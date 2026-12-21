## Differential fuzzer: nifasm (x86-64) against GNU `as --64`.
##
## Generates random single instructions (sometimes a short sequence) as raw
## `(lenient)` nifasm procs, writes the same instruction in Intel syntax for
## GNU as, and compares the bytes. Different bytes are disassembled with
## `objdump -M intel` and compared after normalisation, so an alternative
## encoding of the same instruction is not a finding. Verdicts:
##
## * `mismatch`         both accept, the decodes differ;
## * `accepts-invalid`  nifasm accepts what GNU as rejects (or warns about);
## * `rejects-valid`    the reverse (mostly the known "not supported yet" gaps);
## * `hazard`           `div`/`idiv` with a divisor in rdx, which the lowering
##                      zeroes / sign-extends first.
##
## Cases are tiny, so process startup is the cost: a batch of cases is ONE
## nifasm run (a proc per case; a rejected case names its proc, is dropped and
## the rest rerun), ONE `as` run (errors name the line) and ONE objdump run.
## Each case is fenced by `mov r11, MAGIC+i` markers, found by byte search.
##
## The shape pool is mnemonic x operand shapes; a shape nobody accepts (or
## nifasm never accepts) is retired at runtime. Findings are minimized by
## dropping instructions and shrinking operands (regs, index, scale, disp,
## imm), one batch of candidates per step, keeping the same verdict.
##
##   nim c -d:release -o:nifasm/asmfuzz nifasm/asmfuzz.nim
##   nifasm/asmfuzz --seed:1 --minutes:45      # campaign
##   nifasm/asmfuzz --seed:7 --count:2000      # fixed number of cases
##
## `--out:DIR` (default `asmfuzz.out`) gets log.csv (time_s, programs,
## finding_id, kind, signature), findings.txt and summary.txt; `--work:DIR`
## (default `work`) holds the scratch files; `--nifasm:PATH` picks the binary.

import std / [os, osproc, strutils, random, times, strformat, parseopt, tables, algorithm]

type
  Operand = object
    kind: char         ## 'r' gpr, 'x' xmm, 'i' imm, 'm' mem, 'n' bare int, 'l' label, 'g' global/rodata
    bits: int          ## width for 'r' and 'm' (0 = untyped mem)
    signed: bool       ## signed cast `(i N)` instead of `(u N)`
    reg: int           ## register, or the base of a mem operand (-1: no-base scaled mem)
    index, scale: int  ## mem index register (-1: none) and its scale
    val: int           ## imm, disp, bare int, or global index (0:gi32 1:gu32 2:gi64 3:rf64)
    hasDisp: bool
  Instr = (string, seq[Operand])  ## mnemonic, operands
  Case = seq[Instr]
  Outcome = object
    nifOk, gasOk: bool           ## the assembler accepted the case
    nifBytes, gasBytes: string   ## encoding between the markers
    nifErr, gasErr: string
    verdict: string              ## "ok", "mismatch", ... (see module doc)
    nifAsm, gasAsm: seq[string]  ## normalised objdump lines, only when the bytes differ

const
  R64 = "rax rcx rdx rbx rsp rbp rsi rdi r8 r9 r10 r11 r12 r13 r14 r15".split
  R32 = "eax ecx edx ebx esp ebp esi edi r8d r9d r10d r11d r12d r13d r14d r15d".split
  R16 = "ax cx dx bx sp bp si di r8w r9w r10w r11w r12w r13w r14w r15w".split
  R8 = "al cl dl bl spl bpl sil dil r8b r9b r10b r11b r12b r13b r14b r15b".split
  Imms = [0, 1, -1, 2, 127, 128, -128, -129, 255, 256, 32767, 32768, -32768, -32769,
    65535, 65536, 0x7fffffff, 0x80000000, -0x80000000, -0x80000001, 0xffffffff,
    0x100000000, high(int), low(int), 63, 64, 31, 32, 7, 8]  # no >= 2^63: crashes nifasm (08.md)
  Disps = [0, 1, 127, -128, 128, -129, 255, 4096, -4096, 0x7fffffff, -0x80000000, 1000, -300]
  Cond = "e z ne nz a nbe ae nb nc b nae c be na g nle ge nl l nge le ng o no s ns p np pe po".split
  SetCond = "e z ne nz a nbe ae nb nc b nae c be na g nle ge nl l nge le ng o s p".split
  Jcc = "jmp je jz jne jnz jg jge jl jle ja jae jb jbe jo jno js jns jp jng jnge jna jnae".split
  SysReg = "ltr rdcr0 rdcr2 rdcr3 rdcr4 rdcr8 wrcr0 wrcr3 wrcr4 wrcr8 wrds wres wrss wrfs wrgs".split
  GlobNif = ["gi32.0", "gu32.0", "gi64.0", "rf64.0"]
  GlobGas = ["gi32", "gu32", "gi64", "rf64"]
  Slots = "r8 r16 r32 r64 m8 m16 m32 m64 mraw i x cl".split  ## operand shapes, see `randOp`
  Unary = ("inc dec neg not push pop mul div idiv setcc jmp clflush clflushopt " &
    "prefetcht0 prefetcht1 prefetcht2 prefetchnta invlpg cmpxchg8b lea").split  # bswap/lgdt/lidt: see shapePool
  Binary = ("add sub and or xor cmp test adc sbb mov shl shr sal sar rol ror rcl rcr bt bts btr btc " &
    "xchg cmpxchg xadd bsf bsr imul lea cmovcc addsd subsd mulsd divsd movsd sqrtsd comisd " &
    "addss subss mulss divss movss sqrtss comiss movapd movdqu movupd movups addpd subpd mulpd " &
    "addps subps mulps punpcklqdq movfq movfd cvtsi2sd cvtsi2ss cvttsd2si cvttss2si cvtsd2ss cvtss2sd").split
  Nullary = ("ret nop syscall mfence sfence lfence pause repmovsb repmovsw repmovsd repmovsq repstosb repstosq " &
    "cli sti hlt int3 ud2 cld swapgs iretq lretq pushfq popfq cpuid rdtsc rdmsr wrmsr xgetbv xsetbv " &
    "in8 in16 in32 out8 out16 out32").split
  NoPtrMem = ["lea", "prefetcht0", "prefetcht1", "prefetcht2", "prefetchnta", "clflush", "clflushopt", "lgdt", "lidt", "invlpg"]
  Lockable = "add sub and or xor adc sbb xadd cmpxchg xchg btc bts btr inc dec neg not".split
  Magic = 0x5AC1635200000000  ## high half tags a marker; low half is 2*case (+1 at the end)
  Batch = 64

var
  nifasm = "/home/ageralis/Projects/nimony/bin/nifasm"
  work = "work"
  rng: Rand

proc regs(bits: int): seq[string] = (if bits == 8: R8 elif bits == 16: R16 elif bits == 32: R32 else: R64)
proc ptrOf(bits: int): string = (if bits == 8: "byte ptr " elif bits == 16: "word ptr " elif bits == 32: "dword ptr " elif bits == 64: "qword ptr " else: "")

# ---- operands and rendering --------------------------------------------------------

proc renderOp(o: Operand): (string, string) =
  ## (nifasm, GNU as) text of one operand
  let c = (if o.signed: "i" else: "u")
  case o.kind
  of 'r': ((if o.bits == 64: "(" & R64[o.reg] & ")" else: &"(cast ({c} {o.bits}) ({R64[o.reg]}))"), regs(o.bits)[o.reg])
  of 'x': (&"(xmm{o.reg})", &"xmm{o.reg}")
  of 'i', 'n': ($o.val, $o.val)
  of 'g': (GlobNif[o.val], &"[rip+{GlobGas[o.val]}]")
  of 'l': ("", "")
  else:
    var n, g: string
    if o.reg < 0:
      # no-base scaled form `(mem 0 idx scale [disp])` -> `[idx*scale+disp]` (SIB base=101)
      n = &"(mem 0 ({R64[o.index]}) {o.scale}"
      g = &"{R64[o.index]}*{o.scale}"
      if o.hasDisp:
        n.add " " & $o.val
        g.add (if o.val >= 0: "+" else: "") & $o.val
      else: g.add "+0"
    else:
      n = "(mem (" & R64[o.reg] & ")"
      g = R64[o.reg]
      if o.index >= 0:
        n.add &" ({R64[o.index]}) {o.scale}"
        g.add &"+{R64[o.index]}*{o.scale}"
      if o.hasDisp:
        n.add " " & $o.val
        g.add (if o.val >= 0: "+" else: "") & $o.val
    n.add ")"
    ((if o.bits > 0: &"(cast ({c} {o.bits}) {n})" else: n), ptrOf(o.bits) & "[" & g & "]")

proc render(it: Instr; id = 0): (string, string) =
  ## (nifasm, GNU as) text of one instruction; translates pseudo-mnemonics
  ## (`movfq`, `imul3`, `lea3`, `callr`, `repmovsb`...). `id` disambiguates local
  ## labels/vars in multi-instruction cases. The as side may span several lines.
  var (mn, ops) = it
  if mn.startsWith("lock "):
    let (n, g) = render((mn[5..^1], ops), id)
    return ("(lock " & n & ")", "lock " & g)
  # indirect register call via a typed proc-pointer local (only path to `emitCallReg`)
  if mn == "callr":
    let r = R64[ops[0].reg]
    return (&"(var :f{id}.0 ({r}) fn_t.0) (prepare f{id}.0 (call))", "call " & r)
  # forward branch to a local label: both assemblers relax over `nop` to rel8
  if ops.len == 1 and ops[0].kind == 'l':
    return (&"({mn} (lab L{id}.0)) (nop) (lab :L{id}.0)", &"{mn} 1f\nnop\n1:")
  # RIP-relative lea to a local label right after it (exact disp32 = 0)
  if mn == "lea" and ops.len == 2 and ops[1].kind == 'l':
    let r = R64[ops[0].reg]
    return (&"(lea ({r}) (lab L{id}.0)) (lab :L{id}.0)", &"lea {r}, [rip+1f]\n1:")
  # 3-operand `(lea dest base disp)` form (`leaRegBase`)
  if mn == "lea3":
    let (d, b, v) = (R64[ops[0].reg], R64[ops[1].reg], ops[2].val)
    return (&"(lea ({d}) ({b}) {v})", &"lea {d}, [{b}{(if v >= 0: \"+\" else: \"\")}{v}]")
  # RIP-relative global load/store (`emitMovRipPlaceholder`: 32/64-bit signed/unsigned)
  if mn == "gload":
    let (r, g) = (ops[0].reg, ops[1].val)
    let gas = if g == 0: &"movsxd {R64[r]}, dword ptr [rip+{GlobGas[g]}]"
              elif g == 1: &"mov {R32[r]}, dword ptr [rip+{GlobGas[g]}]"
              else: &"mov {R64[r]}, qword ptr [rip+{GlobGas[g]}]"
    return (&"(gload ({R64[r]}) {GlobNif[g]})", gas)
  if mn == "gstore":
    let (r, g) = (ops[0].reg, ops[1].val)
    let gas = if g <= 1: &"mov dword ptr [rip+{GlobGas[g]}], {R32[r]}"
              else: &"mov qword ptr [rip+{GlobGas[g]}], {R64[r]}"
    return (&"(gstore ({R64[r]}) {GlobNif[g]})", gas)
  var ns, gs: seq[string]
  var num = -1   # bare trailing int (a width); as has no operand for it
  var hasXmm = false
  for o in ops:
    if o.kind == 'x': hasXmm = true
  for o in ops:
    var (n, g) = renderOp(o)
    # an uncast `(mem ..)` is a 64-bit operand to nifasm ("(i 64)"); say so to as,
    # which otherwise calls it ambiguous or takes the register's width
    if o.kind == 'm' and o.bits == 0 and not hasXmm and mn notin NoPtrMem:
      g = "qword ptr " & g
    if o.kind == 'g' and mn in ["movsd", "movss"]:
      g = (if mn == "movsd": "qword ptr " else: "dword ptr ") & g
    ns.add n
    if o.kind == 'n': num = o.val else: gs.add g
  # nifasm's shift/rotate count register is RCX whatever its cast: it means CL
  if mn in ["shl", "shr", "sal", "sar", "rol", "ror", "rcl", "rcr"] and ops.len == 2 and
      ops[1].kind == 'r' and ops[1].reg == 1:
    gs[1] = "cl"
  # the width operand of popcnt/movzx/movsx sizes an uncast register source
  if mn in ["popcnt", "movzx", "movsx"] and num in [8, 16, 32] and ops.len >= 2 and
      ops[1].kind == 'r' and ops[1].bits == 64:
    gs[1] = regs(num)[ops[1].reg]
    if mn == "popcnt": gs[0] = regs(num)[ops[0].reg]
  var nif = "(" & mn & (if ns.len > 0: " " & ns.join(" ") else: "") & ")"
  var gm = mn
  case mn
  of "mov":
    # nifasm's `mov` extends narrow memory loads (`emitLoadExt`, signed or unsigned)
    # and truncates 64-bit register stores (`emitMovToMemSized`)
    if ops.len == 2 and ops[0].kind == 'r' and ops[0].bits == 64 and
        ops[1].kind == 'm' and ops[1].bits in [8, 16, 32]:
      if ops[1].signed: gm = (if ops[1].bits == 32: "movsxd" else: "movsx")
      elif ops[1].bits == 32: gs[0] = R32[ops[0].reg]
      else: gm = "movzx"
    elif ops.len == 2 and ops[0].kind == 'm' and ops[0].bits in [8, 16, 32] and
        ops[1].kind == 'r' and ops[1].bits == 64:
      gs[1] = regs(ops[0].bits)[ops[1].reg]
  of "movfq": gm = "movq"
  of "movfd":
    gm = "movd"
    for i, o in ops:
      if o.kind == 'r' and o.bits == 64: gs[i] = R32[o.reg]
  of "div", "idiv":
    # nifasm's div names rdx:rax and sets up rdx itself; as needs that spelled out
    if ops.len == 1:
      return (&"({mn} (rdx) (rax) {ns[0]})", (if mn == "div": "xor rdx, rdx\n" else: "cqo\n") & mn & " " & gs[0])
  of "movzx":
    if num == 32:   # a 32-bit mov zero-extends already
      gm = "mov"
      gs[0] = R32[ops[0].reg]
  of "movsx":
    if num == 32: gm = "movsxd"
  of "bswap":
    if num > 0: gs[0] = regs(num)[ops[0].reg]
  of "imul3":
    nif = "(imul " & ns.join(" ") & ")"
    gm = "imul"
  of "ltr": gs[0] = R16[ops[0].reg]
  of "lretq": gm = "retfq"
  of "in8": return ("(in8)", "in al, dx")
  of "in16": return ("(in16)", "in ax, dx")
  of "in32": return ("(in32)", "in eax, dx")
  of "out8": return ("(out8)", "out dx, al")
  of "out16": return ("(out16)", "out dx, ax")
  of "out32": return ("(out32)", "out dx, eax")
  else:
    if mn.startsWith("rep"): gm = "rep " & mn[3..^1]
    elif mn.startsWith("rdcr"): return (nif, &"mov {gs[0]}, {mn[2..^1]}")
    elif mn.startsWith("wrcr"): return (nif, &"mov {mn[2..^1]}, {gs[0]}")
    elif mn in ["wrds", "wres", "wrss", "wrfs", "wrgs"]: return (nif, &"mov {mn[2..^1]}, {R32[ops[0].reg]}")
  (nif, gm & (if gs.len > 0: " " & gs.join(", ") else: ""))

proc hazard(c: Case): bool =
  ## `div`/`idiv` whose divisor uses rdx, which the lowering clobbers first
  for (mn, ops) in c:
    if mn in ["div", "idiv"] and ops.len == 1:
      let o = ops[0]
      if o.reg == 2 and o.kind in {'r', 'm'} or o.kind == 'm' and o.index == 2: return true

proc randOp(slot: string): Operand =
  case slot[0]
  of 'c': Operand(kind: 'r', bits: 8, reg: 1)
  of 'r':
    let b = parseInt(slot[1..^1])
    Operand(kind: 'r', bits: b, signed: b < 64 and rng.rand(1) == 0, reg: rng.rand(15))
  of 'x': Operand(kind: 'x', reg: rng.rand(15))
  of 'n': Operand(kind: 'n', val: parseInt(slot[1..^1]))
  of 'l': Operand(kind: 'l')
  of 'g': Operand(kind: 'g', val: (if slot.len > 1: parseInt(slot[1..^1]) else: rng.rand(2)))
  of 'd': Operand(kind: 'i', val: rng.sample(Disps))
  of 'u': Operand(kind: 'i', val: rng.rand((1 shl parseInt(slot[1..^1])) - 1))
  of 'i': Operand(kind: 'i', val: (if rng.rand(1.0) < 0.85: rng.sample(Imms) else: rng.rand(-1 shl 31 .. 1 shl 31)))
  else:
    var ix = rng.rand(14)
    if ix >= 4: inc ix   # rsp cannot be an index
    let b = (if slot == "mraw": 0 else: parseInt(slot[1..^1]))
    let noBase = rng.rand(1.0) < 0.15
    Operand(kind: 'm', bits: b, signed: b in [8, 16, 32] and rng.rand(1) == 0,
       reg: (if noBase: -1 else: rng.rand(15)),
       index: (if noBase or rng.rand(1.0) < 0.5: ix else: -1), scale: rng.sample([1, 2, 4, 8]),
       hasDisp: rng.rand(13) > 0, val: rng.sample(Disps))

proc instr(shape: seq[string]): Instr =
  ## a random instruction of `shape` (mnemonic, then operand slots)
  var mn = shape[0]
  if mn == "setcc": mn = "set" & rng.sample(SetCond)
  elif mn == "cmovcc": mn = "cmov" & rng.sample(Cond)
  var ops: seq[Operand]
  for s in shape[1..^1]: ops.add randOp(s)
  if mn in Lockable and ops.len > 0 and ops[0].kind == 'm' and rng.rand(1.0) < 0.15: mn = "lock " & mn
  (mn, ops)

proc shapePool(): seq[seq[string]] =
  for m in Unary:
    for a in Slots: result.add @[m, a]
  for m in Binary:
    for a in Slots:
      for b in Slots: result.add @[m, a, b]
  for m in Nullary: result.add @[m]
  for m in ["movzx", "movsx"]:
    for n in ["n8", "n16", "n32"]:
      for s in "r8 r16 r32 r64 m8 m16 m32 m64".split: result.add @[m, "r64", s, n]
  for n in ["n16", "n32", "n64"]:
    for s in "r16 r32 r64 m16 m32 m64".split:
      result.add @["popcnt", "r64", s, n]
      result.add @["popcnt", "r32", s, n]
    for s in ["r16", "r32", "r64"]: result.add @["bswap", s, n]
  for d in ["r16", "r32", "r64"]:
    for s in "r16 r32 r64 m16 m32 m64 mraw".split: result.add @["imul3", d, s, "i"]
  # control flow, RIP-relative labels/globals/rodata, 3-op SSE, ring-0 system ops
  result.add @["callr", "r64"]
  for m in Jcc: result.add @[m, "l"]
  result.add @["lea", "r64", "l"]
  result.add @["lea3", "r64", "r64", "d"]
  for m in ["gload", "gstore", "lea"]: result.add @[m, "r64", "g"]
  result.add @["lea", "r64", "g3"]
  for m in ["movsd", "movss"]: result.add @[m, "x", "g3"]
  result.add @["shufps", "x", "x", "u8"]
  for m in ["roundsd", "roundss"]: result.add @[m, "x", "x", "u4"]
  for m in ["lgdt", "lidt"]: result.add @[m, "mraw"]
  for m in SysReg: result.add @[m, "r64"]

# ---- running the tools (one process per batch) --------------------------------------

proc markers(b: string): Table[int, string] =
  ## case index -> bytes between its `mov r11, Magic+2i` and `Magic+2i+1` markers
  var start: Table[int, int]
  var p = 0
  while true:
    p = b.find("\x49\xbb", p)   # REX.W `mov r11, imm64`
    if p < 0 or p + 10 > b.len: break
    var v = 0
    for j in countdown(9, 2): v = v shl 8 or ord(b[p + j])
    if v shr 32 == Magic shr 32:
      let i = (v and 0xffffffff) shr 1
      if (v and 1) == 0: start[i] = p + 10
      elif i in start: result[i] = b[start[i] ..< p]
      p += 10
    else: inc p

proc runNifasm(cs: seq[Case]; idx: seq[int]; rs: var seq[Outcome]) =
  ## assembles cases `idx` in one file, one proc `c<i>` each
  var idx = idx
  let src = work / "b.nif"
  let outf = work / "b.out"
  while idx.len > 0:
    var s = "(.nif27)\n(.index)\n(stmts\n" &
      "(type :fn_t.0 (proctype (params) (result) (clobber)))\n" &
      "(gvar :gi32.0 (i 32))\n(gvar :gu32.0 (u 32))\n(gvar :gi64.0 (i 64))\n" &
      "(rodata :rf64.0 \"12345678\")\n"
    for i in idx:
      var body = ""
      for j, it in cs[i]: body.add " " & render(it, j)[0]
      s.add &"(proc :c{i}.0 (params) (result) (clobber) (lenient) (stmts (mov (r11) {Magic + 2*i}){body} (mov (r11) {Magic + 2*i + 1})))\n"
    writeFile(src, s & ")\n")
    removeFile(outf)
    let (o, code) = execCmdEx(quoteShell(nifasm) & " -o:" & quoteShell(outf) & " " & quoteShell(src))
    if code == 0 and fileExists(outf):
      let m = markers(readFile(outf))
      for i in idx:
        rs[i].nifOk = true
        rs[i].nifBytes = m.getOrDefault(i)
      return
    # nifasm stops at the first error, which names the proc: drop that case, rerun the rest
    let k = o.find("in proc c")
    var bad = -1
    if k >= 0:
      var j = k + 9
      while j < o.len and o[j].isDigit: inc j
      if j > k + 9: bad = parseInt(o[k + 9 ..< j])
    if bad in idx:
      rs[bad].nifErr = o.strip
      idx.delete(idx.find(bad))
    elif idx.len == 1:
      rs[idx[0]].nifErr = o.strip
      return
    else:                 # unattributed (a crash): bisect
      runNifasm(cs, idx[0 ..< idx.len div 2], rs)
      runNifasm(cs, idx[idx.len div 2 .. ^1], rs)
      return

proc runGas(cs: seq[Case]; idx: seq[int]; rs: var seq[Outcome]) =
  ## assembles cases `idx` in one file
  var idx = idx
  let src = work / "b.s"
  let outf = work / "b.o"
  while idx.len > 0:
    var s = ".intel_syntax noprefix\n.bss\ngi32: .zero 4\ngu32: .zero 4\ngi64: .zero 8\n.section .rodata\nrf64: .quad 0\n.text\n"
    var owner = newSeq[int](s.count('\n') + 1)   # line number (1-based) -> case
    for k in 0 ..< owner.len: owner[k] = -1
    for i in idx:
      var lines = @[&"mov r11, {Magic + 2*i}"]
      for j, it in cs[i]: lines.add render(it, j)[1].splitLines
      lines.add &"mov r11, {Magic + 2*i + 1}"
      for l in lines:
        s.add l & "\n"
        owner.add i
    writeFile(src, s)
    removeFile(outf)
    let (o, code) = execCmdEx("as --64 -o " & quoteShell(outf) & " " & quoteShell(src))
    # as reports every bad line (warnings too): all those cases are rejects, the rest rerun
    var bad: seq[int]
    for l in o.splitLines:
      # `file:line: message`
      let a = l.find(':')
      let b = if a < 0: -1 else: l.find(':', a + 1)
      if b < 0 or l.find(':', b + 1) < 0: continue
      let num = l.substr(a + 1, b - 1)
      if num.len > 0 and num.allCharsInSet(Digits):
        let i = owner[parseInt(num)]
        if i < 0: continue
        rs[i].gasErr.add l.strip & "\n"
        if i notin bad: bad.add i
    if code == 0 and fileExists(outf):
      let m = markers(readFile(outf))
      for i in idx:
        if i notin bad:
          rs[i].gasOk = true
          rs[i].gasBytes = m.getOrDefault(i)
      return
    if bad.len == 0:
      for i in idx: rs[i].gasErr = o
      return
    var rest: seq[int]
    for i in idx:
      if i notin bad: rest.add i
    idx = rest

proc normalize(l: string): string =
  ## hides objdump spellings that differ between equivalent encodings (zero disp, 0x66 prefix)
  for w in l.splitWhitespace:
    if result.len > 0: result.add ' '
    result.add w
  result = result.replace("+0x0]", "]").replace("data16 ", "")
  # equivalent spellings: `shl r,1` (D1) vs `shl r,0x1` (C1 ib), `xchg a,b` vs `xchg b,a`,
  # `lea a,[b]` vs `mov a,b`
  if result.endsWith(",1"): result = result[0 ..< ^2] & ",0x1"
  let sp = result.find(' ')
  let c = result.find(',')
  if sp > 0 and c > sp and result.find(',', c + 1) < 0:
    let (op, a, b) = (result[0 ..< sp], result[sp + 1 ..< c], result[c + 1 .. ^1])
    if op == "xchg" and '[' notin a and '[' notin b and b < a: result = "xchg " & b & "," & a
    elif op == "lea" and b.len > 2 and b[0] == '[' and b[^1] == ']' and
        b[1 ..< ^1].allCharsInSet(Letters + Digits):
      result = "mov " & a & "," & b[1 ..< ^1]

proc isNop(s: string): bool =
  ## `nop`, `lea r, [r]` (normalised to `mov r,r`), or a move of a 64-bit or xmm
  ## register to itself, where nifasm may emit nothing
  if s == "nop": return true
  let sp = s.find(' ')
  let c = s.find(',')
  if sp < 0 or c < sp or s.find(',', c + 1) >= 0: return false
  let (op, a, b) = (s[0 ..< sp], s[sp + 1 ..< c], s[c + 1 .. ^1])
  a == b and (op == "mov" and a in R64 or op in ["movss", "movsd", "movaps", "movapd"])

proc symbolizeBranches(ls: seq[(int, string)]; size: int): seq[string] =
  ## A direct branch names its target as `@<k>`, the k-th instruction that is not a
  ## no-op, or `@end`, instead of an address: a shorter encoding earlier in the
  ## sequence (`shr eax,1` as D1, no pad REX before a RIP store) moves every
  ## address after it, and nifasm drops self-moves. A target that is itself a
  ## direct `jmp` is followed, as nifasm threads `jcc L0` to where `L0: jmp L1` goes.
  var at: Table[int, int]   # address -> index in ls
  var rank = newSeq[int](ls.len)
  var k = 0
  for i, (a, t) in ls:
    at[a] = i
    rank[i] = k
    if not isNop(t): inc k
  proc target(t: string): int =
    ## the address of a direct branch `t`, or -1
    let sp = t.find(' ')
    if sp < 0 or t[0] notin {'j', 'c', 'l'} or not t.substr(sp + 1).startsWith("0x"): return -1
    let op = t.substr(0, sp - 1)
    if not (op[0] == 'j' or op == "call" or op.startsWith("loop")): return -1
    try: result = parseHexInt(t.substr(sp + 1).split(' ')[0]) except ValueError: result = -1
  for (a, t) in ls:
    var d = target(t)
    if d < 0:
      result.add t
      continue
    var hops = 0
    while d in at and hops < 4 and ls[at[d]][1].startsWith("jmp 0x"):
      let d2 = target(ls[at[d]][1])
      if d2 < 0 or d2 == d: break
      d = d2
      inc hops
    let name = if d in at: "@" & $rank[at[d]] elif d == size: "@end" else: "@?" & $d
    result.add t.substr(0, t.find(' ')) & name

proc disasm(bs: seq[string]): seq[seq[string]] =
  ## one objdump call for all byte strings
  result = newSeq[seq[string]](bs.len)
  var ls = newSeq[seq[(int, string)]](bs.len)
  var files: seq[string]
  var which: Table[string, int]
  for i, b in bs:
    if b.len == 0: continue
    let f = work / &"d{i}.bin"
    writeFile(f, b)
    files.add quoteShell(f)
    which[f] = i
  if files.len == 0: return
  let (o, _) = execCmdEx("objdump -D -b binary -mi386:x86-64 -M intel " & files.join(" "))
  var cur = -1
  for l in o.splitLines:
    if l.endsWith("file format binary"): cur = which.getOrDefault(l.substr(0, l.find(':') - 1), -1)
    elif cur >= 0:
      # `   addr:\tbytes\tinstruction`
      let t1 = l.find('\t')
      let t2 = if t1 < 0: -1 else: l.find('\t', t1 + 1)
      if t2 < 0: continue
      var e = t1 - 1
      while e >= 0 and l[e] in Whitespace: dec e
      if e >= 0 and l[e] == ':':
        var a = -1
        try: a = parseHexInt(l.substr(0, e - 1).strip) except ValueError: discard
        ls[cur].add (a, normalize(l.substr(t2 + 1)))
  for i in 0 ..< bs.len: result[i] = symbolizeBranches(ls[i], bs[i].len)

proc immTooWide(c: Case): bool =
  ## an immediate that fits neither the signed nor the unsigned range of its
  ## memory or register operand's width, which GNU as truncates without a word
  for (mn, ops) in c:
    var bits = 0
    for o in ops:
      if o.kind in {'m', 'r'} and o.bits > 0: bits = o.bits
    for o in ops:
      if o.kind == 'i' and bits in [8, 16, 32] and
          (o.val < -(1 shl (bits - 1)) or o.val > (1 shl bits) - 1): return true

proc hasGlob(c: Case): bool =
  ## true if any operand targets a global/rodata symbol whose RIP disp32 differs
  ## between nifasm's linked ELF and gas's unrelocated object file
  for (_, ops) in c:
    for o in ops:
      if o.kind == 'g': return true

proc normRip(s: string): string =
  ## masks the patched RIP displacement and 7-byte pad REX (`emitMovRipPlaceholder`)
  result = s
  let h = result.find(" # ")
  if h >= 0: result.setLen h
  if result.startsWith("rex "): result = result.substr(4)
  let p = result.find("[rip")
  if p >= 0:
    let q = result.find(']', p)
    if q > p: result = result.substr(0, p - 1) & "[rip+SYM]" & result.substr(q + 1)

proc eval(cs: seq[Case]): seq[Outcome] =
  ## runs both assemblers on the batch, objdump only where the bytes differ
  result = newSeq[Outcome](cs.len)
  var all: seq[int]
  for i in 0 ..< cs.len: all.add i
  runNifasm(cs, all, result)
  runGas(cs, all, result)
  var unsure: seq[int]
  for i, r in result.mpairs:
    r.verdict = if not r.nifOk and not r.gasOk: "ok"
                elif not r.nifOk and "does not fit a" in r.nifErr: "ok"   # as truncates the immediate silently
                elif not r.nifOk and "Immediate too large" in r.nifErr and immTooWide(cs[i]): "ok"   # likewise
                elif not r.nifOk: "rejects-valid"
                elif not r.gasOk: "accepts-invalid"
                elif r.nifBytes == r.gasBytes: "ok"
                elif r.nifBytes.len == 3 and r.nifBytes[0] == '\x48' and r.nifBytes[1] == '\x87' and (ord(r.nifBytes[2]) shr 6) == 3 and
                     ((ord(r.nifBytes[2]) shr 3) and 7) == (ord(r.nifBytes[2]) and 7) and r.gasBytes == "\x90": "ok"   # xchg r,r == nop
                else: (unsure.add i; "?")
    if r.verdict == "ok" and hazard(cs[i]): r.verdict = "hazard"
  if unsure.len == 0: return
  var bs: seq[string]
  for i in unsure: bs.add [result[i].nifBytes, result[i].gasBytes]
  let ds = disasm(bs)
  for j, i in unsure:
    let r = addr result[i]
    r.nifAsm = ds[2*j]
    r.gasAsm = ds[2*j + 1]
    if hasGlob(cs[i]):
      for l in r.nifAsm.mitems: l = normRip(l)
      for l in r.gasAsm.mitems: l = normRip(l)
    # nifasm may drop a no-op (a self-move) anywhere in the sequence, so compare without as's
    var gasReal: seq[string]
    for g in r.gasAsm:
      if not isNop(g): gasReal.add g
    r.verdict = if r.nifAsm == r.gasAsm or r.nifAsm == gasReal: "ok"
                else: "mismatch"

proc errKey(e: string): string =
  ## the error message without its location, so equal errors group together
  for l in e.splitLines:
    if "Error" in l:
      result = l.strip
      for cut in [" at ???", " in proc"]:
        let k = result.find(cut)
        if k >= 0: result.setLen k
      return result.substr(0, 89)
  let s = e.strip
  let k = s.rfind({'\r', '\n'})   # the last line
  s.substr(k + 1, k + 90)

proc bucket(r: Outcome): string =
  ## what the minimizer must keep: the verdict, plus the error for rejects
  if r.verdict == "rejects-valid": r.verdict & " :: " & errKey(r.nifErr) else: r.verdict

# ---- minimizer ---------------------------------------------------------------------

proc shrinks(o: Operand): seq[Operand] =
  ## simpler variants of `o`, one change each
  template alt(f, v) =
    var y = o
    y.f = v
    result.add y
  case o.kind
  of 'r', 'x':
    if o.kind == 'r' and o.signed: alt(signed, false)
    for i in 0..1:
      if o.reg > i and (o.kind == 'r' or i == 0): alt(reg, i)
  of 'i':
    for v in [0, 1, 5]:
      if o.val == low(int) or abs(v) < abs(o.val): alt(val, v)
  of 'm':
    if o.signed: alt(signed, false)
    if o.reg < 0: alt(reg, 0)
    if o.index >= 0 and o.reg >= 0:   # no index: scale back to 1
      var y = o
      (y.index, y.scale) = (-1, 1)
      result.add y
    if o.index >= 0 and o.scale != 1: alt(scale, 1)
    if o.hasDisp: alt(hasDisp, false)
    if o.hasDisp and o.val notin [0, 1]: alt(val, 1)
    if o.index > 1: alt(index, 1)
    for b in 0..1:
      if o.reg > b: alt(reg, b)
  else: discard

proc minimize(c: Case; want: string): Case =
  ## greedy: take the first candidate that keeps bucket `want`, until none does
  result = c
  while true:
    var cands: seq[Case]
    if result.len > 1:
      for i in 0 ..< result.len:
        var t = result
        t.delete(i)
        cands.add t
    for i, (mn, ops) in result:
      for j, o in ops:
        for s in shrinks(o):
          var t = result
          t[i][1][j] = s
          cands.add t
    if cands.len == 0: return
    var hit = -1
    for start in countup(0, cands.len - 1, Batch):
      let rs = eval(cands[start ..< min(cands.len, start + Batch)])
      for j, r in rs:
        if bucket(r) == want:
          hit = start + j
          break
      if hit >= 0: break
    if hit < 0: return
    result = cands[hit]

# ---- driver ------------------------------------------------------------------------

proc hex(b: string): string =
  for c in b: result.add toHex(ord(c), 2).toLowerAscii & " "

proc main() =
  var seed = 1
  var count = 0
  var minutes = 0.0
  var outDir = "asmfuzz.out"
  for kind, k, v in getopt():
    case k
    of "seed": seed = parseInt(v)
    of "count": count = parseInt(v)
    of "minutes": minutes = parseFloat(v)
    of "out": outDir = v
    of "work": work = v
    of "nifasm": nifasm = v
    else: quit "unknown option: " & k
  if count == 0 and minutes == 0: count = 1000
  rng = initRand(seed)
  createDir(outDir)
  createDir(work)
  let shapes = shapePool()
  var tries, nifAcc, anyAcc = newSeq[int](shapes.len)   # per shape, plain single-instruction cases only
  var live: seq[int]
  for k in 0 ..< shapes.len: live.add k
  let log = open(outDir / "log.csv", fmAppend)
  let findings = open(outDir / "findings.txt", fmAppend)
  if log.getFileSize == 0: log.writeLine "time_s,programs,finding_id,kind,signature"
  var seen: seq[string]   # signatures already reported
  var capped: CountTable[string]   # findings per group before minimizing; caps the expensive repeats
  var counts: CountTable[string]
  var total, fid = 0
  let start = epochTime()
  while (count == 0 or total < count) and (minutes == 0 or epochTime() - start < minutes * 60):
    var batch: seq[Case]
    var shapeOf: seq[int]   # -1: a sequence or locked, so it says nothing about one shape
    for b in 0 ..< (if count > 0: min(Batch, count - total) else: Batch):
      let k = rng.sample(live)
      var c = @[instr(shapes[k])]
      if rng.rand(1.0) < 0.1:
        for j in 0 .. rng.rand(2): c.insert(instr(shapes[rng.sample(live)]), 0)
      batch.add c
      shapeOf.add (if c.len == 1 and not c[0][0].startsWith("lock "): k else: -1)
    let rs = eval(batch)
    for i, r in rs:
      inc total
      counts.inc r.verdict
      if shapeOf[i] >= 0:
        inc tries[shapeOf[i]]
        if r.nifOk: inc nifAcc[shapeOf[i]]
        if r.nifOk or r.gasOk: inc anyAcc[shapeOf[i]]
      if r.verdict == "ok": continue
      var mns: seq[string]
      for it in batch[i]: mns.add it[0]
      let group = r.verdict & " " & mns.join(",") & " " & (if shapeOf[i] >= 0: shapes[shapeOf[i]].join(",") else: "seq")
      capped.inc group
      if capped[group] > 6: continue
      # a hazard is one instruction's property: keep that instruction, no minimizing
      var small: Case
      if r.verdict == "hazard":
        for it in batch[i]:
          if hazard(@[it]):
            small = @[it]
            break
      else: small = minimize(batch[i], bucket(r))
      var again = eval(@[small])[0]
      let ds = disasm(@[again.nifBytes, again.gasBytes])
      (again.nifAsm, again.gasAsm) = (ds[0], ds[1])
      var nif, gas: seq[string]
      for j, it in small:
        let (a, b) = render(it, j)
        nif.add a
        gas.add b
      var sig = r.verdict & " | " & nif.join(" ")
      if r.verdict == "rejects-valid": sig.add " :: " & errKey(again.nifErr)
      if sig in seen: continue
      seen.add sig
      inc fid
      let secs = int(epochTime() - start)
      log.writeLine &"{secs},{total},{fid},{r.verdict},\"" & sig.replace('"', '\'') & "\""
      log.flushFile
      findings.write &"## {fid} {r.verdict} t={secs}s n={total}\nnif: {nif.join(\" \")}\ngas: {gas.join(\"; \")}\n" &
        (if again.nifOk: &"nifasm: {hex(again.nifBytes)}| {again.nifAsm.join(\"; \")}\n" else: &"nifasm rejects: {errKey(again.nifErr)}\n") &
        (if again.gasOk: &"as:     {hex(again.gasBytes)}| {again.gasAsm.join(\"; \")}\n\n" else: &"as rejects: {again.gasErr.strip}\n\n")
      findings.flushFile
      echo &"{secs}s #{total} {sig}"
    # retire shapes nobody accepts and shapes nifasm never accepts (known gaps):
    # they only repeat `ok` or the same rejects-valid and waste the budget
    var keep: seq[int]
    for k in live:
      if not (tries[k] >= 2 and anyAcc[k] == 0 or tries[k] >= 8 and nifAcc[k] == 0): keep.add k
    live = keep
    if live.len == 0: break
  let wall = epochTime() - start
  var cnt: seq[string]
  for k, v in counts: cnt.add &"{k}={v}"
  cnt.sort
  let s = &"seed={seed} programs={total} wall_s={int(wall)} cases_per_s={total.float / wall:.1f} " &
          &"distinct_sigs={seen.len} live_shapes={live.len}/{shapes.len} {cnt.join(\" \")}"
  let f = open(outDir / "summary.txt", fmAppend)
  f.writeLine s
  f.close
  echo s

main()
