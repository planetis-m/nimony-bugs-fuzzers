## Borrow checker fuzzer for Nimony: does the checker refuse a program in every way it can be written?
##
## A case is a family (an aliased view, a loop, a call with two overlapping arguments, an argument
## that waits for a later one, a tuple assignment that moves its own destination) and the choices
## in which it differs from the family's base: how the location is written to, where it lives,
## whether it is reached through a routine that returns `var T`, and so on.
## No choice changes what the borrow rules say, so the checker must refuse all of them.
##
## Oracle: each case is rendered twice and judged by `nimony check`. The unsafe program writes
## to a location while it is borrowed. The safe twin has the same declarations and statements,
## but the write comes first (for a call: the arguments come from two variables). Both
## accepted is a hole; the twin shows that the program is valid Nimony and not a mistake of
## the generator. No program is run, so no unsafe program does harm.
##
## The cases are finite, in one fixed shuffled order; `--seed` is the place to start, and a run
## stops when it has seen them all. Signatures: `hole[CASE]` and `crash[CASE]:MSG`. The reducer
## drops choices while the finding persists, so CASE names only what matters, and each
## signature is logged once per run. A twin refused by a borrow rule is not a finding, as the
## rule may be meant that way; such cases are listed in `strict.log`.
##
##   nim c -d:release -o:borrow/borrowpairs borrow/borrowpairs.nim
##   borrow/borrowpairs --seed:1 --count:20
##   borrow/borrowpairs --count:100000                      # all cases
##   borrow/borrowpairs --case:"view write=tuple" --emit    # print one case and its twin

import std / [os, osproc, strutils, random, times, strformat, parseopt, sets, tables]

type
  Family = enum
    ## famView: a view is alive. famLoop: a loop runs. famCall: two arguments of
    ## one call overlap. famPending: an argument is evaluated, then a later one
    ## writes. famStore: the value of an assignment moves what its destination is in.
    famView = "view", famLoop = "loop", famCall = "call", famPending = "pending", famStore = "store"
  Dim = tuple[name: string, options: seq[string]]  ## the first option is the base
  Change = tuple[dim, option: string]
  Case = object
    family: Family
    changes: seq[Change]

const
  Elems = @["ints", "strings", "text"]
  Owners = @["local", "field", "ref", "param", "distinct"]
  Writes = @["assign", "tuple", "call", "result-call", "result-assign"]
  Dims: array[Family, seq[Dim]] = [
    famView: @[(name: "elem", options: Elems), (name: "binding", options: @["let", "rebound"]),
               (name: "scope", options: @["proc", "module"]), (name: "owner", options: Owners),
               (name: "write", options: Writes)],
    famLoop: @[(name: "elem", options: Elems),
               (name: "source", options: @["direct", "view", "iterator", "closure-iterator"]),
               (name: "scope", options: @["proc", "module"]), (name: "owner", options: Owners),
               (name: "write", options: Writes)],
    famCall: @[(name: "first", options: @["whole", "element"]),
               (name: "callee", options: @["container", "open-array"]),
               (name: "second", options: @["value", "var"]),
               (name: "scope", options: @["proc", "module"]), (name: "owner", options: Owners),
               (name: "path1", options: @["direct", "result"]),
               (name: "path2", options: @["direct", "result", "variable-index"])],
    famPending: @[(name: "scope", options: @["proc", "module"]), (name: "owner", options: Owners),
                  (name: "write", options: Writes)],
    # No plain `o[0] = grow(o)`: there the value is computed first, which is safe.
    famStore: @[(name: "target", options: @["tuple", "tuple-second", "nested"]),
                (name: "elem", options: @["ints", "strings"]), (name: "value", options: @["call", "expression"]),
                (name: "scope", options: @["proc", "module"]), (name: "owner", options: Owners)]]

proc pick(c: Case; dim: string): string =
  ## The option of c for dim: its change, or the base.
  for ch in c.changes:
    if ch.dim == dim: return ch.option
  for d in Dims[c.family]:
    if d.name == dim: return d.options[0]
  raiseAssert "no dimension " & dim & " in " & $c.family

proc name(c: Case): string =
  result = $c.family
  for ch in c.changes: result.add " " & ch.dim & "=" & ch.option

proc possible(c: Case): bool =
  ## A parameter needs a routine, and an element is no container to view.
  if c.pick("owner") == "param" and c.pick("scope") == "module": return false
  if c.family == famCall and c.pick("first") == "element" and
      c.pick("callee") == "open-array": return false
  result = true

proc allCases(): seq[Case] =
  ## Every combination of choices.
  for family in Family:
    var cases = @[Case(family: family)]
    for dim in Dims[family]:
      for i in 0 ..< cases.len:
        for o in 1 ..< dim.options.len:
          var c = cases[i]
          c.changes.add (dim: dim.name, option: dim.options[o])
          cases.add c
    for c in cases:
      if possible(c): result.add c

# ------------------------------------------------------------------ rendering

type
  Text = object
    typ, elem, init, fresh: string   ## the container, its element, two values

  Parts = object
    decls, setup, body: seq[string]

proc text(elem: string): Text =
  case elem
  of "ints": Text(typ: "seq[int]", elem: "int", init: "@[1, 2, 3]", fresh: "@[4, 5, 6]")
  of "strings":
    Text(typ: "seq[string]", elem: "string",
         init: "@[\"the first string, long enough for the heap\"]",
         fresh: "@[\"another string, long enough for the heap\"]")
  else:
    Text(typ: "string", elem: "char", init: "\"the first string, long enough for the heap\"",
         fresh: "\"another string, long enough for the heap\"")

proc rootType(c: Case; t: Text): string =
  case c.pick("owner")
  of "field", "ref": "Obj"
  of "distinct": "Alias"
  else: t.typ

proc place(c: Case; t: Text; root: string): string =
  ## The container within the variable root.
  case c.pick("owner")
  of "field", "ref": root & ".s"
  of "distinct": t.typ & "(" & root & ")"
  else: root

proc declare(c: Case; t: Text; root: string): string =
  case c.pick("owner")
  of "field": "var " & root & " = Obj(s: " & t.init & ")"
  of "ref": "var " & root & " = Obj(s: " & t.init & ")"
  of "distinct": "var " & root & " = Alias(" & t.init & ")"
  else: "var " & root & " = " & t.init

proc start(c: Case; t: Text): Parts =
  case c.pick("owner")
  of "field": result.decls.add "type Obj = object\n  s: " & t.typ
  of "ref": result.decls.add "type Obj = ref object\n  s: " & t.typ
  of "distinct": result.decls.add "type Alias = distinct " & t.typ
  else: discard
  result.setup.add declare(c, t, "o")

proc addWhole(p: var Parts; c: Case; t: Text) =
  p.decls.add "proc whole(x: " & rootType(c, t) & "): var " & t.typ & " = " & place(c, t, "x")

proc write(p: var Parts; c: Case; t: Text): string =
  ## A statement that replaces the container.
  let loc = place(c, t, "o")
  let how = c.pick("write")
  if how in ["call", "result-call"]:
    p.decls.add "proc renew(x: var " & t.typ & ") =\n  x = " & t.fresh
  if how in ["result-call", "result-assign"]: addWhole(p, c, t)
  case how
  of "assign": result = loc & " = " & t.fresh
  of "tuple":
    p.setup.add "var n = 0"
    result = "(" & loc & ", n) = (" & t.fresh & ", 1)"
  of "call": result = "renew(" & loc & ")"
  of "result-call": result = "renew(whole(o))"
  else: result = "whole(o) = " & t.fresh

proc viewCase(c: Case; safe: bool): Parts =
  let t = text(c.pick("elem"))
  result = start(c, t)
  let change = result.write(c, t)
  let view = "toOpenArray(" & place(c, t, "o") & ")"
  var borrow = "let v = " & view
  if c.pick("binding") == "rebound":
    result.setup.add "var other = " & t.init
    result.setup.add "var v = toOpenArray(other)"
    borrow = "v = " & view
  result.body = if safe: @[change, borrow] else: @[borrow, change]
  result.body.add "if v.len > 0: echo v[0]"

proc loopCase(c: Case; safe: bool): Parts =
  let t = text(c.pick("elem"))
  result = start(c, t)
  let change = result.write(c, t)
  let loc = place(c, t, "o")
  let source = c.pick("source")
  var over = loc
  case source
  of "view": over = "toOpenArray(" & loc & ")"
  of "iterator", "closure-iterator":
    let pragma = if source == "iterator": "" else: " {.closure.}"
    result.decls.add "iterator each(a: openArray[" & t.elem & "]): " & t.elem & pragma &
      " =\n  for i in 0 ..< a.len: yield a[i]"
    over = "each(" & loc & ")"
  else: discard
  if safe: result.body = @[change, "for x in " & over & ":", "  echo x"]
  else: result.body = @["for x in " & over & ":", "  " & change, "  echo x"]

proc callCase(c: Case; safe: bool): Parts =
  let t = text("strings")
  result = start(c, t)
  let second = if safe: "p" else: "o"
  if safe: result.setup.add declare(c, t, "p")
  let whole = c.pick("first") == "whole"
  let open = c.pick("callee") == "open-array"
  let x = if open: "openArray[string]" elif whole: t.typ else: "string"
  let y = if c.pick("second") == "var": "var string" else: "string"
  let change = if open: "x[0] = \"another string, long enough for the heap\""
               elif whole: "x = " & t.fresh
               else: "x = \"another string, long enough for the heap\""
  result.decls.add "proc put(x: var " & x & "; y: " & y & ") =\n  " & change & "\n  echo y"
  let viaResult = c.pick("path1") == "result"
  if viaResult and whole: addWhole(result, c, t)
  if c.pick("path2") == "result" or (viaResult and not whole):
    result.decls.add "proc item(x: " & rootType(c, t) & "): var string = " & place(c, t, "x") & "[0]"
  let a =
    if whole: (if viaResult: "whole(o)" else: place(c, t, "o"))
    else: (if viaResult: "item(o)" else: place(c, t, "o") & "[0]")
  let b =
    case c.pick("path2")
    of "result": "item(" & second & ")"
    of "variable-index":
      result.setup.add "var i = 0"
      place(c, t, second) & "[i]"
    else: place(c, t, second) & "[0]"
  result.body = @["put(" & a & ", " & b & ")"]

proc pendingCase(c: Case; safe: bool): Parts =
  let t = text("strings")
  result = start(c, t)
  let change = result.write(c, t)
  result.decls.add "proc show(x: " & t.elem & "; k: int) = echo x"
  let a = place(c, t, "o") & "[0]"
  result.body = if safe: @[change, "show(" & a & ", 1)"] else: @["show(" & a & ", (" & change & "; 1))"]

proc storeCase(c: Case; safe: bool): Parts =
  let t = text(c.pick("elem"))
  result = start(c, t)
  let loc = place(c, t, "o")
  let item = if t.elem == "int": "7" else: "\"a third string, long enough for the heap\""
  var value = "(" & loc & " = " & t.fresh & "; " & item & ")"
  if c.pick("value") == "call":
    result.decls.add "proc grow(x: var " & t.typ & "): " & t.elem & " =\n  x = " & t.fresh & "\n  result = " & item
    value = "grow(" & loc & ")"
  if safe:
    result.body.add "let g = " & value
    value = "g"
  let dest = loc & "[0]"
  let target = c.pick("target")
  result.setup.add "var n = 0"
  if target == "nested": result.setup.add "var m = 0"
  result.body.add(
    case target
    of "tuple": "(" & dest & ", n) = (" & value & ", 1)"
    of "tuple-second": "(n, " & dest & ") = (1, " & value & ")"
    else: "(n, (m, " & dest & ")) = (1, (2, " & value & "))")
  result.body.add "echo " & dest

proc render(c: Case; safe: bool): string =
  let p = case c.family
          of famView: viewCase(c, safe)
          of famLoop: loopCase(c, safe)
          of famCall: callCase(c, safe)
          of famPending: pendingCase(c, safe)
          of famStore: storeCase(c, safe)
  var lines = @["# " & c.name & (if safe: " (safe twin)" else: ""), "import std/syncio"]
  lines.add p.decls
  if c.pick("scope") == "module":
    lines.add p.setup & p.body
  elif c.pick("owner") == "param":
    let t = text(if c.family in {famCall, famPending}: "strings" else: c.pick("elem"))
    lines.add "proc run(o: var " & t.typ & ") ="
    for s in p.setup[1 .. ^1] & p.body: lines.add "  " & s
    lines.add ["proc main =", "  " & p.setup[0], "  run(o)", "main()"]
  else:
    lines.add "proc main ="
    for s in p.setup & p.body: lines.add "  " & s
    lines.add "main()"
  result = lines.join("\n") & "\n"

# ------------------------------------------------------------------ judging

type
  Verdict = enum vAccepted, vBorrow, vError, vCrash
  Answer = tuple[verdict: Verdict, message: string]
  Finding = enum
    fRefused = "ok"         ## unsafe refused, twin accepted
    fHole = "hole"          ## both accepted
    fStrict = "strict"      ## the twin is refused by a borrow rule
    fInvalid = "invalid"    ## another error: the case says nothing
    fCrash = "crash"        ## no error message, or a timeout
  Outcome = tuple[finding: Finding, message: string]

const BorrowErrors = ["is borrowed and cannot be", "argument aliases with", "does not live long enough",
  "cannot borrow from", "path is not borrowable", "destination's address was taken",
  "reached through a", "can only borrow from the first parameter"]

var
  nimony = "nimony"
  work = ""
  known: Table[string, Outcome]   # by name: the reducer meets the same cases again and again

proc run(args: openArray[string]; secs: int): (string, int) =
  ## Output and exit code; -1 after a timeout.
  let log = work / "check.log"
  var cmd = "exec"
  for a in args: cmd.add " " & quoteShell(a)
  let p = startProcess("/bin/sh", args = ["-c", cmd & " > " & quoteShell(log) & " 2>&1"])
  var code = p.waitForExit(secs * 1000)
  if p.running:
    p.kill()
    discard p.waitForExit()
    code = -1
  p.close()
  result = (readFile(log), code)

proc normalize(s: string): string =
  ## Without numbers, so that one bug has one signature.
  for c in s:
    if c notin Digits: result.add c
    elif not result.endsWith("N"): result.add 'N'

proc judge(source: string): Answer =
  let file = work / "prog.nim"
  writeFile(file, source)
  let (output, code) = run([nimony, "check", "--nimcache:" & work / "nc", file], 120)
  if code == -1: return (vCrash, "timeout")
  if code == 0: return (vAccepted, "")
  var first = ""
  for line in output.splitLines:
    let at = line.find("Error: ")
    if at < 0 or "unhandled exception" in line: continue
    let message = line[at + 7 .. ^1].split(" [")[0]
    if first.len == 0: first = message
    for e in BorrowErrors:
      if e in message: return (vBorrow, message)
  if first.len > 0: return (vError, first)
  result = (vCrash, "exit " & $code)
  for line in output.splitLines:
    if "unhandled exception" in line or "[Bug]" in line or "[Error]" in line:
      return (vCrash, normalize(line.strip))

proc check(c: Case): Outcome =
  if c.name in known: return known[c.name]
  let unsafe = judge(render(c, safe = false))
  let twin = judge(render(c, safe = true))
  result =
    if unsafe.verdict == vCrash: (fCrash, unsafe.message)
    elif twin.verdict == vCrash: (fCrash, twin.message)
    elif twin.verdict == vBorrow: (fStrict, twin.message)
    elif twin.verdict == vError: (fInvalid, twin.message)
    elif unsafe.verdict == vError: (fInvalid, unsafe.message)
    elif unsafe.verdict == vAccepted: (fHole, "")
    else: (fRefused, "")
  known[c.name] = result

proc reduce(c: Case; o: Outcome): Case =
  ## Drops choices while the outcome stays the same.
  result = c
  var i = 0
  while i < result.changes.len:
    var smaller = result
    smaller.changes.delete i
    if possible(smaller) and check(smaller) == o:
      result = smaller
      i = 0
    else: inc i

proc signature(c: Case; o: Outcome): string =
  result = &"{o.finding}[{c.name}]"
  if o.message.len > 0: result.add ":" & o.message

proc addLine(file, line: string) =
  let f = open(file, fmAppend)
  f.writeLine line
  f.close

proc main() =
  var seed = int(epochTime() * 1000) mod 1_000_000
  var count = 10
  var minutes = 0.0
  var outDir = getAppDir() / "out"
  var doReduce = true
  var emit = false
  var wanted = ""
  for kind, key, val in getopt():
    case key
    of "seed": seed = parseInt(val)
    of "count": count = parseInt(val)
    of "minutes": minutes = parseFloat(val)
    of "nimony": nimony = val
    of "out": outDir = val
    of "work": work = val
    of "noreduce": doReduce = false
    of "case": wanted = val
    of "emit": emit = true
    else: quit "unknown option: " & key

  var cases = allCases()
  var r = initRand(1)      # one order for every seed, so disjoint ranges are disjoint cases
  r.shuffle(cases)
  if wanted.len > 0:
    var one: seq[Case]
    for c in cases:
      if c.name == wanted: one.add c
    if one.len == 0: quit "no such case: " & wanted
    cases = one
  count = min(count, cases.len)
  if emit:
    for k in 0 ..< count:
      let c = cases[(seed + k) mod cases.len]
      echo render(c, safe = false), "\n", render(c, safe = true)
    return

  if work == "": work = getAppDir() / "work" / ("s" & $seed)   # one per process
  nimony = if '/' in nimony: absolutePath(nimony) else: findExe(nimony)
  if not fileExists(nimony): quit "no compiler; pass --nimony:/path/to/nimony/bin/nimony"
  work = absolutePath(work)
  outDir = absolutePath(outDir)
  createDir work
  createDir outDir
  let start = epochTime()
  var total: array[Finding, int]
  var seen: HashSet[string]
  for k in 0 ..< count:
    if minutes > 0 and epochTime() - start > minutes * 60:   # time budget used up
      count = k   # cases actually checked, for the totals below
      break
    let c = cases[(seed + k) mod cases.len]
    let o = check(c)
    inc total[o.finding]
    let elapsed = int(epochTime() - start)
    echo &"[{elapsed}s] {seed + k}: {o.finding}: {c.name}", (if o.message.len > 0: ": " & o.message else: "")
    if o.finding == fStrict: addLine(outDir / "strict.log", c.name & ": " & o.message)
    if o.finding notin {fHole, fCrash}: continue
    let least = if doReduce: reduce(c, o) else: c
    let sig = signature(least, o)
    if seen.containsOrIncl(sig): continue
    echo "  new: ", sig
    let dir = outDir / &"s{seed + k}"
    createDir dir
    writeFile(dir / "prog.nim", render(c, safe = false))
    writeFile(dir / "reduced.nim", render(least, safe = false))
    writeFile(dir / "reduced_safe.nim", render(least, safe = true))
    addLine(outDir / "log.csv", &"{elapsed},{k + 1},{seed + k},\"" & sig.replace("\"", "\"\"") & "\"")
  var totals = ""
  for f in Finding: totals.add &", {total[f]} {f}"
  echo &"{count} of {cases.len} cases{totals}, {seen.len} signatures, {int(epochTime() - start)}s -> {outDir}"
  if total[fRefused] + total[fHole] == 0 and count > 0: quit "no case could be judged"
  if seen.len > 0: quit 1

main()
