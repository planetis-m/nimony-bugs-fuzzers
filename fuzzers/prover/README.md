# provfuzz: soundness fuzzer for Nimony's contract prover (`staticContracts`)

Build: `nim c -d:release -o:prover/provfuzz prover/provfuzz.nim`

Usage: `prover/provfuzz --seed:1 --count:20 [--minutes:45] [--out:DIR] [--work:DIR] [--budget:150] [--noreduce] [--nimony:PATH]`
(run several processes with different seed ranges for parallelism; findings + `log.csv` go to `--out`, default `prover/out/`).
Cap memory per process (children inherit it): `prlimit --as=4294967296 prover/provfuzz ...`

Design (details in the doc comment at the top of `provfuzz.nim`):

* Generator: modules of 16 random procs (statement trees, difffuzz style) with guards, loops, index arithmetic,
  `var`/`ptr`/shared-state writes and claims (`{.assert.}`, indexes, `.requires`, ranges, `.ensures`).
  seed mod 3: 0 = flavour A (shared state and known-bug constructs on), 1 = flavour C (owned state only),
  2 = `func`-rule module (40 routines, legality from the doc rule, judged by `nimony check`).
  Claims stay in the shapes a deliberately simple prover reasons about: comparisons of variables, constants,
  lengths and ±1 offsets, the facts a guard gives, nil tests. Rearranged forms and algebraic identities
  (`hi - 1 - i >= 0`, `min(e, 7) <= 7`) are not generated: the prover does not prove them by design
  (planetis-m/nimony-bugs-llms#705, not planned), so they only cost settle rounds.
* Oracle: settle under staticContracts (delete every rejected claim until it compiles), then run the proved
  claims as run-time tests on ~4000 inputs: proved-but-fails = unsound. Also false-violation and crash
  (signed by the compiler's own message). `incomplete.log` lists true claims the prover rejected; it is not
  a finding class: a rejected true claim is a bug only if the prover is meant to prove its shape.
* Classifier: signature = flavour, claim kind, shared variables named, known-bug constructs present.
* Reducer: delta debugging over the statement tree and sub-expressions; writes `*.reduced.nim`.

`findings/`, `findings2/`: the earlier runs (bugs 01-12). `old/`: the Python versions (v1, v2) and scratch dirs.
