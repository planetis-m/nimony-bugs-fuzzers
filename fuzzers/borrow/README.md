# borrowpairs: borrow checker fuzzer

Build: `nim c -d:release -o:borrow/borrowpairs borrow/borrowpairs.nim`
Usage: `borrow/borrowpairs --seed:1 --count:20 [--minutes:45] [--out:DIR] [--work:DIR] [--noreduce] [--nimony:PATH]`
`borrow/borrowpairs --case:"view write=tuple" --emit` prints a case and its twin; without `--emit` it checks that case.
Parallel: start several processes with disjoint `--seed` ranges within the 1287 cases (each gets its own `work/s<seed>`).

Design (details in the module doc of `borrowpairs.nim`): a program that the borrow checker refuses is written in other
ways that mean the same, and must still be refused. Five families, each a product of choices:

| family | what overlaps | choices |
|---|---|---|
| `view` | a `toOpenArray` view and a write to its source | element type, new or rebound view, scope, owner, write |
| `loop` | a `for` loop and a write in its body | element type, what the loop runs over, scope, owner, write |
| `call` | two arguments of one call | whole or element, `var seq` or `var openArray`, second parameter `var` or not, scope, owner, path of each argument |
| `pending` | an argument that is evaluated and a write in a later argument | scope, owner, write |
| `store` | the destination of a tuple assignment and a write in its right-hand side | place in the tuple, element type, call or expression, scope, owner |

Owner: a local, an object field, a `ref` field, a `var` parameter, a `distinct`. Write: assignment, tuple assignment, a call,
the last two through a `var T` result.

* Oracle: every program has a safe twin with the same statements in a harmless order (for a call: two variables).
  Both accepted = `hole`. Only `nimony check` runs, so it needs no C compiler and no valgrind.
* A hole is a wrong verdict, not a proof of a bad access: compare it with `doc/language.md` and make a program that
  reads freed storage before filing it.
* A twin that a borrow rule refuses goes to `strict.log` and is no finding: the rule may be meant that way.
* Reducer: drops choices while the finding persists. `hole[loop write=tuple]` means that the tuple assignment alone is enough.

The cases are finite: a run stops after all of them, and a second run on the same nimony finds nothing new.
`findings/`: the three holes that had no issue on nimony master a44ed94f. The other ten of that run are in `known.txt`.

Not covered: closures, passive procs, exceptions, case objects, two `ref`s to one object, views stored in objects.
