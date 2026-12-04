# Design rationale

Every definition, hypothesis and design choice in paralever traces to a paper or to a file here.
Source cites a file as `-- ref: docs/<section>/<file>.md`; this page is the index.

## theory/ — the model and the metatheorem

| file | what it settles |
| --- | --- |
| [program-model.md](theory/program-model.md) | why a program is a free monad `ParM` and not a function, and why `par` is N-ary over a `Childs` spine |
| [semantics.md](theory/semantics.md) | `State` total, `step`, `Reaches`, and races as an absorbing `wrong` |
| [access.md](theory/access.md) | footprints, Bernstein independence, and why it is not separating conjunction |
| [theory.md](theory/theory.md) | the whole theory read start to finish, assuming no separation logic |
| [papers.md](theory/papers.md) | the reading list, each entry saying what to take from it; the PDFs are in `theory/papers/` |

## proving/ — how each claim is discharged

| file | what it settles |
| --- | --- |
| [decomposition.md](proving/decomposition.md) | the canonical-outcome proof: why `WellFormed` is recursive and how `wellFormed_canonical` is assembled |
| [equivalence.md](proving/equivalence.md) | `assert f(…) == g(…)` — comparing two programs, which `par_seq_eq` does not do |
| [race-search.md](proving/race-search.md) | turning `wellFormedB p σ = false` into an interleaving a reader can inspect |
| [interleave.md](proving/interleave.md) | the seeded random walk over `step`, and `walk_reaches` |
| [pure-bridge.md](proving/pure-bridge.md) | writing an algorithm as a pure function of the heap and getting a `ParM` tree back |
| [reductions.md](proving/reductions.md) | Σ-shaped loops with a pure accumulator |
| [opaque-ops.md](proving/opaque-ops.md) | declared footprints for bodies we never read |
| [autopar.md](proving/autopar.md) | why registers, not memory, decide the shape of any rewrite |
| [autopar-algorithm.md](proving/autopar-algorithm.md) | the parallelizing pass whose rewrite is a theorem |
| [smt-vc.md](proving/smt-vc.md) | the independence obligation as SMT-LIB, and why a solver's `unsat` is never a proof |

## language/ — the surface and the two front ends

| file | what it settles |
| --- | --- |
| [prl.md](language/prl.md) | the `.prl` file: grammar, functions, input, and the Lean form of every constructor |
| [layout.md](language/layout.md) | `Layout` — declare buffers, not addresses |
| [strings.md](language/strings.md) | a string is a buffer of bytes, not a value |
| [print.md](language/print.md) | output that changes no theorem: erased from both interpreters, and a barrier |
| [loops.md](language/loops.md) | rolled loop nests certified instead of unrolled |
| [block-ir.md](language/block-ir.md) | `Block` — a straight-line IR, so footprints are computed |
| [general-heap.md](language/general-heap.md) | the two-part verdict, and what `Inconclusive` may mean |
| [diagnostics.md](language/diagnostics.md) | a code, a span, a reason, and the caret |
| [cli.md](language/cli.md) | the `paralever` command line: check, run, autopar, prove, vc, convert |
| [mlir.md](language/mlir.md) | MLIR generic form in, `Layout` × `ParProg` out |
| [mlir-pretty.md](language/mlir-pretty.md) | reading the custom form people actually write |

## threading/ — who acts, and where they synchronize

| file | what it settles |
| --- | --- |
| [thread-model.md](threading/thread-model.md) | the thread model: who acts, which threads share what, and which threads a barrier stops |
| [loop-barriers.md](threading/loop-barriers.md) | barriers inside a tile loop: the loop–fork interchange, carried values, and why that needs less than a barrier invariant |

## extending/ — the generalizations under way

| file | what it settles |
| --- | --- |
| [memory-model.md](extending/memory-model.md) | making the memory model a parameter, so pages and translation are instances |
| [atomics.md](extending/atomics.md) | independence becoming commutativity, so atomics and locks are admissible |

## evaluation/ — what the numbers are allowed to say

| file | what it settles |
| --- | --- |
| [bench.md](evaluation/bench.md) | the corpora, and what the harness may measure |
| [scale.md](evaluation/scale.md) | what each stage costs, measured |
| [cost.md](evaluation/cost.md) | work, time, and why `max` is a theorem |
