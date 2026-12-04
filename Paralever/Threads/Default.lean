import Paralever.Threads.Cuda
import Paralever.Threads.Coarse

/-! # The registered model

Nothing in `Core/` or `Theory/` reads a `ThreadModel` yet, so this choice fixes only what
`threadSound` is discharged at when no kernel supplies its own. `unthreaded` is the empty index
space: one scope, one thread, no grouping — the instance under which every existing verdict is
unchanged. A kernel registers `cuda g b` locally. Rationale: `docs/threading/thread-model.md` § 4.
-/

namespace Paralever

attribute [instance] unthreaded

end Paralever
