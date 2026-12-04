import Paralever.Memory.Flat

/-! # The registered model

The theorem is the same under every model, so this choice fixes only precision and cost
(`docs/extending/memory-model.md` § 4). Flat for now; the heap model takes over once buffers carry regions.
-/

namespace Paralever

attribute [instance] flat

end Paralever
