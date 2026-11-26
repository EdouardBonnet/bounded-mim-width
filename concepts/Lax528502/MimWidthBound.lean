import Lax528502.ContractionInput
import Lax528502.MimWidth
import Lax759944.RamPolytime

/-!
---
title: Twin-width at most 2 implies mim-width at most 8
type: theorem
---
Every graph of twin-width at most $2$ has mim-width at most $8$. Given the
graph and a witnessing $2$-sequence, one uniform polynomial-time word RAM
writes a branch decomposition of width at most $8$ (Theorem 1.1).
-/

namespace Lax528502.MimWidthBound

open Lax228581.TwinWidth Lax759944.RamPolytime

/-- Construct a witnessing branch decomposition from the supplied 2-sequence. -/
axiom construct :
    ∃ solve : List ℕ → List ℕ, RamPolytime solve ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (order : Fin n ≃ V)
        (G : SimpleGraph V) (S : PartitionSequence G 2),
        ∃ T, MimWidth.Decomposes G 8 T ∧
          solve (ContractionInput.encode order G S) = MimWidth.encode order T

/-- The structural bound for every finite simple graph of twin-width at most 2. -/
axiom mimWidth_le_eight {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (h : HasTwinWidthAtMost G 2) : MimWidth.mimWidth G ≤ 8

end Lax528502.MimWidthBound
