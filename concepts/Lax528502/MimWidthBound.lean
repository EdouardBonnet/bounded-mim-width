import Lax528502.DecompositionAlgorithms

/-!
---
title: Twin-width at most 2 implies mim-width at most 8
type: theorem
---
Every graph of twin-width at most $2$ admits a branch decomposition of
mim-width at most $8$. Given a witnessing $2$-sequence, one can construct
such a decomposition in polynomial time (Theorem 1.1).
-/

namespace Lax528502.MimWidthBound

open DecompositionAlgorithms Lax228581.TwinWidth

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Every graph of twin-width at most 2 admits a branch decomposition of mim-width at most 8. -/
axiom exists_branchDecomposition (G : SimpleGraph V) (h : HasTwinWidthAtMost G 2) :
    ∃ T, MimWidth.IsBranchDecompositionOfWidthAtMost G T 8

/-- Every graph of twin-width at most 2 has mim-width at most 8. -/
axiom mimWidth_le_eight (G : SimpleGraph V) (h : HasTwinWidthAtMost G 2) :
    MimWidth.mimWidth G ≤ 8

/-- Given a 2-sequence, find a branch decomposition of mim-width at most 8 in polynomial time. -/
axiom construct :
    ∃ algorithm : PolynomialTimeAlgorithm, ∀ I : GraphWithTwoSequence,
      ∃ T, MimWidth.IsBranchDecompositionOfWidthAtMost I.graph T 8 ∧
        algorithm.OutputsBranchDecomposition I T

end Lax528502.MimWidthBound
