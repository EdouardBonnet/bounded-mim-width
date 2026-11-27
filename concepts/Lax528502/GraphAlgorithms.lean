import Lax528502.DecompositionAlgorithms

/-!
---
title: Polynomial-time graph problems given a 2-sequence
type: corollary
---
For every fixed $k$, a polynomial-time word RAM decides $k$-Coloring on graphs
supplied with a $2$-sequence. One can also find a minimum dominating, total
dominating, independent dominating, or connected dominating set, a minimum-weight
feedback vertex set, a minimum subset feedback vertex set, or a longest induced path.

Corollaries 1.2 and 3.11 follow by applying the bounded-mim-width
algorithms to the branch decomposition from Theorem 1.1.
-/

namespace Lax528502.GraphAlgorithms

open DecompositionAlgorithms Lax228581.TwinWidth GraphProblems

/-- For every fixed k, decide k-colorability from a 2-sequence in polynomial time. -/
axiom fixedColoring (k : ℕ) :
    ∃ algorithm : PolynomialTimeAlgorithm,
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (sequence : PartitionSequence G 2),
        algorithm.Decides (numberedSequenceInput sequence) (G.Colorable k)

/-- One polynomial-time algorithm finds an optimum for each of the 7 problems. -/
axiom optimization :
    ∃ algorithm : PolynomialTimeAlgorithm,
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (sequence : PartitionSequence G 2) (problem : Problem n),
        algorithm.FindsOptimum problem G (numberedSequenceInput sequence)

end Lax528502.GraphAlgorithms
