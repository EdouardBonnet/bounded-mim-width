import Lax528502.DecompositionAlgorithms

/-!
---
title: Algorithms supplied with a bounded-mim-width decomposition
type: theorem
---
For fixed width $w$, the domination and fixed-color algorithms of Bergougnoux,
Dreier, and Jaffke, the induced-path and weighted feedback vertex set
algorithms of Jaffke, Kwon, and Telle, and the subset feedback vertex set
algorithm of Bergougnoux, Papadopoulos, and Telle take polynomial time given
a branch decomposition of width at most $w$.

The graph is the initial adjacency matrix on the input. A polynomial-time
subroutine supplies the encoded decomposition. The assertions apply wherever
the returned tree is valid. Framing the auxiliary data separately lets the
same subroutine handle all 7 optimization problems.
-/

namespace Lax528502.BoundedMimAlgorithms

open DecompositionAlgorithms GraphProblems

/-- A polynomial-time branch-decomposition routine suffices for fixed-color decision. -/
axiom fixedColoring (w k : ℕ) (decomposition : PolynomialTimeAlgorithm) :
    ∃ algorithm : PolynomialTimeAlgorithm,
      GivenBranchDecomposition w decomposition fun G input =>
        algorithm.Decides input (G.Colorable k)

/-- The three domination variants that allow the selected set to be disconnected. -/
axiom domination (w : ℕ) (decomposition : PolynomialTimeAlgorithm) :
    ∃ algorithm : PolynomialTimeAlgorithm,
      GivenBranchDecomposition w decomposition fun {n} G input =>
        ∀ problem : Problem n,
          (problem = .dominating ∨ problem = .totalDominating ∨ problem = .independentDominating) →
          algorithm.FindsOptimum problem G input

/-- A polynomial-time branch-decomposition routine suffices to find a minimum connected dominating set. -/
axiom connectedDominating (w : ℕ) (decomposition : PolynomialTimeAlgorithm) :
    ∃ algorithm : PolynomialTimeAlgorithm,
      GivenBranchDecomposition w decomposition fun G input =>
        Problem.connectedDominating.Answer G (algorithm.run input)

/-- A polynomial-time branch-decomposition routine suffices to find a longest induced path. -/
axiom longestInducedPath (w : ℕ) (decomposition : PolynomialTimeAlgorithm) :
    ∃ algorithm : PolynomialTimeAlgorithm,
      GivenBranchDecomposition w decomposition fun G input =>
        Problem.longestInducedPath.Answer G (algorithm.run input)

/-- A common word RAM minimizes deletion weight or hits all cycles through a marked vertex set. -/
axiom feedback (w : ℕ) (decomposition : PolynomialTimeAlgorithm) :
    ∃ algorithm : PolynomialTimeAlgorithm,
      GivenBranchDecomposition w decomposition fun {n} G input =>
        (∀ weight : Fin n → ℕ, algorithm.FindsOptimum (.weightedFeedback weight) G input) ∧
        (∀ marked : Finset (Fin n), algorithm.FindsOptimum (.subsetFeedback marked) G input)

/-- A common solver for every optimization problem in the corollary. -/
axiom optimization (w : ℕ) (decomposition : PolynomialTimeAlgorithm) :
    ∃ algorithm : PolynomialTimeAlgorithm,
      GivenBranchDecomposition w decomposition fun {n} G input =>
        ∀ problem : Problem n, algorithm.FindsOptimum problem G input

end Lax528502.BoundedMimAlgorithms
