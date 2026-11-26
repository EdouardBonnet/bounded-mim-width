import Lax528502.ContractionInput
import Lax528502.MimWidth
import Lax528502.GraphProblems
import Lax759944.RamPolytime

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

open Lax759944.RamPolytime Lax183560 GraphProblems

/-- A polynomial-time branch-decomposition routine suffices for fixed-color decision. -/
axiom fixedColoring (w k : ℕ) (branch : List ℕ → List ℕ) (hb : RamPolytime branch) :
    ∃ solve : List ℕ → List ℕ, RamPolytime solve ∧
      ∀ (x : List ℕ) (n : ℕ) (G : SimpleGraph (Fin n)) (T : Option (BranchDecompositions.BinaryTree (Fin n))),
        (ContractionInput.graph (Equiv.refl _) G).IsPrefix x →
        branch x = MimWidth.encode (Equiv.refl _) T → MimWidth.Decomposes G w T →
        ∃ b : Bool, solve x = [b.toNat] ∧ (b = true ↔ G.Colorable k)

/-- The three domination variants that allow the selected set to be disconnected. -/
axiom domination (w : ℕ) (branch : List ℕ → List ℕ) (hb : RamPolytime branch) :
    ∃ solve : List ℕ → List ℕ, RamPolytime solve ∧
      ∀ (x : List ℕ) (n : ℕ) (G : SimpleGraph (Fin n)) (T : Option (BranchDecompositions.BinaryTree (Fin n))),
        (ContractionInput.graph (Equiv.refl _) G).IsPrefix x →
        branch x = MimWidth.encode (Equiv.refl _) T → MimWidth.Decomposes G w T →
        ∀ P : Problem n, (P = .dominating ∨ P = .totalDominating ∨ P = .independentDominating) →
          P.Answer G (solve (input x P))

/-- A polynomial-time branch-decomposition routine suffices to find a minimum connected dominating set. -/
axiom connectedDominating (w : ℕ) (branch : List ℕ → List ℕ) (hb : RamPolytime branch) :
    ∃ solve : List ℕ → List ℕ, RamPolytime solve ∧
      ∀ (x : List ℕ) (n : ℕ) (G : SimpleGraph (Fin n)) (T : Option (BranchDecompositions.BinaryTree (Fin n))),
        (ContractionInput.graph (Equiv.refl _) G).IsPrefix x →
        branch x = MimWidth.encode (Equiv.refl _) T → MimWidth.Decomposes G w T →
        Problem.connectedDominating.Answer G (solve x)

/-- A polynomial-time branch-decomposition routine suffices to find a longest induced path. -/
axiom longestInducedPath (w : ℕ) (branch : List ℕ → List ℕ) (hb : RamPolytime branch) :
    ∃ solve : List ℕ → List ℕ, RamPolytime solve ∧
      ∀ (x : List ℕ) (n : ℕ) (G : SimpleGraph (Fin n)) (T : Option (BranchDecompositions.BinaryTree (Fin n))),
        (ContractionInput.graph (Equiv.refl _) G).IsPrefix x →
        branch x = MimWidth.encode (Equiv.refl _) T → MimWidth.Decomposes G w T →
        Problem.longestInducedPath.Answer G (solve x)

/-- A common word RAM minimizes deletion weight or hits all cycles through a marked vertex set. -/
axiom feedback (w : ℕ) (branch : List ℕ → List ℕ) (hb : RamPolytime branch) :
    ∃ solve : List ℕ → List ℕ, RamPolytime solve ∧
      ∀ (x : List ℕ) (n : ℕ) (G : SimpleGraph (Fin n)) (T : Option (BranchDecompositions.BinaryTree (Fin n))),
        (ContractionInput.graph (Equiv.refl _) G).IsPrefix x →
        branch x = MimWidth.encode (Equiv.refl _) T → MimWidth.Decomposes G w T →
        (∀ cost : Fin n → ℕ, (Problem.weightedFeedback cost).Answer G (solve (input x (.weightedFeedback cost)))) ∧
        (∀ marked : Finset (Fin n), (Problem.subsetFeedback marked).Answer G (solve (input x (.subsetFeedback marked))))

/-- A common solver for every optimization problem in the corollary. -/
axiom optimization (w : ℕ) (branch : List ℕ → List ℕ) (hb : RamPolytime branch) :
    ∃ solve : List ℕ → List ℕ, RamPolytime solve ∧
      ∀ (x : List ℕ) (n : ℕ) (G : SimpleGraph (Fin n)) (T : Option (BranchDecompositions.BinaryTree (Fin n))),
        (ContractionInput.graph (Equiv.refl _) G).IsPrefix x →
        branch x = MimWidth.encode (Equiv.refl _) T → MimWidth.Decomposes G w T →
        ∀ P : Problem n, P.Answer G (solve (input x P))

end Lax528502.BoundedMimAlgorithms
