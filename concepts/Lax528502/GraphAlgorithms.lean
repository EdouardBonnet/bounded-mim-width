import Lax528502.ContractionInput
import Lax759944.RamPolytime
import Lax528502.GraphProblems

/-!
---
title: Polynomial-time graph problems given a 2-sequence
type: corollary
---
For every fixed $k$, a polynomial-time word RAM decides $k$-Coloring on graphs
supplied with a $2$-sequence. One can also find a minimum dominating, total
dominating, independent dominating, or connected dominating set, a minimum-weight
feedback vertex set, a minimum subset feedback vertex set, or a longest induced path.

These are Corollaries 1.2 and 3.11. They apply the algorithms of Bergougnoux,
Dreier, and Jaffke, Jaffke, Kwon, and Telle, and Bergougnoux, Papadopoulos,
and Telle to the branch decomposition of Theorem 1.1.
-/

namespace Lax528502.GraphAlgorithms

open Lax228581.TwinWidth Lax759944.RamPolytime GraphProblems

/-- The color bound is fixed before the polynomial-time program is chosen. -/
axiom fixedColoring (k : ℕ) :
    ∃ solve : List ℕ → List ℕ, RamPolytime solve ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (S : PartitionSequence G 2),
        ∃ b : Bool, solve (ContractionInput.encode (Equiv.refl _) G S) = [b.toNat] ∧
          (b = true ↔ G.Colorable k)

/-- Construct an optimum for each of the 7 optimization problems. -/
axiom optimization :
    ∃ solve : List ℕ → List ℕ, RamPolytime solve ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (S : PartitionSequence G 2) (P : Problem n),
        P.Answer G (solve (input (ContractionInput.encode (Equiv.refl _) G S) P))

end Lax528502.GraphAlgorithms
