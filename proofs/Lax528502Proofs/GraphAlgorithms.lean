import Lax528502.BoundedMimAlgorithms
import Lax528502.GraphAlgorithms
import Lax528502.MimWidthBound

namespace Lax528502Proofs.GraphAlgorithms

open Lax528502 Lax528502.GraphProblems Lax759944.RamPolytime Lax228581.TwinWidth

private theorem graph_prefix {n : ℕ} (G : SimpleGraph (Fin n)) (S : PartitionSequence G 2) :
    (ContractionInput.graph (Equiv.refl _) G).IsPrefix (ContractionInput.encode (Equiv.refl _) G S) :=
  ⟨_, rfl⟩

/--
---
conclusion: Lax528502.GraphAlgorithms.fixedColoring
---
Give the width-8 decomposition to the fixed-coloring algorithm.
-/
theorem fixedColoring (k : ℕ) :
    ∃ solve : List ℕ → List ℕ, RamPolytime solve ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (S : PartitionSequence G 2),
        ∃ b : Bool, solve (ContractionInput.encode (Equiv.refl _) G S) = [b.toNat] ∧
          (b = true ↔ G.Colorable k) := by
  obtain ⟨branch, hp, hc⟩ := MimWidthBound.construct
  obtain ⟨color, ht, solve⟩ := BoundedMimAlgorithms.fixedColoring 8 k branch hp
  refine ⟨color, ht, ?_⟩
  intro n G S
  obtain ⟨T, valid, eq⟩ := hc (Equiv.refl _) G S
  exact solve _ n G T (graph_prefix G S) eq valid

/--
---
conclusion: Lax528502.GraphAlgorithms.optimization
---
Apply the corresponding bounded-mim-width algorithm with width 8.
-/
theorem optimization :
    ∃ solve : List ℕ → List ℕ, RamPolytime solve ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (S : PartitionSequence G 2) (P : Problem n),
        P.Answer G (solve (input (ContractionInput.encode (Equiv.refl _) G S) P)) := by
  obtain ⟨branch, hp, hc⟩ := MimWidthBound.construct
  obtain ⟨opt, ht, solve⟩ := BoundedMimAlgorithms.optimization 8 branch hp
  refine ⟨opt, ht, ?_⟩
  intro n G S P
  obtain ⟨T, valid, eq⟩ := hc (Equiv.refl _) G S
  exact solve _ n G T (graph_prefix G S) eq valid P

end Lax528502Proofs.GraphAlgorithms
