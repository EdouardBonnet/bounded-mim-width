import Lax528502.BoundedMimAlgorithms
import Lax528502.GraphAlgorithms
import Lax528502.MimWidthBound

namespace Lax528502Proofs.GraphAlgorithms

open Lax528502 Lax528502.DecompositionAlgorithms Lax528502.GraphProblems Lax228581.TwinWidth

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
    ∃ algorithm : PolynomialTimeAlgorithm,
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (sequence : PartitionSequence G 2),
        algorithm.Decides (numberedSequenceInput sequence) (G.Colorable k) := by
  obtain ⟨branch, buildsTree⟩ := MimWidthBound.construct
  obtain ⟨color, solve⟩ := BoundedMimAlgorithms.fixedColoring 8 k branch
  refine ⟨color, ?_⟩
  intro n G S
  obtain ⟨T, valid, eq⟩ := buildsTree (GraphWithTwoSequence.of (Equiv.refl _) G S)
  exact solve _ n G T (graph_prefix G S) eq valid

/--
---
conclusion: Lax528502.GraphAlgorithms.optimization
---
Apply the corresponding bounded-mim-width algorithm with width 8.
-/
theorem optimization :
    ∃ algorithm : PolynomialTimeAlgorithm,
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (sequence : PartitionSequence G 2) (problem : Problem n),
        algorithm.FindsOptimum problem G (numberedSequenceInput sequence) := by
  obtain ⟨branch, buildsTree⟩ := MimWidthBound.construct
  obtain ⟨opt, solve⟩ := BoundedMimAlgorithms.optimization 8 branch
  refine ⟨opt, ?_⟩
  intro n G S P
  obtain ⟨T, valid, eq⟩ := buildsTree (GraphWithTwoSequence.of (Equiv.refl _) G S)
  exact solve _ n G T (graph_prefix G S) eq valid P

end Lax528502Proofs.GraphAlgorithms
