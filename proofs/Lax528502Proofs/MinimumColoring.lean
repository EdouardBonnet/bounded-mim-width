import Lax528502.ColoringReduction
import Lax528502.MinimumColoring
import Lax434930Proofs.PolynomialComposition

namespace Lax528502Proofs.MinimumColoring

open Lax528502 Lax528502.ColoringInstances Lax434930.PolynomialTime
open Lax434930.NondeterministicPolynomialTime Lax429075.Reductions

/--
---
conclusion: Lax528502.MinimumColoring.hardness_with_sequence
---
Compose the reduction to disjoint paths on a DAG with the clique construction.
The latter supplies a 2-sequence on every output.
-/
theorem hardness_with_sequence (A : Language) (hA : A ∈ NP) :
    ∃ f : Word → Word, Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧
      ∀ x, f x ∈ wellFormed ∧ (x ∈ A ↔ f x ∈ minimumColoring) := by
  obtain ⟨g, ⟨hg⟩, hgcorrect⟩ := DisjointPaths.np_complete.2 A hA
  obtain ⟨_, f, _, ⟨hf⟩, _, hcorrect⟩ := ColoringReduction.reduce
  refine ⟨f ∘ g, Lax434930Proofs.PolynomialComposition.comp hg hf, ?_⟩
  intro x
  obtain ⟨⟨I, _, hi⟩, h⟩ := hcorrect (g x)
  exact ⟨⟨I, hi.symm⟩, (hgcorrect x).trans h⟩

/--
---
conclusion: Lax528502.MinimumColoring.np_complete
---
Combine the coloring verifier with the promise-preserving reduction.
-/
theorem np_complete : NPComplete minimumColoring := by
  refine ⟨ColoringReduction.membership, ?_⟩
  intro A hA
  obtain ⟨f, hf, h⟩ := Lax528502.MinimumColoring.hardness_with_sequence A hA
  exact ⟨f, hf, fun x => (h x).2⟩

end Lax528502Proofs.MinimumColoring
