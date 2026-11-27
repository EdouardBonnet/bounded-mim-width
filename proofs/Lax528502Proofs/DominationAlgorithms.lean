import Lax528502.BoundedMimAlgorithms
import Lax528502Proofs.DominationProgram

namespace Lax528502Proofs.DominationAlgorithms

open Lax528502 Lax528502.DecompositionAlgorithms Lax528502.GraphProblems Lax528502.MimWidth Lax759944.RamPolytime
open WordPrograms WordEnumeration DominationProgram

def tag : Variant → ℕ | .ordinary => 0 | .total => 1 | .independent => 2
private def frame (v : Variant × Tape) := pack v.2 [tag v.1]

/--
---
conclusion: Lax528502.BoundedMimAlgorithms.domination
---
The program reads the problem tag and returns a minimum witness. Each
tree table retains the best actual vertex set for each pair of sparse
neighborhood representatives on the two sides of the cut.
-/
theorem domination (w : ℕ) (decomposition : PolynomialTimeAlgorithm) :
    ∃ algorithm : PolynomialTimeAlgorithm,
      GivenBranchDecomposition w decomposition fun {n} G input =>
        ∀ problem : Problem n,
          (problem = .dominating ∨ problem = .totalDominating ∨ problem = .independentDominating) →
          algorithm.FindsOptimum problem G input := by
  obtain ⟨branch, hb⟩ := decomposition
  choose f hf ok using fun v => DominationProgram.solve v w branch hb
  let data : Realizes frame (fun v => v.2) := first (identity frame)
  let problem : Scalar frame (fun v => tag v.1) := rest (identity frame)
  have run (v : Variant) : Realizes frame (fun x => f v x.2) := data.comp ⟨_,hf v,fun _ => rfl⟩
  let total := WordPrograms.branch (WordLogic.eq problem (literal frame 1)) (run .total) (run .independent)
  have all : Realizes frame (fun p => f p.1 p.2) := by
    apply (WordPrograms.branch (WordLogic.eq problem (literal frame 0)) (run .ordinary) total).congr
    rintro ⟨v,x⟩; cases v <;> simp [tag]
  obtain ⟨machine,poly,eq⟩ := all
  refine ⟨⟨machine,poly⟩, ?_⟩
  intro x n G T pref tree width P kind
  have instanceOk (v : Variant) : (v.problem n).Answer G (machine (frame (v,x))) := by
    rw [eq (v,x)]; exact ok v x n G T pref tree width
  rcases kind with rfl|rfl|rfl
  · exact instanceOk .ordinary
  · exact instanceOk .total
  · exact instanceOk .independent

end Lax528502Proofs.DominationAlgorithms
