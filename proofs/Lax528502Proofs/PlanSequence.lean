import Lax528502Proofs.BlockGrowth
import Lax528502Proofs.PlanColoring
import Lax528502Proofs.CliqueConstruction
import Lax528502.ColoringReduction

namespace Lax528502Proofs.PlanSequence

open Lax528502 Lax528502.CliqueConstruction Lax228581.TwinWidth BlockGrid CliquePalette
open MergeChecks SequenceRelations

private theorem grid {m : ℕ} (steps : List Step) (wide : 2≤m) (long : 2≤steps.length) (align : Aligned m 0 steps) :
    ∃ g : Grid (vertexCount (m+1) steps), g.m=m ∧ g.M=vertexCount (m+1) steps/m := by
  let n := vertexCount (m+1) steps
  have sz : n=m*(steps.length+1)+steps.length := by
    dsimp only [n]; rw [BlockGeometry.size,Nat.add_mul,Nat.one_mul,Nat.mul_succ]; omega
  have residue : steps.length%m=0 := by simpa only [Nat.zero_add] using BlockGeometry.aligned_end steps 0 align
  have divides : n%m=0 := by rw [sz,Nat.mul_add_mod,residue]
  have eq : n=m*(n/m) := by have := Nat.mod_add_div n m; omega
  have count : 3≤n/m := by
    apply (Nat.le_div_iff_mul_le (by omega : 0<m)).mpr
    have bound := Nat.mul_le_mul_left m (by omega : 3≤steps.length+1)
    rw [Nat.mul_comm]; omega
  exact ⟨⟨m,n/m,wide,count,eq⟩,rfl,rfl⟩

theorem sequence {m : ℕ} (steps : List Step) (wide : 2≤m) (long : 2≤steps.length) (align : Aligned m 0 steps)
    (legal : ∀ op∈steps, Legal (m+1) op) :
    let n := vertexCount (m+1) steps
    let ms := Lax528502.CliqueConstruction.merges m (n/m)
    ∃ S : PartitionSequence (graph (m+1) steps) 2, S.stepCount=ms.length ∧ ∀ i≤ms.length,
      same (relation (stage Fin.val ms i)) (within (S.partition i)) := by
  obtain ⟨g,dim,blocks⟩ := grid steps wide long align
  have shape := BlockGeometry.regular (by omega : 0<steps.length) align legal
  have band := g.band (by simpa only [dim] using shape)
  have ok := BlockGrowth.entire g band
  rw [dim,blocks] at ok
  exact sequence_of ok.checks

theorem encoded (P : Plan) (wide : 2≤P.colors-1) (long : 2≤(pad (P.colors-1) 0 P.steps).length)
    (legal : ∀ op∈P.steps, Legal P.colors op) :
    ∃ S : PartitionSequence (graph P.colors (pad (P.colors-1) 0 P.steps)) 2,
      P.words=P.colors :: ContractionInput.encode (Equiv.refl _) _ S := by
  cases P with
  | mk k ops =>
    cases k with
    | zero => simp at wide
    | succ m =>
      change 2≤m at wide
      let ss := pad m 0 ops
      let n := vertexCount (m+1) ss
      let ms := Lax528502.CliqueConstruction.merges m (n/m)
      have align := Lax528502Proofs.CliqueConstruction.padding_aligns m (by omega) 0 ops
      obtain ⟨S,count,agree⟩ := sequence ss wide long align (PlanColoring.legal_pad ops legal m 0)
      refine ⟨S,?_⟩
      change (m+1) :: (ContractionInput.graph _ _ ++ [ms.length] ++ _) =
        (m+1) :: (ContractionInput.graph _ _ ++ ([S.stepCount] ++ _))
      rw [count,List.append_assoc]
      congr 2
      apply congrArg (List.cons ms.length)
      apply List.flatMap_congr
      intro i hi
      apply congrArg (ContractionInput.matrix n n)
      funext u v; exact propext (agree i (Nat.lt_succ_iff.mp (List.mem_range.mp hi)) u v)

/--
---
conclusion: Lax528502.ColoringReduction.correct
---
A coloring of the padded cliques is equivalent to a successful routing of
the terminal colors. Growing block prefixes from right to left and then
merging consecutive blocks keeps every red degree at most 2.
-/
theorem image (I : DisjointPaths.Instance) : ∃ J : ColoringInstances.Instance,
    CliqueConstruction.words I=J.words ∧ (J.graph.Colorable J.colors ↔ I.Routable) := by
  let P := PlanColoring.construction I
  have one : 0<I.terminals.length := List.length_pos_iff.mpr I.nonempty
  have act := PlanColoring.terminal_bound I
  have wide : 2≤P.colors-1 := by
    dsimp only [P]; rw [PlanColoring.color_count]; dsimp [PlanColoring.active]; omega
  have long : 2≤(pad (P.colors-1) 0 P.steps).length := by
    change 2≤(pad _ 0 (plan _ _ _).steps).length
    rw [PlanColoring.step_list,pad.eq_def]; simp
  obtain ⟨S,eq⟩ := encoded P wide long (PlanColoring.legal I)
  exact ⟨⟨_,_,S,P.colors,by omega⟩,eq,PlanColoring.colorable_iff I⟩

end Lax528502Proofs.PlanSequence
