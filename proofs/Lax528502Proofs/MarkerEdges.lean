import Lax528502Proofs.MarkerIndices

namespace Lax528502Proofs.MarkerEdges

open Lax528502 Lax528502.AuxiliaryTree Lax528502.TreeBags Lax228581.TwinWidth
open Lax528502Proofs.StageMarks Lax528502Proofs.TreeMarkers Lax528502Proofs.HierarchyTree
open Lax528502Proofs.HierarchyGeometry Lax528502Proofs.WordPositions Lax528502Proofs.MarkerIndices
open Lax528502Proofs.AuxiliaryParts Lax528502Proofs.TreeTopology

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (o : Fin n ≃ V) {G : SimpleGraph V} (S : PartitionSequence G 2)

def ChildAt (p q : ℕ) := ∃ i < S.stepCount, ∃ v, 2 ≤ (family S i v).card ∧
  origin o S (i+1) v = p ∧ origin o S i v = q

private theorem stage_eq {i : ℕ} (hi : i ≤ S.stepCount) (v : V) {p : ℕ} {s : AuxiliaryTree.Tree V}
    (mark : (rootMarks o S)[p]? = some (some s)) (eq : origin o S i v = p) :
    stageTree S (vertices o) i (part S i v) = some s := by
  obtain ⟨t,ht,_⟩ := stage_correct S (all_vertices o) hi (part_spec S hi v).1
  have m := marker_of_tree o S hi v ht
  rw [eq,mark] at m
  exact ht.trans (Option.some.inj m).symm

theorem child_iff {p q : ℕ} {s c : AuxiliaryTree.Tree V}
    (hp : (rootMarks o S)[p]? = some (some s)) (hq : (rootMarks o S)[q]? = some (some c)) :
    ChildAt o S p q ↔ c ∈ children s := by
  have childList {i : ℕ} (hi : i < S.stepCount) (v : V) (a : 2 ≤ (family S i v).card) (eq : origin o S (i+1) v = p) :
      children s = childTrees o S i v :=
    children_join _ (stage_eq o S hi v hp eq : join (childTrees o S i v) = some s)
      (by rw [(children_map o S hi v).1,blocks_length o S hi v]; exact a)
  constructor
  · rintro ⟨i,hi,v,a,np,nc⟩
    rw [childList hi v a np]
    exact List.mem_filterMap.mpr ⟨_,(mem_blocks o S hi v).mpr (family_self S hi v),stage_eq o S hi.le v hq nc⟩
  · intro hc
    have zero : label o (some s) = 0 := by cases s <;> first | rfl | simp [children] at hc
    have hn : 0 < n := by obtain ⟨v,_⟩ := support_nonempty s; exact Nat.zero_lt_of_lt (o.symm v).isLt
    obtain one | ⟨_,i,hi,v,a,np⟩ | ⟨v,_,val⟩ := classify_root o S hn (mark_value o S hp)
    · omega
    · rw [childList hi v a np] at hc
      obtain ⟨U,hu,treeU⟩ := List.mem_filterMap.mp hc
      obtain ⟨old,sub⟩ := PartitionHierarchy.mem_constituents.mp ((mem_blocks o S hi v).mp hu)
      obtain ⟨x,hx⟩ := (auxiliary_parts S hi.le).nonempty _ old
      have ux := part_eq S hi.le old hx
      have par := part_eq S hi (part_spec S hi v).1 (sub hx)
      have atX := marker_of_tree o S hi.le x (by simpa only [ux] using treeU)
      exact ⟨i,hi,x,by simpa only [family,par] using a,(origin_same o S par).trans np,unique_pos (full_nodup o S) atX hq⟩
    · omega

end Lax528502Proofs.MarkerEdges
