import Lax528502Proofs.PrefixLayout
import Lax528502Proofs.GraphQueries

namespace Lax528502Proofs.HierarchyGeometry

open Lax528502 Lax528502.Fringes Lax228581.TwinWidth
open Lax528502Proofs.HierarchyTree Lax528502Proofs.AuxiliaryParts Lax528502Proofs.PartitionStages
open Lax528502Proofs.PrefixLayout

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (o : Fin n ≃ V) {G : SimpleGraph V}
variable (S : PartitionSequence G 2)

def vertices := List.ofFn o

omit [Fintype V] [DecidableEq V] in
theorem all_vertices (v : V) : v ∈ vertices o := List.mem_ofFn.mpr ⟨o.symm v,o.apply_symm_apply v⟩

def first (X : Finset V) := firstIndex (vertices o) X

omit [Fintype V] in
theorem first_spec {X : Finset V} (hx : X.Nonempty) :
    ∃ a : Fin n, a.val = first o X ∧ o a ∈ X ∧ ∀ b : Fin n, o b ∈ X → a ≤ b := by
  obtain ⟨v,hv⟩ := hx
  have lo : first o X < (vertices o).length :=
    List.findIdx_lt_length_of_exists ⟨v,all_vertices o v,decide_eq_true hv⟩
  let a : Fin n := ⟨first o X,by simpa [vertices] using lo⟩
  have hit := @List.findIdx_getElem V (fun v => decide (v ∈ X)) (vertices o) lo
  refine ⟨a,rfl,by simpa [a,vertices,first,firstIndex] using hit,?_⟩
  intro b hb
  apply le_of_not_gt
  intro lt
  have no := @List.not_of_lt_findIdx V (fun v => decide (v ∈ X)) (vertices o) b.val lt
  simp [vertices,hb] at no

noncomputable def part (i : ℕ) (v : V) : Finset V := (owner (auxiliary G S i) v).getD ∅

theorem part_eq {i : ℕ} (hi : i ≤ S.stepCount) {X : Finset V} (hx : X ∈ auxiliary G S i) {v : V} (hv : v ∈ X) :
    part S i v = X := by simp only [part,owner_eq (auxiliary_parts S hi) (fun _ h => h) hx hv,Option.getD_some]

theorem part_spec {i : ℕ} (hi : i ≤ S.stepCount) (v : V) :
    part S i v ∈ auxiliary G S i ∧ v ∈ part S i v := by
  obtain ⟨X,hx,vx⟩ := (auxiliary_parts S hi).cover v
  simpa only [part_eq S hi hx vx] using And.intro hx vx

theorem part_refines {i j : ℕ} (ij : i ≤ j) (hj : j ≤ S.stepCount) (v : V) :
    part S i v ⊆ part S j v := by
  induction j, ij using Nat.le_induction with
  | base => rfl
  | succ j _ ih =>
    obtain ⟨Y,hy,sub⟩ := PartitionHierarchy.refines G S j hj _ (part_spec S (by omega : j ≤ S.stepCount) v).1
    rw [part_eq S hj hy (sub (part_spec S (by omega) v).2)]
    exact (ih (by omega)).trans sub

theorem same_up {i j : ℕ} (ij : i ≤ j) (hj : j ≤ S.stepCount) {u v : V} (h : part S i u = part S i v) :
    part S j u = part S j v :=
  part_eq S hj (part_spec S hj v).1 (part_refines S ij hj v (h ▸ (part_spec S (ij.trans hj) u).2))

noncomputable def family (i : ℕ) (v : V) := PartitionHierarchy.constituents G S i (part S (i+1) v)
noncomputable def blocks (i : ℕ) (v : V) := ordered (vertices o) (family S i v)
noncomputable def earlier (i : ℕ) (v : V) := (family S i v).filter (fun U => first o U < first o (part S i v))

/-- The displacement to a child's word counts every preceding child word
and the fork tags up to and including the tags immediately before the child. -/
noncomputable def shift (i : ℕ) (v : V) :=
  (earlier o S i v).sum (fun U => 2*U.card-1) + tagCount (family S i v).card ((earlier o S i v).card+1)

theorem family_self {i : ℕ} (hi : i < S.stepCount) (v : V) : part S i v ∈ family S i v :=
  PartitionHierarchy.mem_constituents.mpr ⟨(part_spec S hi.le v).1,part_refines S (Nat.le_succ i) hi v⟩

theorem mem_blocks {i : ℕ} (hi : i < S.stepCount) (v : V) {U : Finset V} :
    U ∈ blocks o S i v ↔ U ∈ family S i v :=
  mem_ordered (auxiliary_parts S hi.le) (fun _ h => (PartitionHierarchy.mem_constituents.mp h).1) (all_vertices o)

theorem different_names {i : ℕ} (hi : i ≤ S.stepCount) {U W : Finset V}
    (hu : U ∈ auxiliary G S i) (hw : W ∈ auxiliary G S i) (ne : U ≠ W) : first o U ≠ first o W := by
  have parts := auxiliary_parts S hi
  obtain ⟨a,ha,au,_⟩ := first_spec o (parts.nonempty _ hu)
  obtain ⟨b,hb,bw,_⟩ := first_spec o (parts.nonempty _ hw)
  exact fun e => ne (parts.unique hu hw au (show o a ∈ W from (Fin.ext (ha.trans (e.trans hb.symm)) : a = b) ▸ bw))

theorem blocks_sorted {i : ℕ} (hi : i < S.stepCount) (v : V) :
    (blocks o S i v).Pairwise fun U W => first o U < first o W := by
  have h := (ordered_indices (vertices o) (family S i v)).and (ordered_nodup (vertices o) (family S i v))
  apply h.imp_of_mem
  intro U W u w both
  apply Nat.lt_of_le_of_ne both.1
  exact different_names o S hi.le (PartitionHierarchy.mem_constituents.mp ((mem_blocks o S hi v).mp u)).1
    (PartitionHierarchy.mem_constituents.mp ((mem_blocks o S hi v).mp w)).1 both.2

theorem blocks_set {i : ℕ} (hi : i < S.stepCount) (v : V) : (blocks o S i v).toFinset = family S i v :=
  Finset.ext fun _ => List.mem_toFinset.trans (mem_blocks o S hi v)

theorem blocks_length {i : ℕ} (hi : i < S.stepCount) (v : V) : (blocks o S i v).length = (family S i v).card := by
  rw [← blocks_set o S hi v]
  exact (List.toFinset_card_of_nodup (show (blocks o S i v).Nodup from ordered_nodup ..)).symm

theorem earlier_split {i : ℕ} (hi : i < S.stepCount) (v : V) {a b : List (Finset V)}
    (hs : blocks o S i v = a++part S i v::b) : a.toFinset = earlier o S i v := by
  have ps := blocks_sorted o S hi v
  rw [hs,List.pairwise_append] at ps
  have left {U} (u : U ∈ a) := ps.2.2 U u (part S i v) (by simp)
  have right {U} (u : U ∈ b) := (List.pairwise_cons.mp ps.2.1).1 U u
  ext U
  simp only [List.mem_toFinset,earlier,Finset.mem_filter,← mem_blocks o S hi v,hs,List.mem_append,List.mem_cons]
  exact ⟨fun u => ⟨.inl u,left u⟩,fun ⟨whereU,lt⟩ => whereU.elim id (fun h => h.elim
    (fun e => (Nat.lt_irrefl _ (e ▸ lt)).elim) (fun w => (Nat.lt_asymm lt (right w)).elim))⟩

/-- The start of the stage-i subtree in the final prefix word. -/
noncomputable def origin (i : ℕ) (v : V) :=
  ∑ j ∈ Finset.range S.stepCount, if i ≤ j then shift o S j v else 0

theorem origin_last (v : V) : origin o S S.stepCount v = 0 := by
  exact Finset.sum_eq_zero (fun j h => if_neg (Nat.not_le_of_lt (Finset.mem_range.mp h)))

theorem origin_step {i : ℕ} (hi : i < S.stepCount) (v : V) :
    origin o S i v = origin o S (i+1) v + shift o S i v := by
  classical
  have split (j : ℕ) : (if i ≤ j then shift o S j v else 0) =
      (if i+1 ≤ j then shift o S j v else 0) + (if j = i then shift o S j v else 0) := by
    split_ifs <;> omega
  simp only [origin,split,Finset.sum_add_distrib]
  simp [hi]

theorem shift_same {i : ℕ} (hi : i < S.stepCount) {u v : V} (h : part S i u = part S i v) :
    shift o S i u = shift o S i v := by
  have next := same_up S (Nat.le_succ i) hi h
  simp only [shift,earlier,family,h,next]

theorem origin_same {i : ℕ} {u v : V} (h : part S i u = part S i v) : origin o S i u = origin o S i v := by
  apply Finset.sum_congr rfl
  intro j hj
  split_ifs with ij
  · exact shift_same o S (Finset.mem_range.mp hj) (same_up S ij (Finset.mem_range.mp hj).le h)
  · rfl

end Lax528502Proofs.HierarchyGeometry
