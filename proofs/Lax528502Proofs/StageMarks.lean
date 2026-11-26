import Lax528502Proofs.TreeMarkers

namespace Lax528502Proofs.StageMarks

open Lax528502 Lax528502.Fringes Lax528502.AuxiliaryTree Lax528502.TreeBags Lax228581.TwinWidth
open Lax528502Proofs.HierarchyGeometry Lax528502Proofs.HierarchyTree Lax528502Proofs.PrefixLayout
open Lax528502Proofs.StageWords Lax528502Proofs.WordPositions Lax528502Proofs.TreeMarkers
open Lax528502Proofs.AuxiliaryParts

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (o : Fin n ≃ V) {G : SimpleGraph V}
variable (S : PartitionSequence G 2)

noncomputable def markAt (i : ℕ) (X : Finset V) := (stageTree S (vertices o) i X).elim [] marks
noncomputable def rootMarks := markAt o S S.stepCount Finset.univ
noncomputable def childTrees (i : ℕ) (v : V) := (blocks o S i v).filterMap (stageTree S (vertices o) i)

theorem mark_length {i : ℕ} (hi : i ≤ S.stepCount) {U : Finset V} (hu : U ∈ auxiliary G S i) :
    (markAt o S i U).length = 2*U.card-1 := by
  obtain ⟨t,h,val,_⟩ := stage_correct S (all_vertices o) hi hu
  simp only [markAt,h,Option.elim_some,marks_length o,valid_length o val]

theorem children_map {i : ℕ} (hi : i < S.stepCount) (v : V) :
    (childTrees o S i v).length = (blocks o S i v).length ∧
      (childTrees o S i v).map marks = (blocks o S i v).map (markAt o S i) := by
  apply all_words
  intro X hx
  have good := (PartitionHierarchy.mem_constituents.mp ((mem_blocks o S hi v).mp hx)).1
  obtain ⟨t,h,_,_⟩ := stage_correct S (all_vertices o) hi.le good
  exact ⟨_,h⟩

theorem mark_child {i : ℕ} (hi : i < S.stepCount) (v : V) :
    Interval (markAt o S (i+1) (part S (i+1) v)) (shift o S i v) (markAt o S i (part S i v)) := by
  obtain ⟨t,ht,_,_⟩ := stage_correct S (all_vertices o) hi (part_spec S hi v).1
  have hj : join (childTrees o S i v) = some t := ht
  obtain ⟨len,wm⟩ := children_map o S hi v
  obtain ⟨a,b,eq⟩ := List.append_of_mem ((mem_blocks o S hi v).mpr (family_self S hi v))
  have earlierLength (X : Finset V) (h : X ∈ a) := mark_length o S hi.le
    (PartitionHierarchy.mem_constituents.mp ((mem_blocks o S hi v).mp (eq ▸ List.mem_append_left _ h))).1
  have nd : (a++part S i v::b).Nodup := eq ▸ (show (blocks o S i v).Nodup from ordered_nodup ..)
  have before := earlier_split o S hi v eq
  have al : (a.map (markAt o S i)).flatten.length = (earlier o S i v).sum (fun U => 2*U.card-1) := by
    rw [lengths_sum _ _ nd.of_append_left earlierLength,before]
  have size := blocks_length o S hi v
  have acard : a.length = (earlier o S i v).card := by rw [← before,List.toFinset_card_of_nodup nd.of_append_left]
  change Interval ((stageTree S (vertices o) (i+1) (part S (i+1) v)).elim [] marks) _ _
  rw [ht,Option.elim_some,marks_join _ hj,len,wm,size]
  have xs : (blocks o S i v).map (markAt o S i) =
      a.map (markAt o S i) ++ markAt o S i (part S i v)::b.map (markAt o S i) := by simp [eq]
  rw [xs]
  have h := marks_interval t (family S i v).card 0 (a.map (markAt o S i)) (markAt o S i (part S i v))
    (b.map (markAt o S i))
  simpa only [tagCount,zero_add,Nat.sub_zero,al,List.length_map,acard,shift] using h

theorem mark_embedded (i : ℕ) (hi : i ≤ S.stepCount) (v : V) :
    Interval (rootMarks o S) (origin o S i v) (markAt o S i (part S i v)) := by
  by_cases last : i = S.stepCount
  · subst i; rw [last_part,origin_last]; exact Interval.start _
  · have step : i < S.stepCount := by omega
    rw [origin_step o S step v]
    exact (mark_embedded (i+1) step v).trans (mark_child o S step v)
termination_by S.stepCount-i

theorem marker_of_tree {i : ℕ} (hi : i ≤ S.stepCount) (v : V) {t : AuxiliaryTree.Tree V}
    (h : stageTree S (vertices o) i (part S i v) = some t) :
    (rootMarks o S)[origin o S i v]? = some (some t) := by
  have loc := mark_embedded o S i hi v
  apply loc.get (j := 0)
  simpa only [markAt,h,Option.elim_some] using marks_start t

theorem marker_tree {i : ℕ} (hi : i ≤ S.stepCount) (v : V) :
    ∃ t, (rootMarks o S)[origin o S i v]? = some (some t) ∧ t.support = part S i v := by
  obtain ⟨t,e,val,_⟩ := stage_correct S (all_vertices o) hi (part_spec S hi v).1
  exact ⟨t,marker_of_tree o S hi v e,val.2⟩

theorem root_labels : (rootMarks o S).map (label o) = root o S := by
  unfold rootMarks markAt root wordAt
  cases stageTree S (vertices o) S.stepCount Finset.univ with
  | none => rfl
  | some t => exact labels o t

theorem mark_value {q : ℕ} {t : AuxiliaryTree.Tree V} (h : (rootMarks o S)[q]? = some (some t)) :
    (root o S)[q]? = some (label o (some t)) := by
  rw [← root_labels o S,List.getElem?_map,h]; rfl

def Below (p : ℕ) (v : V) := ∃ i ≤ S.stepCount, origin o S i v = p

theorem stage_of_marker {q : ℕ} {t : AuxiliaryTree.Tree V} (h : (rootMarks o S)[q]? = some (some t)) :
    ∃ i ≤ S.stepCount, ∃ v, origin o S i v = q ∧ part S i v = t.support := by
  have hn : 0 < n := by
    obtain ⟨v,_⟩ := TreeTopology.support_nonempty t
    exact Nat.zero_lt_of_lt (o.symm v).isLt
  have useStage (i : ℕ) (hi : i ≤ S.stepCount) (v : V) (eq : origin o S i v = q) :
      ∃ i ≤ S.stepCount, ∃ v, origin o S i v = q ∧ part S i v = t.support := by
    obtain ⟨s,ls,sv⟩ := marker_tree o S hi v
    obtain rfl : s = t := Option.some.inj (Option.some.inj ((eq ▸ ls).symm.trans h))
    exact ⟨i,hi,v,eq,sv.symm⟩
  rcases classify_root o S hn (mark_value o S h) with one | ⟨_,i,hi,v,_,e⟩ | ⟨v,e,_⟩
  · exact (real_label o t one).elim
  · exact useStage (i+1) hi v e
  · exact useStage 0 (Nat.zero_le _) v e

theorem below_iff {q : ℕ} {t : AuxiliaryTree.Tree V} (h : (rootMarks o S)[q]? = some (some t)) (v : V) :
    Below o S q v ↔ v ∈ t.support := by
  constructor
  · rintro ⟨i,hi,e⟩
    obtain ⟨s,ms,ss⟩ := marker_tree o S hi v
    obtain rfl : s = t := Option.some.inj (Option.some.inj ((e ▸ ms).symm.trans h))
    rw [ss]; exact (part_spec S hi v).2
  · intro vmem
    obtain ⟨i,hi,u,e,su⟩ := stage_of_marker o S h
    have ev := part_eq S hi (part_spec S hi u).1 (su ▸ vmem)
    exact ⟨i,hi,(origin_same o S ev).trans e⟩

end Lax528502Proofs.StageMarks
