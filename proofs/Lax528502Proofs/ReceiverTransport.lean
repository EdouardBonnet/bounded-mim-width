import Lax528502Proofs.AuxiliaryParts

namespace Lax528502Proofs.ReceiverTransport

open Lax528502.Fringes Lax228581.TwinWidth
open Lax528502Proofs.PartitionStages Lax528502Proofs.RedMerges Lax528502Proofs.FringeLocal
open Lax528502Proofs.RedComponents Lax528502Proofs.Receivers Lax528502Proofs.AuxiliaryParts
open Lax528502Proofs.FringeLift

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

noncomputable abbrev up (S : PartitionSequence G 2) (i : ℕ) (hi : i < S.stepCount) :=
  (atStage S i hi).image

/-- Use the neighbor as representative at a leaf of the old red graph. -/
noncomputable def anchor (G : SimpleGraph V) (P : Finset (Finset V)) (U : Finset V) : Finset V := by
  classical
  exact if h : ∃ W, Red G P U W ∧ redDegree G P U = 1 then h.choose else U

omit [DecidableEq V] in
theorem anchor_other {P : Finset (Finset V)} {U W : Finset V} (r : Red G P U W)
    (one : redDegree G P U = 1) : anchor G P U = W := by
  classical
  have ex : ∃ W, Red G P U W ∧ redDegree G P U = 1 := ⟨W,r,one⟩
  simp only [anchor,dif_pos ex]
  exact only_neighbor ex.choose_spec.1 r one

omit [DecidableEq V] in
theorem anchor_fixed {P : Finset (Finset V)} {U : Finset V} (h : ¬ ∃ W, Red G P U W ∧ redDegree G P U = 1) :
    anchor G P U = U := by classical simp [anchor,h]

omit [DecidableEq V] in
theorem anchor_two {P : Finset (Finset V)} {U : Finset V} (h : redDegree G P U = 2) : anchor G P U = U :=
  anchor_fixed (fun ⟨_,_,one⟩ => by omega)

theorem anchor_linked {P : Finset (Finset V)} {U : Finset V} (deg : ∀ Q ∈ P, redDegree G P Q ≤ 2) :
    Linked G P U (anchor G P U) := by
  by_cases h : ∃ W, Red G P U W ∧ redDegree G P U = 1
  · obtain ⟨W,r,one⟩ := h
    rw [anchor_other r one]
    exact .single ⟨r,fun s => by have t := (selected_degrees s deg).1; omega⟩
  · rw [anchor_fixed h]

theorem image_linked (S : PartitionSequence G 2) {i : ℕ} (hi : i < S.stepCount) {U W : Finset V}
    (r : Red G (S.partition i) U W) (ns : ¬ Selected G (S.partition (i+1)) (up S i hi U) (up S i hi W)) :
    Linked G (S.partition (i+1)) (up S i hi U) (up S i hi W) := by
  by_cases e : up S i hi U = up S i hi W
  · rw [e]
  · exact .single ⟨(atStage S i hi).red_image r e,ns⟩

/-- Every newly sent vertex follows the lift of its new edge. In the old
partition it was already sent along the lift, or it lay in a degree-1 block. -/
theorem send_descends (S : PartitionSequence G 2) {i : ℕ} (hi : i < S.stepCount)
    {U D : Finset V} {v : V} (hu : U ∈ S.partition i) (vu : v ∈ U)
    (send : Sends S (i+1) v (up S i hi U) D) :
    ∃ W, Red G (S.partition i) U W ∧ up S i hi W = D ∧ (Sends S i v U W ∨ redDegree G (S.partition i) U = 1) := by
  let m := atStage S i hi
  have vf := send.2
  rcases step_cases S hi send.1 with empty | ⟨e,he,res⟩
  · simp [empty] at vf
  obtain ⟨r,_,right⟩ := mem_lifts.mp he
  have vd : v ∉ e.2 := fun h => send.1.1.2.2.1 ((stages S hi).unique send.1.1.1 send.1.1.2.1
    (subset_parent _ _ _ vu) (right h))
  have target := (m.image_lift send.1.1.1 send.1.1.2.1 he).2
  rcases res with ⟨old,eq⟩ | ⟨one,_,eq⟩ | ⟨_,_,eq⟩
  · rw [eq] at vf
    have ve : v ∈ e.1 := by
      rcases fringe_cases S hi.le old with ⟨empty,_⟩ | ⟨w,_⟩ | ⟨w,_⟩
      · simp [empty] at vf
      · exact w.1 vf
      · exact (vd (w.1 vf)).elim
    have id := m.old.unique r.1 hu ve vu
    refine ⟨e.2,id ▸ r,target,.inl ?_⟩
    exact id ▸ (show Sends S i v e.1 e.2 from ⟨old,vf⟩)
  · rw [eq] at vf
    have id := m.old.unique r.1 hu vf vu
    exact ⟨e.2,id ▸ r,target,.inr (id ▸ one)⟩
  · exact (vd (eq ▸ vf)).elim

theorem send_ascends (S : PartitionSequence G 2) {i : ℕ} (hi : i < S.stepCount) {U W : Finset V}
    {v : V} (r : Red G (S.partition i) U W) (vu : v ∈ U)
    (s : Selected G (S.partition (i+1)) (up S i hi U) (up S i hi W))
    (old : Sends S i v U W ∨ redDegree G (S.partition i) U = 1) :
    Sends S (i+1) v (up S i hi U) (up S i hi W) := by
  have lift : (U,W) ∈ lifts G (S.partition i) (up S i hi U) (up S i hi W) :=
    mem_lifts.mpr ⟨r,subset_parent _ _ _,subset_parent _ _ _⟩
  refine ⟨s,?_⟩
  rcases with_lift S hi s lift with ⟨sel,eq⟩ | ⟨_,_,eq⟩ | ⟨two,one,_⟩
  · rw [eq]
    rcases old with send | one
    · exact send.2
    · have two := (selected_degrees sel (fun _ h => S.redDegree_le i hi.le h)).1
      change redDegree G (S.partition i) U = 2 at two
      omega
  · exact eq ▸ vu
  · change redDegree G (S.partition i) U = 2 at two
    change redDegree G (S.partition i) W = 1 at one
    rcases old with send | oneU
    · have twoW := (selected_degrees send.1 (fun _ h => S.redDegree_le i hi.le h)).2
      omega
    · omega

/-- An undeleted old edge connects representatives in the same new component. -/
theorem transport_edge (S : PartitionSequence G 2) {i : ℕ} (hi : i < S.stepCount) {U W : Finset V}
    (edge : Remaining G (S.partition i) U W) :
    Linked G (S.partition (i+1)) (up S i hi (anchor G (S.partition i) U))
      (up S i hi (anchor G (S.partition i) W)) := by
  let m := atStage S i hi
  rcases degree_one_or_two edge.1 (m.old_degree _ edge.1.1) with u | u <;>
    rcases degree_one_or_two (red_symm edge.1) (m.old_degree _ edge.1.2.1) with w | w
  · rw [anchor_other edge.1 u,anchor_other (red_symm edge.1) w]
    exact linked_symm (image_linked S hi edge.1 (fun s => m.not_both_one edge.1 s u w))
  · rw [anchor_other edge.1 u,anchor_two w]
  · rw [anchor_two u,anchor_other (red_symm edge.1) w]
  · rw [anchor_two u,anchor_two w]
    exact image_linked S hi edge.1 (fun s => edge.2 (m.selected_lift edge.1 s u w))

theorem transport_path (S : PartitionSequence G 2) {i : ℕ} (hi : i < S.stepCount) {U W : Finset V}
    (link : Linked G (S.partition i) U W) :
    Linked G (S.partition (i+1)) (up S i hi (anchor G (S.partition i) U))
      (up S i hi (anchor G (S.partition i) W)) := by
  induction link with
  | refl => exact .refl
  | tail _ h ih => exact ih.trans (transport_edge S hi h)

/-- The old receiver and its whole residual component acquire one new
component, even when the vertex itself changes original part or receiver. -/
theorem receiver_transport (S : PartitionSequence G 2) {i : ℕ} (hi : i < S.stepCount) {v : V} {Q D : Finset V}
    (old : Receives G S i v Q) (new : Receives G S (i+1) v D) :
    Linked G (S.partition (i+1)) (up S i hi (anchor G (S.partition i) Q)) D := by
  let m := atStage S i hi
  obtain ⟨U,hu,vu,move⟩ := old
  have vp : v ∈ up S i hi U := subset_parent _ _ _ vu
  have newChoice := (receives_iff hi (m.image_mem hu) vp).mp new
  rcases move with os | ⟨eq,noOld⟩
  · change Sends S i v U Q at os
    obtain ⟨twoU,twoQ⟩ := selected_degrees os.1 m.old_degree
    rw [anchor_two twoQ]
    rcases newChoice with ns | ⟨rfl,noNew⟩
    · obtain ⟨W,_,id,ow | one⟩ := send_descends S hi hu vu ns
      · rw [os.unique hi.le vu ow,id]
      · omega
    · exact linked_symm (image_linked S hi os.1.1 (fun s => noNew ⟨_,send_ascends S hi os.1.1 vu s (.inl os)⟩))
  · subst Q
    by_cases leaf : ∃ W, Red G (S.partition i) U W ∧ redDegree G (S.partition i) U = 1
    · obtain ⟨W,r,one⟩ := leaf
      rw [anchor_other r one]
      rcases newChoice with ns | ⟨rfl,noNew⟩
      · obtain ⟨Z,uz,eq,_⟩ := send_descends S hi hu vu ns
        rw [only_neighbor r uz one,eq]
      · exact linked_symm (image_linked S hi r (fun s => noNew ⟨_,send_ascends S hi r vu s (.inr one)⟩))
    · rw [anchor_fixed leaf]
      rcases newChoice with ns | ⟨rfl,_⟩
      · obtain ⟨W,r,_,os | one⟩ := send_descends S hi hu vu ns
        · exact (noOld ⟨W,os⟩).elim
        · exact (leaf ⟨W,r,one⟩).elim
      · exact .refl

theorem region_refines (S : PartitionSequence G 2) {i : ℕ} (hi : i < S.stepCount) (R : Finset V) :
    region S i R ⊆ region S (i+1) (up S i hi (anchor G (S.partition i) R)) := by
  intro v h
  obtain ⟨Q,old,link⟩ := mem_region.mp h
  obtain ⟨D,new⟩ := receiver_exists S hi v
  exact (receiver_region hi new).mpr ((transport_path S hi link).trans (receiver_transport S hi old new))

end Lax528502Proofs.ReceiverTransport
