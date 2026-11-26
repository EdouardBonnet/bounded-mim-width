import Lax528502Proofs.Receivers
import Lax528502Proofs.RedComponents

namespace Lax528502Proofs.AuxiliaryParts

open Lax528502.Fringes Lax228581.TwinWidth
open Lax528502Proofs.PartitionStages Lax528502Proofs.RedMerges Lax528502Proofs.Receivers
open Lax528502Proofs.RedComponents Lax528502Proofs.FringeLift

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

noncomputable def region (S : PartitionSequence G 2) (i : ℕ) (R : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun v => ∃ Q, Receives G S i v Q ∧ Linked G (S.partition i) Q R

theorem mem_region {S : PartitionSequence G 2} {i : ℕ} {v : V} {R : Finset V} :
    v ∈ region S i R ↔ ∃ Q, Receives G S i v Q ∧ Linked G (S.partition i) R Q := by
  classical
  simp only [region,Finset.mem_filter,Finset.mem_univ,true_and]
  exact exists_congr fun _ => and_congr_right fun _ => ⟨linked_symm,linked_symm⟩

theorem receiver_region {S : PartitionSequence G 2} {i : ℕ} (hi : i ≤ S.stepCount) {v : V} {R Q : Finset V}
    (h : Receives G S i v Q) : v ∈ region S i R ↔ Linked G (S.partition i) R Q := by
  rw [mem_region]
  exact ⟨fun ⟨D,r,l⟩ => receiver_unique hi r h ▸ l,fun l => ⟨Q,h,l⟩⟩

theorem region_eq {S : PartitionSequence G 2} {i : ℕ} {R Q : Finset V} (l : Linked G (S.partition i) R Q) :
    region S i R = region S i Q := by
  ext v
  rw [mem_region,mem_region]
  exact exists_congr fun _ => and_congr_right fun _ => ⟨(linked_symm l).trans,l.trans⟩

theorem mem_aux {S : PartitionSequence G 2} {i : ℕ} {X : Finset V} :
    X ∈ auxiliary G S i ↔ X ≠ ∅ ∧ ∃ R ∈ S.partition i, region S i R = X := by
  classical
  change X ∈ ((S.partition i).image (region S i)).erase ∅ ↔ _
  simp

theorem auxiliary_parts (S : PartitionSequence G 2) {i : ℕ} (hi : i ≤ S.stepCount) :
    Parts (auxiliary G S i) := by
  refine ⟨fun _ h => Finset.nonempty_iff_ne_empty.mpr (mem_aux.mp h).1,?_,?_⟩
  · intro v
    obtain ⟨Q,r⟩ := receiver_exists S hi v
    have inQ : v ∈ region S i Q := (receiver_region hi r).mpr .refl
    exact ⟨_,mem_aux.mpr ⟨Finset.ne_empty_of_mem inQ,Q,receiver_mem r,rfl⟩,inQ⟩
  · intro A B ha hb v va vb
    obtain ⟨_,R,_,rfl⟩ := mem_aux.mp ha
    obtain ⟨_,Q,_,rfl⟩ := mem_aux.mp hb
    obtain ⟨D,r⟩ := receiver_exists S hi v
    exact region_eq (((receiver_region hi r).mp va).trans (linked_symm ((receiver_region hi r).mp vb)))

/-- The central part and its two neighbors, with each undeleted neighbor
a leaf. This describes every residual component incident with a selected edge. -/
structure Fan (G : SimpleGraph V) (P : Finset (Finset V)) (B A C : Finset V) : Prop where
  ba : Red G P B A
  bc : Red G P B C
  distinct : A ≠ C
  left : Side G P B A
  right : Side G P B C

namespace Fan

variable {S : PartitionSequence G 2} {i : ℕ} {B A C : Finset V}
variable (f : Fan G (S.partition i) B A C) (hi : i ≤ S.stepCount)

include f
theorem swap : Fan G (S.partition i) B C A := ⟨f.bc,f.ba,f.distinct.symm,f.right,f.left⟩

include hi
theorem links {Q : Finset V} :
    Linked G (S.partition i) B Q ↔ Q = B ∨ Q = A ∧ redDegree G (S.partition i) A = 1 ∨
      Q = C ∧ redDegree G (S.partition i) C = 1 :=
  fan_linked (fun _ h => S.redDegree_le i hi h) f.ba f.bc f.distinct f.left f.right

theorem center_of_two {Q : Finset V} (h : Linked G (S.partition i) B Q)
    (q : redDegree G (S.partition i) Q = 2) : Q = B := by
  rcases (f.links hi).mp h with e | ⟨rfl,one⟩ | ⟨rfl,one⟩ <;> first | exact e | omega

theorem leaf_region (one : redDegree G (S.partition i) A = 1) : A ⊆ region S i B := by
  intro v hv
  have noSend : ¬ ∃ D, Sends S i v A D := by
    rintro ⟨D,s⟩
    have two := (selected_degrees s.1 (fun _ h => S.redDegree_le i hi h)).1
    omega
  have r : Receives G S i v A := ⟨A,f.ba.2.1,hv,.inr ⟨rfl,noSend⟩⟩
  exact (receiver_region hi r).mpr ((f.links hi).mpr (.inr (.inl ⟨rfl,one⟩)))

theorem selected_out (s : Selected G (S.partition i) B A) : ¬ Linked G (S.partition i) B A := by
  intro h
  exact f.ba.2.2.1 (f.center_of_two hi h (selected_degrees s (fun _ h => S.redDegree_le i hi h)).2).symm

theorem selected_region (s : Selected G (S.partition i) B A) {v : V} (va : v ∈ A) :
    v ∈ region S i B ↔ v ∈ fringe G S i B A := by
  have eq := fringe_symm S hi s
  constructor
  · intro vx
    obtain ⟨Q,r,l⟩ := mem_region.mp vx
    rcases (receives_iff hi f.ba.2.1 va).mp r with send | ⟨rfl,_⟩
    · obtain rfl : Q = B := f.center_of_two hi l (selected_degrees send.1 (fun _ h => S.redDegree_le i hi h)).2
      exact eq ▸ send.2
    · exact (f.selected_out hi s l).elim
  · intro vf
    exact mem_region.mpr ⟨B,⟨A,f.ba.2.1,va,.inl ⟨selected_symm s,eq ▸ vf⟩⟩,.refl⟩

theorem sent_out {v : V} (vb : v ∈ B) (send : Sends S i v B A) : v ∉ region S i B :=
  fun vx => f.selected_out hi send.1 ((receiver_region hi (show Receives G S i v A from
    ⟨B,f.ba.1,vb,.inl send⟩)).mp vx)

theorem omitted_center {v : V} (vb : v ∈ B) (vx : v ∉ region S i B) :
    Sends S i v B A ∨ Sends S i v B C := by
  by_cases sent : ∃ Q, Sends S i v B Q
  · obtain ⟨Q,h⟩ := sent
    rcases neighbor_cases (S.redDegree_le i hi f.ba.1) f.ba f.bc f.distinct h.1.1 with rfl | rfl
    · exact .inl h
    · exact .inr h
  · exact (vx (mem_region.mpr ⟨B,⟨B,f.ba.1,vb,.inr ⟨rfl,sent⟩⟩,.refl⟩)).elim

theorem vertices {v : V} (vx : v ∈ region S i B) : v ∈ B ∨ v ∈ A ∨ v ∈ C := by
  obtain ⟨Q,⟨U,hu,vu,move⟩,link⟩ := mem_region.mp vx
  rcases move with ⟨s,_⟩ | ⟨rfl,_⟩
  · obtain rfl : Q = B := f.center_of_two hi link (selected_degrees s (fun _ h => S.redDegree_le i hi h)).2
    rcases neighbor_cases (S.redDegree_le i hi f.ba.1) f.ba f.bc f.distinct (red_symm s.1) with rfl | rfl
    · exact .inr (.inl vu)
    · exact .inr (.inr vu)
  · rcases (f.links hi).mp link with rfl | ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact .inl vu
    · exact .inr (.inl vu)
    · exact .inr (.inr vu)

end Fan
end Lax528502Proofs.AuxiliaryParts
