import Lax528502Proofs.FringeLocal
import Lax528502Proofs.FringeLift

namespace Lax528502Proofs.Receivers

open Lax528502 Lax528502.Fringes Lax228581.TwinWidth
open Lax528502Proofs.PartitionStages Lax528502Proofs.RedMerges Lax528502Proofs.FringeLocal

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

def Sends (S : PartitionSequence G 2) (i : ℕ) (v : V) (B C : Finset V) : Prop :=
  Selected G (S.partition i) B C ∧ v ∈ fringe G S i B C

theorem Sends.witness {S : PartitionSequence G 2} {i : ℕ} (hi : i ≤ S.stepCount)
    {v : V} {B C : Finset V} (vb : v ∈ B) (h : Sends S i v B C) : Witness S i (fringe G S i B C) B C := by
  rcases fringe_cases S hi h.1 with ⟨empty,_⟩ | ⟨f,_⟩ | ⟨f,_⟩
  · have hv := h.2
    simp [empty] at hv
  · exact f
  · exact (h.1.1.2.2.1 ((stages S hi).unique h.1.1.1 h.1.1.2.1 vb (f.1 h.2))).elim

theorem Sends.unique {S : PartitionSequence G 2} {i : ℕ} (hi : i ≤ S.stepCount)
    {v : V} {B A C : Finset V} (vb : v ∈ B) (a : Sends S i v B A) (c : Sends S i v B C) : A = C := by
  by_contra ne
  have dis := witness_disjoint S hi a.1.1.2.1 a.1.1.1 c.1.1.2.1 a.1.1.2.2.1 c.1.1.2.2.1 ne
    (a.witness hi vb) (c.witness hi vb)
  exact Finset.disjoint_left.mp dis a.2 c.2

theorem receiver_mem {S : PartitionSequence G 2} {i : ℕ} {v : V} {Q : Finset V} (h : Receives G S i v Q) :
    Q ∈ S.partition i := by
  obtain ⟨P,hp,_,hm⟩ := h
  rcases hm with ⟨s,_⟩ | ⟨rfl,_⟩
  · exact s.1.2.1
  · exact hp

theorem receiver_exists (S : PartitionSequence G 2) {i : ℕ} (hi : i ≤ S.stepCount) (v : V) :
    ∃ Q, Receives G S i v Q := by
  obtain ⟨P,hp,vp⟩ := (stages S hi).cover v
  by_cases sent : ∃ Q, Sends S i v P Q
  · obtain ⟨Q,hq⟩ := sent
    exact ⟨Q,P,hp,vp,.inl hq⟩
  · exact ⟨P,P,hp,vp,.inr ⟨rfl,sent⟩⟩

theorem receives_iff {S : PartitionSequence G 2} {i : ℕ} (hi : i ≤ S.stepCount)
    {v : V} {P Q : Finset V} (hp : P ∈ S.partition i) (vp : v ∈ P) :
    Receives G S i v Q ↔ Sends S i v P Q ∨ (Q = P ∧ ¬ ∃ R, Sends S i v P R) := by
  constructor
  · rintro ⟨P',hp',vp',h⟩
    exact (stages S hi).unique hp' hp vp' vp ▸ h
  · exact fun h => ⟨P,hp,vp,h⟩

theorem receiver_unique {S : PartitionSequence G 2} {i : ℕ} (hi : i ≤ S.stepCount) {v : V} {A C : Finset V}
    (a : Receives G S i v A) (c : Receives G S i v C) : A = C := by
  obtain ⟨B,hb,vb⟩ := (stages S hi).cover v
  have fromB := fun {Q} => (receives_iff (Q := Q) hi hb vb).mp
  rcases fromB a with s | ⟨rfl,ns⟩ <;> rcases fromB c with t | ⟨rfl,nt⟩
  · exact s.unique hi vb t
  · exact (nt ⟨_,s⟩).elim
  · exact (ns ⟨_,t⟩).elim
  · rfl

end Lax528502Proofs.Receivers
