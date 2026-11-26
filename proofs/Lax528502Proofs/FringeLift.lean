import Lax528502Proofs.FringeTrace

namespace Lax528502Proofs.FringeLift

open Lax528502.Fringes Lax228581.TwinWidth
open Lax528502Proofs.PartitionStages Lax528502Proofs.RedMerges Lax528502Proofs.FringeTrace

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [Fintype V] in
theorem mem_swap {P : Finset (Finset V)} {B C : Finset V} {e : Finset V × Finset V} :
    e.swap ∈ lifts G P C B ↔ e ∈ lifts G P B C := by
  rw [mem_lifts,mem_lifts]
  exact ⟨fun ⟨r,a,b⟩ => ⟨red_symm r,b,a⟩,fun ⟨r,a,b⟩ => ⟨red_symm r,b,a⟩⟩

omit [Fintype V] in
theorem empty_swap {P : Finset (Finset V)} {B C : Finset V} (h : lifts G P B C = ∅) :
    lifts G P C B = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  have hh := mem_swap.mpr he
  simp [h] at hh

omit [Fintype V] in
theorem one_swap {P : Finset (Finset V)} {B C : Finset V} {e : Finset V × Finset V}
    (one : lifts G P B C = {e}) : lifts G P C B = {e.swap} := by
  ext p
  have swap := mem_swap (G := G) (P := P) (B := C) (C := B) (e := p)
  simpa [one,Prod.swap_eq_iff_eq_swap] using swap.symm

omit [Fintype V] in
theorem continues_swap {P : Finset (Finset V)} {B C : Finset V} (h : Continues G P B C) :
    Continues G P C B := by
  obtain ⟨e,one,a,b⟩ := h
  exact ⟨e.swap,one_swap one,b,a⟩

omit [Fintype V] in
theorem stopped_swap {P : Finset (Finset V)} {B C : Finset V} (h : Stopped G P B C) :
    Stopped G P C B := by
  rcases h with empty | ⟨e,one,h⟩
  · exact .inl (empty_swap empty)
  · exact .inr ⟨e.swap,one_swap one,h.elim (fun d => .inr ⟨d.2,d.1⟩) (fun d => .inl ⟨d.2,d.1⟩)⟩

theorem fringe_symm (S : PartitionSequence G 2) {i : ℕ} (hi : i ≤ S.stepCount)
    {B C : Finset V} (s : Selected G (S.partition i) B C) : fringe G S i B C = fringe G S i C B := by
  classical
  obtain ⟨k,ki,stop,good⟩ := trace_stage S hi s
  rw [fringe_at S ki stop good, fringe_at S ki (stopped_swap stop) (fun j l u => continues_swap (good j l u))]
  rcases stop with empty | ⟨e,one,_⟩
  · simp [empty,empty_swap empty]
  · simp [one,one_swap one, Finset.union_comm]

/-- Possible histories of a new selected edge with a specified old red lift. -/
def LiftResult (S : PartitionSequence G 2) (i : ℕ) (B C : Finset V) (e : Finset V × Finset V) : Prop :=
  (Selected G (S.partition i) e.1 e.2 ∧ fringe G S (i+1) B C = fringe G S i e.1 e.2) ∨
  (redDegree G (S.partition i) e.1 = 1 ∧ redDegree G (S.partition i) e.2 = 2 ∧
    fringe G S (i+1) B C = e.1) ∨
  (redDegree G (S.partition i) e.1 = 2 ∧ redDegree G (S.partition i) e.2 = 1 ∧
    fringe G S (i+1) B C = e.2)

theorem with_lift (S : PartitionSequence G 2) {i : ℕ} (hi : i < S.stepCount)
    {B C : Finset V} (s : Selected G (S.partition (i+1)) B C)
    {e : Finset V × Finset V} (he : e ∈ lifts G (S.partition i) B C) : LiftResult S i B C e := by
  classical
  let m := atStage S i hi
  have later : ∀ j, i < j → j ≤ i+1 → Continues G (S.partition j) B C :=
    fun j l u => (show j = i+1 by omega) ▸ continues_self S hi s
  have one := m.selected_lifts s he
  have r := (mem_lifts.mp he).1
  obtain ⟨a,b⟩ := m.image_lift s.1.1 s.1.2.1 he
  have sel : Selected G (S.partition (i+1)) (m.image e.1) (m.image e.2) := a ▸ b ▸ s
  rcases degree_one_or_two r (m.old_degree _ r.1) with da | da <;>
    rcases degree_one_or_two (red_symm r) (m.old_degree _ r.2.1) with db | db
  · exact (m.not_both_one r sel da db).elim
  · have stop : Stopped G (S.partition i) B C := .inr ⟨e,one,.inl ⟨da,db⟩⟩
    exact .inr (.inl ⟨da,db,by simpa [one,da,db] using fringe_at S (Nat.lt_succ_self i) stop later⟩)
  · have stop : Stopped G (S.partition i) B C := .inr ⟨e,one,.inr ⟨da,db⟩⟩
    exact .inr (.inr ⟨da,db,by simpa [one,da,db] using fringe_at S (Nat.lt_succ_self i) stop later⟩)
  · have old := m.selected_lift r sel da db
    obtain ⟨k,ki,stop,good⟩ := trace_stage S hi.le old
    have eqs (j : ℕ) (ji : j ≤ i) :=
      restrict_lifts S ji (Nat.le_succ i) hi s.1.1 s.1.2.1 s.1.2.2.1 one
    have stop' : Stopped G (S.partition k) B C := by simpa only [Stopped,eqs k ki.le] using stop
    have good' (j : ℕ) (kj : k < j) (ji : j ≤ i+1) : Continues G (S.partition j) B C := by
      by_cases h : j ≤ i
      · simpa only [Continues,eqs j h] using good j kj h
      · exact later j (by omega) ji
    exact .inl ⟨old,by rw [fringe_at S (by omega : k < i+1) stop' good',fringe_at S ki stop good,eqs k ki.le]⟩

theorem step_cases (S : PartitionSequence G 2) {i : ℕ} (hi : i < S.stepCount)
    {B C : Finset V} (s : Selected G (S.partition (i+1)) B C) :
    fringe G S (i+1) B C = ∅ ∨ ∃ e ∈ lifts G (S.partition i) B C, LiftResult S i B C e := by
  classical
  by_cases non : (lifts G (S.partition i) B C).Nonempty
  · obtain ⟨e,he⟩ := non
    exact .inr ⟨e,he,with_lift S hi s he⟩
  · have empty := Finset.not_nonempty_iff_eq_empty.mp non
    have later : ∀ j, i < j → j ≤ i+1 → Continues G (S.partition j) B C :=
      fun j l u => (show j = i+1 by omega) ▸ continues_self S hi s
    exact .inl (by simpa [empty] using fringe_at S (Nat.lt_succ_self i) (Or.inl empty) later)

end Lax528502Proofs.FringeLift
