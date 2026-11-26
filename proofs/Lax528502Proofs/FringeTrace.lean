import Lax528502Proofs.RedMerges
import Lax528502Proofs.ChainHistory

namespace Lax528502Proofs.FringeTrace

open Lax528502 Lax528502.Fringes Lax228581.TwinWidth
open Lax528502Proofs.PartitionStages Lax528502Proofs.RedMerges Lax528502Proofs.ChainHistory

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Red adjacency persists on taking ancestors that belong to different final parts. -/
theorem ancestor_lift {d i j k : ℕ} (S : PartitionSequence G d) (jk : j ≤ k) (ki : k ≤ i)
    (hi : i ≤ S.stepCount) {X Y : Finset V} (x : X ∈ S.partition i) (y : Y ∈ S.partition i) (ne : X ≠ Y)
    {p : Finset V × Finset V} (h : p ∈ lifts G (S.partition j) X Y) :
    ∃ q ∈ lifts G (S.partition k) X Y, p.1 ⊆ q.1 ∧ p.2 ⊆ q.2 := by
  obtain ⟨r,hx,hy⟩ := mem_lifts.mp h
  obtain ⟨A,ha,sa⟩ := refines S jk (ki.trans hi) r.1
  obtain ⟨B,hb,sb⟩ := refines S jk (ki.trans hi) r.2.1
  have parts := stages S (jk.trans (ki.trans hi))
  obtain ⟨u,hu⟩ := parts.nonempty _ r.1
  obtain ⟨v,hv⟩ := parts.nonempty _ r.2.1
  have ax := refines_to S ki hi ha x (sa hu) (hx hu)
  have by' := refines_to S ki hi hb y (sb hv) (hy hv)
  have ab : A ≠ B := fun eq => ne ((stages S hi).unique x y (ax (sa hu)) (by' (eq ▸ sa hu)))
  exact ⟨(A,B), mem_lifts.mpr ⟨⟨ha,hb,ab,fun h => r.2.2.2 (homogeneous_sub h sa sb)⟩,ax,by'⟩,sa,sb⟩

/-- Earlier lifts of a unique lift and earlier lifts of its parent edge coincide. -/
theorem restrict_lifts {d i j k : ℕ} (S : PartitionSequence G d) (jk : j ≤ k) (ki : k ≤ i)
    (hi : i ≤ S.stepCount) {X Y : Finset V} (x : X ∈ S.partition i) (y : Y ∈ S.partition i) (ne : X ≠ Y)
    {p : Finset V × Finset V} (one : lifts G (S.partition k) X Y = {p}) :
    lifts G (S.partition j) X Y = lifts G (S.partition j) p.1 p.2 := by
  classical
  have hp : p ∈ lifts G (S.partition k) X Y := by simp [one]
  obtain ⟨_,px,py⟩ := mem_lifts.mp hp
  ext q
  constructor
  · intro hq
    obtain ⟨u,hu,a,b⟩ := ancestor_lift S jk ki hi x y ne hq
    obtain rfl : u = p := by simpa only [one,Finset.mem_singleton] using hu
    exact mem_lifts.mpr ⟨(mem_lifts.mp hq).1,a,b⟩
  · intro hq
    obtain ⟨rr,a,b⟩ := mem_lifts.mp hq
    exact mem_lifts.mpr ⟨rr,a.trans px,b.trans py⟩

omit [Fintype V] in
theorem self_lifts {P : Finset (Finset V)} (p : Parts P) {X Y : Finset V} (red : Red G P X Y) :
    lifts G P X Y = {(X,Y)} := by
  classical
  ext q
  rw [mem_lifts, Finset.mem_singleton]
  constructor
  · rintro ⟨qr,hx,hy⟩
    apply Prod.ext
    · exact ancestor_eq p qr.1 red.1 (p.nonempty _ qr.1) (by rfl) hx
    · exact ancestor_eq p qr.2.1 red.2.1 (p.nonempty _ qr.2.1) (by rfl) hy
  · rintro rfl
    exact ⟨red,by rfl,by rfl⟩

theorem continues_self (S : PartitionSequence G 2) {i : ℕ} (hi : i ≤ S.stepCount)
    {X Y : Finset V} (sel : Selected G (S.partition i) X Y) : Continues G (S.partition i) X Y :=
  ⟨(X,Y),self_lifts (stages S hi) sel.1,
    selected_degrees sel (fun _ h => S.redDegree_le i hi h)⟩

theorem red_initial_false (S : PartitionSequence G 2) {X Y : Finset V}
    (red : Red G (S.partition 0) X Y) : False := by
  obtain ⟨x,y,_,mixed⟩ := red
  rw [S.starts] at x y
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp x
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp y
  by_cases e : G.Adj a b
  · exact mixed (.inl (by simpa using e))
  · exact mixed (.inr (by simpa using e))

/-- The stopped edge is absent, or exactly one endpoint of its unique lift
has degree 1. All later stages through the selected edge remain degree 2. -/
def Stopped (G : SimpleGraph V) (P : Finset (Finset V)) (X Y : Finset V) : Prop :=
  lifts G P X Y = ∅ ∨ ∃ p, lifts G P X Y = {p} ∧
    ((redDegree G P p.1 = 1 ∧ redDegree G P p.2 = 2) ∨
     (redDegree G P p.1 = 2 ∧ redDegree G P p.2 = 1))

omit [Fintype V] in
theorem stopped_not_continues {P : Finset (Finset V)} {X Y : Finset V} (s : Stopped G P X Y) :
    ¬ Continues G P X Y := by
  rintro ⟨q,hq,da,db⟩
  rcases s with empty | ⟨p,hp,hdeg⟩
  · simp [empty] at hq
  · obtain rfl : p = q := Finset.singleton_inj.mp (hp.symm.trans hq)
    omega

theorem trace_stage (S : PartitionSequence G 2) {i : ℕ} (hi : i ≤ S.stepCount) {X Y : Finset V}
    (s : Selected G (S.partition i) X Y) :
    ∃ k < i, Stopped G (S.partition k) X Y ∧
      ∀ j, k < j → j ≤ i → Continues G (S.partition j) X Y := by
  classical
  induction i generalizing X Y with
  | zero => exact (red_initial_false S s.1).elim
  | succ i ih =>
    let m := atStage S i hi
    have now := continues_self S hi s
    have atLast (stop : Stopped G (S.partition i) X Y) :
        ∃ k < i+1, Stopped G (S.partition k) X Y ∧
          ∀ j, k < j → j ≤ i+1 → Continues G (S.partition j) X Y := by
      exact ⟨i, by omega, stop, fun j hj hle => (show j = i+1 by omega) ▸ now⟩
    by_cases non : (lifts G (S.partition i) X Y).Nonempty
    · obtain ⟨p,hp⟩ := non
      have one := m.selected_lifts s hp
      obtain ⟨ax,by'⟩ := m.image_lift s.1.1 s.1.2.1 hp
      have sel : Selected G (S.partition (i+1)) (m.image p.1) (m.image p.2) := ax ▸ by' ▸ s
      have red := (mem_lifts.mp hp).1
      rcases degree_one_or_two red (m.old_degree _ red.1) with a | a <;>
        rcases degree_one_or_two (red_symm red) (m.old_degree _ red.2.1) with b | b
      · exact (m.not_both_one red sel a b).elim
      · exact atLast (.inr ⟨p,one,.inl ⟨a,b⟩⟩)
      · exact atLast (.inr ⟨p,one,.inr ⟨a,b⟩⟩)
      · obtain ⟨k,hk,stop,good⟩ := ih (by omega) (m.selected_lift red sel a b)
        have eqs (j : ℕ) (hj : j ≤ i) :=
          restrict_lifts S hj (Nat.le_succ i) hi s.1.1 s.1.2.1 s.1.2.2.1 one
        refine ⟨k, by omega, ?_, ?_⟩
        · simpa only [Stopped, eqs k hk.le] using stop
        · intro j kj ji
          by_cases hji : j ≤ i
          · simpa only [Continues, eqs j hji] using good _ kj hji
          · exact (show j = i+1 by omega) ▸ now
    · exact atLast (.inl (Finset.not_nonempty_iff_eq_empty.mp non))

theorem fringe_at (S : PartitionSequence G 2) {i k : ℕ} {X Y : Finset V} (hk : k < i)
    (stop : Stopped G (S.partition k) X Y) (good : ∀ j, k < j → j ≤ i → Continues G (S.partition j) X Y) :
    fringe G S i X Y = (lifts G (S.partition k) X Y).biUnion fun e =>
      (if redDegree G (S.partition k) e.1 = 1 then e.1 else ∅) ∪
      (if redDegree G (S.partition k) e.2 = 1 then e.2 else ∅) := by
  classical
  let stops := (Finset.range i).filter fun j => ¬ Continues G (S.partition j) X Y
  have mem : k ∈ stops := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk,stopped_not_continues stop⟩
  have non : stops.Nonempty := ⟨k,mem⟩
  have last : stops.max' non = k := by
    apply Nat.le_antisymm _ (Finset.le_max' _ _ mem)
    apply Finset.max'_le
    intro j hj
    obtain ⟨hji, notGood⟩ := Finset.mem_filter.mp hj
    exact le_of_not_gt fun h => notGood (good j h (Finset.mem_range.mp hji).le)
  unfold fringe
  change (if h : stops.Nonempty then _ else _) = _
  rw [dif_pos non, last]

end Lax528502Proofs.FringeTrace
