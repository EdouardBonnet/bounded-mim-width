import Lax528502Proofs.FreePositions

namespace Lax528502Proofs.RoutingSweep

open Lax528502.CliqueConstruction CliqueSwitches FreePositions

structure Network where
  vertices : ℕ
  edges : ℕ
  position : ℕ → ℕ
  enter : ℕ → List ℕ
  leave : ℕ → List ℕ
  tail : ℕ → ℕ
  head : ℕ → ℕ

namespace Network

variable (D : Network)

def Port (p : ℕ) := D.vertices ≤ p ∧ p < D.vertices+D.edges

structure Ordered : Prop where
  position_lt : ∀ i<D.vertices, D.position i<D.vertices
  position_inj : ∀ i<D.vertices, ∀ j<D.vertices, D.position i=D.position j → i=j
  forward : ∀ p, D.Port p → D.tail p<D.head p
  head_lt : ∀ p, D.Port p → D.head p<D.vertices
  incoming : ∀ i<D.vertices, ∀ p, p∈D.enter i ↔ D.Port p ∧ D.head p=i
  outgoing : ∀ i<D.vertices, ∀ p, p∈D.leave i ↔ D.Port p ∧ D.tail p=i

def event (j : ℕ) := star (D.position j) (D.enter j) ++ star (D.position j) (D.leave j)
def route := (List.range D.vertices).flatMap D.event

structure Trace (P Q : State) where
  before : ℕ → State
  middle : ℕ → State
  initial : before 0=P
  final : before D.vertices=Q
  enter_step : ∀ i<D.vertices, Walk (star (D.position i) (D.enter i)) (before i) (middle i)
  leave_step : ∀ i<D.vertices, Walk (star (D.position i) (D.leave i)) (middle i) (before (i+1))

private theorem stages (n : ℕ) (P Q : State) :
    Walk ((List.range n).flatMap D.event) P Q ↔ ∃ s : ℕ → State, s 0=P ∧ s n=Q ∧
      ∀ j<n, Walk (D.event j) (s j) (s (j+1)) := by
  induction n generalizing Q with
  | zero =>
    constructor
    · intro h
      exact ⟨fun _ => P,rfl,(show Q=P from h).symm,fun j hj => by omega⟩
    · rintro ⟨s,base,finish,_⟩; exact finish.symm.trans base
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,append]
    constructor
    · rintro ⟨T,path,last⟩
      obtain ⟨s,base,finish,steps⟩ := (ih T).mp path
      let z := Function.update s (n+1) Q
      refine ⟨z,by simp [z,base],by simp [z],?_⟩
      intro j hj
      by_cases top : j=n
      · subst j; simpa [z,finish] using last
      · have a : j≠n+1 := by omega
        have e : j+1≠n+1 := by omega
        simpa [z,Function.update_of_ne a,Function.update_of_ne e] using steps j (by omega)
    · rintro ⟨s,base,finish,steps⟩
      exact ⟨s n,(ih _).mpr ⟨s,base,rfl,fun j hj => steps j (by omega)⟩,finish ▸ steps n (by omega)⟩

theorem trace_iff (P Q : State) : Nonempty (D.Trace P Q) ↔ Walk D.route P Q := by
  classical
  rw [route,stages]
  constructor
  · rintro ⟨t⟩
    exact ⟨t.before,t.initial,t.final,fun i hi => (append ..).mpr ⟨_,t.enter_step i hi,t.leave_step i hi⟩⟩
  · rintro ⟨s,base,finish,steps⟩
    have split (i : ℕ) : ∃ T : State, i<D.vertices → Walk (star (D.position i) (D.enter i)) (s i) T ∧
        Walk (star (D.position i) (D.leave i)) T (s (i+1)) := by
      by_cases hi : i<D.vertices
      · obtain ⟨T,a,b⟩ := (append ..).mp (steps i hi)
        exact ⟨T,fun _ => ⟨a,b⟩⟩
      · exact ⟨s i,fun h => (hi h).elim⟩
    choose mid parts using split
    exact ⟨⟨s,mid,base,finish,fun i hi => (parts i hi).1,fun i hi => (parts i hi).2⟩⟩

variable {D} (O : D.Ordered) {P Q : State} (t : D.Trace P Q)
include O t

theorem enter_gt (i : ℕ) (hi : i<D.vertices) (p : ℕ) (hp : p∈D.enter i) : D.position i<p :=
  (O.position_lt i hi).trans_le (((O.incoming i hi p).mp hp).1.1)

theorem leave_gt (i : ℕ) (hi : i<D.vertices) (p : ℕ) (hp : p∈D.leave i) : D.position i<p :=
  (O.position_lt i hi).trans_le (((O.outgoing i hi p).mp hp).1.1)

theorem enter_fixed (i : ℕ) (hi : i<D.vertices) (p : ℕ) (ne : p≠D.position i) (outside : p∉D.enter i) :
    t.middle i p=t.before i p := star_fixed (fun q hq => enter_gt O t i hi q hq) (t.enter_step i hi) p ne outside

theorem leave_fixed (i : ℕ) (hi : i<D.vertices) (p : ℕ) (ne : p≠D.position i) (outside : p∉D.leave i) :
    t.before (i+1) p=t.middle i p := star_fixed (fun q hq => leave_gt O t i hi q hq) (t.leave_step i hi) p ne outside

theorem stable (a b : ℕ) (ab : a≤b) (last : b≤D.vertices) (p : ℕ)
    (quiet : ∀ j, a≤j → j<b → p≠D.position j ∧ p∉D.enter j ∧ p∉D.leave j) :
    t.before b p=t.before a p := by
  induction b with
  | zero => have e : a=0 := by omega
            subst a; rfl
  | succ b ih =>
    by_cases atEnd : a=b+1
    · subst a; rfl
    have small : a≤b := by omega
    obtain ⟨ne,hin,hout⟩ := quiet b small (by omega)
    exact (leave_fixed O t b last p ne hout).trans ((enter_fixed O t b last p ne hin).trans
      (ih small (by omega) (fun j aj jb => quiet j aj (by omega))))

private theorem vertex_quiet (i j : ℕ) (hi : i<D.vertices) (hj : j<D.vertices) (ne : i≠j) :
    D.position i≠D.position j ∧ D.position i∉D.enter j ∧ D.position i∉D.leave j := by
  have small := O.position_lt i hi
  exact ⟨fun e => ne (O.position_inj i hi j hj e),
    fun h => (Nat.not_le_of_lt small) (((O.incoming j hj _).mp h).1.1),
    fun h => (Nat.not_le_of_lt small) (((O.outgoing j hj _).mp h).1.1)⟩

theorem vertex_initial (i : ℕ) (hi : i<D.vertices) : t.before i (D.position i)=P (D.position i) := by
  rw [stable O t 0 i (by omega) hi.le (D.position i) (fun j _ hj => vertex_quiet O t i j hi (by omega) (by omega)),t.initial]

theorem vertex_final (i : ℕ) (hi : i<D.vertices) : t.before (i+1) (D.position i)=Q (D.position i) := by
  exact (stable O t (i+1) D.vertices hi le_rfl (D.position i) (fun j ij hj => vertex_quiet O t i j hi hj (by omega))).symm.trans
    (DFunLike.congr_fun t.final _)

private theorem port_ne (p : ℕ) (hp : D.Port p) (j : ℕ) (hj : j<D.vertices) : p≠D.position j :=
  (O.position_lt j hj).trans_le hp.1 |>.ne'

private theorem port_quiet (p : ℕ) (hp : D.Port p) (j : ℕ) (hj : j<D.vertices) (src : D.tail p≠j) (dst : D.head p≠j) :
    p≠D.position j ∧ p∉D.enter j ∧ p∉D.leave j :=
  ⟨port_ne O t p hp j hj,fun h => dst ((O.incoming j hj _).mp h).2,fun h => src ((O.outgoing j hj _).mp h).2⟩

theorem port_initial (p : ℕ) (hp : D.Port p) : t.middle (D.tail p) p=P p := by
  have lt := O.forward p hp
  have size := O.head_lt p hp
  have small := lt.trans size
  rw [enter_fixed O t _ small _ (port_ne O t _ hp _ small) (fun h => lt.ne' ((O.incoming _ small p).mp h).2),
    stable O t 0 (D.tail p) (by omega) small.le p (fun j _ hj => port_quiet O t p hp j (by omega) (by omega) (by omega)),t.initial]

theorem port_transit (p : ℕ) (hp : D.Port p) : t.before (D.head p) p=t.before (D.tail p+1) p := by
  have lt := O.forward p hp
  have size := O.head_lt p hp
  exact stable O t _ _ lt size.le p (fun j lj hj => port_quiet O t _ hp j (by omega) (by omega) (by omega))

theorem port_final (p : ℕ) (hp : D.Port p) : t.middle (D.head p) p=Q p := by
  have lt := O.forward p hp
  have size := O.head_lt p hp
  have toEnd := stable O t (D.head p+1) D.vertices size le_rfl p
    (fun j hj jn => port_quiet O t _ hp j jn (by omega) (by omega))
  have tail := leave_fixed O t _ size p (port_ne O t _ hp _ size) (fun h => lt.ne ((O.outgoing _ size _).mp h).2)
  exact tail.symm.trans (toEnd.symm.trans (DFunLike.congr_fun t.final _))

end Network
end Lax528502Proofs.RoutingSweep
