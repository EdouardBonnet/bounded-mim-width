import Lax528502Proofs.RoutingSweep
import Lax528502Proofs.PathOwners

namespace Lax528502Proofs.SweepSound

open CliqueSwitches FreePositions RoutingSweep RoutingSweep.Network

/-- An arc occupies a distinct position between its tail and its head. -/
def Arc (D : Network) (u v : Fin D.vertices) :=
  ∃ p, D.Port p ∧ D.tail p=u.val ∧ D.head p=v.val

def Routes {m : ℕ} (D : Network) (s t : Fin m → Fin D.vertices) :=
  ∃ paths : Fin m → List (Fin D.vertices),
    (∀ i, (paths i).head?=some (s i) ∧ (paths i).getLast?=some (t i) ∧ (paths i).IsChain (Arc D)) ∧
    ∀ i j, i≠j → Disjoint (paths i).toFinset (paths j).toFinset

def Delivered {m : ℕ} (D : Network) (s t : Fin m → Fin D.vertices) :=
  ∃ Q : State, Walk D.route (Equiv.refl _) Q ∧ ∀ i, Q (D.position (t i))=D.position (s i)

private theorem star_contains {v : ℕ} {ps : List ℕ} {P Q : State} (gt : ∀ q∈ps,v<q) (walk : Walk (star v ps) P Q)
    (x : ℕ) (loc : x∈v::ps) : ∃ z∈v::ps, Q z=P x := by
  let z := Q.symm (P x)
  have color : Q z=P x := Q.apply_symm_apply _
  refine ⟨z,?_,color⟩
  by_contra outside
  have zv : z≠v := fun eq => outside (by simp [eq])
  have unused : z∉ps := fun h => outside (List.mem_cons_of_mem _ h)
  have atZ := star_fixed gt walk z zv unused
  exact outside (P.injective (atZ.symm.trans color) ▸ loc)

theorem routes_of_delivered {m : ℕ} (D : Network) (O : D.Ordered) (s t : Fin m → Fin D.vertices)
    (separate : Function.Injective s) (sources : ∀ i, D.enter (s i)=[]) (h : Delivered D s t) : Routes D s t := by
  classical
  obtain ⟨Q,walk,arrived⟩ := h
  obtain ⟨T⟩ := (trace_iff D _ _).2 walk
  let own (i : Fin m) (u : Fin D.vertices) := T.middle u (D.position u)=D.position (s i)
  have first (i : Fin m) : own i (s i) := by
    have e := T.enter_step (s i) (s i).isLt
    rw [sources] at e
    change T.middle (s i)=T.before (s i) at e
    exact (DFunLike.congr_fun e _).trans (vertex_initial O T _ (s i).isLt)
  have notAtPort (i : Fin m) (p : ℕ) (hp : D.Port p) : Q p≠D.position (s i) := by
    intro eq
    have wrong := Q.injective (eq.trans (arrived i).symm)
    have lt := O.position_lt _ (t i).isLt
    exact (Nat.not_lt_of_ge hp.1) (wrong ▸ lt)
  have advance (i : Fin m) (u : Fin D.vertices) (ours : own i u) : u=t i ∨ ∃ v, Arc D u v ∧ own i v := by
    by_cases done : u=t i
    · exact Or.inl done
    right
    have newLoc := star_contains (leave_gt O T _ u.isLt) (T.leave_step _ u.isLt) (D.position u) List.mem_cons_self
    obtain ⟨p,location,moved⟩ := newLoc
    have token : T.before (u.val+1) p=D.position (s i) := moved.trans ours
    rcases List.mem_cons.mp location with eq|port
    · obtain rfl : p=D.position u := eq
      have same := Q.injective (((vertex_final O T _ u.isLt).symm.trans token).trans (arrived i).symm)
      exact (done (Fin.ext (O.position_inj _ u.isLt _ (t i).isLt same))).elim
    obtain ⟨hp,src⟩ := (O.outgoing _ u.isLt _).mp port
    let v : Fin D.vertices := ⟨D.head p,O.head_lt p hp⟩
    have carry : T.before v p=D.position (s i) := (port_transit O T p hp).trans (by simpa [src] using token)
    have pin : p∈D.enter v := (O.incoming _ v.isLt p).mpr ⟨hp,rfl⟩
    obtain ⟨z,zIn,after⟩ := star_contains (enter_gt O T _ v.isLt) (T.enter_step _ v.isLt) p (List.mem_cons_of_mem _ pin)
    have tagged := after.trans carry
    rcases List.mem_cons.mp zIn with atVertex|other
    · exact ⟨v,⟨p,hp,src,rfl⟩,by change T.middle v (D.position v)=_; rwa [atVertex] at tagged⟩
    · obtain ⟨hzp,dst⟩ := (O.incoming _ v.isLt _).mp other
      have final := port_final O T z hzp
      rw [dst] at final
      exact (notAtPort i z hzp (final.symm.trans tagged)).elim
  have forward (u v : Fin D.vertices) : Arc D u v → u<v := by
    rintro ⟨p,port,tail,head⟩
    change u.val<v.val
    simpa only [tail,head] using O.forward p port
  have paths (i : Fin m) := PathOwners.finish_path (Arc D) forward (t i) (own i) (advance i) (s i) (first i)
  choose p start stop chain owned using paths
  refine ⟨p,fun i => ⟨start i,stop i,chain i⟩,?_⟩
  intro i j ne
  apply Finset.disjoint_left.mpr
  intro u hi hj
  have color : D.position (s i)=D.position (s j) :=
    (owned i u (List.mem_toFinset.mp hi)).symm.trans (owned j u (List.mem_toFinset.mp hj))
  exact ne (separate (Fin.ext (O.position_inj _ (s i).isLt _ (s j).isLt color)))

end Lax528502Proofs.SweepSound
