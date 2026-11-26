import Lax528502Proofs.PlanInstance

namespace Lax528502Proofs.PlanRoutes

open Lax528502.DisjointPaths PlanInstance RoutingSweep SweepSound

variable (I : Instance)

@[simp] theorem src_eq (i j : T I) : src I i=src I j ↔ i=j :=
  ⟨fun e => Fin.ext (congrArg (fun u : V I => u.val) e),congrArg _⟩
@[simp] theorem end_eq (i j : T I) : sink I i=sink I j ↔ i=j :=
  ⟨fun e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e)),congrArg _⟩
@[simp] theorem old_eq (u v : Fin I.n) : orig I u=orig I v ↔ u=v :=
  ⟨fun e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e)),congrArg _⟩
@[simp] theorem src_old (i : T I) (u : Fin I.n) : src I i≠orig I u := by
  intro eq; have h := congrArg Fin.val eq; change i.val=I.terminals.length+u.val at h; have := i.isLt; omega
@[simp] theorem src_end (i j : T I) : src I i≠sink I j := by
  intro eq; have h := congrArg Fin.val eq; change i.val=I.terminals.length+I.n+j.val at h; have := i.isLt; omega
@[simp] theorem old_end (u : Fin I.n) (i : T I) : orig I u≠sink I i := by
  intro eq; have h := congrArg Fin.val eq; change I.terminals.length+u.val=I.terminals.length+I.n+i.val at h
  have := u.isLt; omega

theorem no_in (i : T I) : (net I).enter (src I i)=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro p inside
  obtain ⟨port,dst⟩ := ((ordered I).incoming _ (src I i).isLt _).mp inside
  obtain ⟨a,b,form,eq⟩ := edge_at I port
  rw [head_at,eq,back] at dst
  obtain rfl : b=src I i := Fin.ext dst
  rcases form with ⟨j,_,h⟩|⟨_,v,_,_,h⟩|⟨j,_,h⟩
  · exact src_old I i _ h
  · exact src_old I i _ h
  · exact src_end I i j h

theorem wrap (h : I.Routable) : Routes (net I) (src I) (sink I) := by
  obtain ⟨p,ends,apart⟩ := h
  let q (i : T I) := (src I i :: (p i).map (orig I)) ++ [sink I i]
  refine ⟨q,?_,?_⟩
  · intro i
    obtain ⟨start,stop,chain⟩ := ends i
    change (p i).head?=some (source I i) at start
    change (p i).getLast?=some (target I i) at stop
    have old_chain : ((p i).map (orig I)).IsChain (Arc (net I)) :=
      List.isChain_map_of_isChain _ (fun a b e => (arc_iff I ..).mpr (Or.inr (Or.inl ⟨a,b,e,rfl,rfl⟩))) chain
    have first : (src I i :: (p i).map (orig I)).IsChain (Arc (net I)) := by
      refine List.isChain_cons.mpr ⟨?_,old_chain⟩
      intro v hv
      obtain rfl : orig I (source I i)=v := by simpa [start] using hv
      exact (arc_iff I ..).mpr (Or.inl ⟨i,rfl,rfl⟩)
    have non : (p i).map (orig I)≠[] := by
      simpa using (show p i≠[] by intro eq; rw [eq] at start; cases start)
    refine ⟨rfl,List.getLast?_append_of_ne_nil _ (by simp),List.isChain_append.mpr ⟨first,by simp,?_⟩⟩
    intro u hu v hv
    obtain rfl : v=sink I i := by simpa [eq_comm] using hv
    obtain rfl : orig I (target I i)=u := by simpa [List.getLast?_cons_of_ne_nil non,stop] using hu
    exact (arc_iff I ..).mpr (Or.inr (Or.inr ⟨i,rfl,rfl⟩))
  · intro i j ne
    apply Finset.disjoint_left.mpr
    intro v vi vj
    have mem (k : T I) : v∈(q k).toFinset ↔ v=src I k ∨ (∃ a∈p k,orig I a=v) ∨ v=sink I k := by
      simp only [q,List.mem_toFinset,List.mem_append,List.mem_cons,List.mem_map,List.not_mem_nil,or_false,or_assoc]
    rcases (mem i).mp vi with rfl|⟨a,ha,rfl⟩|rfl <;>
      rcases (mem j).mp vj with h|⟨b,hb,e⟩|h
    · exact ne ((src_eq I ..).mp h)
    · exact src_old I _ _ e.symm
    · exact src_end I _ _ h
    · exact src_old I _ _ h.symm
    · exact Finset.disjoint_left.mp (apart i j ne) (List.mem_toFinset.mpr ha)
        (List.mem_toFinset.mpr (((old_eq I ..).mp e) ▸ hb))
    · exact old_end I _ _ h
    · exact src_end I _ _ h.symm
    · exact old_end I _ _ e
    · exact ne ((end_eq I ..).mp h)

theorem unwrap (h : Routes (net I) (src I) (sink I)) : I.Routable := by
  obtain ⟨p,ends,apart⟩ := h
  let own (i : T I) (u : Fin I.n) := orig I u∈p i
  have unique {i j : T I} {v : V I} (hi : v∈p i) (hj : v∈p j) : i=j := by
    by_contra ne
    exact Finset.disjoint_left.mp (apart i j ne) (List.mem_toFinset.mpr hi) (List.mem_toFinset.mpr hj)
  have next (i : T I) (u : V I) (hu : u∈p i) (ne : u≠sink I i) :
      ∃ v∈p i, EdgeForm I u v := by
    obtain ⟨v,hv,arc⟩ := (PathOwners.next_edge (p i) (ends i).2.1 hu (ends i).2.2).resolve_left ne
    exact ⟨v,hv,(arc_iff I ..).mp arc⟩
  have start (i : T I) : own i (source I i) := by
    obtain ⟨v,hv,form⟩ := next i (src I i) (List.mem_of_mem_head? (ends i).1) (src_end I i i)
    rcases form with ⟨j,e,rfl⟩|⟨a,_,_,e,_⟩|⟨j,e,_⟩
    · exact (src_eq I ..).mp e ▸ hv
    · exact (src_old I i a e).elim
    · exact (src_old I i _ e).elim
  have advance (i : T I) (u : Fin I.n) (hu : own i u) : u=target I i ∨ ∃ v, I.arc u v ∧ own i v := by
    obtain ⟨v,hv,form⟩ := next i (orig I u) hu (old_end I u i)
    rcases form with ⟨j,e,_⟩|⟨a,b,arc,e,rfl⟩|⟨j,e,rfl⟩
    · exact (src_old I j u e.symm).elim
    · exact Or.inr ⟨b,((old_eq I ..).mp e).symm ▸ arc,hv⟩
    · have ij := unique hv (List.mem_of_mem_getLast? (ends j).2.1)
      exact Or.inl (ij ▸ (old_eq I ..).mp e)
  have paths (i : T I) := PathOwners.finish_path I.arc I.forward (target I i) (own i) (advance i) _ (start i)
  choose q first last chain members using paths
  refine ⟨q,fun i => ⟨first i,last i,chain i⟩,?_⟩
  intro i j ne
  apply Finset.disjoint_left.mpr
  intro u hi hj
  exact ne (unique (members i u (List.mem_toFinset.mp hi)) (members j u (List.mem_toFinset.mp hj)))

theorem delivered_iff : Delivered (net I) (src I) (sink I) ↔ I.Routable :=
  (SweepComplete.delivered_iff (ordered I) (fun _ _ e => (src_eq I ..).mp e) (no_in I)).trans ⟨unwrap I,wrap I⟩

end Lax528502Proofs.PlanRoutes
