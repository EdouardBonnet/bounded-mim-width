import Lax528502Proofs.SweepSound

namespace Lax528502Proofs.RouteSelection

open RoutingSweep RoutingSweep.Network SweepSound CliqueSwitches FreePositions

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure Path (D : Network) (s t : Fin D.vertices) where
  hops : ℕ
  node : Fin (hops+1) → Fin D.vertices
  port : Fin hops → ℕ
  start : node 0=s
  finish : node (Fin.last hops)=t
  valid : ∀ j, D.Port (port j) ∧ D.tail (port j)=(node j.castSucc).val ∧ D.head (port j)=(node j.succ).val

namespace Path

theorem injective {D : Network} (O : D.Ordered) {s t} (p : Path D s t) : Function.Injective p.node := by
  apply StrictMono.injective
  apply Fin.strictMono_iff_lt_succ.mpr
  intro j
  obtain ⟨port,src,dst⟩ := p.valid j
  change (p.node j.castSucc).val < (p.node j.succ).val
  simpa only [src,dst] using O.forward _ port

theorem from_list {D : Network} {s t : Fin D.vertices} {xs : List (Fin D.vertices)}
    (first : xs.head?=some s) (last : xs.getLast?=some t) (chain : xs.IsChain (Arc D)) :
    ∃ path : Path D s t, ∀ i, path.node i∈xs := by
  cases xs with
  | nil => cases first
  | cons a xs =>
    let nodes := (a::xs).get
    have edge (i : Fin xs.length) : Arc D (nodes i.castSucc) (nodes i.succ) :=
      List.isChain_iff_getElem.mp chain i.val (by simp)
    choose port hp src dst using edge
    have endp : nodes (Fin.last xs.length)=t := by
      rw [List.getLast?_eq_some_getLast (by simp),List.getLast_eq_getElem] at last
      exact Option.some.inj last
    exact ⟨⟨xs.length,nodes,port,Option.some.inj first,endp,fun i => ⟨hp i,src i,dst i⟩⟩,fun i => List.get_mem (a::xs) i⟩

end Path

variable {D : Network} {m : ℕ} {s t : Fin m → Fin D.vertices}

abbrev Visit (paths : ∀ i, Path D (s i) (t i)) := Σ i, Fin ((paths i).hops+1)
def time (paths : ∀ i, Path D (s i) (t i)) (v : Visit paths) := ((paths v.1).node v.2).val

theorem paths_of_routes (O : D.Ordered) (h : Routes D s t) :
    ∃ paths : ∀ i, Path D (s i) (t i), Function.Injective (time paths) := by
  obtain ⟨p,ends,disj⟩ := h
  have build (i : Fin m) := Path.from_list (ends i).1 (ends i).2.1 (ends i).2.2
  choose paths member using build
  refine ⟨paths,?_⟩
  rintro ⟨i,k⟩ ⟨j,l⟩ eq
  have node : (paths i).node k=(paths j).node l := Fin.ext eq
  have ij : i=j := by
    by_contra ne
    exact Finset.disjoint_left.mp (disj i j ne) (List.mem_toFinset.mpr (member i k))
      (List.mem_toFinset.mpr (node ▸ member j l))
  subst j
  exact congrArg (Sigma.mk i) ((paths i).injective O node)

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure Picks (D : Network) where
  enter : ℕ → Option ℕ
  leave : ℕ → Option ℕ
  incoming : ∀ j<D.vertices, ∀ p, enter j=some p → p∈D.enter j
  outgoing : ∀ j<D.vertices, ∀ p, leave j=some p → p∈D.leave j

private noncomputable def pick (paths : ∀ i, Path D (s i) (t i)) (f : Visit paths → Option ℕ) (j : ℕ) : Option ℕ := by
  classical exact if yes : ∃ z, time paths z=j then f yes.choose else none

private theorem pick_at (paths : ∀ i, Path D (s i) (t i)) (uniq : Function.Injective (time paths))
    (f : Visit paths → Option ℕ) (z : Visit paths) : pick paths f (time paths z)=f z := by
  classical
  have hit : ∃ w, time paths w=time paths z := ⟨z,rfl⟩
  exact (dif_pos hit).trans (congrArg f (uniq hit.choose_spec))

private def previous (paths : ∀ i, Path D (s i) (t i)) (z : Visit paths) :=
  if h : 0<z.2.val then some ((paths z.1).port ⟨z.2.val-1,by have := z.2.isLt; omega⟩) else none

private def following (paths : ∀ i, Path D (s i) (t i)) (z : Visit paths) :=
  if h : z.2.val<(paths z.1).hops then some ((paths z.1).port ⟨z.2.val,h⟩) else none

noncomputable def picks (O : D.Ordered) (paths : ∀ i, Path D (s i) (t i)) : Picks D where
  enter := pick paths (previous paths)
  leave := pick paths (following paths)
  incoming := by
    classical
    intro j hj p e
    unfold pick at e; split_ifs at e with hit
    let z := hit.choose
    change previous paths z=some p at e
    unfold previous at e; split_ifs at e with gt
    let k : Fin (paths z.1).hops := ⟨z.2.val-1,by have := z.2.isLt; omega⟩
    obtain rfl : (paths z.1).port k=p := Option.some.inj e
    obtain ⟨hp,_,dst⟩ := (paths z.1).valid k
    have idx : k.succ=z.2 := Fin.ext (by dsimp [k]; omega)
    exact (O.incoming _ hj _).mpr ⟨hp,dst.trans ((congrArg (fun a => ((paths z.1).node a).val) idx).trans hit.choose_spec)⟩
  outgoing := by
    classical
    intro j hj p e
    unfold pick at e; split_ifs at e with hit
    let z := hit.choose
    change following paths z=some p at e
    unfold following at e; split_ifs at e with lt
    let k : Fin (paths z.1).hops := ⟨z.2.val,lt⟩
    obtain rfl : (paths z.1).port k=p := Option.some.inj e
    obtain ⟨hp,src,_⟩ := (paths z.1).valid k
    exact (O.outgoing _ hj _).mpr ⟨hp,src.trans hit.choose_spec⟩

theorem enter_zero (O : D.Ordered) (paths : ∀ i, Path D (s i) (t i)) (uniq : Function.Injective (time paths)) (i : Fin m) :
    (picks O paths).enter ((paths i).node 0).val=none := by
  exact (pick_at paths uniq (previous paths) ⟨i,0⟩).trans rfl

theorem leave_last (O : D.Ordered) (paths : ∀ i, Path D (s i) (t i)) (uniq : Function.Injective (time paths)) (i : Fin m) :
    (picks O paths).leave ((paths i).node (Fin.last _)).val=none := by
  exact (pick_at paths uniq (following paths) ⟨i,Fin.last _⟩).trans (by simp [following])

theorem enter_port (O : D.Ordered) (paths : ∀ i, Path D (s i) (t i)) (uniq : Function.Injective (time paths))
    (i : Fin m) (k : Fin (paths i).hops) : (picks O paths).enter ((paths i).node k.succ).val=some ((paths i).port k) := by
  exact (pick_at paths uniq (previous paths) ⟨i,k.succ⟩).trans (by simp [previous])

theorem leave_port (O : D.Ordered) (paths : ∀ i, Path D (s i) (t i)) (uniq : Function.Injective (time paths))
    (i : Fin m) (k : Fin (paths i).hops) : (picks O paths).leave ((paths i).node k.castSucc).val=some ((paths i).port k) := by
  exact (pick_at paths uniq (following paths) ⟨i,k.castSucc⟩).trans (by simp [following,k.isLt])

end Lax528502Proofs.RouteSelection
