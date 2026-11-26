import Lax528502Proofs.RouteSelection

namespace Lax528502Proofs.SweepComplete

open CliqueSwitches FreePositions RoutingSweep RoutingSweep.Network SweepSound RouteSelection

variable {D : Network} {m : ℕ} {s t : Fin m → Fin D.vertices}

def move (P : State) (center : ℕ) : Option ℕ → State
  | none => P
  | some q => twist P center q

private def before (D : Network) (a : Picks D) : ℕ → State
  | 0 => Equiv.refl _
  | j+1 => move (move (before D a j) (D.position j) (a.enter j)) (D.position j) (a.leave j)

private def middle (D : Network) (a : Picks D) (j : ℕ) := move (before D a j) (D.position j) (a.enter j)

private theorem move_star (P : State) (p : ℕ) (xs : List ℕ) (sel : Option ℕ)
    (gt : ∀ q∈xs,p<q) (valid : ∀ q,sel=some q → q∈xs) : Walk (star p xs) P (move P p sel) := by
  cases sel with
  | none => exact star_idle p xs gt P
  | some q => exact star_one p xs gt (valid q rfl) P

private def trace (O : D.Ordered) (a : Picks D) : D.Trace (Equiv.refl _) (before D a D.vertices) where
  before := before D a
  middle := middle D a
  initial := rfl
  final := rfl
  enter_step _ hi := move_star _ _ _ _ (fun _ hq => (O.position_lt _ hi).trans_le (((O.incoming _ hi _).mp hq).1.1)) (a.incoming _ hi)
  leave_step _ hi := move_star _ _ _ _ (fun _ hq => (O.position_lt _ hi).trans_le (((O.outgoing _ hi _).mp hq).1.1)) (a.outgoing _ hi)

theorem delivered_of_routes (O : D.Ordered) (routed : Routes D s t) : Delivered D s t := by
  obtain ⟨ps,unique⟩ := paths_of_routes O routed
  let a := picks O ps
  let T := trace O a
  refine ⟨_,(trace_iff ..).mp ⟨T⟩,?_⟩
  intro i
  let p := ps i
  let label := D.position (s i)
  have atNode (j : Fin (p.hops+1)) : T.middle (p.node j) (D.position (p.node j))=label := by
    induction j using Fin.induction with
    | zero =>
      have no : a.enter (p.node 0)=none := enter_zero O ps unique i
      change move (T.before (p.node 0)) _ (a.enter (p.node 0)) _=_
      rw [no]
      exact (vertex_initial O T _ (p.node 0).isLt).trans (congrArg (fun u : Fin D.vertices => D.position u) p.start)
    | succ j ih =>
      let u := p.node j.castSucc
      let v := p.node j.succ
      let port := p.port j
      obtain ⟨hp,src,dst⟩ := p.valid j
      have selectOut : a.leave u=some port := leave_port O ps unique i j
      have selectIn : a.enter v=some port := enter_port O ps unique i j
      have out : T.before (u.val+1) port=T.middle u (D.position u) := by
        change move (T.middle u) (D.position u) (a.leave u) port=_
        rw [selectOut]; simp [move,twist]
      have carried : T.before v port=T.before (u.val+1) port := by
        change D.tail port=u.val at src
        change D.head port=v.val at dst
        rw [← src,← dst]; exact port_transit O T port hp
      change move (T.before v) (D.position v) (a.enter v) (D.position v)=label
      rw [selectIn]
      change T.before v (Equiv.swap (D.position v) port (D.position v)) = label
      rw [Equiv.swap_apply_left,carried,out]; exact ih
  let last := p.node (Fin.last p.hops)
  have no : a.leave last=none := leave_last O ps unique i
  have final := vertex_final O T _ last.isLt
  have restore : T.before (last.val+1) (D.position last)=T.middle last (D.position last) := by
    change move (T.middle last) _ (a.leave last) _=_
    rw [no]; rfl
  rw [← p.finish]
  exact final.symm.trans (restore.trans (atNode _))

theorem delivered_iff (O : D.Ordered) (separate : Function.Injective s) (sources : ∀ i, D.enter (s i)=[]) :
    Delivered D s t ↔ Routes D s t := ⟨routes_of_delivered D O s t separate sources,delivered_of_routes O⟩

end Lax528502Proofs.SweepComplete
