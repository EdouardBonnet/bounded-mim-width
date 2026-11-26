import Lax528502Proofs.GraphQueries
import Lax528502Proofs.FringeLocal

namespace Lax528502Proofs.RedQueries

open Lax228581.TwinWidth Lax528502.Fringes
open Lax528502Proofs.GraphQueries Lax528502Proofs.MatrixRead Lax528502Proofs.PartitionStages
open Lax528502Proofs.RedMerges Lax528502Proofs.FringeLocal

variable {α β V : Type}

infixr:36 " ⋏ " => Query.both
infixr:32 " ⋎ " => either

/-- Search the two original parts for a pair of the specified adjacency. -/
def cross (edge : Bool) (i : α) (a b : β) : Query α β :=
  exVertex fun l u => exVertex fun m w =>
    .same i (m u) (m (l a)) ⋏ .same i w (m (l b)) ⋏
      (if edge then .adj (m u) w else (Query.adj (m u) w).neg)

def red (i : α) (a b : β) : Query α β :=
  (Query.same i a b).neg ⋏ cross false i a b ⋏ cross true i a b

def selected (i : α) (b c : β) : Query α β :=
  red i b c ⋏ exVertex fun l a => exVertex fun m d =>
    red i (m a) (m (l b)) ⋏ red i (m (l c)) d ⋏
    (Query.same i (m a) (m (l c))).neg ⋏ (Query.same i (m (l b)) d).neg ⋏
    (Query.same i (m a) d).neg ⋏ (red i (m a) d).neg

/-- On a red edge, having another neighbor distinguishes degree 2 from degree 1. -/
def other (i : α) (a b : β) : Query α β :=
  exVertex fun l u => red i (l a) u ⋏ (Query.same i u (l b)).neg

variable [Fintype V] [DecidableEq V] {n : ℕ} (o : Fin n ≃ V) (G : SimpleGraph V) (S : PartitionSequence G 2)

theorem named {i : Stage S} {A : Finset V} (h : A ∈ S.partition i) :
    ∃ u : V, block G S i u = A := by
  obtain ⟨u,hu⟩ := (stages S (Nat.le_of_lt_succ i.isLt)).nonempty _ h
  exact ⟨u,block_eq G S (Nat.le_of_lt_succ i.isLt) h hu⟩

theorem same_as_member (i : Stage S) (u a : V) :
    block G S i u = block G S i a ↔ u ∈ block G S i a := by
  have hi := Nat.le_of_lt_succ i.isLt
  have orig := block_spec G S hi u
  exact ⟨fun e => e ▸ orig.2,block_eq G S hi (block_spec G S hi a).1⟩

variable (t : α → Stage S) (v : β → V)

theorem cross_spec (edge : Bool) (i : α) (a b : β) :
    meaning o G S (cross edge i a b) t v ↔
      ∃ u ∈ block G S (t i) (v a), ∃ w ∈ block G S (t i) (v b),
        if edge then G.Adj u w else ¬ G.Adj u w := by
  cases edge <;> simp only [cross,exVertex,meaning,extend,Bool.false_eq_true,if_false,if_true,
    same_as_member] <;> grind

theorem red_spec (i : α) (a b : β) :
    meaning o G S (red i a b) t v ↔ Red G (S.partition (t i)) (block G S (t i) (v a)) (block G S (t i) (v b)) := by
  have hi := Nat.le_of_lt_succ (t i).isLt
  simp only [red,meaning,cross_spec,Bool.false_eq_true,if_false,if_true,Red,
    (block_spec G S hi (v a)).1,(block_spec G S hi (v b)).1,true_and,Homogeneous,
    not_or,not_forall,exists_prop,not_not,ne_eq]

theorem selected_spec (i : α) (b c : β) :
    meaning o G S (selected i b c) t v ↔
      Selected G (S.partition (t i)) (block G S (t i) (v b)) (block G S (t i) (v c)) := by
  simp only [selected,exVertex,meaning,red_spec,extend,Selected]
  constructor
  · rintro ⟨bc,x,y,r⟩
    exact ⟨bc,_,_,r⟩
  · rintro ⟨bc,A,D,ab,cd,ne⟩
    obtain ⟨x,hx⟩ := named G S ab.1
    obtain ⟨y,hy⟩ := named G S cd.2.1
    exact ⟨bc,x,y,by simpa only [hx,hy] using And.intro ab (And.intro cd ne)⟩

theorem other_spec (i : α) (a b : β)
    (r : Red G (S.partition (t i)) (block G S (t i) (v a)) (block G S (t i) (v b))) :
    meaning o G S (other i a b) t v ↔ redDegree G (S.partition (t i)) (block G S (t i) (v a)) = 2 := by
  simp only [other,exVertex,meaning,red_spec,extend]
  constructor
  · rintro ⟨x,ax,xb⟩
    exact degree_two (S.redDegree_le _ (Nat.le_of_lt_succ (t i).isLt) r.1) ax r xb
  · intro deg
    obtain ⟨C,ac,cb⟩ := other_neighbor r deg
    obtain ⟨x,hx⟩ := named G S ac.2.1
    exact ⟨x,by simpa only [hx] using ac,by simpa only [hx] using cb⟩

end Lax528502Proofs.RedQueries
