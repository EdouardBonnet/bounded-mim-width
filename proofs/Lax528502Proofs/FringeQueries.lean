import Lax528502Proofs.RedQueries
import Lax528502Proofs.Receivers

namespace Lax528502Proofs.FringeQueries

open Lax228581.TwinWidth Lax528502.Fringes
open Lax528502Proofs.GraphQueries Lax528502Proofs.MatrixRead Lax528502Proofs.RedQueries
open Lax528502Proofs.PartitionStages Lax528502Proofs.RedMerges Lax528502Proofs.FringeTrace
open Lax528502Proofs.Receivers

variable {α β V : Type}

/-- An unmarked lift has two degree-2 endpoints. A marked lift has a
degree-1 endpoint containing the indicated vertex. -/
def endpoint (j : α) (x y : β) : Option β → Query α β
  | none => other j x y ⋏ other j y x
  | some v => ((other j x y).neg ⋏ .same j v x) ⋎ ((other j y x).neg ⋏ .same j v y)

def markedPair (i j : α) (a b x y : β) (v : Option β) : Query α β :=
  red j x y ⋏ .same i x a ⋏ .same i y b ⋏ endpoint j x y v

def liftTest (i j : α) (a b : β) (v : Option β) : Query α β :=
  exVertex fun l x => exVertex fun m y =>
    markedPair i j (m (l a)) (m (l b)) (m x) y (v.map (m ∘ l))

def sent (i : α) (a b v : β) : Query α β :=
  selected i a b ⋏ exStage fun l j =>
    .earlier j (l i) ⋏ liftTest (l i) j a b (some v) ⋏
      (exStage fun m k => .earlier (m j) k ⋏ .earlier k (m (l i)) ⋏ (liftTest (m (l i)) k a b none).neg).neg

def receiver (i : α) (v q : β) : Query α β :=
  sent i v q v ⋎ (.same i q v ⋏ (exVertex fun l r => sent i (l v) r (l v)).neg)

variable [Fintype V] [DecidableEq V] {n : ℕ} (o : Fin n ≃ V) (G : SimpleGraph V) (S : PartitionSequence G 2)

def EndCondition (P : Finset (Finset V)) (e : Finset V × Finset V) : Option V → Prop
  | none => redDegree G P e.1 = 2 ∧ redDegree G P e.2 = 2
  | some v => (redDegree G P e.1 = 1 ∧ v ∈ e.1) ∨ (redDegree G P e.2 = 1 ∧ v ∈ e.2)

def HasLift (P : Finset (Finset V)) (A B : Finset V) (v : Option V) :=
  ∃ e ∈ lifts G P A B, EndCondition G P e v

variable (t : α → Stage S) (u : β → V)

theorem endpoint_spec (j : α) (x y : β) (v : Option β)
    (r : Red G (S.partition (t j)) (block G S (t j) (u x)) (block G S (t j) (u y))) :
    meaning o G S (endpoint j x y v) t u ↔
      EndCondition G (S.partition (t j)) (block G S (t j) (u x),block G S (t j) (u y)) (v.map u) := by
  have hi := Nat.le_of_lt_succ (t j).isLt
  have dx := degree_one_or_two r (S.redDegree_le _ hi r.1)
  have dy := degree_one_or_two (red_symm r) (S.redDegree_le _ hi r.2.1)
  cases v with
  | none => simp only [endpoint,meaning,other_spec o G S t u _ _ _ r,other_spec o G S t u _ _ _ (red_symm r),
      Option.map_none,EndCondition]
  | some v =>
    simp only [endpoint,meaning_either,meaning,other_spec o G S t u _ _ _ r,other_spec o G S t u _ _ _ (red_symm r),
      same_as_member,Option.map_some,EndCondition]
    rcases dx with dx | dx <;> rcases dy with dy | dy <;> simp [dx,dy]

theorem subset_iff_same (i j : Stage S) (ji : j ≤ i) (x a : V) :
    block G S j x ⊆ block G S i a ↔ block G S i x = block G S i a := by
  have hj := Nat.le_of_lt_succ j.isLt
  have hi := Nat.le_of_lt_succ i.isLt
  rw [same_as_member G S i]
  exact ⟨fun h => h (block_spec G S hj x).2,fun h =>
    refines_to S ji hi (block_spec G S hj x).1 (block_spec G S hi a).1 (block_spec G S hj x).2 h⟩

theorem pair_spec (i j : α) (ji : t j ≤ t i) (a b x y : β) (v : Option β) :
    meaning o G S (markedPair i j a b x y v) t u ↔
      (block G S (t j) (u x),block G S (t j) (u y)) ∈
        lifts G (S.partition (t j)) (block G S (t i) (u a)) (block G S (t i) (u b)) ∧
      EndCondition G (S.partition (t j)) (block G S (t j) (u x),block G S (t j) (u y)) (v.map u) := by
  simp only [markedPair,meaning,red_spec,mem_lifts,subset_iff_same G S _ _ ji]
  exact ⟨fun ⟨r,a,b,h⟩ => ⟨⟨r,a,b⟩,(endpoint_spec o G S t u j x y v r).mp h⟩,
    fun ⟨⟨r,a,b⟩,h⟩ => ⟨r,a,b,(endpoint_spec o G S t u j x y v r).mpr h⟩⟩

theorem lift_spec (i j : α) (ji : t j ≤ t i) (a b : β) (v : Option β) :
    meaning o G S (liftTest i j a b v) t u ↔
      HasLift G (S.partition (t j)) (block G S (t i) (u a)) (block G S (t i) (u b)) (v.map u) := by
  cases v <;> simp only [liftTest,exVertex,meaning,pair_spec o G S t _ _ _ ji,extend,Option.map_none,Option.map_some,
    Function.comp_apply,HasLift] <;> constructor
  all_goals first
    | rintro ⟨x,y,h⟩; exact ⟨_,h⟩
    | rintro ⟨⟨A,B⟩,h,c⟩
      have r := (mem_lifts.mp h).1
      obtain ⟨x,hx⟩ := named G S r.1
      obtain ⟨y,hy⟩ := named G S r.2.1
      exact ⟨x,y,by simpa only [hx,hy] using And.intro h c⟩

omit [Fintype V] in
theorem good_lift {P : Finset (Finset V)} {A B : Finset V} (good : Continues G P A B) :
    HasLift G P A B none ∧ ∀ v, ¬ HasLift G P A B (some v) := by
  obtain ⟨e,one,hx,hy⟩ := good
  simp [HasLift,one,EndCondition,hx,hy]

omit [Fintype V] in
theorem stopped_lift {P : Finset (Finset V)} {A B : Finset V} (stop : Stopped G P A B) :
    ¬ HasLift G P A B none := by
  rcases stop with empty | ⟨e,one,⟨hx,hy⟩ | ⟨hx,hy⟩⟩ <;> simp_all [HasLift,EndCondition]

/-- A vertex in the fringe witnesses the unique stopping stage. At every
strictly intermediate stage both endpoints of the lift have degree 2. -/
theorem fringe_iff {i : Stage S} {A B : Finset V} (sel : Selected G (S.partition i) A B) (v : V) :
    v ∈ fringe G S i A B ↔ ∃ j : Stage S, j < i ∧ HasLift G (S.partition j) A B (some v) ∧
      ∀ k : Stage S, j < k → k < i → HasLift G (S.partition k) A B none := by
  classical
  obtain ⟨j,hj,stop,good⟩ := trace_stage S (Nat.le_of_lt_succ i.isLt) sel
  let s : Stage S := ⟨j,hj.trans i.isLt⟩
  have atStop : v ∈ fringe G S i A B ↔ HasLift G (S.partition s) A B (some v) := by
    rw [fringe_at S hj stop good]
    simp only [Finset.mem_biUnion,Finset.mem_union,HasLift,EndCondition]
    apply exists_congr
    intro e
    apply and_congr_right
    intro _
    by_cases hx : redDegree G (S.partition s) e.1 = 1 <;>
      by_cases hy : redDegree G (S.partition s) e.2 = 1 <;> simp_all [s]
  constructor
  · intro hv
    exact ⟨s,hj,atStop.mp hv,fun k sk ki => (good_lift G (good k sk ki.le)).1⟩
  · rintro ⟨k,ki,marked,later⟩
    rcases lt_trichotomy k s with lt | rfl | gt
    · exact (stopped_lift G stop (later s lt hj)).elim
    · exact atStop.mpr marked
    · exact ((good_lift G (good k gt ki.le)).2 v marked).elim

theorem sent_spec (i : α) (a b v : β) :
    meaning o G S (sent i a b v) t u ↔
      Sends S (t i) (u v) (block G S (t i) (u a)) (block G S (t i) (u b)) := by
  classical
  simp only [sent,exStage,meaning,selected_spec,extend,Sends]
  apply and_congr_right
  intro sel
  rw [fringe_iff G S sel]
  apply exists_congr
  intro j
  apply and_congr_right
  intro ji
  rw [lift_spec o G S _ _ _ _ ji.le]
  apply and_congr_right
  intro _
  push Not
  apply forall_congr'
  intro k
  apply imp_congr_right
  intro jk
  apply imp_congr_right
  intro ki
  exact lift_spec o G S _ _ _ _ ki.le _ _ _

theorem receiver_spec (i : α) (v q : β) :
    meaning o G S (receiver i v q) t u ↔ Receives G S (t i) (u v) (block G S (t i) (u q)) := by
  have hi := Nat.le_of_lt_succ (t i).isLt
  rw [receives_iff hi (block_spec G S hi (u v)).1 (block_spec G S hi (u v)).2]
  simp only [receiver,meaning_either,exVertex,meaning,sent_spec,extend]
  apply or_congr_right
  apply and_congr_right
  intro _
  apply not_congr
  exact ⟨fun ⟨x,h⟩ => ⟨_,h⟩,fun ⟨Q,h⟩ => by
    obtain ⟨x,hx⟩ := named G S h.1.1.2.1
    exact ⟨x,by simpa only [hx] using h⟩⟩

end Lax528502Proofs.FringeQueries
