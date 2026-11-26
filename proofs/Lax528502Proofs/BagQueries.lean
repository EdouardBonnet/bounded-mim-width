import Lax528502Proofs.MarkerEdges
import Lax528502Proofs.HierarchyProgram

namespace Lax528502Proofs.BagQueries

open Lax528502 Lax528502.AuxiliaryTree Lax528502.TreeBags Lax228581.TwinWidth
open Lax528502Proofs.CountingTerms Lax528502Proofs.CountingLogic Lax528502Proofs.GraphQueries
open Lax528502Proofs.VertexScans Lax528502Proofs.ShiftProgram Lax528502Proofs.HierarchyGeometry
open Lax528502Proofs.HierarchyProgram Lax528502Proofs.StageWords Lax528502Proofs.WordPositions
open Lax528502Proofs.StageMarks Lax528502Proofs.MarkerIndices Lax528502Proofs.MarkerEdges Lax528502Proofs.TreeMarkers

variable {V : Type} {k : ℕ}

def slots : Term k := 2*vertexCount-1
def realNode (p : Term k) := 1-equal (symbol p) 1
def nodeRank (p : Term k) := scan p (positive (realNode here))
def inSupport (p x : Term k) := someBelow stagesCount (equal (position here (lift x)) (lift p))
def isChild (p q : Term k) := someBelow (stagesCount-1) (someBelow vertexCount
  ((arity (lift here) here - 1) * (equal (position (lift here+1) here) (lift (lift p)) *
    equal (position (lift here) here) (lift (lift q)))))

variable [Fintype V] [DecidableEq V] {n : ℕ} (o : Fin n ≃ V) {G : SimpleGraph V} (S : PartitionSequence G 2)
variable (ρ : Fin k → ℕ)

theorem slots_value : GraphQueries.read o G S slots ρ = 2*n-1 := by
  simp only [GraphQueries.read,slots,eval_sub,eval_mul,eval_num,read_vertices]

theorem slots_fit : 2*n-1 ≤ (words o G S).length := by
  rw [words,MatrixRead.input_length]
  have h : 2*n ≤ 2+n*n := by cases n <;> nlinarith
  omega

theorem support_spec (p x : Term k) (v : V) (code : GraphQueries.read o G S x ρ = o.symm v) :
    Holds (inSupport p x) (words o G S) (words o G S).length ρ ↔ Below o S (GraphQueries.read o G S p ρ) v := by
  rw [inSupport,holds_below _ _ _ _ _ (by simpa only [read_stages] using (MatrixRead.dimensions o G S).2),read_stages]
  apply exists_congr
  intro j
  have pos := position_spec o S (Fin.cases j ρ) here (lift x) j v rfl (by simpa [GraphQueries.read] using code)
  simp only [GraphQueries.read] at pos ⊢
  simp only [holds_equal,pos,eval_lift,Nat.lt_succ_iff]

theorem child_spec (p q : Term k) :
    Holds (isChild p q) (words o G S) (words o G S).length ρ ↔
      ChildAt o S (GraphQueries.read o G S p ρ) (GraphQueries.read o G S q ρ) := by
  have lim : (stagesCount-1 : Term k).eval (words o G S) (words o G S).length ρ = S.stepCount := by
    simp only [eval_sub,eval_num,read_stages,Nat.add_sub_cancel]
  rw [isChild,holds_below _ _ _ _ _ (lim ▸ (Nat.le_succ _).trans (MatrixRead.dimensions o G S).2),lim]
  apply exists_congr
  intro i
  apply and_congr_right
  intro hi
  rw [holds_below _ _ _ _ _ (by simpa only [read_vertices] using (MatrixRead.dimensions o G S).1),read_vertices]
  have each (a : Fin n) :
      Holds ((arity (lift here) here-1) * (equal (position (lift here+1) here) (lift (lift p)) *
          equal (position (lift here) here) (lift (lift q))))
        (words o G S) (words o G S).length (Fin.cases a.val (Fin.cases i ρ)) ↔
        2 ≤ (family S i (o a)).card ∧ origin o S (i+1) (o a) = GraphQueries.read o G S p ρ ∧
          origin o S i (o a) = GraphQueries.read o G S q ρ := by
    let η : Fin (k+2) → ℕ := Fin.cases a.val (Fin.cases i ρ)
    have a' : GraphQueries.read o G S here η = (o.symm (o a)).val := by simp [η,GraphQueries.read]
    have i' : GraphQueries.read o G S (lift here) η = i := by simp [η,GraphQueries.read]
    have c := (counts o S η (lift here) here hi (o a) i' a').1
    have pp := position_spec o S η (lift here+1) here (i+1) (o a) (by simp [η,GraphQueries.read]) a'
    have pq := position_spec o S η (lift here) here i (o a) i' a'
    simp only [GraphQueries.read,η] at c pp pq ⊢
    simp only [holds_and,holds_lt,eval_num,c,holds_equal,pp,pq,eval_lift]
    rfl
  exact ⟨fun ⟨x,hx,h⟩ => ⟨_,(each ⟨x,hx⟩).mp h⟩,fun ⟨v,h⟩ =>
    ⟨_,(o.symm v).isLt,(each (o.symm v)).mpr (by simpa using h)⟩⟩

theorem real_spec (hn : 0 < n) (p : Term k) (bound : GraphQueries.read o G S p ρ < (rootMarks o S).length) :
    Holds (realNode p) (words o G S) (words o G S).length ρ ↔
      ((rootMarks o S)[GraphQueries.read o G S p ρ]?).join.isSome := by
  let q := GraphQueries.read o G S p ρ
  let m := (rootMarks o S)[q]
  have hit : (root o S)[q]? = some (label o m) := by
    rw [← root_labels o S,List.getElem?_map,List.getElem?_eq_getElem bound]; rfl
  have lab := symbol_correct o S ρ hn p hit
  simp only [GraphQueries.read] at lab
  rw [realNode,holds_not,holds_equal,eval_num,lab,List.getElem?_eq_getElem bound]
  change (label o m ≠ 1) ↔ m.isSome
  cases m with
  | none => simp [label]
  | some t => simp [real_label o t]

private theorem rank_sum {α : Type} (ls : List (Option α)) (p : ℕ) (bound : p ≤ ls.length) :
    rank ls p = ∑ i ∈ Finset.range p, if ls[i]?.join.isSome then 1 else 0 := by
  induction p with
  | zero => simp [rank]
  | succ p ih =>
    rw [Finset.sum_range_succ,← ih (by omega)]
    simp only [rank,List.take_succ_eq_append_getElem bound,List.filterMap_append,List.length_append,
      List.getElem?_eq_getElem bound,Option.join_some]
    cases ls[p] <;> simp

theorem rank_spec (hn : 0 < n) (p : Term k) (bound : GraphQueries.read o G S p ρ ≤ (rootMarks o S).length) :
    GraphQueries.read o G S (nodeRank p) ρ = rank (rootMarks o S) (GraphQueries.read o G S p ρ) := by
  have len : (rootMarks o S).length = 2*n-1 := by
    rw [← root_length o S hn,← root_labels o S,List.length_map]
  have small := bound.trans (len ▸ slots_fit o S)
  rw [rank_sum _ _ bound,← Fin.sum_univ_eq_sum_range]
  apply scan_value (words o G S) (words o G S).length ρ p _ rfl small
  intro i
  have ok := real_spec (k := k+1) o S (Fin.cases i.val ρ) hn (here : Term (k+1))
    (by simpa only [GraphQueries.read,eval_here] using i.isLt.trans_le bound)
  simp only [Holds,GraphQueries.read,eval_here] at ok
  simp only [eval_positive,ok]

end Lax528502Proofs.BagQueries
