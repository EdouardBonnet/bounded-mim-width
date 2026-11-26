import Lax528502Proofs.StageMarks

namespace Lax528502Proofs.MarkerIndices

open Lax528502 Lax528502.AuxiliaryTree Lax528502.TreeBags Lax228581.TwinWidth
open Lax528502Proofs.TreeMarkers Lax528502Proofs.StageMarks Lax528502Proofs.HierarchyTree
open Lax528502Proofs.HierarchyGeometry Lax528502Proofs.TreeTopology

variable {α V : Type}

def rank (xs : List (Option α)) (p : ℕ) := ((xs.take p).filterMap id).length

theorem rank_at {xs : List (Option α)} {p : ℕ} {x : α} (hit : xs[p]? = some (some x)) :
    (xs.filterMap id)[rank xs p]? = some x := by
  induction xs generalizing p with
  | nil => simp at hit
  | cons a xs ih =>
    cases p with
    | zero =>
      obtain rfl : a = some x := Option.some.inj hit
      rfl
    | succ p => cases a <;> simpa [rank,List.getElem?_cons_succ] using ih hit

theorem unrank {xs : List (Option α)} {j : ℕ} {x : α} (hit : (xs.filterMap id)[j]? = some x) :
    ∃ q, xs[q]? = some (some x) ∧ rank xs q = j := by
  induction xs generalizing j with
  | nil => simp at hit
  | cons a xs ih =>
    cases a with
    | none =>
      obtain ⟨q,h,e⟩ := ih hit
      exact ⟨q+1,h,by simpa [rank] using e⟩
    | some a =>
      cases j with
      | zero => exact ⟨0,by simpa using congrArg (Option.map some) hit,rfl⟩
      | succ j =>
        obtain ⟨q,h,e⟩ := ih hit
        exact ⟨q+1,h,by simpa [rank] using e⟩

theorem unique_pos {xs : List (Option α)} (nd : (xs.filterMap id).Nodup) {i j : ℕ} {x : α}
    (hi : xs[i]? = some (some x)) (hj : xs[j]? = some (some x)) : i = j := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons a xs ih =>
    have base (k : ℕ) (h : xs[k]? = some (some x)) (eq : a = some x) : False := by
      rw [eq] at nd
      have no : x ∉ xs.filterMap id := (List.nodup_cons.mp nd).1
      exact no (List.mem_filterMap.mpr ⟨some x,List.mem_of_getElem? h,rfl⟩)
    have tail : (xs.filterMap id).Nodup := by cases a <;> simp_all
    cases i <;> cases j
    · rfl
    · exact (base _ hj (Option.some.inj hi)).elim
    · exact (base _ hi (Option.some.inj hj)).elim
    · exact congrArg Nat.succ (ih tail hi hj)

variable [Fintype V] [DecidableEq V] {n : ℕ} (o : Fin n ≃ V) {G : SimpleGraph V} (S : PartitionSequence G 2)

theorem full_marks {r : AuxiliaryTree.Tree V} (h : tree S (vertices o) = some r) :
    rootMarks o S = marks r := by
  unfold tree at h
  split_ifs at h with empty
  simp only [rootMarks,markAt,h,Option.elim_some]

theorem full_nodup : ((rootMarks o S).filterMap id).Nodup := by
  unfold rootMarks markAt
  cases e : stageTree S (vertices o) S.stepCount Finset.univ with
  | none => simp
  | some r =>
    obtain ⟨v,_⟩ := support_nonempty r
    let _ : Nonempty V := ⟨v⟩
    obtain ⟨t,h,val,_⟩ := stage_correct S (all_vertices o) le_rfl (ends S)
    obtain rfl : t = r := Option.some.inj (h.symm.trans e)
    simpa only [Option.elim_some,real_marks] using subtrees_nodup val.1

theorem real_positions {r : AuxiliaryTree.Tree V} (h : tree S (vertices o) = some r)
    (i : Position (some r)) :
    ∃ q t, (rootMarks o S)[q]? = some (some t) ∧ rank (rootMarks o S) q = i ∧ (nodes (some r)).get i = some t := by
  have hi : i.val < (subtrees r).length := by simpa [nodes] using i.isLt
  let t := (subtrees r)[i.val]
  have get : ((rootMarks o S).filterMap id)[i.val]? = some t := by
    rw [full_marks o S h,real_marks]; exact List.getElem?_eq_getElem hi
  obtain ⟨q,hq,rank⟩ := unrank get
  exact ⟨q,t,hq,rank,List.getElem_map some⟩

end Lax528502Proofs.MarkerIndices
