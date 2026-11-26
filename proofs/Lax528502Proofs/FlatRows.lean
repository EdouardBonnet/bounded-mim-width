import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

namespace Lax528502Proofs.FlatRows

variable {A : Type}
def start (rows : List (List A)) (j : ℕ) := (rows.take j).flatten.length

@[simp] theorem start_zero (rows : List (List A)) : start rows 0=0 := rfl
@[simp] theorem start_cons (r : List A) (rows : List (List A)) (j : ℕ) : start (r::rows) (j+1)=r.length+start rows j := by
  simp [start]
theorem start_step (rows : List (List A)) (j : Fin rows.length) :
    start rows (j.val+1)=start rows j.val+(rows.get j).length := by
  rw [start,List.take_succ_eq_append_getElem j.isLt,List.flatten_append,List.flatten_singleton,List.length_append]; rfl
theorem start_mono (rows : List (List A)) : Monotone (start rows) := by
  apply monotone_nat_of_le_succ
  intro j; by_cases bound : j<rows.length
  · exact (start_step rows ⟨j,bound⟩) ▸ Nat.le_add_right _ _
  · simp only [start,List.take_of_length_le (by omega : rows.length≤ j),List.take_of_length_le (by omega : rows.length≤ j+1),le_refl]

theorem start_sum (rows : List (List A)) (j : ℕ) :
    (∑ i : Fin rows.length, if i.val<j then (rows.get i).length else 0)=start rows j := by
  induction rows generalizing j with
  | nil => simp [start]
  | cons r rows ih =>
    cases j with
    | zero => simp
    | succ j =>
      change (∑ i : Fin (rows.length+1), if i.val<j+1 then ((r::rows).get i).length else 0)=_
      rw [Fin.sum_univ_succ,start_cons]
      simp only [Fin.val_zero,Nat.zero_lt_succ,if_true,List.get_cons_zero,Fin.val_succ,Nat.succ_lt_succ_iff,List.get_cons_succ']
      rw [ih]

theorem locate (rows : List (List A)) (i : ℕ) (hi : i<rows.flatten.length) :
    ∃ j : Fin rows.length, ∃ q : Fin (rows.get j).length,
      i=start rows j.val+q.val ∧ rows.flatten[i]=(rows.get j).get q := by
  induction rows generalizing i with
  | nil => simp at hi
  | cons r rows ih =>
    by_cases small : i<r.length
    · exact ⟨0,⟨i,small⟩,by simp,List.getElem_append_left small⟩
    · have size := hi; simp only [List.flatten_cons,List.length_append] at size
      obtain ⟨j,q,eq,val⟩ := ih (i-r.length) (by omega)
      refine ⟨j.succ,q,?_,?_⟩
      · simp only [Fin.val_succ,start_cons]; omega
      · exact (List.getElem_append_right (Nat.le_of_not_gt small)).trans val

def entry (field : A → ℕ) (rows : List (List A)) (i : ℕ) (j : Fin rows.length) :=
  if inside : start rows j.val ≤ i ∧ i-start rows j.val<(rows.get j).length then
    field ((rows.get j).get ⟨i-start rows j.val,inside.2⟩) else 0

theorem value (field : A → ℕ) (rows : List (List A)) (i : Fin rows.flatten.length) :
    (∑ j : Fin rows.length, entry field rows i.val j)=field (rows.flatten.get i) := by
  obtain ⟨j,q,eq,val⟩ := locate rows i.val i.isLt
  have hq := q.isLt
  rw [Finset.sum_eq_single j]
  · have idx : i.val-start rows j.val=q.val := by omega
    simp only [entry,dif_pos (show start rows j.val ≤ i.val ∧ i.val-start rows j.val<(rows.get j).length by omega)]
    rw [List.get_eq_getElem (l := rows.flatten),val]; congr 2; exact Fin.ext idx
  · intro z _ ne
    apply dif_neg
    intro hit
    have order := start_mono rows
    rcases lt_or_gt_of_ne ne with lt|gt
    · have bound := order (show z.val+1≤ j.val from lt)
      rw [start_step rows z] at bound; omega
    · have bound := order (show j.val+1≤ z.val from gt)
      rw [start_step rows j] at bound; omega
  · simp

end Lax528502Proofs.FlatRows
