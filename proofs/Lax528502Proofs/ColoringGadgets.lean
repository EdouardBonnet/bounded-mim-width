import Lax528502.ColoringGadgets
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Lax528502Proofs.ColoringGadgets

open Lax528502.ColoringGadgets

variable {k : ℕ}

private theorem inflationary (π : Equiv.Perm (Fin k)) (h : ∀ q, q ≤ π q) :
    π = Equiv.refl _ := by
  have eqsum := (Equiv.sum_comp π (fun q : Fin k => q.val)).symm
  have same := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (f := fun q : Fin k => q.val) (g := fun q => (π q).val) (fun q _ => h q)).mp eqsum
  exact Equiv.ext fun q => Fin.ext (same q (Finset.mem_univ q)).symm

private theorem changes (i : Consecutive k) (π : Equiv.Perm (Fin k))
    (h : (Operation.choice i).Proper π) :
    π = Equiv.refl _ ∨ π = Equiv.swap i.left i.right := by
  have step := i.next
  have ne : i.left ≠ i.right := by intro eq; rw [eq] at step; omega
  have below (q : Fin k) (hq : π q < q) : π q = i.left ∧ q = i.right := by
    have p := h q
    change ¬ (π q < q ∧ (π q,q) ≠ (i.left,i.right)) at p
    simpa using (show (π q,q) = (i.left,i.right) from by by_contra contra; exact p ⟨hq,contra⟩)
  by_cases hr : π i.right = i.left
  · right
    let τ := Equiv.swap i.left i.right
    have hleft : π i.left ≠ i.left := fun eq => ne (π.injective (eq.trans hr.symm))
    have strong : ∀ q, q ≤ (τ.trans π) q := by
      intro q
      change q ≤ π (Equiv.swap i.left i.right q)
      by_cases hl : q = i.left
      · subst q; simp [hr]
      by_cases hh : q = i.right
      · subst q
        rw [Equiv.swap_apply_right]
        have weak : i.left ≤ π i.left :=
          le_of_not_gt fun lt => ne (below _ lt).2
        have strict := lt_of_le_of_ne weak hleft.symm
        change i.left.val < (π i.left).val at strict
        change i.right.val ≤ (π i.left).val
        omega
      rw [Equiv.swap_apply_of_ne_of_ne hl hh]
      exact le_of_not_gt fun lt => hh (below _ lt).2
    have hi := inflationary (τ.trans π) strong
    apply Equiv.ext
    intro q
    have hh := DFunLike.congr_fun hi (τ q)
    simpa [τ] using hh
  · left
    apply inflationary
    intro q
    apply le_of_not_gt
    intro lt
    obtain ⟨hval, rfl⟩ := below q lt
    exact hr hval

private theorem choice_id (i : Consecutive k) : (Operation.choice i).Proper (Equiv.refl _) :=
  fun _ bad => (lt_irrefl _) bad.1

private theorem choice_swap (i : Consecutive k) :
    (Operation.choice i).Proper (Equiv.swap i.left i.right) := by
  intro q h
  obtain ⟨lt, diff⟩ := h
  have step := i.next
  by_cases hl : q = i.left
  · subst q
    rw [Equiv.swap_apply_left] at lt
    change i.right.val < i.left.val at lt
    omega
  by_cases hr : q = i.right
  · subst q; exact diff (by simp)
  rw [Equiv.swap_apply_of_ne_of_ne hl hr] at lt
  exact lt_irrefl _ lt

/--
---
conclusion: Lax528502.ColoringGadgets.proper_iff_allows
---
A permutation that never decreases a position is the identity, since its
values have the same sum as the original positions. The choice gadget
allows just one decrease, from the right position of its pair to the left.
Exchanging these two positions removes that decrease. The extra edge of
the swap gadget rules out the identity.
-/
theorem proper_iff_allows (op : Operation k) (π : Equiv.Perm (Fin k)) :
    op.Proper π ↔ op.Allows π := by
  cases op with
  | copy =>
    exact ⟨fun h => inflationary _ (fun q => le_of_not_gt (h q)),
      fun eq => eq ▸ fun _ => lt_irrefl _⟩
  | choice i =>
    exact ⟨changes i π, fun h => h.elim (fun eq => eq ▸ choice_id i) (fun eq => eq ▸ choice_swap i)⟩
  | swap i =>
    constructor
    · intro h
      rcases changes i π (fun q bad => h q (Or.inl bad)) with eq | eq
      · subst π; exact (h i.left (Or.inr rfl)).elim
      · exact eq
    · rintro rfl q (bad | eq)
      · exact choice_swap i q bad
      · have hl := congrArg Prod.snd eq
        change q = i.left at hl
        subst q
        have hr := congrArg Prod.fst eq
        simp only [Equiv.swap_apply_left] at hr
        have step := i.next
        change i.right = i.left at hr
        rw [hr] at step
        omega

end Lax528502Proofs.ColoringGadgets
