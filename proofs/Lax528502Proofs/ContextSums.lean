import Lax528502Proofs.ContextMaps
import Mathlib.Algebra.BigOperators.Fin

namespace Lax528502Proofs.ContextSums

open ContextNumbers ContextMaps CountingTerms CountingLogic

variable {X : Type} {k : ℕ} {C : Context X k}

theorem iteNumber {f g : X → ℕ} {p : X → Prop} [DecidablePred p] (h : Test C p)
    (yes : Number C f) (no : Number C g) : Number C (fun x => if p x then f x else g x) :=
  chooseNumber h (yes.pull _) (no.pull _)

theorem bit {p : X → Prop} [DecidablePred p] (h : Test C p) : Number C (fun x => if p x then 1 else 0) :=
  iteNumber h (Number.const _ 1) (Number.const _ 0)

theorem sum {b : X → ℕ} (bound : Number C b) {f : Context.Index b → ℕ} (body : Number (C.push b) f) :
    Number C (fun x => ∑ j : Fin (b x), f ⟨x,j⟩) := by
  obtain ⟨c,hc⟩ := bound.small
  obtain ⟨d,hd⟩ := body.small
  obtain ⟨size,a,ha⟩ := bound.code
  obtain ⟨value,e,he⟩ := body.code
  refine ⟨⟨c+d,fun x => ?_⟩,⟨.sum (choose (lift size-here) value 0),c+a+e,fun x N fit => ?_⟩⟩
  · calc (∑ j : Fin (b x), f ⟨x,j⟩) ≤ ∑ _ : Fin (b x), C.base x^d := Finset.sum_le_sum fun j _ => hd ⟨x,j⟩
         _ = b x * C.base x^d := by simp
         _ ≤ C.base x^(c+d) := by rw [pow_add]; exact Nat.mul_le_mul_right _ (hc x)
  · have fits (p : ℕ) (h : p≤c+a+e) := (C.power x h).trans fit
    have sz := ha x N (fits _ (by omega))
    have smaller := (hc x).trans (fits _ (by omega))
    let z (i : ℕ) := if h : i<b x then f ⟨x,⟨i,h⟩⟩ else 0
    change (∑ j ∈ Finset.range N, (choose (lift size-here) value 0).eval (C.tape x) N (Fin.cases j (C.vars x)))=_
    calc _ = ∑ j ∈ Finset.range N, z j := by
            apply Finset.sum_congr rfl
            intro j _
            simp only [eval_choose,eval_sub,eval_here,eval_lift,eval_num,Nat.sub_pos_iff_lt]
            change (if j<C.eval size x N then _ else 0)=_
            rw [sz]; by_cases h : j<b x
            · simp only [if_pos h,z,dif_pos h]
              exact he ⟨x,⟨j,h⟩⟩ N (fits _ (by omega))
            · simp [h,z]
         _ = ∑ j ∈ Finset.range (b x), z j := (Finset.sum_subset (Finset.range_mono smaller)
               (fun j _ out => dif_neg (fun h => out (Finset.mem_range.mpr h)))).symm
         _ = ∑ j : Fin (b x), f ⟨x,j⟩ := (Finset.sum_fin_eq_sum_range (fun j : Fin (b x) => f ⟨x,j⟩)).symm

theorem existsIndex {b : X → ℕ} (bound : Number C b) {p : Context.Index b → Prop} (h : Test (C.push b) p) :
    Test C (fun x => ∃ i, p ⟨x,i⟩) := by
  classical
  apply ((Number.const C 0).lt (sum bound (bit h))).congr
  intro x
  simp only [Nat.pos_iff_ne_zero,ne_eq,Finset.sum_eq_zero_iff,Finset.mem_univ,true_implies,ite_eq_right_iff,
    one_ne_zero,imp_false,not_forall,not_not]

end Lax528502Proofs.ContextSums
