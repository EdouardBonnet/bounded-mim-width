import Lax528502Proofs.CliqueSwitches
import Mathlib.Data.Fintype.EquivFin

namespace Lax528502Proofs.CliquePalette

open Lax528502.CliqueConstruction Lax528502.ColoringGadgets CliqueSwitches

variable {k : ℕ}
abbrev Palette (k : ℕ) := Equiv.Perm (Fin k)

/-- Each exchange uses adjacent active positions. The last position is the dummy. -/
def Legal (k : ℕ) : Step → Prop
  | .copy => True
  | .swap p q | .choice p q => q=p+1 ∧ q<k-1

def embed (P : Palette k) : State := P.extendDomain Fin.equivSubtype

@[simp] theorem embed_fin (P : Palette k) (x : Fin k) : embed P x.val = (P x).val :=
  P.extendDomain_apply_subtype Fin.equivSubtype x.isLt

theorem embed_above (P : Palette k) (x : ℕ) (hx : k≤x) : embed P x=x :=
  P.extendDomain_apply_not_subtype Fin.equivSubtype (Nat.not_lt.mpr hx)

theorem embed_inj : Function.Injective (@embed k) := by
  intro P Q e
  apply Equiv.ext; intro i
  apply Fin.ext
  simpa only [embed_fin] using DFunLike.congr_fun e i.val

@[simp] theorem embed_id : embed (Equiv.refl (Fin k)) = Equiv.refl ℕ := Equiv.Perm.extendDomain_refl ..

private theorem embed_swap (i j : Fin k) : embed (Equiv.swap i j)=Equiv.swap i.val j.val := by
  apply Equiv.ext; intro x
  by_cases hl : x<k
  · let a : Fin k := ⟨x,hl⟩
    exact (embed_fin (Equiv.swap i j) a).trans (Fin.val_injective.swap_apply i j a).symm
  · have xi : x≠i.val := by have := i.isLt; omega
    have xj : x≠j.val := by have := j.isLt; omega
    rw [embed_above _ _ (by omega),Equiv.swap_apply_of_ne_of_ne xi xj]

theorem embed_twist (i j : Fin k) (P : Palette k) :
    embed ((Equiv.swap i j).trans P)=twist (embed P) i.val j.val := by
  rw [embed,← Equiv.Perm.extendDomain_trans]
  change (embed (Equiv.swap i j)).trans (embed P)=_
  rw [embed_swap]; rfl

def Cross (op : Step) (P Q : Palette k) := ∀ a b : Fin k, op.Edge a.val b.val → P a≠Q b

private def liftOp (op : Step) (h : Legal k op) : Operation k :=
  match op with
  | .copy => .copy
  | .choice p q => .choice ⟨⟨p,by have := h.1; have := h.2; omega⟩,⟨q,by have := h.2; omega⟩,h.1⟩
  | .swap p q => .swap ⟨⟨p,by have := h.1; have := h.2; omega⟩,⟨q,by have := h.2; omega⟩,h.1⟩

private theorem lift_edges (op : Step) (h : Legal k op) (p q : Fin k) :
    (liftOp op h).Edge p q ↔ op.Edge p.val q.val := by
  cases op <;> simp [liftOp,Operation.Edge,EdgePattern.Edge,Prod.ext_iff,Fin.ext_iff]

private theorem trans_eq (P Q D : Palette k) : Q.trans P.symm=D ↔ Q=D.trans P := by
  constructor
  · intro e; apply Equiv.ext; intro x
    simpa using congrArg P (DFunLike.congr_fun e x)
  · rintro rfl; apply Equiv.ext; intro x; simp

theorem cross_iff (op : Step) (legal : Legal k op) (P Q : Palette k) :
    Cross op P Q ↔ Next op (embed P) (embed Q) := by
  let R := Q.trans P.symm
  have crossing : Cross op P Q ↔ (liftOp op legal).Proper R := by
    constructor
    · intro h q bad
      exact h (R q) q ((lift_edges ..).mp bad) (P.apply_symm_apply _)
    · intro h a b edge equal
      have loc : R b=a := P.injective (by simpa [R] using equal.symm)
      exact h b (loc ▸ (lift_edges ..).mpr edge)
  rw [crossing,Lax528502.ColoringGadgets.proper_iff_allows]
  cases op with
  | copy =>
    change Q.trans P.symm=Equiv.refl _ ↔ embed Q=embed P
    rw [trans_eq,Equiv.refl_trans,embed_inj.eq_iff]
  | swap p q =>
    let i : Fin k := ⟨p,by have := legal.1; have := legal.2; omega⟩
    let j : Fin k := ⟨q,by have := legal.2; omega⟩
    change Q.trans P.symm=Equiv.swap i j ↔ embed Q=twist (embed P) i.val j.val
    rw [trans_eq,← embed_twist,embed_inj.eq_iff]
  | choice p q =>
    let i : Fin k := ⟨p,by have := legal.1; have := legal.2; omega⟩
    let j : Fin k := ⟨q,by have := legal.2; omega⟩
    change Q.trans P.symm=Equiv.refl _ ∨ Q.trans P.symm=Equiv.swap i j ↔ embed Q=embed P ∨ embed Q=twist (embed P) i.val j.val
    rw [trans_eq,trans_eq,Equiv.refl_trans,← embed_twist,embed_inj.eq_iff,embed_inj.eq_iff]

theorem next_embed (op : Step) (legal : Legal k op) (P : Palette k) {T : State} (step : Next op (embed P) T) :
    ∃ Q : Palette k, T=embed Q ∧ Cross op P Q := by
  suffices h : ∃ Q : Palette k,T=embed Q by
    obtain ⟨Q,rfl⟩ := h; exact ⟨Q,rfl,(cross_iff _ legal _ _).mpr step⟩
  cases op with
  | copy => exact ⟨P,step⟩
  | swap p q =>
    let i : Fin k := ⟨p,by have := legal.1; have := legal.2; omega⟩
    let j : Fin k := ⟨q,by have := legal.2; omega⟩
    exact ⟨(Equiv.swap i j).trans P,step.trans (embed_twist i j P).symm⟩
  | choice p q =>
    rcases step with stay|swap
    · exact ⟨P,stay⟩
    · let i : Fin k := ⟨p,by have := legal.1; have := legal.2; omega⟩
      let j : Fin k := ⟨q,by have := legal.2; omega⟩
      exact ⟨(Equiv.swap i j).trans P,swap.trans (embed_twist i j P).symm⟩

theorem dummy_fixed (op : Step) (legal : Legal k op) (P Q : Palette k) (cross : Cross op P Q) (last : Fin k)
    (hl : last.val=k-1) : Q last=P last := by
  have h := (cross_iff _ legal _ _).mp cross
  apply Fin.ext
  rw [← embed_fin,← embed_fin,hl]
  cases op with
  | copy => exact DFunLike.congr_fun h _
  | swap p q =>
    have lt := legal.2
    have eq := legal.1
    change embed Q=twist (embed P) p q at h
    rw [h,twist,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  | choice p q =>
    have lt := legal.2
    have eq := legal.1
    rcases h with h|h
    · exact DFunLike.congr_fun h _
    · rw [h,twist,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]

theorem relabel (xs : List Step) (P Q R : State) (walk : Walk xs P Q) : Walk xs (P.trans R) (Q.trans R) := by
  induction xs generalizing P with
  | nil => exact congrArg (Equiv.trans · R) walk
  | cons op xs ih =>
    obtain ⟨T,h,rest⟩ := walk
    refine ⟨T.trans R,?_,ih T rest⟩
    cases op with
    | copy | swap => exact congrArg (Equiv.trans · R) h
    | choice a b => rcases h with h|h <;> simp only [Next] <;> first | exact Or.inl (congrArg (Equiv.trans · R) h) | exact Or.inr (congrArg (Equiv.trans · R) h)

end Lax528502Proofs.CliquePalette
