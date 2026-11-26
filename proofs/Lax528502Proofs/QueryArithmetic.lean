import Lax528502Proofs.FiniteQueries

namespace Lax528502Proofs.QueryArithmetic

open FiniteQueries

variable (xs : List ℕ) (ρ : Val)

@[simp] theorem numeral_value (a : ℕ) : val xs ρ (no_index (OfNat.ofNat a) : Expr) = a := rfl
@[simp] theorem variable_value (s : String) : val xs ρ (.var s) = ρ s := rfl
@[simp] theorem length_value : val xs ρ .len = xs.length := rfl
@[simp] theorem read_value (a : Expr) : val xs ρ (.read a) = xs.getD (val xs ρ a) 0 := rfl
@[simp] theorem add_value (a b : Expr) : val xs ρ (a+b) = val xs ρ a+val xs ρ b := rfl
@[simp] theorem sub_value (a b : Expr) : val xs ρ (a-b) = val xs ρ a-val xs ρ b := rfl
@[simp] theorem mul_value (a b : Expr) : val xs ρ (a*b) = val xs ρ a*val xs ρ b := rfl
@[simp] theorem div_value (a b : Expr) : val xs ρ (a/b) = val xs ρ a/val xs ρ b := rfl
@[simp] theorem equal_value (a b : Expr) : holds xs ρ (.eq a b) ↔ val xs ρ a=val xs ρ b := Iff.rfl
@[simp] theorem lt_value (a b : Expr) : holds xs ρ (.lt a b) ↔ val xs ρ a<val xs ρ b := Iff.rfl
@[simp] theorem and_value (p q : Formula) : holds xs ρ (p.and q) ↔ holds xs ρ p ∧ holds xs ρ q := Iff.rfl
@[simp] theorem neg_value (p : Formula) : holds xs ρ p.neg ↔ ¬holds xs ρ p := Iff.rfl
@[simp] theorem exists_value (s : String) (a : Expr) (p : Formula) : holds xs ρ (.existsBelow s a p) ↔
    ∃ j<min (val xs ρ a) xs.length, holds xs (assign ρ s j) p := Iff.rfl

end Lax528502Proofs.QueryArithmetic
