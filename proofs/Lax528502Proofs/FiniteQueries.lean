import Lax528502Proofs.CountingOutput
import Lax528502Proofs.CountingLogic

namespace Lax528502Proofs.FiniteQueries

open CountingTerms CountingLogic CountingOutput

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- Arithmetic expressions on the native word tape with named variables. -/
inductive Expr where
  | num (n : ℕ)
  | var (name : String)
  | len
  | read (a : Expr)
  | op (f : Op) (a b : Expr)
  | sum (name : String) (body : Expr)

instance (n : ℕ) : OfNat Expr n := ⟨.num n⟩
instance : Add Expr := ⟨.op .add⟩
instance : Sub Expr := ⟨.op .sub⟩
instance : Mul Expr := ⟨.op .mul⟩
instance : Div Expr := ⟨.op .div⟩

set_option genInjectivity false in
set_option genSizeOfSpec false in
inductive Formula where
  | eq (a b : Expr)
  | lt (a b : Expr)
  | neg (p : Formula)
  | and (p q : Formula)
  | existsBelow (name : String) (bound : Expr) (p : Formula)
  | letValue (name : String) (value : Expr) (p : Formula)

def disj (p q : Formula) := (p.neg.and q.neg).neg
def imp (p q : Formula) := (p.and q.neg).neg
def iffQ (p q : Formula) := (imp p q).and (imp q p)
def all (s : String) (b : Expr) (p : Formula) := (Formula.existsBelow s b p.neg).neg

abbrev Val := String → ℕ
abbrev Code (k : ℕ) := String → Term k

def assign {α : Type} (f : String → α) (s : String) (v : α) (x : String) := if x=s then v else f x

def val (xs : List ℕ) (ρ : Val) : Expr → ℕ
  | .num n => n
  | .var s => ρ s
  | .len => xs.length
  | .read a => xs.getD (val xs ρ a) 0
  | .op f a b => f.machine.apply (val xs ρ a) (val xs ρ b)
  | .sum s a => partialSum (fun j => val xs (assign ρ s j) a) xs.length

def holds (xs : List ℕ) (ρ : Val) : Formula → Prop
  | .eq a b => val xs ρ a = val xs ρ b
  | .lt a b => val xs ρ a < val xs ρ b
  | .neg p => ¬ holds xs ρ p
  | .and p q => holds xs ρ p ∧ holds xs ρ q
  | .existsBelow s bound p => ∃ a < min (val xs ρ bound) xs.length, holds xs (assign ρ s a) p
  | .letValue s a p => holds xs (assign ρ s (val xs ρ a)) p

theorem true_disj (xs : List ℕ) (ρ : Val) (p q : Formula) :
    holds xs ρ (disj p q) ↔ holds xs ρ p ∨ holds xs ρ q := by classical unfold disj; simp only [holds]; tauto
theorem true_imp (xs : List ℕ) (ρ : Val) (p q : Formula) :
    holds xs ρ (imp p q) ↔ (holds xs ρ p → holds xs ρ q) := by classical simp [imp,holds]
theorem true_iff (xs : List ℕ) (ρ : Val) (p q : Formula) :
    holds xs ρ (iffQ p q) ↔ (holds xs ρ p ↔ holds xs ρ q) := by rw [iffQ,holds,true_imp,true_imp]; tauto
theorem true_all (xs : List ℕ) (ρ : Val) (s : String) (b : Expr) (p : Formula) :
    holds xs ρ (all s b p) ↔ ∀ a < min (val xs ρ b) xs.length, holds xs (assign ρ s a) p := by classical simp [all,holds]

variable {k : ℕ}

def expr : {k : ℕ} → Code k → Expr → Term k
  | _,_,.num n => .lit n
  | _,ρ,.var s => ρ s
  | _,_,.len => .length
  | _,ρ,.read a => .input (expr ρ a)
  | _,ρ,.op f a b => .bin f (expr ρ a) (expr ρ b)
  | _,ρ,.sum s a => .sum (expr (assign (lift ∘ ρ) s here) a)

def compile : Formula → {k : ℕ} → Code k → Term k
  | .eq a b,_,ρ => equal (expr ρ a) (expr ρ b)
  | .lt a b,_,ρ => expr ρ b-expr ρ a
  | .neg p,_,ρ => 1-compile p ρ
  | .and p q,_,ρ => compile p ρ * compile q ρ
  | .existsBelow s b p,_,ρ => someBelow (minimum (expr ρ b) .length) (compile p (assign (lift ∘ ρ) s here))
  | .letValue s a p,_,ρ => compile p (assign ρ s (expr ρ a))

theorem expr_val (xs : List ℕ) (σ : Code k) (η : Fin k → ℕ) (ρ : Val)
    (e : ∀ s, (σ s).eval xs xs.length η = ρ s) (a : Expr) : (expr σ a).eval xs xs.length η = val xs ρ a := by
  induction a generalizing k ρ with
  | num n => delta val; rw [Expr.brecOn.eq (motive := fun _ => Val → ℕ) (.num n) (val._f xs)]; rfl
  | var | len => simp_all [expr,Term.eval,val]
  | read a ih => simp [expr,Term.eval,val,ih σ η ρ e]
  | op f a b ha hb => simp [expr,Term.eval,val,ha σ η ρ e,hb σ η ρ e]
  | sum s a ih =>
    simp only [expr,Term.eval,val,partialSum]
    apply Finset.sum_congr rfl
    intro j _
    apply ih
    intro x; by_cases hv : x=s <;> simp [assign,hv,e]

theorem compile_spec (p : Formula) (xs : List ℕ) (σ : Code k) (η : Fin k → ℕ) (ρ : Val)
    (e : ∀ s, (σ s).eval xs xs.length η = ρ s) : Holds (compile p σ) xs xs.length η ↔ holds xs ρ p := by
  induction p generalizing k ρ with
  | eq a b =>
    delta holds
    rw [Formula.brecOn.eq (motive := fun _ => Val → Prop) (.eq a b) (holds._f xs)]
    change Holds (equal (expr σ a) (expr σ b)) xs xs.length η ↔ val xs ρ a = val xs ρ b
    rw [holds_equal,expr_val _ _ _ _ e,expr_val _ _ _ _ e]
  | lt a b => simp [compile,holds,expr_val _ _ _ _ e]
  | neg p ih => exact (holds_not ..).trans (not_congr (ih σ η ρ e))
  | and p q ih jh => exact (holds_and ..).trans (and_congr (ih σ η ρ e) (jh σ η ρ e))
  | existsBelow s b p ih =>
    rw [compile,holds_below _ _ _ _ _ ((eval_minimum ..).trans_le (Nat.min_le_right ..)),eval_minimum,expr_val _ _ _ _ e]
    change (∃ j < min (val xs ρ b) xs.length, _) ↔ ∃ j < min (val xs ρ b) xs.length, _
    apply exists_congr
    intro j; apply and_congr_right; intro _
    apply ih
    intro x; by_cases hv : x=s <;> simp [assign,hv,e]
  | letValue s a p ih =>
    apply ih
    intro x; by_cases hv : x=s <;> simp [assign,hv,expr_val _ _ _ _ e,e]

def bit (p : Formula) (xs : List ℕ) : ℕ := (positive (compile p (fun _ => (0 : Term 1)))).eval xs xs.length (fun _ => 0)

theorem bit_poly (p : Formula) : Lax759944.RamPolytime.RamPolytime (fun xs => [bit p xs]) := by
  have h := polytime (1 : Term 0) (positive (compile p (fun _ => (0 : Term 1)))) 1
    (fun xs => by simp [count])
  simpa [entries,count,bit,atIndex] using h

theorem bit_value (p : Formula) (xs : List ℕ) [Decidable (holds xs (fun _ => 0) p)] :
    bit p xs = if holds xs (fun _ => 0) p then 1 else 0 := by
  have h := compile_spec p xs (fun _ => (0 : Term 1)) (fun _ => 0) (fun _ => 0) (fun _ => rfl)
  change (0 < _) ↔ _ at h
  simp only [bit,eval_positive,h]

end Lax528502Proofs.FiniteQueries
