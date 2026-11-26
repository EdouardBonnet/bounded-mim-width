import Lax528502Proofs.CountingTerms

namespace Lax528502Proofs.CountingLogic

open Lax528502Proofs.CountingTerms

variable {k l : ℕ}

instance (n : ℕ) : OfNat (Term k) n := ⟨.lit n⟩
instance : Add (Term k) := ⟨.bin .add⟩
instance : Sub (Term k) := ⟨.bin .sub⟩
instance : Mul (Term k) := ⟨.bin .mul⟩
instance : Div (Term k) := ⟨.bin .div⟩

def rename : {k l : ℕ} → (Fin k → Fin l) → Term k → Term l
  | _, _, _, .lit n => .lit n
  | _, _, m, .var j => .var (m j)
  | _, _, _, .length => .length
  | _, _, _, .domain => .domain
  | _, _, m, .input a => .input (rename m a)
  | _, _, m, .bin op a b => .bin op (rename m a) (rename m b)
  | _, _, m, .sum a => .sum (rename (Fin.cases 0 (fun j => (m j).succ)) a)

def lift (a : Term k) : Term (k+1) := rename Fin.succ a
def here : Term (k+1) := .var 0

theorem eval_rename (xs : List ℕ) (N : ℕ) (a : Term k) (m : Fin k → Fin l) (η : Fin l → ℕ) :
    (rename m a).eval xs N η = a.eval xs N (η ∘ m) := by
  induction a generalizing l with
  | lit | var | length | domain => rfl
  | input a ih => simp only [rename,Term.eval,ih]
  | bin op a b ha hb => simp only [rename,Term.eval,ha,hb]
  | sum a ih =>
    simp only [rename,Term.eval,partialSum]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih]
    congr 1
    funext u
    exact Fin.cases rfl (fun _ => rfl) u

@[simp] theorem eval_lift (xs : List ℕ) (N i : ℕ) (a : Term k) (η : Fin k → ℕ) :
    (lift a).eval xs N (Fin.cases i η) = a.eval xs N η := by rw [lift,eval_rename]; rfl

@[simp] theorem eval_here (xs : List ℕ) (N i : ℕ) (η : Fin k → ℕ) :
    (here : Term (k+1)).eval xs N (Fin.cases i η) = i := rfl

@[simp] theorem eval_num (xs : List ℕ) (N n : ℕ) (η : Fin k → ℕ) :
    (no_index (OfNat.ofNat n) : Term k).eval xs N η = n := rfl
@[simp] theorem eval_add (xs : List ℕ) (N : ℕ) (a b : Term k) (η : Fin k → ℕ) :
    (a+b).eval xs N η = a.eval xs N η + b.eval xs N η := rfl
@[simp] theorem eval_sub (xs : List ℕ) (N : ℕ) (a b : Term k) (η : Fin k → ℕ) :
    (a-b).eval xs N η = a.eval xs N η - b.eval xs N η := rfl
@[simp] theorem eval_mul (xs : List ℕ) (N : ℕ) (a b : Term k) (η : Fin k → ℕ) :
    (a*b).eval xs N η = a.eval xs N η * b.eval xs N η := rfl
@[simp] theorem eval_div (xs : List ℕ) (N : ℕ) (a b : Term k) (η : Fin k → ℕ) :
    (a/b).eval xs N η = a.eval xs N η / b.eval xs N η := rfl

def minimum (a b : Term k) := a - (a-b)
def positive (a : Term k) : Term k := 1 - (1-a)
def leq (a b : Term k) : Term k := 1 - (a-b)
def equal (a b : Term k) : Term k := 1 - ((a-b)+(b-a))
def remainder (a b : Term k) := a - (a/b)*b
def choose (test yes no : Term k) := positive test * yes + (1-positive test) * no

@[simp] theorem eval_remainder (xs : List ℕ) (N : ℕ) (a b : Term k) (η : Fin k → ℕ) :
    (remainder a b).eval xs N η = a.eval xs N η % b.eval xs N η := by
  simp only [remainder,eval_sub,eval_mul,eval_div]
  have := Nat.mod_add_div (a.eval xs N η) (b.eval xs N η)
  rw [Nat.mul_comm] at this
  omega

@[simp] theorem eval_minimum (xs : List ℕ) (N : ℕ) (a b : Term k) (η : Fin k → ℕ) :
    (minimum a b).eval xs N η = min (a.eval xs N η) (b.eval xs N η) := by simp [minimum]; omega

@[simp] theorem eval_positive (xs : List ℕ) (N : ℕ) (a : Term k) (η : Fin k → ℕ) :
    (positive a).eval xs N η = if 0 < a.eval xs N η then 1 else 0 := by
  simp only [positive,eval_sub,eval_num]; split_ifs <;> omega

@[simp] theorem eval_choose (xs : List ℕ) (N : ℕ) (a b c : Term k) (η : Fin k → ℕ) :
    (choose a b c).eval xs N η = if 0 < a.eval xs N η then b.eval xs N η else c.eval xs N η := by
  simp only [choose,eval_add,eval_mul,eval_sub,eval_num,eval_positive]; split_ifs <;> simp

/-- Positivity represents truth. Sums and products give disjunction and
conjunction without a separate machine instruction. -/
def Holds (a : Term k) (xs : List ℕ) (N : ℕ) (η : Fin k → ℕ) := 0 < a.eval xs N η

@[simp] theorem holds_lift (xs : List ℕ) (N i : ℕ) (a : Term k) (η : Fin k → ℕ) :
    Holds (lift a) xs N (Fin.cases i η) ↔ Holds a xs N η := by simp [Holds]

@[simp] theorem holds_and (xs : List ℕ) (N : ℕ) (a b : Term k) (η : Fin k → ℕ) :
    Holds (a*b) xs N η ↔ Holds a xs N η ∧ Holds b xs N η := by simp [Holds]

@[simp] theorem holds_or (xs : List ℕ) (N : ℕ) (a b : Term k) (η : Fin k → ℕ) :
    Holds (a+b) xs N η ↔ Holds a xs N η ∨ Holds b xs N η := by simp [Holds]

@[simp] theorem holds_not (xs : List ℕ) (N : ℕ) (a : Term k) (η : Fin k → ℕ) :
    Holds (1-a) xs N η ↔ ¬ Holds a xs N η := by simp [Holds]

@[simp] theorem holds_lt (xs : List ℕ) (N : ℕ) (a b : Term k) (η : Fin k → ℕ) :
    Holds (b-a) xs N η ↔ a.eval xs N η < b.eval xs N η := by simp [Holds]

@[simp] theorem holds_le (xs : List ℕ) (N : ℕ) (a b : Term k) (η : Fin k → ℕ) :
    Holds (leq a b) xs N η ↔ a.eval xs N η ≤ b.eval xs N η := by simp [Holds,leq]; omega

@[simp] theorem holds_equal (xs : List ℕ) (N : ℕ) (a b : Term k) (η : Fin k → ℕ) :
    Holds (equal a b) xs N η ↔ a.eval xs N η = b.eval xs N η := by simp [Holds,equal]; omega

@[simp] theorem equal_pos (xs : List ℕ) (N : ℕ) (a b : Term k) (η : Fin k → ℕ) :
    0 < (equal a b).eval xs N η ↔ a.eval xs N η = b.eval xs N η := holds_equal ..

@[simp] theorem holds_sum (xs : List ℕ) (N : ℕ) (a : Term (k+1)) (η : Fin k → ℕ) :
    Holds a.sum xs N η ↔ ∃ i < N, Holds a xs N (Fin.cases i η) := by
  simp only [Holds, Term.eval, partialSum, Nat.pos_iff_ne_zero, ne_eq, Finset.sum_eq_zero_iff,
    Finset.mem_range, not_forall]
  grind

/-- Iterate over a smaller numbered range of the domain. -/
def someBelow (bound : Term k) (test : Term (k+1)) := ((lift bound - here) * test).sum

theorem holds_below (xs : List ℕ) (N : ℕ) (a : Term (k+1)) (n : Term k) (η : Fin k → ℕ)
    (hn : n.eval xs N η ≤ N) :
    Holds (someBelow n a) xs N η ↔ ∃ i < n.eval xs N η, Holds a xs N (Fin.cases i η) := by
  simp only [someBelow,holds_sum,holds_and,holds_lt,eval_here,eval_lift]
  exact ⟨fun ⟨i,_,hi,h⟩ => ⟨i,hi,h⟩,fun ⟨i,hi,h⟩ => ⟨i,hi.trans_le hn,hi,h⟩⟩

end Lax528502Proofs.CountingLogic
