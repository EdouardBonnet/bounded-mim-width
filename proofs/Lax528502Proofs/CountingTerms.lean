import Lax808846Proofs.Spec

namespace Lax528502Proofs.CountingTerms

open Lax808846Proofs.Imp

set_option genSizeOfSpec false in
/-- Counting terms for the vertex and stage scans of the decomposition
algorithm. A sum ranges over the domain of the query and binds one index. -/
inductive Op where | add | sub | mul | div

set_option genInjectivity false in
set_option genSizeOfSpec false in
inductive Term : ℕ → Type where
  | lit {k} (n : ℕ) : Term k
  | var {k} (j : Fin k) : Term k
  | length {k} : Term k
  | domain {k} : Term k
  | input {k} (i : Term k) : Term k
  | bin {k} (op : Op) (a b : Term k) : Term k
  | sum {k} (a : Term (k+1)) : Term k

def Op.machine : Op → Bop
  | .add => .add | .sub => .sub | .mul => .mul | .div => .div

variable {k : ℕ}

def partialSum (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, f i

@[simp] theorem prefix_zero (f : ℕ → ℕ) : partialSum f 0 = 0 := by simp [partialSum]

@[simp] theorem prefix_succ (f : ℕ → ℕ) (n : ℕ) : partialSum f (n+1) = partialSum f n + f n := by
  exact Finset.sum_range_succ f n

theorem prefix_mono (f : ℕ → ℕ) : Monotone (partialSum f) :=
  monotone_nat_of_le_succ (fun n => by simp)

def Term.eval (xs : List ℕ) (N : ℕ) : {k : ℕ} → Term k → (Fin k → ℕ) → ℕ
  | _, .lit n, _ => n
  | _, .var j, ρ => ρ j
  | _, .length, _ => xs.length
  | _, .domain, _ => N
  | _, .input e, ρ => xs.getD (e.eval xs N ρ) 0
  | _, .bin op a b, ρ => op.machine.apply (a.eval xs N ρ) (b.eval xs N ρ)
  | _, .sum a, ρ => partialSum (fun j => a.eval xs N (Fin.cases j ρ)) N

/-- A common exponent for intermediate values when each input and index is
smaller than the chosen base. -/
def Term.exponent : {k : ℕ} → Term k → ℕ
  | _, .lit n => n+1
  | _, .var _ | _, .length | _, .domain => 1
  | _, .input e => e.exponent + 1
  | _, .bin _ a b => a.exponent + b.exponent + 1
  | _, .sum a => a.exponent + 1

theorem Term.exponent_pos (e : Term k) : 0 < e.exponent := by
  delta exponent
  rw [Term.brecOn.eq]
  cases e <;> exact Nat.zero_lt_succ _

noncomputable def Term.cost : {k : ℕ} → Term k → Polynomial ℕ
  | _, .lit _ | _, .var _ | _, .length | _, .domain => 2
  | _, .input e => e.cost + 8
  | _, .bin _ a b => a.cost + b.cost + 4
  | _, .sum a => (a.cost + 12) * Polynomial.X + 8

structure Bounded (base : ℕ) (xs : List ℕ) (N : ℕ) where
  two : 2 ≤ base
  length : xs.length < base
  domain : N < base
  entries : ∀ x ∈ xs, x < base

theorem Bounded.read {base N : ℕ} {xs : List ℕ} (h : Bounded base xs N) (i : ℕ) : xs.getD i 0 < base := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hi : i < xs.length
  · simpa [List.getElem?_eq_getElem hi] using h.entries _ (List.getElem_mem hi)
  · simp [List.getElem?_eq_none (Nat.le_of_not_gt hi),Nat.zero_lt_of_lt h.length]

theorem one_power {base p : ℕ} (hb : 2 ≤ base) (hp : 0 < p) : base ≤ base^p :=
  (pow_one base).symm.trans_le (Nat.pow_le_pow_right (by omega) hp)

private theorem bin_bound (op : Op) {a b A B base : ℕ} (ha : a < A) (hb : b < B)
    (hbase : 2 ≤ base) : op.machine.apply a b < A*B*base := by
  have aB : A ≤ A*B := Nat.le_mul_of_pos_right _ (by omega)
  have bA : B ≤ A*B := Nat.le_mul_of_pos_left _ (by omega)
  have twice := Nat.mul_le_mul_left (A*B) hbase
  cases op with
  | add => simp [Op.machine]; omega
  | sub => simp [Op.machine]; have := Nat.sub_le a b; omega
  | div => simp [Op.machine]; have := Nat.div_le_self a b; omega
  | mul => simp [Op.machine]; have := Nat.mul_le_mul ha.le hb.le; nlinarith

theorem Term.eval_lt (e : Term k) {base N : ℕ} {xs : List ℕ} (h : Bounded base xs N)
    (ρ : Fin k → ℕ) (hρ : ∀ j, ρ j < base) : e.eval xs N ρ < base^e.exponent := by
  induction e with
  | lit n =>
    apply (Nat.lt_two_pow_self (n := n)).trans_le
    exact (Nat.pow_le_pow_left h.two _).trans (Nat.pow_le_pow_right (by have := h.two; omega) (Nat.le_succ n))
  | var j => simpa [eval,exponent] using hρ j
  | length => simpa [eval,exponent] using h.length
  | domain => simpa [eval,exponent] using h.domain
  | input e _ =>
    exact (h.read _).trans_le (one_power h.two (Term.exponent_pos (.input e)))
  | bin op a b ha hb =>
    simpa [exponent,pow_succ,pow_add,eval] using bin_bound op (ha ρ hρ) (hb ρ hρ) h.two
  | sum a ih =>
    have before (j) (hj : j ∈ Finset.range N) : a.eval xs N (Fin.cases j ρ) ≤ base^a.exponent := by
      apply (ih _ ?_).le
      exact Fin.cases ((Finset.mem_range.mp hj).trans h.domain) hρ
    change (∑ j ∈ Finset.range N, a.eval xs N (Fin.cases j ρ)) < base^(a.exponent+1)
    calc
      _ ≤ ∑ _ ∈ Finset.range N, base^a.exponent := Finset.sum_le_sum before
      _ = N * base^a.exponent := by simp
      _ < base^(a.exponent+1) := by
        rw [pow_succ,Nat.mul_comm (base^a.exponent)]
        exact Nat.mul_lt_mul_of_pos_right h.domain (by have := h.two; positivity)

end Lax528502Proofs.CountingTerms
