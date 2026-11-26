import Lax528502Proofs.BagTape
import Lax528502Proofs.CountingOutput

namespace Lax528502Proofs.GeometricBounds

open Polynomial Lax528502.ContractionInput Lax228581.TwinWidth
open Lax528502Proofs.BagTape Lax528502Proofs.MatrixRead Lax528502Proofs.CountingTerms

/-- A fixed natural polynomial is bounded at every input by one power of
the input plus 2, including inputs 0 and 1. -/
theorem power_bound (P : Polynomial ℕ) : ∃ e : ℕ, ∀ z, P.eval z ≤ (z+2)^e := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    obtain ⟨p,hp⟩ := hp
    obtain ⟨q,hq⟩ := hq
    refine ⟨max p q+1,fun z => ?_⟩
    let M := (z+2)^max p q
    have a : P.eval z ≤ M := (hp z).trans (Nat.pow_le_pow_right (by omega) (le_max_left ..))
    have b : Q.eval z ≤ M := (hq z).trans (Nat.pow_le_pow_right (by omega) (le_max_right ..))
    rw [Polynomial.eval_add,pow_succ]
    exact (Nat.add_le_add a b).trans (by change M+M ≤ M*(z+2); nlinarith)
  | monomial n a =>
    refine ⟨a+n,fun z => ?_⟩
    rw [Polynomial.eval_monomial,pow_add]
    exact Nat.mul_le_mul (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _))
      (Nat.pow_le_pow_left (by omega) _)

theorem xp_bound (P : Polynomial ℕ) : ∃ c : ℕ, 0 < c ∧
    ∀ n t, 2 ≤ t → P.eval (domain n t) ≤ (n+2)^(c*t) := by
  obtain ⟨e,he⟩ := power_bound P
  refine ⟨10*(e+1),by positivity,fun n t ht => ?_⟩
  let D := domain n t
  have dpos : 1 ≤ D := Nat.one_le_pow _ _ (by omega)
  have b : D+2 ≤ (n+2)^(rounds t+2) := by
    rw [pow_add]; change D+2 ≤ D*((n+2)^2)
    have four : 4 ≤ (n+2)^2 := Nat.pow_le_pow_left (show 2≤n+2 by omega) 2
    nlinarith [Nat.mul_le_mul_left D four]
  have ex : rounds t+2 ≤ 10*t := by simp only [rounds,tupleLength]; omega
  calc
    _ ≤ (D+2)^e := he _
    _ ≤ ((n+2)^(rounds t+2))^e := Nat.pow_le_pow_left b e
    _ = (n+2)^((rounds t+2)*e) := (pow_mul ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) ((Nat.mul_le_mul_right e ex).trans (by nlinarith))

noncomputable def basePoly : Polynomial ℕ := 100*(X+2)^4
def base (D : ℕ) := 100*(D+2)^4

@[simp] theorem eval_base (D : ℕ) : basePoly.eval D = base D := by simp [basePoly,base]

theorem room (D : ℕ) : 2*D+4 < base D := by
  have sq : (D+2)^2 ≥ D+2 := by nlinarith
  have fourth : (D+2)^4 ≥ (D+2)^2 := by rw [show (4:ℕ)=2+2 by decide,pow_add]; nlinarith
  dsimp [base]; omega

private theorem matrix_bit {m n : ℕ} {R : Fin m → Fin n → Prop} {a : ℕ} (h : a ∈ matrix m n R) : a ≤ 1 := by
  classical
  obtain ⟨row,rows,cell⟩ := List.mem_flatten.mp h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp rows
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp cell
  split_ifs <;> decide

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (o : Fin n ≃ V) {G : SimpleGraph V}
variable (S : PartitionSequence G 2) (t : ℕ)

theorem input_values (v : ℕ) (hv : v ∈ t::encode o G S) : v ≤ domain n t := by
  have dim := dimensions o G S
  have len := input_fits o S t
  change (encode o G S).length ≤ _ at len
  have small := (rounds_fit n t).le
  have one : 1 ≤ domain n t := Nat.one_le_pow _ _ (by omega)
  rcases List.mem_cons.mp hv with rfl | h
  · have : v ≤ rounds v := by simp only [rounds,tupleLength]; omega
    exact this.trans small
  rcases List.mem_append.mp h with hg | hs
  · rcases List.mem_cons.mp hg with rfl | bits
    · exact dim.1.trans len
    · exact (matrix_bit bits).trans one
  · rcases List.mem_append.mp hs with header | cells
    · obtain rfl := List.mem_singleton.mp header
      omega
    · obtain ⟨i,_,bit⟩ := List.mem_flatMap.mp cells
      exact (matrix_bit bit).trans one

theorem data_bound : Bounded (base (domain n t)) (data o S t) (domain n t) := by
  have room := room (domain n t)
  have len := input_fits o S t
  have r := rounds_fit n t
  refine ⟨by omega,?_,by omega,?_⟩
  · change (prepared _ n t).length < _
    simp only [prepared,powers,List.length_append,List.length_cons,List.length_map,List.length_range]
    omega
  · intro a h
    rcases List.mem_append.mp h with raw | digits
    · have := input_values o S t a raw; omega
    · obtain ⟨j,lt,rfl⟩ := List.mem_map.mp digits
      have bound : (n+2)^j ≤ domain n t := Nat.pow_le_pow_right (by omega) (List.mem_range.mp lt).le
      omega

end Lax528502Proofs.GeometricBounds
