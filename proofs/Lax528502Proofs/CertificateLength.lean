import Lax528502Proofs.BitParsing
import Lax528502Proofs.CountingOutput

namespace Lax528502Proofs.CertificateLength

open Lax528502.ColoringInstances Lax759944.BinaryWordEncoding

private theorem symbol_length (xs : List Symbol) : xs.length ≤ (xs.flatMap SymbolTransfer.bits).length ∧
    (xs.flatMap SymbolTransfer.bits).length ≤ 2*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have step : 1 ≤ (SymbolTransfer.bits x).length ∧ (SymbolTransfer.bits x).length ≤ 2 := by cases x <;> decide
    simp only [List.flatMap_cons,List.length_append,List.length_cons]; omega

theorem binary_lower (xs : List ℕ) : xs.length ≤ (binary xs).length :=
  (CountingOutput.length_le_bits xs).trans (symbol_length (encode xs)).1

theorem binary_upper (xs : List ℕ) (n : ℕ) (fits : ∀ v ∈ xs, v < n) :
    (binary xs).length ≤ 2*(xs.length*(n+1)) := by
  apply (symbol_length (encode xs)).2.trans
  apply Nat.mul_le_mul_left
  change bitSize xs ≤ xs.length*(n+1)
  induction xs with
  | nil => simp [bitSize,encode]
  | cons a xs ih =>
    have sa := Nat.size_le.mpr ((fits a (by simp)).trans Nat.lt_two_pow_self)
    have tail := ih (fun v h => fits v (List.mem_cons_of_mem _ h))
    rw [CountingOutput.bit_cons,List.length_cons,Nat.succ_mul]
    omega

end Lax528502Proofs.CertificateLength
