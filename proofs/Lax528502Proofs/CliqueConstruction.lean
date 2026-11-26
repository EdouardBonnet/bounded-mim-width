import Lax528502.CliqueConstruction
import Mathlib.Data.Nat.ModEq

namespace Lax528502Proofs.CliqueConstruction

open Lax528502.CliqueConstruction

private theorem copies (m previous count : ℕ) (rest : List Step) :
    Aligned m previous (List.replicate count .copy ++ rest) ↔ Aligned m (previous + count) rest := by
  induction count generalizing previous with
  | zero => simp
  | succ count ih =>
    rw [List.replicate_succ, List.cons_append]
    change Aligned m (previous + 1) (List.replicate count .copy ++ rest) ↔ _
    rw [ih]
    rw [show previous + 1 + count = previous + (count + 1) by omega]

private theorem close (m previous : ℕ) (hm : 0 < m) :
    previous + (m - previous % m) ≡ 0 [MOD m] := calc
  _ ≡ previous % m + (m - previous % m) [MOD m] :=
    (Nat.mod_modEq previous m).symm.add_right _
  _ = m := by have := Nat.mod_lt previous hm; omega
  _ ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr dvd_rfl

private theorem next_column (m previous p : ℕ) (hm : 0 < m) :
    previous + (1 + (p % m + (m - previous % m)) % m) + 1 ≡ p + 2 [MOD m] := calc
  _ ≡ previous + (1 + (p % m + (m - previous % m))) + 1 [MOD m] :=
    (((Nat.mod_modEq _ m).add_left 1).add_left previous).add_right 1
  _ = previous + (m - previous % m) + p % m + 2 := by omega
  _ ≡ 0 + p + 2 [MOD m] := ((close m previous hm).add (Nat.mod_modEq p m)).add_right 2
  _ = p + 2 := by omega

/--
---
conclusion: Lax528502.CliqueConstruction.padding_aligns
---
Copies preserve the color order. Counting the inserted copies places a swap
or choice with left position p at column p+2 modulo k−1. The closing copies
make the number of columns equal to 1 modulo k−1.
-/
theorem padding_aligns (m : ℕ) (hm : 0 < m) (previous : ℕ) (ops : List Step) :
    Aligned m previous (pad m previous ops) := by
  induction ops generalizing previous with
  | nil =>
    change Aligned m previous (List.replicate (m - previous % m) .copy)
    rw [← List.append_nil (List.replicate _ _), copies]
    simpa [Aligned, Nat.ModEq] using close m previous hm
  | cons op ops ih =>
    rw [pad.eq_def, copies]
    cases op with
    | copy => exact ih _
    | choice p q => exact ⟨next_column m previous p hm, ih _⟩
    | swap p q => exact ⟨next_column m previous p hm, ih _⟩

end Lax528502Proofs.CliqueConstruction
