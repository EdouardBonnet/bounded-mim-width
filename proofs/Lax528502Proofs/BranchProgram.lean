import Lax528502.BinaryRefinement
import Lax528502.MimWidthBound
import Lax218471.Combinators
import Lax759944.TuringRamPolytimeEquivalence
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Size

namespace Lax528502Proofs.BranchProgram

open Lax528502 Lax528502.AuxiliaryTree Lax228581.TwinWidth Lax808846.Ram
open Lax759944.RamPolytime Lax759944.BinaryWordEncoding Polynomial

/-- Drop the distinction between the two kinds of forks. -/
private def forget (xs : List ℕ) := xs.map (· - 1)

/-- Consume the length prefix, set cell 1 to one, and repeatedly read, subtract
one, and write. An exhausted read terminates the program. -/
private def program : Program :=
  [.read 0, .set 1 1, .read 0, .sub 0 0 1, .write 0, .jump 2]

private theorem loop (w : ℕ) (hw : 1 < 2^w) (input xs out : List ℕ) (m : ℕ → ℕ)
    (hm : m 1 = 1) (fits : ∀ x ∈ xs, x < 2^w) :
    ∃ m', run w program (4 * xs.length) ⟨2, m, input, xs, out⟩ =
      some ⟨2, m', input, [], out ++ forget xs⟩ := by
  induction xs generalizing m out with
  | nil => exact ⟨m, by simp [run, forget]⟩
  | cons a xs ih =>
    have ha := fits a (by simp)
    have ha' : a - 1 < 2^w := lt_of_le_of_lt (Nat.sub_le ..) ha
    let m' := setCell w (setCell w m 0 a) 0 (a - 1)
    have hold : m' 1 = 1 := by simp [m', setCell, hm]
    obtain ⟨mf, hloop⟩ := ih (out ++ [a - 1]) m' hold (fun v hv => fits v (by simp [hv]))
    refine ⟨mf, ?_⟩
    rw [List.length_cons, Nat.mul_succ]
    simp only [Nat.add_succ, Nat.add_zero, run, step, program, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.bind_some, Instr.effect,
      List.head?_cons, Option.map_some, List.tail_cons, Nat.zero_mod, Nat.mod_eq_of_lt hw]
    simpa [program, m', setCell, hm, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha', forget,
      List.append_assoc] using hloop

private theorem program_run (w : ℕ) (hw : 1 < 2^w) (xs : List ℕ)
    (fits : ∀ a ∈ xs, a < 2^w) :
    RunsTo w program (xs.length :: xs) (forget xs) (4 * xs.length + 3) := by
  let m := setCell w (setCell w (fun _ => 0) 0 xs.length) 1 1
  have hm : m 1 = 1 := by simp [m, setCell, Nat.mod_eq_of_lt hw]
  obtain ⟨mf, h⟩ := loop w hw (xs.length :: xs) xs [] m hm fits
  refine ⟨4 * xs.length + 2, ⟨2, mf, xs.length :: xs, [], forget xs⟩, ?_, rfl, rfl, rfl⟩
  simpa [run, step, program, initState, Instr.effect, m] using h

private theorem bit_bounds (xs : List ℕ) :
    xs.length ≤ bitSize xs ∧ ∀ a ∈ xs, a < 2 ^ (bitSize xs + 2) := by
  induction xs with
  | nil => simp [bitSize, Lax759944.BinaryWordEncoding.encode]
  | cons v xs ih =>
    have size : bitSize (v :: xs) = v.bits.length + 1 + bitSize xs := by
      simp [bitSize, Lax759944.BinaryWordEncoding.encode, encodeNat, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    rw [size]
    constructor
    · simp only [List.length_cons]; omega
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · have h := Nat.lt_size_self a
        rw [← Nat.size_eq_bits_len] at h
        exact h.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      · exact (ih.2 _ ha).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

private theorem forget_polytime : RamPolytime forget := by
  refine ⟨program, X + C 2, C 4 * X + C 3, ?_⟩
  intro xs
  simp only [eval_add, eval_X, eval_C, eval_mul]
  obtain ⟨hlen, hin⟩ := bit_bounds xs
  constructor
  · intro a ha
    rcases List.mem_append.mp ha with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact (show xs.length ≤ bitSize xs + 2 by omega).trans_lt Nat.lt_two_pow_self
      · exact hin a h
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      exact lt_of_le_of_lt (Nat.sub_le ..) (hin _ hv)
  · intro w hw
    have hw' : 1 < 2 ^ w := (show 1 < 2 ^ 2 by decide).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
    exact ⟨_, by omega, program_run _ hw' xs (fun v hv =>
      (hin v hv).trans_le (Nat.pow_le_pow_right (by decide) hw))⟩

private theorem forget_word {V : Type} {n : ℕ} (order : Fin n ≃ V) (h : AuxiliaryTree.Tree V) :
    forget (h.word order) = MimWidth.treeWord order h.refine := by
  induction h <;> simp_all [forget, Tree.word, MimWidth.treeWord, Tree.refine, List.append_assoc]

/--
---
conclusion: Lax528502.MimWidthBound.construct
---
Construct the auxiliary tree, resolve its high-degree nodes, and write the
binary tree. On its prefix encoding the final RAM pass takes 4 instructions
per token plus 3 instructions for initialization and termination.
-/
theorem construct :
    ∃ solve : List ℕ → List ℕ, RamPolytime solve ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (order : Fin n ≃ V)
        (G : SimpleGraph V) (S : PartitionSequence G 2),
        ∃ T, MimWidth.Decomposes G 8 T ∧
          solve (ContractionInput.encode order G S) = MimWidth.encode order T := by
  obtain ⟨build, hbuild, hcorrect⟩ := AuxiliaryTree.construct
  let eqv := Lax759944.TuringRamPolytimeEquivalence.ramPolytime_iff_turingPolytime
  refine ⟨forget ∘ build, (eqv _).2 (Lax218471.Combinators.comp
    (ea := Lax759944.BinaryWordEncoding.encode) (eb := Lax759944.BinaryWordEncoding.encode)
    (ec := Lax759944.BinaryWordEncoding.encode) ((eqv _).1 hbuild) ((eqv _).1 forget_polytime)), ?_⟩
  intro V _ _ n order G S
  obtain ⟨h, hc, he⟩ := hcorrect order G S
  refine ⟨h.map Tree.refine, BinaryRefinement.width_le_eight G h hc, ?_⟩
  change forget (build _) = _
  rw [he]
  cases h with
  | none => rfl
  | some h => exact forget_word order h

end Lax528502Proofs.BranchProgram
