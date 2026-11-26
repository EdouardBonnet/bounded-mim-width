import Lax528502Proofs.ColoringFields
import Lax528502Proofs.PartitionTables

namespace Lax528502Proofs.ColoringMatrices

open Lax528502 Lax528502.ContractionInput Lax228581.TwinWidth
open MatrixRead PartitionTables SequenceRelations

variable {n : ℕ} (G : SimpleGraph (Fin n)) (S : PartitionSequence G 2) (k : ℕ)

noncomputable def raw := k :: encode (Equiv.refl _) G S

theorem size : (raw G S k).length = 3+n*n+(S.stepCount+1)*(n*n) := by
  simp only [raw,List.length_cons,input_length]; omega

theorem first : (raw G S k).getD 0 0 = k := rfl
theorem second : (raw G S k).getD 1 0 = n := rfl
theorem count_at : (raw G S k).getD (2+n*n) 0 = S.stepCount := by
  rw [show 2+n*n=(1+n*n)+1 by omega,raw,List.getD_cons_succ,read_count]
theorem edge_at (a b : Fin n) : (raw G S k).getD (2+(a.val*n+b.val)) 0 = bit (G.Adj a b) := by
  classical
  rw [show 2+(a.val*n+b.val) = (1+(a.val*n+b.val))+1 by omega,raw,List.getD_cons_succ,read_adj]
  rfl
theorem part_at (i : ℕ) (hi : i ≤ S.stepCount) (a b : Fin n) :
    (raw G S k).getD (3+n*n+i*(n*n)+(a.val*n+b.val)) 0 = bit (within (S.partition i) a b) := by
  classical
  rw [show 3+n*n+i*(n*n)+(a.val*n+b.val)=(2+n*n+i*(n*n)+(a.val*n+b.val))+1 by omega,
    raw,List.getD_cons_succ,read_same _ _ _ i hi]
  have rel := within_eq (PartitionStages.stages S hi) (block_spec G S hi a).1 (block_spec G S hi b).1
    (block_spec G S hi a).2 (block_spec G S hi b).2
  simp only [Equiv.refl_apply,bit,rel]
  by_cases h : block G S i a = block G S i b <;> simp_all

theorem assemble (ws : List ℕ) (length : ws.length = (raw G S k).length)
    (head : ws.getD 0 0 = k) (dim : ws.getD 1 0 = n) (m : ws.getD (2+n*n) 0 = S.stepCount)
    (edges : ∀ a b : Fin n, ws.getD (2+(a.val*n+b.val)) 0 = bit (G.Adj a b))
    (parts : ∀ i ≤ S.stepCount, ∀ a b : Fin n, ws.getD (3+n*n+i*(n*n)+(a.val*n+b.val)) 0 =
      bit (within (S.partition i) a b)) : ws = raw G S k := by
  apply List.ext_getElem length
  intro j hl hr
  rw [@List.getElem_eq_getD _ _ _ hl 0,@List.getElem_eq_getD _ _ _ hr 0]
  cases j with
  | zero => exact head.trans (first ..).symm
  | succ j =>
    cases j with
    | zero => exact dim.trans (second ..).symm
    | succ j =>
      have row {a : ℕ} (h : a < n*n) : ∃ i b : Fin n, a = i.val*n+b.val := by
        have hn : 0 < n := by by_contra! z; simp [Nat.eq_zero_of_le_zero z] at h
        exact ⟨⟨a/n,(Nat.div_lt_iff_lt_mul hn).mpr h⟩,⟨a%n,Nat.mod_lt _ hn⟩,(Nat.div_add_mod' ..).symm⟩
      rcases lt_trichotomy j (n*n) with left | eq | right
      · obtain ⟨a,b,idx⟩ := row left
        rw [show j+1+1 = 2+(a.val*n+b.val) by omega]
        exact (edges a b).trans (edge_at G S k a b).symm
      · rw [show j+1+1=2+n*n by omega]
        exact m.trans (count_at ..).symm
      · let l := j-(n*n+1)
        have lt : l < (S.stepCount+1)*(n*n) := by rw [size] at hr; dsimp [l]; omega
        have nn : 0 < n*n := by by_contra! z; simp [Nat.eq_zero_of_le_zero z] at lt
        let i := l/(n*n)
        have hi : i ≤ S.stepCount := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul nn).mpr lt)
        obtain ⟨a,b,idx⟩ := row (Nat.mod_lt l nn)
        have value : l = i*(n*n)+(a.val*n+b.val) := by dsimp [i]; rw [← idx,Nat.div_add_mod']
        rw [show j+1+1=3+n*n+i*(n*n)+(a.val*n+b.val) by dsimp [l] at value; omega]
        exact (parts i hi a b).trans (part_at G S k i hi a b).symm

end Lax528502Proofs.ColoringMatrices
