import Lax528502Proofs.ComponentQueries
import Lax528502Proofs.CountingOutput

namespace Lax528502Proofs.PartitionTables

open Lax228581.TwinWidth Lax528502.Fringes Lax528502.PartitionHierarchy
open Lax528502Proofs.CountingTerms Lax528502Proofs.CountingLogic Lax528502Proofs.CountingOutput
open Lax528502Proofs.GraphQueries Lax528502Proofs.ComponentQueries Lax528502Proofs.MatrixRead
open Lax528502.ContractionInput Lax759944.RamPolytime
open Polynomial (X)

variable {k : ℕ}

def area : Term k := vertexCount*vertexCount
def size : Term 0 := 2+stagesCount*area

/-- Split a row-major cell index into a stage, a row and a column. -/
def cell (p : Term k) : Term k :=
  positive (compiled (auxiliarySame () false true) (fun _ => p/area)
    (fun b => if b then remainder (remainder p area) vertexCount else remainder p area / vertexCount))

def output : Term 1 := choose (equal here 0) vertexCount
  (choose (equal here 1) stagesCount (cell (here-2)))

noncomputable def build (xs : List ℕ) := entries size output xs xs.length

theorem runs : RamPolytime build := by
  apply polytime size output (2+X*(X*X))
  intro xs
  have b : ∀ {k} (ρ : Fin k → ℕ), vertexCount.eval xs xs.length ρ ≤ xs.length := by
    intro k ρ; exact (eval_minimum ..).trans_le (Nat.min_le_right ..)
  have s : stagesCount.eval xs xs.length Fin.elim0 ≤ xs.length :=
    (eval_minimum ..).trans_le (Nat.min_le_right ..)
  have len := length_le_bits xs
  have prod := Nat.mul_le_mul (s.trans len) (Nat.mul_le_mul ((b Fin.elim0).trans len) ((b Fin.elim0).trans len))
  simpa only [count,size,area,eval_add,eval_num,eval_mul,Polynomial.eval_add,Polynomial.eval_ofNat,
    Polynomial.eval_mul,Polynomial.eval_X,Nat.add_le_add_iff_left] using prod

noncomputable def bit (p : Prop) : ℕ := by classical exact if p then 1 else 0

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (o : Fin n ≃ V) (G : SimpleGraph V) (S : PartitionSequence G 2)

private theorem cell_spec (p : Term k) (ρ : Fin k → ℕ) (j : Stage S) (a b : Fin n)
    (hj : read o G S p ρ / (n*n) = j) (ha : read o G S p ρ % (n*n) / n = a)
    (hb : read o G S p ρ % (n*n) % n = b) :
    read o G S (cell p) ρ = bit (∃ X ∈ auxiliary G S j, o a ∈ X ∧ o b ∈ X) := by
  classical
  let A (d : Bool) : V := if d then o b else o a
  have h := correct o G S (auxiliarySame () false true) (fun _ => j) A (fun _ => p/area)
    (fun z => if z then remainder (remainder p area) vertexCount else remainder p area / vertexCount) ρ
    (fun _ => by simpa only [GraphQueries.read,eval_div,area,eval_mul,read_vertices] using hj)
    (fun z => by cases z <;> simp only [A,Bool.false_eq_true,if_true,if_false,GraphQueries.read,eval_div,eval_remainder,
      area,eval_mul,read_vertices,Equiv.symm_apply_apply] <;> assumption)
  have criterion := h.trans (auxiliary_spec o G S (fun _ => j) A () false true)
  simp only [Holds,A,Bool.false_eq_true,if_false,if_true] at criterion
  simp only [GraphQueries.read,cell,eval_positive,bit]
  by_cases hc : ∃ X ∈ auxiliary G S j, o a ∈ X ∧ o b ∈ X
  · rw [if_pos (criterion.mpr hc),if_pos hc]
  · rw [if_neg (fun h => hc (criterion.mp h)),if_neg hc]

private noncomputable def row (j : ℕ) :=
  matrix n n fun a b => ∃ X ∈ auxiliary G S j, o a ∈ X ∧ o b ∈ X

theorem tables_length : (tables o G S).length = 2+(S.stepCount+1)*(n*n) := by
  change (((List.range (S.stepCount+1)).flatMap (row o G S)).length+1)+1 = _
  rw [flat_length _ _ (n*n) (by simp [row,matrix_length]),List.length_range]
  omega

theorem tables_cell (j : Stage S) (a b : Fin n) :
    (tables o G S).getD (2+(j.val*(n*n)+(a.val*n+b.val))) 0 =
      bit (∃ X ∈ auxiliary G S j, o a ∈ X ∧ o b ∈ X) := by
  classical
  let p := j.val*(n*n)+(a.val*n+b.val)
  change (n :: (S.stepCount+1) :: (List.range (S.stepCount+1)).flatMap (row o G S)).getD (2+p) 0 = _
  rw [Nat.add_comm 2 p]
  change ((List.range (S.stepCount+1)).flatMap (row o G S)).getD p 0 = _
  have h := Nat.mul_le_mul_right n a.isLt
  rw [Nat.succ_mul] at h
  rw [show p = j.val*(n*n)+(a.val*n+b.val) from rfl,
    flat_get _ _ (n*n) (by simp [row,matrix_length]) j.val _ (by simpa using j.isLt) (by omega)]
  simp only [List.getElem_range,row,matrix_get,bit]
  split_ifs <;> rfl

theorem build_spec : build (encode o G S) = tables o G S := by
  classical
  let xs := words o G S
  have c : count size xs xs.length = 2+(S.stepCount+1)*(n*n) := by
    simp only [count,size,area,eval_add,eval_num,eval_mul,xs,read_stages,read_vertices]
  have lengths : (build xs).length = (tables o G S).length := by
    simp [build,entries,c,tables_length]
  apply List.ext_getElem lengths
  intro h left right
  rw [show (build xs)[h] = atIndex output xs xs.length h by simp [build,entries]]
  have tableAt := @List.getElem_eq_getD _ (tables o G S) h right 0
  rw [tableAt]
  cases h with
  | zero => simp [atIndex,output,eval_choose,equal_pos,here,Term.eval,xs,tables]
  | succ h =>
    cases h with
    | zero => simp [atIndex,output,eval_choose,equal_pos,here,Term.eval,xs,tables]
    | succ p =>
      rw [tables_length] at right
      have bound : p < (S.stepCount+1)*(n*n) := by omega
      have hn : 0 < n := by by_contra! z; simp [Nat.eq_zero_of_le_zero z] at bound
      have sq := Nat.mul_pos hn hn
      let j : Stage S := ⟨p/(n*n),(Nat.div_lt_iff_lt_mul sq).mpr bound⟩
      let a : Fin n := ⟨p%(n*n)/n,(Nat.div_lt_iff_lt_mul hn).mpr (Nat.mod_lt p sq)⟩
      let b : Fin n := ⟨p%(n*n)%n,Nat.mod_lt _ hn⟩
      have index : j.val*(n*n)+(a.val*n+b.val) = p := by
        change p/(n*n)*(n*n)+(p%(n*n)/n*n+p%(n*n)%n) = p
        rw [Nat.div_add_mod',Nat.div_add_mod']
      have tab := tables_cell o G S j a b
      rw [index,Nat.add_comm 2 p] at tab
      apply Eq.trans _ tab.symm
      change (output.eval xs xs.length (fun _ => p+2)) = _
      simp only [output,eval_choose,equal_pos,here,Term.eval,Nat.succ_ne_zero,if_false]
      apply cell_spec o G S (here-2) _ j a b <;> simp [GraphQueries.read,here,Term.eval,j,a,b]

/--
---
conclusion: Lax528502.PartitionHierarchy.compute_partitions
---
The RAM scans the supplied matrices for red edges and their degree-1
endpoints at the last stopping stage. Residual connectivity needs paths
of length at most 3. Each auxiliary matrix entry is a fixed counting term.
-/
theorem compute_partitions :
    ∃ build : List ℕ → List ℕ, RamPolytime build ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (order : Fin n ≃ V)
        (G : SimpleGraph V) (S : PartitionSequence G 2), build (encode order G S) = tables order G S :=
  ⟨build,runs,fun o G S => build_spec o G S⟩

end Lax528502Proofs.PartitionTables
