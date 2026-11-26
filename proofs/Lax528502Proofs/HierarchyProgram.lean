import Lax528502Proofs.WordPositions
import Lax528502Proofs.ShiftProgram
import Lax528502Proofs.CountingOutput

namespace Lax528502Proofs.HierarchyProgram

open Lax528502 Lax528502.Fringes Lax228581.TwinWidth
open Lax528502Proofs.CountingTerms Lax528502Proofs.CountingLogic Lax528502Proofs.CountingOutput
open Lax528502Proofs.GraphQueries Lax528502Proofs.VertexScans Lax528502Proofs.ShiftProgram
open Lax528502Proofs.HierarchyGeometry Lax528502Proofs.HierarchyTree Lax528502Proofs.StageWords
open Lax528502Proofs.WordPositions Lax759944.RamPolytime
open Polynomial (X)

variable {k : ℕ}

def leafValue (p : Term k) := scan vertexCount
  (choose (equal (position 0 here) (lift p)) (here+2) 0)

def forkTest (p : Term k) := someBelow (stagesCount-1) (someBelow vertexCount
  ((arity (lift here) here - 1) * equal (position (lift here+1) here) (lift (lift p))))

def symbol (p : Term k) := leafValue p + (1-(leafValue p+forkTest p))
def size : Term 0 := 2*vertexCount-1
noncomputable def build (xs : List ℕ) := entries size (symbol here) xs xs.length

theorem runs : RamPolytime build := by
  apply polytime size (symbol here) (2*X)
  intro xs
  have v : vertexCount.eval xs xs.length (Fin.elim0 : Fin 0 → ℕ) ≤ xs.length :=
    (eval_minimum ..).trans_le (Nat.min_le_right ..)
  have b := (Nat.mul_le_mul_left 2 (v.trans (length_le_bits xs)))
  simp only [count,size,eval_sub,eval_mul,eval_num,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]
  omega

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (o : Fin n ≃ V) {G : SimpleGraph V} (S : PartitionSequence G 2)
variable (ρ : Fin k → ℕ)

theorem leaf_value (p : Term k) :
    GraphQueries.read o G S (leafValue p) ρ =
      ∑ v : V, if origin o S 0 v = GraphQueries.read o G S p ρ then (o.symm v).val+2 else 0 := by
  apply vertex_sum
  intro v
  have pos := position_spec o S (Fin.cases (o.symm v).val ρ) 0 here 0 v rfl rfl
  simp only [GraphQueries.read] at pos ⊢
  simp only [eval_choose,equal_pos,pos,eval_lift,eval_add,eval_here,eval_num]

theorem fork_test_iff (p : Term k) :
    Holds (forkTest p) (words o G S) (words o G S).length ρ ↔ AtFork o S (GraphQueries.read o G S p ρ) := by
  have lim : (stagesCount-1 : Term k).eval (words o G S) (words o G S).length ρ = S.stepCount := by
    simp only [eval_sub,eval_num,read_stages,Nat.add_sub_cancel]
  rw [forkTest,holds_below _ _ _ _ _ (lim ▸ (Nat.le_succ _).trans (MatrixRead.dimensions o G S).2),lim]
  apply exists_congr
  intro i
  apply and_congr_right
  intro hi
  rw [holds_below _ _ _ _ _ (by simpa only [read_vertices] using (MatrixRead.dimensions o G S).1),read_vertices]
  have test (a : Fin n) :
      Holds ((arity (lift here) here-1) * equal (position (lift here+1) here) (lift (lift p)))
        (words o G S) (words o G S).length (Fin.cases a.val (Fin.cases i ρ)) ↔
        2 ≤ (family S i (o a)).card ∧ origin o S (i+1) (o a) = GraphQueries.read o G S p ρ := by
    let η : Fin (k+2) → ℕ := Fin.cases a.val (Fin.cases i ρ)
    have hn : GraphQueries.read o G S here η = (o.symm (o a)).val := by simp [η,GraphQueries.read]
    have c := (counts o S η (lift here) here hi (o a) (by simp [η,GraphQueries.read]) hn).1
    have pos := position_spec o S η (lift here+1) here (i+1) (o a) (by simp [η,GraphQueries.read]) hn
    simp only [GraphQueries.read,η] at c pos ⊢
    simp only [holds_and,holds_lt,eval_num,c,holds_equal,pos,eval_lift]
    rfl
  exact ⟨fun ⟨x,hx,ok⟩ => ⟨_,(test ⟨x,hx⟩).mp ok⟩,fun ⟨v,ok⟩ =>
    ⟨_,(o.symm v).isLt,(test (o.symm v)).mpr (by simpa using ok)⟩⟩

theorem symbol_correct (hn : 0 < n) (p : Term k) {z : ℕ} (hit : (root o S)[GraphQueries.read o G S p ρ]? = some z) :
    GraphQueries.read o G S (symbol p) ρ = z := by
  classical
  let q := GraphQueries.read o G S p ρ
  let l := GraphQueries.read o G S (leafValue p) ρ
  let f := GraphQueries.read o G S (forkTest p) ρ
  change l+(1-(l+f)) = z
  have ft : 0 < f ↔ AtFork o S q := fork_test_iff o S ρ p
  by_cases leaf : ∃ v, origin o S 0 v = q
  · obtain ⟨v,hv⟩ := leaf
    have lab := leaf_test o S hit v hv
    have unique (a : V) : origin o S 0 a = q ↔ a = v := by
      refine ⟨fun h => o.symm.injective (Fin.ext ?_),fun e => e ▸ hv⟩
      have := leaf_test o S hit a h
      omega
    have value : l = (o.symm v).val+2 := by
      rw [show l = _ from leaf_value o S ρ p]
      change (∑ a, if origin o S 0 a = q then _ else _) = _
      simp only [unique,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    omega
  · have zero : l = 0 := by
      rw [show l = _ from leaf_value o S ρ p]
      exact Finset.sum_eq_zero (fun a _ => if_neg (fun h => leaf ⟨a,h⟩))
    by_cases fork : AtFork o S q
    · have := ft.mpr fork
      have := fork_test o S hit fork
      omega
    · have no : f = 0 := Nat.eq_zero_of_not_pos (fun h => fork (ft.mp h))
      rcases classify_root o S hn hit with one | ⟨_,has⟩ | ⟨v,m,_⟩
      · omega
      · exact (fork has).elim
      · exact (leaf ⟨v,m⟩).elim

theorem writes : build (ContractionInput.encode o G S) = AuxiliaryTree.encode o (tree S (vertices o)) := by
  let xs := words o G S
  have len : count size xs xs.length = 2*n-1 := by simp [count,size,xs]
  by_cases hn : 0 < n
  · rw [encode_tree o S hn]
    have eq : (build xs).length = (root o S).length := by simp [build,entries,len,root_length o S hn]
    apply List.ext_getElem eq
    intro j hj hr
    rw [show (build xs)[j] = atIndex (symbol here) xs xs.length j by simp [build,entries]]
    exact symbol_correct o S (fun _ : Fin 1 => j) hn here (List.getElem?_eq_getElem hr)
  · have zero := Nat.eq_zero_of_not_pos hn
    rw [encode_empty o S zero]
    change entries size (symbol here) xs xs.length = []
    simp [entries,len,zero]

/--
---
conclusion: Lax528502.PartitionHierarchy.construct
---
Order siblings by their first vertex. Each earlier sibling on the path to
a vertex occupies twice its cardinality minus 1 words. Adding these
lengths and the intervening fork tags gives the absolute position of
every leaf and original fork. The remaining positions carry inserted forks.
-/
theorem construct :
    ∃ build : List ℕ → List ℕ, RamPolytime build ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (order : Fin n ≃ V)
        (G : SimpleGraph V) (S : PartitionSequence G 2), ∃ h, PartitionHierarchy.FromPartitions G S h ∧
          build (ContractionInput.encode order G S) = AuxiliaryTree.encode order h :=
  ⟨build,runs,fun o _G S => ⟨_,tree_correct S (all_vertices o),writes o S⟩⟩

end Lax528502Proofs.HierarchyProgram
