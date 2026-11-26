import Lax528502Proofs.AuxiliaryTree
import Lax528502Proofs.BagMachine
import Lax528502Proofs.BagOutput

namespace Lax528502Proofs.BagConstruction

open Lax528502 Lax528502.TreeBags Lax228581.TwinWidth Lax808846.Ram
open Lax528502Proofs.StageMarks Lax528502Proofs.MarkerIndices Lax528502Proofs.TreeMarkers
open Lax528502Proofs.HierarchyTree Lax528502Proofs.HierarchyGeometry Lax528502Proofs.BagTape
open Lax528502Proofs.BagEntries Lax528502Proofs.BagOutput Lax528502Proofs.GeometricBounds

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (o : Fin n ≃ V)
variable {G : SimpleGraph V} (S : PartitionSequence G 2)

theorem node_bound : (nodes (tree S (vertices o))).length ≤ 2*n+1 := by
  by_cases hn : 0 < n
  · obtain ⟨r,hr⟩ := has_tree o S hn
    have bound := List.length_filterMap_le id (rootMarks o S)
    rw [BagCells.slot_count o S hn,full_marks o S hr,real_marks] at bound
    simp only [hr,nodes,List.length_map]
    omega
  · simp [no_tree o S (Nat.eq_zero_of_not_pos hn),nodes]

theorem count_bound (t : ℕ) : CountingOutput.count size (data o S t) (domain n t) < base (domain n t) := by
  let D := domain n t
  let m := (nodes (tree S (vertices o))).length
  let b := D+2
  have order : n ≤ D := (MatrixRead.dimensions o G S).1.trans (input_fits o S t)
  have nodes : m ≤ 2*b := by have := node_bound o S; dsimp [m,b]; omega
  have total := Nat.add_le_add (Nat.mul_le_mul nodes nodes) (Nat.mul_le_mul nodes (order.trans (Nat.le_add_right _ 2)))
  have two : 2 ≤ b := by dsimp [b]; omega
  have sq : 1 ≤ b^2 := Nat.one_le_pow _ _ (by omega)
  have fourth : b^2 ≤ b^4 := Nat.pow_le_pow_right (by omega) (by decide)
  rw [size_value]
  change 1+m*m+m*n < 100*b^4
  change m*m+m*n ≤ 2*b*(2*b)+2*b*b at total
  nlinarith only [total,sq,fourth]

/--
---
conclusion: Lax528502.TreeBags.compute
---
Enumerate tuples of neighbors in base $n+2$. Test distinctness, adjacency,
and independence to determine the heavy and inside labels. Use the original
forks of the computed hierarchy to write the tree and bag matrices in preorder.
The tape, every intermediate value and every address fit in the stated word size.
-/
theorem compute :
    ∃ (p : Program) (c : ℕ), 0 < c ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (order : Fin n ≃ V)
        (G : SimpleGraph V) (S : PartitionSequence G 2) (t : ℕ), 2 ≤ t →
        ∃ h : Option (Lax528502.AuxiliaryTree.Tree V), Lax528502.AuxiliaryTree.Certified G h ∧
          ∀ w, (n+2) ^ (c*t) < 2^w →
            ∃ steps ≤ (n+2) ^ (c*t),
              RunsTo w p (ContractionInput.tape (t :: ContractionInput.encode order G S))
                (word order G (4 * (t-1)) h) steps := by
  obtain ⟨p,c,hc,run⟩ := BagMachine.compile size output
  refine ⟨p,c,hc,?_⟩
  intro V _ _ n o G S t ht
  refine ⟨tree S (vertices o),AuxiliaryTree.certified_of (tree_correct S (all_vertices o)),?_⟩
  intro w hw
  obtain ⟨steps,bound,done⟩ := run o S t ht (count_bound o S t) w hw
  exact ⟨steps,bound,writes o S t ▸ done⟩

end Lax528502Proofs.BagConstruction
