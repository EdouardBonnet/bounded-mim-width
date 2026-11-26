import Lax528502.Fringes
import Lax528502.AuxiliaryTree

/-!
---
title: The hierarchy of auxiliary parts
type: lemma
---
Every part of the next auxiliary partition is a union of at most 5 parts of
the current partition. Keep a node when its part persists, and give every
new part the nodes of its constituent parts as children. Starting with the
singletons gives the rooted tree of Lemma 3.10. All its nodes are auxiliary
parts and it can be constructed in polynomial time.
-/

namespace Lax528502.PartitionHierarchy

open Lax228581.TwinWidth Lax759944.RamPolytime AuxiliaryTree

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The old auxiliary blocks contained in the specified new block. -/
noncomputable def constituents (G : SimpleGraph V) (S : PartitionSequence G 2) (i : ℕ)
    (Y : Finset V) : Finset (Finset V) := by
  classical
  exact (Fringes.auxiliary G S i).filter (· ⊆ Y)

/-- The auxiliary partitions are nested under each contraction. -/
axiom refines (G : SimpleGraph V) (S : PartitionSequence G 2) (i : ℕ) (hi : i < S.stepCount)
    (X : Finset V) (hx : X ∈ Fringes.auxiliary G S i) :
    ∃ Y ∈ Fringes.auxiliary G S (i+1), X ⊆ Y

/-- Each new block is the union of at most 5 old blocks. -/
axiom child_bound (G : SimpleGraph V) (S : PartitionSequence G 2) (i : ℕ) (hi : i < S.stepCount)
    (Y : Finset V) (hy : Y ∈ Fringes.auxiliary G S (i+1)) :
    (constituents G S i Y).card ≤ 5 ∧ (constituents G S i Y).biUnion id = Y

/-- Leaves are the vertices, and each node records a part at a valid stage. -/
def FromPartitions {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : PartitionSequence G 2) : Option (AuxiliaryTree.Tree V) → Prop
  | none => IsEmpty V
  | some h => h.refine.Valid Finset.univ ∧ h.All fun s =>
      ∃ i ≤ S.stepCount, s.support ∈ Fringes.auxiliary G S i

/-- The structural hierarchy, with all of its nodes witnessed by auxiliary parts. -/
axiom exists_tree (G : SimpleGraph V) (S : PartitionSequence G 2) : ∃ h, FromPartitions G S h

/-- The order, the number of stages, and the auxiliary equivalence matrices in stage order. -/
noncomputable def tables {n : ℕ} (order : Fin n ≃ V) (G : SimpleGraph V) (S : PartitionSequence G 2) :
    List ℕ :=
  n :: (S.stepCount+1) :: (List.range (S.stepCount+1)).flatMap fun i =>
    ContractionInput.matrix n n fun a b => ∃ X ∈ Fringes.auxiliary G S i, order a ∈ X ∧ order b ∈ X

/-- A single polynomial-time RAM computes every auxiliary equivalence matrix. -/
axiom compute_partitions :
    ∃ build : List ℕ → List ℕ, RamPolytime build ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (order : Fin n ≃ V)
        (G : SimpleGraph V) (S : PartitionSequence G 2), build (ContractionInput.encode order G S) = tables order G S

axiom construct :
    ∃ build : List ℕ → List ℕ, RamPolytime build ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (order : Fin n ≃ V)
        (G : SimpleGraph V) (S : PartitionSequence G 2), ∃ h, FromPartitions G S h ∧
          build (ContractionInput.encode order G S) = AuxiliaryTree.encode order h

end Lax528502.PartitionHierarchy
