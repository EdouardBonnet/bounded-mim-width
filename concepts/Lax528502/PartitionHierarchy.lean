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

/-- Leaves are the vertices, and each node records a part at a valid stage. -/
def FromPartitions {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : PartitionSequence G 2) : Option (AuxiliaryTree.Tree V) → Prop
  | none => IsEmpty V
  | some h => h.refine.Valid Finset.univ ∧ h.All fun s =>
      ∃ i ≤ S.stepCount, s.support ∈ Fringes.auxiliary G S i

axiom construct :
    ∃ build : List ℕ → List ℕ, RamPolytime build ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (order : Fin n ≃ V)
        (G : SimpleGraph V) (S : PartitionSequence G 2), ∃ h, FromPartitions G S h ∧
          build (ContractionInput.encode order G S) = AuxiliaryTree.encode order h

end Lax528502.PartitionHierarchy
