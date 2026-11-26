import Lax528502.MimWidthBound
import Lax528502.TreeIndependenceBound
import Lax528502.TreeBags
import Lax528502.BinaryRefinement
import Lax528502Proofs.AuxiliaryTree

namespace Lax528502Proofs.WidthBounds

open Lax528502 Lax228581.TwinWidth TreeIndependence

/--
---
conclusion: Lax528502.MimWidthBound.mimWidth_le_eight
---
Refine the tree of auxiliary parts to a binary tree. Its cuts witness the
bound in the minimum over branch decompositions.
-/
theorem mimWidth_le_eight {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (h : HasTwinWidthAtMost G 2) : MimWidth.mimWidth G ≤ 8 := by
  obtain ⟨S⟩ := h
  obtain ⟨h,valid⟩ := PartitionHierarchy.exists_tree G S
  exact Nat.sInf_le (show ∃ T, MimWidth.Decomposes G 8 T from
    ⟨_,BinaryRefinement.width_le_eight G h (AuxiliaryTree.certified_of valid)⟩)

/--
---
conclusion: Lax528502.TreeIndependenceBound.treeIndependence_le
---
Use the heavy-vertex and inside labels as bags on the auxiliary tree.
Their independence bounds witness the minimum over tree decompositions.
-/
theorem treeIndependence_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (t : ℕ) (ht : 2 ≤ t) (hfree : InducedBicliqueFree G t) (h : HasTwinWidthAtMost G 2) :
    treeIndependenceNumber G ≤ 84 * (t - 1) := by
  obtain ⟨S⟩ := h
  obtain ⟨h,parts⟩ := PartitionHierarchy.exists_tree G S
  have valid := AuxiliaryTree.certified_of parts
  obtain ⟨D,number,_,bags⟩ := TreeBags.decomposition G t ht hfree h valid
  apply Nat.sInf_le (m := 84 * (t - 1))
  refine ⟨D,?_⟩
  intro u
  obtain ⟨j,rfl⟩ := number.surjective u
  rw [bags j]
  exact TreeBags.bag_bound G t ht hfree h valid j

end Lax528502Proofs.WidthBounds
