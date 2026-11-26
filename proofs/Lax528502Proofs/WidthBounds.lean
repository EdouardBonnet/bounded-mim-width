import Lax528502.MimWidthBound
import Lax528502.TreeIndependenceBound

namespace Lax528502Proofs.WidthBounds

open Lax528502 Lax228581.TwinWidth TreeIndependence

/--
---
conclusion: Lax528502.MimWidthBound.mimWidth_le_eight
---
Number the vertices, apply the construction to a witnessing sequence, and
take the minimum over branch decompositions.
-/
theorem mimWidth_le_eight {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (h : HasTwinWidthAtMost G 2) : MimWidth.mimWidth G ≤ 8 := by
  obtain ⟨S⟩ := h
  obtain ⟨_, _, solve⟩ := MimWidthBound.construct
  obtain ⟨T, hT, _⟩ := solve (Fintype.equivFin V).symm G S
  exact Nat.sInf_le (show ∃ T, MimWidth.Decomposes G 8 T from ⟨T, hT⟩)

/--
---
conclusion: Lax528502.TreeIndependenceBound.treeIndependence_le
---
Run the tree-decomposition construction at a sufficient word width. Its bags
witness the bound in the definition of the tree-independence number.
-/
theorem treeIndependence_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (t : ℕ) (ht : 2 ≤ t) (hfree : InducedBicliqueFree G t) (h : HasTwinWidthAtMost G 2) :
    treeIndependenceNumber G ≤ 84 * (t - 1) := by
  obtain ⟨S⟩ := h
  obtain ⟨_, c, _, solve⟩ := TreeIndependenceBound.construct
  let b := (Fintype.card V + 2) ^ (c * t)
  obtain ⟨D, _, _, _, hD, _⟩ := solve (Fintype.equivFin V).symm G S t ht hfree b b.lt_two_pow_self
  exact Nat.sInf_le (show ∃ D, BagBound (G := G) D (84 * (t - 1)) from ⟨D, hD⟩)

end Lax528502Proofs.WidthBounds
