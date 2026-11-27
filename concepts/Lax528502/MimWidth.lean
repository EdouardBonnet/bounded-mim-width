import Lax183560.BranchDecompositions
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Powerset

/-!
---
title: Maximum induced matching width
type: definition
---
For a vertex set $X$, keep only the edges crossing from $X$ to its complement.
The cut value is the maximum size of an induced matching in this bipartite
graph. Adjacencies between two endpoints on the same side play no role.

Rooting a subcubic branch decomposition at an edge gives a binary tree whose
leaves are the vertices of the graph. Its width is the largest cut value below
a node. The mim-width of the graph is the minimum of these widths. The empty
graph has width $0$.
-/

namespace Lax528502.MimWidth

open Lax183560

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Pairs are oriented from the cut side to its complement. Between the two
endpoint sets, the only edges are the matching pairs themselves. -/
structure InducedMatching (G : SimpleGraph V) (X : Finset V) (M : Finset (V × V)) : Prop where
  sides : ∀ e ∈ M, e.1 ∈ X ∧ e.2 ∉ X
  induced : ∀ e ∈ M, ∀ f ∈ M, G.Adj e.1 f.2 ↔ e = f

/-- The largest induced matching across a cut. -/
noncomputable def cutMim (G : SimpleGraph V) (X : Finset V) : ℕ := by
  classical
  exact (Finset.univ.filter (InducedMatching G X)).sup Finset.card

/-- A branch decomposition of width at most the specified bound. The empty
tree is available precisely when the vertex type is empty. -/
def Decomposes (G : SimpleGraph V) (k : ℕ) : Option (BranchDecompositions.BinaryTree V) → Prop
  | none => IsEmpty V
  | some T => T.Valid Finset.univ ∧ T.cutWidth (cutMim G) ≤ k

/-- The leaves of the branch tree are the vertices of G and every cut has
mim-width at most the stated bound. The empty graph has an empty tree. -/
abbrev IsBranchDecompositionOfWidthAtMost (G : SimpleGraph V) (T : Option (BranchDecompositions.BinaryTree V))
    (widthAtMost : ℕ) : Prop := Decomposes G widthAtMost T

/-- The minimum width of a branch decomposition. -/
noncomputable def mimWidth (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ T, Decomposes G k T}

/-- Prefix notation for a branch tree. A fork is 0 and a leaf is its
vertex number plus 1. -/
def treeWord {n : ℕ} (order : Fin n ≃ V) : BranchDecompositions.BinaryTree V → List ℕ
  | .leaf v => [(order.symm v).val + 1]
  | .fork l r => 0 :: treeWord order l ++ treeWord order r

/-- The empty list represents the empty decomposition. -/
def encode {n : ℕ} (order : Fin n ≃ V) (T : Option (BranchDecompositions.BinaryTree V)) : List ℕ :=
  T.elim [] (treeWord order)

end Lax528502.MimWidth
