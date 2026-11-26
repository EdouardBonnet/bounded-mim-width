import Lax228581.Treewidth
import Lax528502.ContractionInput
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
---
title: Tree-independence number and induced bicliques
type: definition
---
The independence number of a tree decomposition is the largest independence
number of one of its bags. Minimizing over all tree decompositions gives the
tree-independence number. An induced $K_{t,t}$ consists of 2 disjoint
independent sets of size $t$ with all edges between them present.
-/

namespace Lax528502.TreeIndependence

open Lax228581.Treewidth

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Exclusion of an induced complete bipartite graph with both sides of size t. -/
def InducedBicliqueFree (G : SimpleGraph V) (t : ℕ) : Prop :=
  ¬ ∃ A B : Finset V, A.card = t ∧ B.card = t ∧ Disjoint A B ∧
    G.IsIndepSet (A : Set V) ∧ G.IsIndepSet (B : Set V) ∧
    ∀ a ∈ A, ∀ b ∈ B, G.Adj a b

/-- Every independent subset of a bag has at most k vertices. -/
def BagBound {G : SimpleGraph V} (D : TreeDecomposition G) (k : ℕ) : Prop :=
  ∀ i, ∀ A ⊆ D.bag i, G.IsIndepSet (A : Set V) → A.card ≤ k

/-- Minimum over the independence bounds of the decompositions of G. -/
noncomputable def treeIndependenceNumber (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ D : TreeDecomposition G, BagBound D k}

/-- Number of tree nodes, adjacency matrix of the tree, then the node-by-vertex
bag membership matrix. The choice of node numbering belongs to the producer. -/
noncomputable def encode {n m : ℕ} {G : SimpleGraph V} (order : Fin n ≃ V)
    (D : TreeDecomposition G) (nodes : Fin m ≃ D.Node) : List ℕ :=
  m :: ContractionInput.matrix m m (fun i j => D.tree.Adj (nodes i) (nodes j)) ++
    ContractionInput.matrix m n (fun i j => order j ∈ D.bag (nodes i))

end Lax528502.TreeIndependence
