import Lax528502.AuxiliaryTree
import Lax808846.Ram

/-!
---
title: Bags of the auxiliary tree
type: lemma
---
Put $K=4(t-1)$. For an internal node with leaf set $X$ and children with
leaf sets $Y$, use the bag $H_X\cup\bigcup_Y I_Y$. Each leaf carries its
own vertex. The labels $H_X\cup I_X$ on the parent edges cover the cuts.
For each graph vertex their occurrences form a connected subtree containing
its leaf. In particular every graph edge has its ends together in a bag.

To compute $H_X$, enumerate subsets of $K+1$ neighbors of each outside
vertex and test independence. The sets $I_X$ then follow by scanning
adjacencies. This constructs the bags in $n^{O(t)}$ time (Section 4).
-/

namespace Lax528502.TreeBags

open AuxiliaryTree Lax228581.Treewidth Lax228581.TwinWidth Lax759944.RamPolytime Lax808846.Ram

variable {V : Type}

/-- Children in the order used to serialize the auxiliary tree. -/
def children : AuxiliaryTree.Tree V → List (AuxiliaryTree.Tree V)
  | .leaf _ => []
  | .two a b => [a,b]
  | .three a b c => [a,b,c]
  | .four a b c d => [a,b,c,d]
  | .five a b c d e => [a,b,c,d,e]

/-- Nodes in preorder. A valid leaf labeling distinguishes all subtrees. -/
def subtrees : AuxiliaryTree.Tree V → List (AuxiliaryTree.Tree V)
  | s@(.leaf _) => [s]
  | s@(.two a b) => s :: subtrees a ++ subtrees b
  | s@(.three a b c) => s :: subtrees a ++ subtrees b ++ subtrees c
  | s@(.four a b c d) => s :: subtrees a ++ subtrees b ++ subtrees c ++ subtrees d
  | s@(.five a b c d e) => s :: subtrees a ++ subtrees b ++ subtrees c ++ subtrees d ++ subtrees e

/-- Use a single node with an empty bag for the empty graph. -/
def nodes : Option (AuxiliaryTree.Tree V) → List (Option (AuxiliaryTree.Tree V))
  | none => [none]
  | some s => (subtrees s).map some

/-- Tree adjacency, expressed on node labels. -/
def adjacent (x y : Option (AuxiliaryTree.Tree V)) : Prop :=
  match x, y with
  | some a, some b => b ∈ children a ∨ a ∈ children b
  | _, _ => False

variable [Fintype V] [DecidableEq V]

/-- The union of the inside labels of the children. -/
noncomputable def childLabels (G : SimpleGraph V) (k : ℕ)
    (cs : List (AuxiliaryTree.Tree V)) : Finset V :=
  (cs.map fun c => ChainCuts.inside G c.support k).foldr (· ∪ ·) ∅

noncomputable def bag (G : SimpleGraph V) (k : ℕ) : Option (AuxiliaryTree.Tree V) → Finset V
  | none => ∅
  | some (.leaf v) => {v}
  | some s => ChainCuts.heavy G s.support k ∪ childLabels G k (children s)

/-- Node positions are the numbering used on the output tape. -/
abbrev Position (h : Option (AuxiliaryTree.Tree V)) := Fin (nodes h).length

/-- The concrete incidence matrices of the tree and its bags in preorder. -/
noncomputable def word {n : ℕ} (order : Fin n ≃ V) (G : SimpleGraph V) (k : ℕ)
    (h : Option (AuxiliaryTree.Tree V)) : List ℕ :=
  let ns := nodes h
  ns.length :: ContractionInput.matrix ns.length ns.length (fun i j => adjacent (ns.get i) (ns.get j)) ++
    ContractionInput.matrix ns.length n (fun i j => order j ∈ bag G k (ns.get i))

/-- The stated bags on the specified tree form a tree decomposition of G. -/
axiom decomposition (G : SimpleGraph V) (t : ℕ) (ht : 2 ≤ t)
    (hfree : TreeIndependence.InducedBicliqueFree G t)
    (h : Option (AuxiliaryTree.Tree V)) (hc : Certified G h) :
    ∃ (D : TreeDecomposition G) (number : Position h ≃ D.Node),
      (∀ i j, D.tree.Adj (number i) (number j) ↔ adjacent ((nodes h).get i) ((nodes h).get j)) ∧
      ∀ i, D.bag (number i) = bag G (4 * (t - 1)) ((nodes h).get i)

/-- Each canonical bag has independence number at most 84(t-1). -/
axiom bag_bound (G : SimpleGraph V) (t : ℕ) (ht : 2 ≤ t)
    (hfree : TreeIndependence.InducedBicliqueFree G t)
    (h : Option (AuxiliaryTree.Tree V)) (hc : Certified G h) (i : Position h) :
    ∀ A ⊆ bag G (4 * (t - 1)) ((nodes h).get i), G.IsIndepSet (A : Set V) →
      A.card ≤ 84 * (t - 1)

/-- Given the polynomial-time auxiliary-tree builder, enumerate independent
sets of size 4(t-1)+1 and write the resulting canonical bags. -/
axiom compute (build : List ℕ → List ℕ) (hb : RamPolytime build) :
    ∃ (p : Program) (c : ℕ), 0 < c ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (order : Fin n ≃ V)
        (G : SimpleGraph V) (S : PartitionSequence G 2) (t : ℕ), 2 ≤ t →
        ∀ h : Option (AuxiliaryTree.Tree V), Certified G h →
          build (ContractionInput.encode order G S) = AuxiliaryTree.encode order h →
          ∀ w, (n+2) ^ (c*t) < 2^w →
            ∃ steps ≤ (n+2) ^ (c*t),
              RunsTo w p (ContractionInput.tape (t :: ContractionInput.encode order G S))
                (word order G (4 * (t-1)) h) steps

end Lax528502.TreeBags
