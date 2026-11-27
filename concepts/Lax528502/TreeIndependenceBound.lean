import Lax528502.DecompositionAlgorithms

/-!
---
title: Tree-independence number of induced-biclique-free graphs of twin-width at most 2
type: theorem
---
Let $t\ge 2$. If $G$ has twin-width at most $2$ and contains no induced
$K_{t,t}$, its tree-independence number is at most $84(t-1)$. A word RAM
given $t$, $G$, and a $2$-sequence outputs a tree decomposition with this
bag bound in $n^{O(t)}$ instructions (Theorem 4.1).

One program and one absolute constant serve every $t$ and every graph order
$n$. A word width sufficient to address $(n+2)^{ct}$ cells suffices. The
addition of $2$ includes the cases $n=0$ and $n=1$.
-/

namespace Lax528502.TreeIndependenceBound

open DecompositionAlgorithms Lax228581.TwinWidth Lax228581.Treewidth Lax808846.Ram TreeIndependence

variable {V : Type} [Fintype V] [DecidableEq V]

/-- For t ≥ 2, excluding an induced K_{t,t} bounds the tree-independence number. -/
axiom treeIndependence_le (G : SimpleGraph V) (t : ℕ) (ht : 2 ≤ t)
    (hfree : InducedBicliqueFree G t) (h : HasTwinWidthAtMost G 2) :
    treeIndependenceNumber G ≤ 84 * (t - 1)

/-- Given a 2-sequence, find a tree decomposition with the stated bag bound in time n^{O(t)}. -/
axiom construct :
    ∃ (program : Program) (c : ℕ), 0 < c ∧
      ∀ (I : GraphWithTwoSequence) (t : ℕ), 2 ≤ t → InducedBicliqueFree I.graph t →
        ∃ D : TreeDecomposition I.graph, bagIndependenceNumber D ≤ 84 * (t - 1) ∧
          OutputsTreeDecompositionWithin program I t D ((I.n + 2) ^ (c * t))

end Lax528502.TreeIndependenceBound
