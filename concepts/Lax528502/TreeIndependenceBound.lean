import Lax528502.TreeIndependence
import Lax808846.Ram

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

open Lax228581.TwinWidth Lax228581.Treewidth Lax808846.Ram TreeIndependence

/-- A single program constructs a tree and its bags in time n to an exponent
linear in t. The word-width threshold is fixed by the input parameters. -/
axiom construct :
    ∃ (program : Program) (c : ℕ), 0 < c ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (order : Fin n ≃ V)
        (G : SimpleGraph V) (S : PartitionSequence G 2) (t : ℕ),
        2 ≤ t → InducedBicliqueFree G t →
        ∀ w : ℕ, (n + 2) ^ (c * t) < 2 ^ w →
          ∃ (D : TreeDecomposition G) (m : ℕ) (nodes : Fin m ≃ D.Node)
            (steps : ℕ), BagBound D (84 * (t - 1)) ∧ steps ≤ (n + 2) ^ (c * t) ∧
              RunsTo w program (ContractionInput.tape (t :: ContractionInput.encode order G S))
                (TreeIndependence.encode order D nodes) steps

/-- Excluding an induced biclique bounds the independence number of the bags. -/
axiom treeIndependence_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (t : ℕ) (ht : 2 ≤ t) (hfree : InducedBicliqueFree G t) (h : HasTwinWidthAtMost G 2) :
    treeIndependenceNumber G ≤ 84 * (t - 1)

end Lax528502.TreeIndependenceBound
