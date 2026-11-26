import Lax528502.MimWidth
import Lax528502.TreeIndependence

/-!
---
title: Covers of a cut by chain graphs
type: lemma
---
A chain subgraph of a cut has nested neighborhoods on one side. If $r$ chain
subgraphs cover all crossing edges, any induced matching across the cut has
size at most $r$.

For the tree-independence bound, put $K=r(t-1)$. Let $H_X$ consist of the
vertices outside $X$ with an independent set of more than $K$ neighbors in
$X$. Let $I_X$ consist of the vertices in $X$ adjacent to an outside vertex
outside $H_X$. The two sets cover the cut. When $G$ excludes an induced
$K_{t,t}$, their independence numbers are at most $K$ and $rK$, respectively
(Lemma 4.2).
-/

namespace Lax528502.ChainCuts

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The neighborhoods of vertices of Y in X are linearly ordered by inclusion. -/
def ChainOn (G : SimpleGraph V) (X Y : Finset V) : Prop :=
  ∀ y ∈ Y, ∀ z ∈ Y,
    (∀ x ∈ X, G.Adj x y → G.Adj x z) ∨ (∀ x ∈ X, G.Adj x z → G.Adj x y)

/-- For each chain and outside vertex, specify its neighbors on the inside. -/
structure Cover (G : SimpleGraph V) (X : Finset V) (r : ℕ) where
  neighbors : Fin r → V → Finset V
  sound : ∀ j v u, u ∈ neighbors j v → u ∈ X ∧ v ∉ X ∧ G.Adj u v
  nested : ∀ j v w, neighbors j v ⊆ neighbors j w ∨ neighbors j w ⊆ neighbors j v
  covers : ∀ u ∈ X, ∀ v ∉ X, G.Adj u v → ∃ j, u ∈ neighbors j v

/-- A cut covered by r chain graphs has induced matching number at most r. -/
axiom cutMim_le {G : SimpleGraph V} {X : Finset V} {r : ℕ}
    (C : Cover G X r) : MimWidth.cutMim G X ≤ r

/-- The outside vertices with a large independent set of neighbors inside. -/
noncomputable def heavy (G : SimpleGraph V) (X : Finset V) (k : ℕ) : Finset V := by
  classical
  exact Xᶜ.filter fun v => ∃ A ⊆ X, G.IsIndepSet (A : Set V) ∧ k < A.card ∧ ∀ a ∈ A, G.Adj a v

/-- Inside endpoints of cut edges with an outside endpoint outside H. -/
noncomputable def inside (G : SimpleGraph V) (X : Finset V) (k : ℕ) : Finset V := by
  classical
  exact X.filter fun u => ∃ v ∉ X, v ∉ heavy G X k ∧ G.Adj u v

/-- The independence bounds for the two sides of the cut cover. -/
axiom independence_bounds {G : SimpleGraph V} {X : Finset V} {r t : ℕ}
    (C : Cover G X r) (ht : 2 ≤ t) (hfree : TreeIndependence.InducedBicliqueFree G t) :
    let K := r * (t - 1)
    (∀ A ⊆ heavy G X K, G.IsIndepSet (A : Set V) → A.card ≤ K) ∧
    (∀ A ⊆ inside G X K, G.IsIndepSet (A : Set V) → A.card ≤ r * K)

end Lax528502.ChainCuts
