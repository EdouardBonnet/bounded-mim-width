import Lax528502.ColoringInstances
import Lax429075.Reductions
import Mathlib.Data.List.Chain

/-!
---
title: Vertex-disjoint paths in directed acyclic graphs
type: theorem
---
Given an acyclic digraph and a list of ordered pairs of distinct terminals,
decide whether there are pairwise vertex-disjoint directed paths joining the
prescribed pairs. The number of pairs is part of the input. This problem is
NP-complete by Ganian, Hliněný, Kneis, Langer, Obdržálek, and Rossmanith,
Theorem 4.8(b). The vertices below are numbered in a topological order.
-/

namespace Lax528502.DisjointPaths

open Lax434930.PolynomialTime Lax429075.Reductions

structure Instance where
  n : ℕ
  arc : Fin n → Fin n → Prop
  forward : ∀ u v, arc u v → u < v
  terminals : List (Fin n × Fin n)
  nonempty : terminals ≠ []
  distinct : (terminals.flatMap fun p => [p.1, p.2]).Nodup

/-- The order and arc matrix, then the count of terminal pairs and the pairs. -/
noncomputable def Instance.bits (I : Instance) : Word :=
  ColoringInstances.binary (I.n :: ContractionInput.matrix I.n I.n I.arc ++
    [I.terminals.length] ++ I.terminals.flatMap fun (s, t) => [s.val, t.val])

def Instance.Routable (I : Instance) : Prop :=
  ∃ paths : Fin I.terminals.length → List (Fin I.n),
    (∀ i, (paths i).head? = some (I.terminals.get i).1 ∧
      (paths i).getLast? = some (I.terminals.get i).2 ∧ (paths i).IsChain I.arc) ∧
    ∀ i j, i ≠ j → Disjoint (paths i).toFinset (paths j).toFinset

def language : Language := {w | ∃ I : Instance, I.bits = w ∧ I.Routable}

/-- The source problem for the coloring reduction. -/
axiom np_complete : NPComplete language

end Lax528502.DisjointPaths
