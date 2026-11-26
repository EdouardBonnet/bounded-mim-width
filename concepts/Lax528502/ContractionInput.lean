import Lax228581.TwinWidth
import Mathlib.Data.List.OfFn

/-!
---
title: Graphs with a supplied contraction sequence
type: definition
---
Number the vertices from $0$ to $n-1$. Write $n$ and the adjacency matrix of
the graph in row order. Append the number of merges and, for each partition
from the singletons to the last partition, its equivalence matrix in the same
order. An entry is $1$ precisely when the two vertices belong to the same part.
There are $n$ such matrices for a nonempty graph and 1 empty matrix for the
empty graph. The input thus has polynomial size in $n$ and does not depend on
a choice of names for the parts.
-/

namespace Lax528502.ContractionInput

open Lax228581.TwinWidth

/-- The incidence matrix of a relation on numbered rows and columns. -/
noncomputable def matrix (m n : ℕ) (R : Fin m → Fin n → Prop) : List ℕ := by
  classical
  exact (List.ofFn fun i => List.ofFn fun j => if R i j then 1 else 0).flatten

/-- The graph alone, as a prefix of an instance with a contraction sequence. -/
noncomputable def graph {V : Type} {n : ℕ} (order : Fin n ≃ V) (G : SimpleGraph V) : List ℕ :=
  n :: matrix n n (fun i j => G.Adj (order i) (order j))

/-- An explicit graph and its supplied partition sequence, in the given vertex order. -/
noncomputable def encode {V : Type} [Fintype V] [DecidableEq V] {n d : ℕ} (order : Fin n ≃ V)
    (G : SimpleGraph V) (S : PartitionSequence G d) : List ℕ :=
  graph order G ++ ([S.stepCount] ++
    (List.range (S.stepCount + 1)).flatMap fun k =>
      matrix n n fun i j => ∃ B ∈ S.partition k, order i ∈ B ∧ order j ∈ B)

/-- The physical input convention of the polynomial-time word RAM. -/
def tape (x : List ℕ) : List ℕ := x.length :: x

end Lax528502.ContractionInput
