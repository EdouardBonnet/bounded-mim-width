import Lax528502.ContractionInput
import Lax528502.GraphProblems
import Lax528502.MimWidth
import Lax528502.TreeIndependence
import Lax759944.RamPolytime
import Lax808846.Ram

/-!
---
title: Computing decompositions from a given 2-sequence
type: definition
---
A graph with a given $2$-sequence comes with a numbering of its vertices.
A branch-decomposition algorithm returns its tree in that numbering. A
tree-decomposition algorithm also chooses a numbering of the bags and writes
the tree and its bags. A time bound of $B$ instructions applies at every word
width large enough to address $B$.
-/

namespace Lax528502.DecompositionAlgorithms

open Lax183560 Lax228581.TwinWidth Lax228581.Treewidth
open Lax759944.RamPolytime Lax808846.Ram

/-- A finite graph, its vertex numbering, and a witnessing contraction sequence. -/
structure GraphWithTwoSequence where
  Vertex : Type
  [finiteVertices : Fintype Vertex]
  [decidableVertices : DecidableEq Vertex]
  n : ℕ
  order : Fin n ≃ Vertex
  graph : SimpleGraph Vertex
  sequence : PartitionSequence graph 2

attribute [instance] GraphWithTwoSequence.finiteVertices GraphWithTwoSequence.decidableVertices

/-- Present a graph and its supplied sequence in the given vertex order. -/
def GraphWithTwoSequence.of {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
    (order : Fin n ≃ V) (G : SimpleGraph V) (S : PartitionSequence G 2) : GraphWithTwoSequence :=
  { Vertex := V, n := n, order := order, graph := G, sequence := S }

/-- A numbered graph and its sequence on the RAM input. -/
noncomputable def GraphWithTwoSequence.input (I : GraphWithTwoSequence) : List ℕ :=
  ContractionInput.encode I.order I.graph I.sequence

/-- A word-RAM algorithm with a verified polynomial running time. -/
structure PolynomialTimeAlgorithm where
  run : List ℕ → List ℕ
  polynomialTime : RamPolytime run

/-- Return the indicated branch tree, using the vertex numbers of the input. -/
def PolynomialTimeAlgorithm.OutputsBranchDecomposition (algorithm : PolynomialTimeAlgorithm)
    (I : GraphWithTwoSequence) (T : Option (BranchDecompositions.BinaryTree I.Vertex)) : Prop :=
  algorithm.run I.input = MimWidth.encode I.order T

/-- Return the same tree and bags at every word width that can address the
instruction budget. The output includes the complete tree and bag incidence matrices. -/
def OutputsTreeDecompositionWithin (program : Program) (I : GraphWithTwoSequence) (t : ℕ)
    (D : TreeDecomposition I.graph) (budget : ℕ) : Prop :=
  ∃ (m : ℕ) (nodes : Fin m ≃ D.Node), ∀ w : ℕ, budget < 2 ^ w →
    ∃ steps ≤ budget, RunsTo w program (ContractionInput.tape (t :: I.input))
      (TreeIndependence.encode I.order D nodes) steps

/-- Decide the proposition with a single Boolean answer on the given input. -/
def PolynomialTimeAlgorithm.Decides (algorithm : PolynomialTimeAlgorithm)
    (input : List ℕ) (proposition : Prop) : Prop :=
  ∃ answer : Bool, algorithm.run input = [answer.toNat] ∧ (answer = true ↔ proposition)

/-- Return an optimal vertex set for the requested problem or report infeasibility. -/
def PolynomialTimeAlgorithm.FindsOptimum (algorithm : PolynomialTimeAlgorithm)
    {n : ℕ} (problem : GraphProblems.Problem n) (G : SimpleGraph (Fin n))
    (graphInput : List ℕ) : Prop :=
  problem.Answer G (algorithm.run (GraphProblems.input graphInput problem))

/-- A graph already numbered by the vertices of its contraction sequence. -/
noncomputable def numberedSequenceInput {n : ℕ} {G : SimpleGraph (Fin n)}
    (sequence : PartitionSequence G 2) : List ℕ :=
  ContractionInput.encode (Equiv.refl _) G sequence

/-- A guarantee on every input whose graph and computed branch decomposition
have the stated width. Auxiliary problem data may follow the graph. -/
def GivenBranchDecomposition (width : ℕ) (branch : PolynomialTimeAlgorithm)
    (guarantee : ∀ {n : ℕ}, SimpleGraph (Fin n) → List ℕ → Prop) : Prop :=
  ∀ (x : List ℕ) (n : ℕ) (G : SimpleGraph (Fin n)) (T : Option (BranchDecompositions.BinaryTree (Fin n))),
    (ContractionInput.graph (Equiv.refl _) G).IsPrefix x →
    branch.run x = MimWidth.encode (Equiv.refl _) T →
    MimWidth.IsBranchDecompositionOfWidthAtMost G T width → guarantee G x

end Lax528502.DecompositionAlgorithms
