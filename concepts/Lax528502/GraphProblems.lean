import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
---
title: Domination, feedback vertex sets, and induced paths
type: definition
---
The objectives are minimum cardinality for domination and subset feedback
vertex set, minimum total weight for weighted feedback vertex set, and
maximum number of vertices for induced paths. An optimum is returned as a
vertex set. Weights and the set of marked vertices are part of the input.
-/

namespace Lax528502.GraphProblems

/-- The optimization problems and their additional instance data. Weights are
nonnegative integers in binary. A subset feedback vertex set hits every cycle
that visits a marked vertex. -/
inductive Problem (n : ℕ)
  | dominating | totalDominating | independentDominating | connectedDominating
  | weightedFeedback (weight : Fin n → ℕ)
  | subsetFeedback (marked : Finset (Fin n))
  | longestInducedPath

/-- Membership bits in vertex order. -/
def incidence {n : ℕ} (S : Finset (Fin n)) : List ℕ :=
  List.ofFn fun i => if i ∈ S then 1 else 0

/-- Problem tag and data following the graph and its sequence. -/
def Problem.words {n : ℕ} : Problem n → List ℕ
  | .dominating => [0]
  | .totalDominating => [1]
  | .independentDominating => [2]
  | .connectedDominating => [3]
  | .weightedFeedback w => 4 :: List.ofFn w
  | .subsetFeedback marked => 5 :: incidence marked
  | .longestInducedPath => [6]

def Dominates {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ v, v ∈ S ∨ ∃ u ∈ S, G.Adj u v

/-- The set can be ordered as a path with no chords. -/
def InducesPath {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∃ p : List (Fin n), p ≠ [] ∧ p.Nodup ∧ p.toFinset = S ∧
    ∀ i j : Fin p.length, G.Adj (p.get i) (p.get j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val

def Problem.Feasible {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    Problem n → Prop
  | .dominating => Dominates G S
  | .totalDominating => ∀ v, ∃ u ∈ S, G.Adj u v
  | .independentDominating => Dominates G S ∧ G.IsIndepSet (S : Set (Fin n))
  | .connectedDominating => Dominates G S ∧ (G.induce (S : Set (Fin n))).Connected
  | .weightedFeedback _ => (G.induce {v | v ∉ S}).IsAcyclic
  | .subsetFeedback marked =>
      ∀ v, ∀ p : G.Walk v v, p.IsCycle → (∃ u ∈ p.support, u ∈ marked) →
        ∃ u ∈ p.support, u ∈ S
  | .longestInducedPath => InducesPath G S

/-- Compare two feasible vertex sets according to the selected objective. -/
def Problem.AtLeastAsGood {n : ℕ} (S T : Finset (Fin n)) : Problem n → Prop
  | .weightedFeedback w => S.sum w ≤ T.sum w
  | .longestInducedPath => T.card ≤ S.card
  | _ => S.card ≤ T.card

/-- Output 0 if infeasible, or 1 and the membership vector of an optimum. -/
def Problem.Answer {n : ℕ} (P : Problem n) (G : SimpleGraph (Fin n)) (out : List ℕ) : Prop :=
  (out = [0] ∧ ¬ ∃ S, P.Feasible G S) ∨
    ∃ S, out = 1 :: incidence S ∧ P.Feasible G S ∧
      ∀ T, P.Feasible G T → P.AtLeastAsGood S T

/-- Frame a graph instance and its accompanying problem data. -/
def input {n : ℕ} (x : List ℕ) (P : Problem n) : List ℕ := x.length :: x ++ P.words

end Lax528502.GraphProblems
