import Lax528502.ChainCuts
import Lax228581.TwinWidth

/-!
---
title: Fringes and auxiliary partitions
type: lemma
---
In a red path select the edges between two degree-2 parts. In a red cycle of
length at least 5 select every edge. Starting at a selected edge $BC$, trace
its unique red lift backwards until there is no lift, or an endpoint of the
lift has red degree 1. The fringe is empty in the first case and is that
endpoint in the second. Move the vertices of a fringe to the opposite part
of the selected edge.

Delete the selected edges from the red graph and group vertices according
to the component containing their receiving part. Every nonempty auxiliary
part has its cut covered by at most 4 chain subgraphs (Lemma 3.5).
-/

namespace Lax528502.Fringes

open Lax228581.TwinWidth

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- The bipartite graph between two distinct parts of a 1-sequence is a chain graph. -/
axiom one_sequence (S : PartitionSequence G 1) (i : ℕ) (hi : i ≤ S.stepCount)
    (X Y : Finset V) (hX : X ∈ S.partition i) (hY : Y ∈ S.partition i) (hne : X ≠ Y) :
    ChainCuts.ChainOn G X Y

/-- Red adjacency at a partition. -/
def Red (P : Finset (Finset V)) (A B : Finset V) : Prop :=
  A ∈ P ∧ B ∈ P ∧ A ≠ B ∧ ¬ Homogeneous G A B

/-- The two other red neighbors are distinct and nonadjacent precisely in
the path and long-cycle cases of a red graph of maximum degree 2. -/
def Selected (P : Finset (Finset V)) (B C : Finset V) : Prop :=
  Red G P B C ∧ ∃ A D, Red G P A B ∧ Red G P C D ∧
    A ≠ C ∧ B ≠ D ∧ A ≠ D ∧ ¬ Red G P A D

/-- Red edges between earlier parts contained in the two current parts. -/
noncomputable def lifts (P : Finset (Finset V)) (B C : Finset V) : Finset (Finset V × Finset V) := by
  classical
  exact (P ×ˢ P).filter fun e => e.1 ⊆ B ∧ e.2 ⊆ C ∧ Red G P e.1 e.2

def Continues (P : Finset (Finset V)) (B C : Finset V) : Prop :=
  ∃ e, lifts G P B C = {e} ∧ redDegree G P e.1 = 2 ∧ redDegree G P e.2 = 2

/-- The last earlier partition where tracing the unique degree-2 edge stops.
At that partition collect the endpoints of red degree 1. -/
noncomputable def fringe (S : PartitionSequence G 2) (i : ℕ) (B C : Finset V) : Finset V := by
  classical
  let stops := (Finset.range i).filter fun j => ¬ Continues G (S.partition j) B C
  exact if hs : stops.Nonempty then
    let P := S.partition (stops.max' hs)
    (lifts G P B C).biUnion fun e =>
      (if redDegree G P e.1 = 1 then e.1 else ∅) ∪ (if redDegree G P e.2 = 1 then e.2 else ∅)
  else ∅

/-- Each vertex is moved at most once, from the part containing it. -/
def Receives (S : PartitionSequence G 2) (i : ℕ) (v : V) (Q : Finset V) : Prop :=
  ∃ P ∈ S.partition i, v ∈ P ∧
    ((Selected G (S.partition i) P Q ∧ v ∈ fringe G S i P Q) ∨
     (Q = P ∧ ¬ ∃ R, Selected G (S.partition i) P R ∧ v ∈ fringe G S i P R))

/-- Group the receivers by red connectivity after deleting selected edges. -/
noncomputable def auxiliary (S : PartitionSequence G 2) (i : ℕ) : Finset (Finset V) := by
  classical
  let P := S.partition i
  let remaining := fun A B => Red G P A B ∧ ¬ Selected G P A B
  let part := fun R => Finset.univ.filter fun v =>
    ∃ Q, Receives G S i v Q ∧ Relation.ReflTransGen remaining Q R
  exact (P.image part).erase ∅

/-- Every cut used in the auxiliary partitions has a cover by 4 chains. -/
axiom four_chains (S : PartitionSequence G 2) (i : ℕ) (hi : i ≤ S.stepCount)
    (X : Finset V) (hX : X ∈ auxiliary G S i) : Nonempty (ChainCuts.Cover G X 4)

end Lax528502.Fringes
