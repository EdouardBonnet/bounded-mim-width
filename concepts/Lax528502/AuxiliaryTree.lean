import Lax528502.ChainCuts
import Lax759944.RamPolytime

/-!
---
title: The auxiliary tree of a 2-sequence
type: lemma
---
Move each fringe of a red edge to the neighboring part, then group the parts
in the red components left after deleting the selected edges. The resulting
partitions refine one another. Suppressing repetitions gives a rooted tree.
Its internal nodes have between 2 and 5 children. Every cut below a node is
covered by at most 4 chain subgraphs (Lemmas 3.5, 3.7, 3.9, and 3.10).

In the prefix encoding, an original fork has tag $0$ and a fork added to
write a node with more than 2 children has tag $1$. A leaf with vertex
number $v$ is written as $v+2$. Contracting the added forks recovers the
auxiliary tree.
-/

namespace Lax528502.AuxiliaryTree

open Lax183560 Lax228581.TwinWidth Lax759944.RamPolytime

inductive Tree (V : Type)
  | leaf (v : V)
  | two (a b : Tree V)
  | three (a b c : Tree V)
  | four (a b c d : Tree V)
  | five (a b c d e : Tree V)

variable {V : Type}

open BranchDecompositions.BinaryTree in
/-- Resolve every node into binary forks. At a node with 5 children, the
parent edge and the first child form one of the 3 pairs of incident edges. -/
def Tree.refine : Tree V → BranchDecompositions.BinaryTree V
  | .leaf v => .leaf v
  | .two a b => fork a.refine b.refine
  | .three a b c => fork a.refine (fork b.refine c.refine)
  | .four a b c d => fork (fork a.refine b.refine) (fork c.refine d.refine)
  | .five a b c d e => fork a.refine (fork (fork b.refine c.refine) (fork d.refine e.refine))

/-- The vertices below the root of this subtree. -/
def Tree.support [DecidableEq V] (h : Tree V) : Finset V := h.refine.leaves.toFinset

/-- A predicate holds below every node, including the root. -/
def Tree.All (P : Tree V → Prop) : Tree V → Prop
  | h@(.leaf _) => P h
  | h@(.two a b) => P h ∧ a.All P ∧ b.All P
  | h@(.three a b c) => P h ∧ a.All P ∧ b.All P ∧ c.All P
  | h@(.four a b c d) => P h ∧ a.All P ∧ b.All P ∧ c.All P ∧ d.All P
  | h@(.five a b c d e) => P h ∧ a.All P ∧ b.All P ∧ c.All P ∧ d.All P ∧ e.All P

/-- A hierarchy of the vertex set together with the 4-chain property at each cut. -/
def Certified [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Option (Tree V) → Prop
  | none => IsEmpty V
  | some h => h.refine.Valid Finset.univ ∧ h.All fun s => Nonempty (ChainCuts.Cover G s.support 4)

def Tree.word {n : ℕ} (order : Fin n ≃ V) : Tree V → List ℕ
  | .leaf v => [(order.symm v).val + 2]
  | .two a b => 0 :: a.word order ++ b.word order
  | .three a b c => 0 :: a.word order ++ [1] ++ b.word order ++ c.word order
  | .four a b c d => [0, 1] ++ a.word order ++ b.word order ++ [1] ++ c.word order ++ d.word order
  | .five a b c d e =>
      0 :: a.word order ++ [1, 1] ++ b.word order ++ c.word order ++ [1] ++ d.word order ++ e.word order

def encode {n : ℕ} (order : Fin n ≃ V) (h : Option (Tree V)) : List ℕ :=
  h.elim [] (Tree.word order)

/-- Construct the auxiliary tree in polynomial time from the 2-sequence. -/
axiom construct :
    ∃ build : List ℕ → List ℕ, RamPolytime build ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (order : Fin n ≃ V)
        (G : SimpleGraph V) (S : PartitionSequence G 2),
        ∃ h, Certified G h ∧ build (ContractionInput.encode order G S) = encode order h

end Lax528502.AuxiliaryTree
