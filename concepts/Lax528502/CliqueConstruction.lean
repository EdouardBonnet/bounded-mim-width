import Lax528502.DisjointPaths
import Lax528502.ColoringGadgets

/-!
---
title: The ordered-clique graph and its contraction sequence
type: lemma
---
The disjoint paths reduction assigns a position to each vertex and each arc,
and one extra position to the dummy vertex. Incoming and outgoing arcs are
processed in topological order by optional exchanges of two positions.
Copies of the ordered cliques align each modified crossing edge with a block
boundary. After deleting the dummy, merge the prefixes of the blocks from
right to left and then contract consecutive blocks (Section 5).
-/

namespace Lax528502.CliqueConstruction

open ColoringGadgets

abbrev Step := EdgePattern ℕ

/-- Exchange p and q optionally, restoring every intermediate position. -/
def exchange (p q : ℕ) : List Step :=
  let moves := (List.range (q - p - 1)).map fun i =>
    EdgePattern.swap (p + i) (p + i + 1)
  moves ++ [.choice (q - 1) q] ++ moves.reverse

structure Plan where
  colors : ℕ
  steps : List Step

/-- Number sources, sinks, and old vertices, add private terminal arcs, and
process the vertices in a topological order. All positions start at 0. -/
def plan (n : ℕ) (arcs terminals : List (ℕ × ℕ)) : Plan :=
  let pairs := terminals.zipIdx
  let old := fun v => 2 * terminals.length + v
  let vertices := pairs.map (fun (_, h) => 2*h) ++ (List.range n).map old ++
    pairs.map (fun (_, h) => 2*h+1)
  let edges := pairs.map (fun ((s,_), h) => (2*h, old s)) ++
    arcs.map (fun (u,v) => (old u, old v)) ++ pairs.map (fun ((_,t), h) => (old t, 2*h+1))
  let indexed := edges.zipIdx
  let transfers := fun v (arcsAtVertex : List ((ℕ × ℕ) × ℕ)) =>
    arcsAtVertex.flatMap fun (_, i) => exchange v (vertices.length + i)
  let route := vertices.flatMap fun v =>
    transfers v (indexed.filter fun ((_,t), _) => t == v) ++
      transfers v (indexed.filter fun ((s,_), _) => s == v)
  let active := vertices.length + edges.length
  let free := (List.range active).filter fun p => !(p < 2 * pairs.length && p % 2 == 1)
  let permute := free.flatMap fun p => (free.filter (p < ·)).flatMap (exchange p)
  let swaps := pairs.map fun (_, h) => EdgePattern.swap (2*h) (2*h+1)
  ⟨active + 1, .copy :: route ++ permute ++ swaps⟩

/-- Insert at least one copy before each operation and at the closing edge.
If the left position is p, the new column has index p+2 modulo m=k−1. -/
def pad (m previous : ℕ) : List Step → List Step
  | [] => List.replicate (m - previous % m) .copy
  | step :: rest =>
    let copies := match step with
      | .copy => 1
      | .swap p _ | .choice p _ => 1 + (p % m + (m - previous % m)) % m
    List.replicate copies .copy ++ step :: pad m (previous + copies + 1) rest

/-- Check the congruence of every special step and of the total column count. -/
def Aligned (m previous : ℕ) : List Step → Prop
  | [] => previous % m = 0
  | .copy :: xs => Aligned m (previous + 1) xs
  | .swap p _ :: xs | .choice p _ :: xs =>
    (previous + 1) % m = (p + 2) % m ∧ Aligned m (previous + 1) xs

/-- Padding places every modified crossing edge at the prescribed block boundary. -/
axiom padding_aligns (m : ℕ) (hm : 0 < m) (previous : ℕ) (ops : List Step) :
    Aligned m previous (pad m previous ops)

/-- Delete the dummy vertex of column 0 and use the vertex numbering C−1. -/
def vertexCount (k : ℕ) (steps : List Step) : ℕ := k * (steps.length + 1) - 1

def graph (k : ℕ) (steps : List Step) : SimpleGraph (Fin (vertexCount k steps)) :=
  let column := fun (v : Fin (vertexCount k steps)) => (v.val + 1) / k
  let position := fun (v : Fin (vertexCount k steps)) => k - 1 - ((v.val + 1) % k)
  let forward := fun u v =>
    (column v = column u + 1 ∧ (steps[column u]?.getD .copy).Edge (position u) (position v)) ∨
    (column u = steps.length ∧ column v = 0 ∧ position u < position v)
  { Adj := fun u v => u ≠ v ∧ (column u = column v ∨ forward u v ∨ forward v u)
    symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.elim (fun e => Or.inl e.symm)
      (fun e => Or.inr e.symm)⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }

/-- The pair (a,b) means that the part represented by b joins the part
represented by a. First grow every block prefix, then merge adjacent blocks. -/
def merges (blockSize blocks : ℕ) : List (ℕ × ℕ) :=
  let grow := (List.range (blockSize - 1)).flatMap fun j =>
    (List.range blocks).reverse.map fun i => (blockSize*i, blockSize*i+j+1)
  grow ++ (List.range (blocks - 1)).map fun i => (0, blockSize*(i+1))

def representative (ms : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  ms.foldl (fun part (a,b) => if part = b then a else part) v

/-- Serialize the graph, followed by the equivalence matrix after every
prefix of the merge list, in the coloring input format. -/
noncomputable def Plan.words (P : Plan) : List ℕ :=
  let k := P.colors
  let steps := pad (k-1) 0 P.steps
  let n := vertexCount k steps
  let ms := merges (k-1) (n / (k-1))
  let partitions := (List.range (ms.length + 1)).flatMap fun i =>
    let rep := representative (ms.take i)
    ContractionInput.matrix n n fun u v => rep u.val = rep v.val
  k :: ContractionInput.graph (Equiv.refl _) (graph k steps) ++ [ms.length] ++ partitions

/-- The graph, color count, and explicit 2-sequence prescribed on a DAG input. -/
noncomputable def words (I : DisjointPaths.Instance) : List ℕ := by
  classical
  let arcs := (List.ofFn fun (u : Fin I.n) => (List.ofFn id).filterMap fun v =>
    if I.arc u v then some (u.val,v.val) else none).flatten
  exact (plan I.n arcs (I.terminals.map fun (s,t) => (s.val,t.val))).words

end Lax528502.CliqueConstruction
