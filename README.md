# Graphs of twin-width at most 2 have bounded mim-width

Lax submission `lax-528502` accompanies the manuscript by Édouard Bonnet and Yeonsu Chang. The Lean formalizers are Édouard Bonnet, Yeonsu Chang, and GPT-6.2-Astra max. Run `lax build . --replay` in this folder to check the proofs and generate the annotated PDF.

The polynomial-time claims use `RamPolytime` from `lax-759944`. The time bound depending on $t$ uses the instruction-counted execution relation `RunsTo` from `lax-808846`.

| Paper result | Formal statement |
| --- | --- |
| Theorem 1.1. Every graph of twin-width at most 2 admits a branch decomposition of mim-width at most 8. Given a 2-sequence, one can construct it in polynomial time. | [MimWidthBound](concepts/Lax528502/MimWidthBound.lean) |
| Theorem 4.1. For $t\ge 2$, every graph of twin-width at most 2 with no induced $K_{t,t}$ has tree-independence number at most $84(t-1)$. Given a 2-sequence, one can construct a tree decomposition meeting this bound in $n^{O(t)}$ time. | [TreeIndependenceBound](concepts/Lax528502/TreeIndependenceBound.lean) |
| Theorem 5.2. When the number of colors is part of the input, Minimum Coloring is NP-complete even when a witnessing 2-sequence is supplied. The hardness reduction produces a valid instance on every input. | [MinimumColoring](concepts/Lax528502/MinimumColoring.lean) |

Corollary 3.11 gives polynomial-time algorithms for fixed-$k$ Coloring and 7 optimization problems on the same input representation. [GraphAlgorithms](concepts/Lax528502/GraphAlgorithms.lean)

## Proof status

Lean proves Theorems 1.1, 4.1, and 5.2. For Theorem 1.1, the word RAM computes every auxiliary partition from the input matrices, writes the auxiliary tree in prefix order, and refines that tree to mim-width at most 8. For Theorem 4.1, it enumerates tuples of $4(t-1)+1$ neighbors and writes the tree and bag incidence matrices in preorder. Its instruction count and its word-size requirement satisfy the bounds in the theorem.

For Theorem 5.2, Lean verifies NP membership and derives NP-hardness of disjoint paths on a DAG from Cook–Levin. The reduction writes a colorable graph exactly when the paths exist. Every output includes a contraction sequence of red degree at most 2. Malformed inputs map to a fixed negative instance. The word-RAM program and its polynomial running-time proof cover the entire output, including the equivalence matrix after each merge. [Reduction program](proofs/Lax528502Proofs/ReductionProgram.lean) · [Contraction sequence](proofs/Lax528502Proofs/PlanSequence.lean) · [Disjoint paths](proofs/Lax528502Proofs/DisjointPaths.lean)

For fixed-color decision in Corollary 3.11, Lean proves that each color class has a representative of size at most the cut mim-width. A polynomial-time word RAM combines these representatives on the branch tree and decides colorability, including the empty graph and $k=0$. [Fixed-coloring program](proofs/Lax528502Proofs/FixedColoring.lean)

The 7 optimization algorithms in Corollary 3.11 return optimal vertex sets. The 4 domination algorithms minimize cardinality. Connected Dominating Set and Longest Induced Path use the verified component search from `lax-271696` on a compressed sparse row representation of each auxiliary graph. For Longest Induced Path, the program also tracks vertex degrees truncated at 3 and maximizes the number of vertices on the path. [Domination algorithms](proofs/Lax528502Proofs/DominationAlgorithms.lean) · [Connected domination](proofs/Lax528502Proofs/ConnectedDomination.lean) · [Longest induced path](proofs/Lax528502Proofs/PathProgram.lean) · [Archive component search adapter](proofs/Lax528502Proofs/ArchiveComponents.lean)

For Subset Feedback Vertex Set, the program compares the component counts before and after removing marked vertices and counts edges incident to those vertices. Lean proves that this test accepts exactly the retained sets containing no cycle through a marked vertex. Marking every vertex and maximizing retained weight gives Weighted Feedback Vertex Set for arbitrary nonnegative binary weights. Both programs return the complementary deletion set. [Cycle criterion](proofs/Lax528502Proofs/MarkedCycles.lean) · [Cut certificates](proofs/Lax528502Proofs/FeedbackProfiles.lean) · [Feedback program](proofs/Lax528502Proofs/FeedbackProgram.lean) · [Corollary 3.11](proofs/Lax528502Proofs/GraphAlgorithms.lean)
