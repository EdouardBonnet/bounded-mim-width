# Graphs of twin-width at most 2 have bounded mim-width

Lax submission `lax-528502` accompanies the manuscript by Édouard Bonnet and Yeonsu Chang. The supplied 2-sequence is encoded as part of each algorithmic input. Run `lax build . --replay` in this folder to check the proofs and generate the annotated PDF.

The polynomial-time claims use `RamPolytime` from `lax-759944`. The time bound depending on $t$ uses the instruction-counted execution relation `RunsTo` from `lax-808846`.

| Paper result | Formal statement |
| --- | --- |
| Theorem 1.1. A polynomial-time word RAM constructs a branch decomposition of mim-width at most 8. | [MimWidthBound](concepts/Lax528502/MimWidthBound.lean) |
| Theorem 4.1. For an induced-$K_{t,t}$-free graph and $t\ge 2$, a word RAM constructs a tree decomposition of bag independence number at most $84(t-1)$ in $n^{O(t)}$ time. | [TreeIndependenceBound](concepts/Lax528502/TreeIndependenceBound.lean) |
| Theorem 5.2. Minimum Coloring is NP-complete with the number of colors in the input. Every output of the hardness reduction carries a 2-sequence. | [MinimumColoring](concepts/Lax528502/MinimumColoring.lean) |

Corollary 3.11 gives polynomial-time algorithms for fixed-$k$ Coloring and 7 optimization problems on the same input representation. [GraphAlgorithms](concepts/Lax528502/GraphAlgorithms.lean)

## Proof status

Lean proves Theorem 1.1, including the polynomial-time word RAM that constructs the branch decomposition. It computes every auxiliary partition from the input matrices, writes the auxiliary tree in prefix order, and refines that tree to mim-width at most 8. The structural part of Theorem 4.1, including the bound on the independence number of every bag, also has a complete proof. The following algorithmic and complexity claims are open.

| Where used | Claims requiring proofs |
| --- | --- |
| Theorem 4.1 | A RAM program computes the bags in the stated time. [TreeBags](concepts/Lax528502/TreeBags.lean) |
| Theorem 5.2 | The ordered-clique construction gives a correct polynomial-time reduction, the target language is in NP, and the source disjoint paths problem is NP-complete. [ColoringReduction](concepts/Lax528502/ColoringReduction.lean) · [DisjointPaths](concepts/Lax528502/DisjointPaths.lean) |
| Corollary 3.11 | The cited algorithms for fixed-color decision and optimization run in polynomial time given a branch decomposition of bounded mim-width. [BoundedMimAlgorithms](concepts/Lax528502/BoundedMimAlgorithms.lean) |
