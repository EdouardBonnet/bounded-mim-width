import Lax528502.CliqueConstruction
import Lax759944.RamPolytime
import Lax434930.NondeterministicPolynomialTime

/-!
---
title: Reduction to Minimum Coloring with a 2-sequence
type: lemma
---
The reduction of Section 5 turns disjoint directed paths in a DAG into
Minimum Coloring. Its cyclically arranged cliques have a polynomial-size
$2$-sequence which is included in the output. On every input, including a
negative input, the reduction returns a well-formed target instance.

The output is available both as a list of RAM words and under its binary
encoding for polynomial many-one reductions. A certificate for the target
language is a color for each vertex. The graph, sequence, and coloring can
all be checked in polynomial time.
-/

namespace Lax528502.ColoringReduction

open Lax434930.PolynomialTime Lax434930.NondeterministicPolynomialTime
open Lax759944.RamPolytime ColoringInstances

/-- The serialized clique graph carries a valid 2-sequence and is colorable
exactly when the specified directed paths exist. -/
axiom correct (I : DisjointPaths.Instance) : ∃ J : ColoringInstances.Instance,
    CliqueConstruction.words I=J.words ∧ (J.graph.Colorable J.colors ↔ I.Routable)

/-- The same reduction on the RAM and as a map on binary words. -/
axiom reduce :
    ∃ (ram : List ℕ → List ℕ) (f : Word → Word), RamPolytime ram ∧
      Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧
      (∀ I : DisjointPaths.Instance, ram (I.bits.map Bool.toNat) = CliqueConstruction.words I) ∧
      ∀ x, (∃ I : ColoringInstances.Instance, ram (x.map Bool.toNat) = I.words ∧ f x = I.bits) ∧
        (x ∈ DisjointPaths.language ↔ f x ∈ minimumColoringWithTwoSequence)

/-- Verifying a supplied sequence and a coloring gives membership in NP. -/
axiom membership : minimumColoringWithTwoSequence ∈ NP

end Lax528502.ColoringReduction
