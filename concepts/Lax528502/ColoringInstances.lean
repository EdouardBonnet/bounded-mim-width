import Lax528502.ContractionInput
import Lax434930.PolynomialTime
import Lax759944.BinaryWordEncoding
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
---
title: Minimum Coloring with a witnessing 2-sequence
type: definition
---
An instance consists of a graph $G$, a positive integer $k$, and a valid
$2$-sequence of $G$. It is accepted if $G$ has a proper $k$-coloring.
The binary language contains exactly the encodings of accepted instances.
The promise consists of the encodings of all instances, including negative ones.
-/

namespace Lax528502.ColoringInstances

open Lax228581.TwinWidth Lax434930.PolynomialTime Lax759944.BinaryWordEncoding

/-- Write the RAM binary encoding over 2 symbols. A separator is 1, a zero
digit is 00, and a one digit is 01. These codewords form a prefix code. -/
def binary (words : List ℕ) : Word :=
  (encode words).flatMap fun s => match s with
    | .separator => [true]
    | .zero => [false, false]
    | .one => [false, true]

structure Instance where
  n : ℕ
  graph : SimpleGraph (Fin n)
  sequence : PartitionSequence graph 2
  colors : ℕ
  positive : 0 < colors

noncomputable def Instance.words (I : Instance) : List ℕ :=
  I.colors :: ContractionInput.encode (Equiv.refl _) I.graph I.sequence

noncomputable def Instance.bits (I : Instance) : Word := binary I.words

def wellFormed : Language := {w | ∃ I : Instance, I.bits = w}

def minimumColoring : Language :=
  {w | ∃ I : Instance, I.bits = w ∧ I.graph.Colorable I.colors}

end Lax528502.ColoringInstances
