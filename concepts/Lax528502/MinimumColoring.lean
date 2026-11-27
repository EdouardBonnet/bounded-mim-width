import Lax528502.ColoringInstances
import Lax429075.Reductions

/-!
---
title: Minimum Coloring is NP-complete on graphs of twin-width at most 2
type: theorem
---
When $k$ is part of the input, deciding whether $G$ is $k$-colorable is
NP-complete even if a $2$-sequence of $G$ is given (Theorem 5.2). Every
language in NP has a polynomial many-one reduction whose outputs satisfy
the promise on both yes and no instances.
-/

namespace Lax528502.MinimumColoring

open Lax434930.PolynomialTime Lax434930.NondeterministicPolynomialTime
open Lax429075.Reductions ColoringInstances

/-- Minimum Coloring is NP-complete even when the input supplies a 2-sequence. -/
axiom np_complete : NPComplete minimumColoringWithTwoSequence

/-- The reduction supplies a valid 2-sequence on both yes and no instances. -/
axiom hardness_with_sequence (A : Language) (hA : A ∈ NP) :
    PolynomialManyOneReduction A minimumColoringWithTwoSequence (withOutputsIn := validColoringInstances)

end Lax528502.MinimumColoring
