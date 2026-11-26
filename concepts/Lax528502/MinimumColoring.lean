import Lax528502.ColoringInstances
import Lax429075.Reductions

/-!
---
title: Minimum Coloring is NP-complete at twin-width 2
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

/-- Every output belongs to the class and carries its own 2-sequence. -/
axiom hardness_with_sequence (A : Language) (hA : A ∈ NP) :
    ∃ f : Word → Word, Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧
      ∀ x, f x ∈ wellFormed ∧ (x ∈ A ↔ f x ∈ minimumColoring)

/-- NP-completeness under polynomial many-one reductions. -/
axiom np_complete : NPComplete minimumColoring

end Lax528502.MinimumColoring
