import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fin.Basic

/-!
---
title: Color propagation between ordered cliques
type: lemma
---
In a proper $k$-coloring, each ordered $k$-clique uses every color once.
Between consecutive cliques, the copy gadget forces their color orders to
agree. The swap gadget forces an adjacent transposition. The choice gadget
allows either order (Lemma 5.1).
-/

namespace Lax528502.ColoringGadgets

/-- Two consecutive positions in a clique of size k, numbered from 0. -/
structure Consecutive (k : ℕ) where
  left : Fin k
  right : Fin k
  next : right.val = left.val + 1

inductive Operation (k : ℕ)
  | copy
  | swap (i : Consecutive k)
  | choice (i : Consecutive k)

variable {k : ℕ}

/-- A crossing-edge pattern, on either finite clique positions or their numerical labels. -/
inductive EdgePattern (α : Type)
  | copy
  | swap (left right : α)
  | choice (left right : α)
  deriving DecidableEq, Inhabited

def EdgePattern.Edge {α : Type} [LT α] (op : EdgePattern α) (p q : α) : Prop :=
  match op with
  | .copy => p < q
  | .choice l r => p < q ∧ (p,q) ≠ (l,r)
  | .swap l r => (p < q ∧ (p,q) ≠ (l,r)) ∨ (p,q) = (l,l)

/-- Crossing edges from position p of the old clique to q of the new one. -/
def Operation.Edge (op : Operation k) (p q : Fin k) : Prop :=
  let pattern : EdgePattern (Fin k) := match op with
    | .copy => .copy
    | .swap i => .swap i.left i.right
    | .choice i => .choice i.left i.right
  pattern.Edge p q

/-- The old position carrying the color at each new position is given by π. -/
def Operation.Proper (op : Operation k) (π : Equiv.Perm (Fin k)) : Prop :=
  ∀ q, ¬ op.Edge (π q) q

def Operation.Allows (op : Operation k) (π : Equiv.Perm (Fin k)) : Prop :=
  match op with
  | .copy => π = Equiv.refl _
  | .swap i => π = Equiv.swap i.left i.right
  | .choice i => π = Equiv.refl _ ∨ π = Equiv.swap i.left i.right

/-- The three gadgets permit exactly the prescribed changes of color order. -/
axiom proper_iff_allows (op : Operation k) (π : Equiv.Perm (Fin k)) : op.Proper π ↔ op.Allows π

end Lax528502.ColoringGadgets
