import Lax528502.AuxiliaryTree

/-!
---
title: Resolving the auxiliary tree into a branch decomposition
type: lemma
---
An auxiliary node has degree at most 6. Partition its incident edges into
groups of size at most 2 and attach the groups to a central node. Each new
cut has one side equal to the union of at most 2 old sides. Its induced
matching number is at most $4+4=8$.
-/

namespace Lax528502.BinaryRefinement

open AuxiliaryTree

axiom width_le_eight {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (h : Option (AuxiliaryTree.Tree V)) (hc : Certified G h) :
    MimWidth.Decomposes G 8 (h.map AuxiliaryTree.Tree.refine)

end Lax528502.BinaryRefinement
