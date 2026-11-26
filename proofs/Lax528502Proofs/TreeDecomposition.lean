import Lax528502Proofs.TreeBagPaths
import Lax528502Proofs.TreeNodeGraph

namespace Lax528502Proofs.TreeDecomposition

open Lax528502 Lax528502.AuxiliaryTree Lax528502.TreeBags Lax528502.TreeIndependence
open Lax528502Proofs.TreeTopology Lax528502Proofs.TreeNodeGraph
open Lax228581.Treewidth

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private theorem all_nodes {P : AuxiliaryTree.Tree V → Prop} {r : AuxiliaryTree.Tree V}
    (hc : r.All P) : ∀ x ∈ subtrees r, P x := by
  induction r <;> simp_all [subtrees, Tree.All] <;> grind

private theorem bag_connected (G : SimpleGraph V) (t : ℕ) (ht : 2 ≤ t)
    (hf : InducedBicliqueFree G t) {r : AuxiliaryTree.Tree V} (hc : Certified G (some r))
    (v : V) : ((graph r).induce {i : Node r | v ∈ bag G (4*(t-1)) (some i.val)}).Connected := by
  let k := 4*(t-1)
  let U := {i : Node r | v ∈ bag G k (some i.val)}
  have hv : v ∈ r.support := by rw [show r.support = Finset.univ from hc.1.2]; simp
  have hl := leaf_mem hv
  let base : U := ⟨⟨.leaf v,hl⟩, by simp [U, bag]⟩
  let P := fun (s : AuxiliaryTree.Tree V) => ∀ (hs : s ∈ subtrees r) (hb : v ∈ bag G k (some s)),
    ((graph r).induce U).Reachable base ⟨⟨s,hs⟩,hb⟩
  have seed : P (.leaf v) := fun _ _ => .refl _
  have step : TreeBagPaths.Transmits G k r v P := by
    intro s hs c hc' sb cb
    have cr := desc_trans r hs (child_mem hc')
    have e : ((graph r).induce U).Adj ⟨⟨s,hs⟩,sb⟩ ⟨⟨c,cr⟩,cb⟩ := Or.inl hc'
    exact ⟨fun ps _ _ => (ps hs sb).trans e.reachable, fun pc _ _ => (pc cr cb).trans e.symm.reachable⟩
  have large (s : AuxiliaryTree.Tree V) (hs : s ∈ subtrees r) :=
    (ChainCuts.independence_bounds (all_nodes hc.2 s hs).some ht hf).1
  apply ((graph r).induce U).connected_iff_exists_forall_reachable.mpr
  refine ⟨base, fun x => ?_⟩
  have good := TreeBagPaths.propagate (by dsimp [k]; omega) seed step large r
    (self_mem _) hc.1.1 hv x.val.val x.val.property x.property
  exact good x.val.property x.property

private noncomputable def number (r : AuxiliaryTree.Tree V) (hn : (subtrees r).Nodup) :
    Position (some r) ≃ Node r :=
  (finCongr (by simp [nodes])).trans (enumeration r hn)

omit [Fintype V] [DecidableEq V] in
private theorem get_number (r : AuxiliaryTree.Tree V) (hn : (subtrees r).Nodup)
    (i : Position (some r)) : (nodes (some r)).get i = some (number r hn i).val := by
  change ((subtrees r).map some).get i = some ((subtrees r).get (i.cast (by simp [nodes])))
  exact List.getElem_map some

/--
---
conclusion: Lax528502.TreeBags.decomposition
---
The parent-child graph on preorder nodes is a tree. Inside labels reach down
to their vertex's leaf. Heavy labels reach up to that leaf's branch, where
the sibling inequality connects them to an inside label. These paths connect
the occurrences of each vertex. For an edge, descend until its ends separate,
then use the cut labels to find a bag containing both ends.
-/
theorem decomposition (G : SimpleGraph V) (t : ℕ) (ht : 2 ≤ t) (hf : InducedBicliqueFree G t)
    (h : Option (AuxiliaryTree.Tree V)) (hc : Certified G h) :
    ∃ (D : TreeDecomposition G) (ns : Position h ≃ D.Node),
      (∀ i j, D.tree.Adj (ns i) (ns j) ↔ adjacent ((nodes h).get i) ((nodes h).get j)) ∧
      ∀ i, D.bag (ns i) = bag G (4 * (t - 1)) ((nodes h).get i) := by
  classical
  cases h with
  | none =>
    let _ : IsEmpty V := hc
    let D : TreeDecomposition G := {
      Node := Fin 1
      tree := ⊥
      isTree := ⟨SimpleGraph.connected_bot_iff.mpr ⟨inferInstance,inferInstance⟩, SimpleGraph.isAcyclic_bot⟩
      bag := fun _ => ∅
      vertex_mem_bag := fun v => isEmptyElim v
      edge_mem_bag := fun {v} => isEmptyElim v
      bag_indices_connected := fun v => isEmptyElim v }
    have get_none (i : Position (none : Option (AuxiliaryTree.Tree V))) : (nodes none).get i = none := by
      simpa [nodes] using (nodes (none : Option (AuxiliaryTree.Tree V))).get_mem i
    refine ⟨D, Equiv.refl _, fun i j => ?_, fun i => ?_⟩
    · rw [get_none i, get_none j]; rfl
    · rw [get_none i]; rfl
  | some r =>
    have hn := subtrees_nodup hc.1.1
    let ns := number r hn
    let _ := Fintype.ofEquiv _ (enumeration r hn)
    have full (v : V) : v ∈ r.support := by rw [show r.support = Finset.univ from hc.1.2]; simp
    let D : TreeDecomposition G := {
      Node := Node r
      tree := graph r
      isTree := isTree r hn
      bag := fun x => bag G (4*(t-1)) (some x.val)
      vertex_mem_bag := fun v => ⟨⟨.leaf v, leaf_mem (full v)⟩, by simp [bag]⟩
      edge_mem_bag := fun {u v} e => by
        obtain ⟨s,hs,hm⟩ := TreeBagPaths.edge_bag (k := 4*(t-1)) (by omega) e r hc.1.1 (full u) (full v)
        exact ⟨⟨s,hs⟩, hm⟩
      bag_indices_connected := bag_connected G t ht hf hc }
    refine ⟨D, ns, fun i j => ?_, fun i => ?_⟩
    · rw [get_number r hn i, get_number r hn j]; rfl
    · rw [get_number r hn i]

end Lax528502Proofs.TreeDecomposition
