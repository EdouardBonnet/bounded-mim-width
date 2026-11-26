import Lax528502Proofs.TreeTopology

namespace Lax528502Proofs.TreeNodeGraph

open Lax528502 Lax528502.TreeBags Lax528502Proofs.TreeTopology

variable {V : Type}

abbrev Node (r : AuxiliaryTree.Tree V) := {s // s ∈ subtrees r}

def graph (r : AuxiliaryTree.Tree V) : SimpleGraph (Node r) where
  Adj a b := b.val ∈ children a.val ∨ a.val ∈ children b.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => (Nat.lt_irrefl _) (child_size (h.elim id id))⟩

private def arcs (r : AuxiliaryTree.Tree V) : List (AuxiliaryTree.Tree V × AuxiliaryTree.Tree V) :=
  (subtrees r).flatMap fun s => (children s).map (s, ·)

private theorem mem_arc {r : AuxiliaryTree.Tree V} {p : AuxiliaryTree.Tree V × AuxiliaryTree.Tree V} :
    p ∈ arcs r ↔ p.1 ∈ subtrees r ∧ p.2 ∈ children p.1 := by
  rcases p with ⟨a,b⟩
  simp [arcs]

private theorem arc_count (r : AuxiliaryTree.Tree V) : (arcs r).length + 1 = (subtrees r).length := by
  induction r <;> simp_all [arcs, subtrees, children, List.flatMap_append] <;> omega

private theorem reaches_descendant (r s : AuxiliaryTree.Tree V) (hs : s ∈ subtrees r) :
    ∀ {x} (hx : x ∈ subtrees s),
      (graph r).Reachable ⟨s,hs⟩ ⟨x,desc_trans r hs hx⟩ := by
  induction s using induction_children with
  | step s ih =>
    intro x hx
    rcases mem_subtrees.mp hx with rfl | ⟨c,hc,hx⟩
    · exact .refl _
    · have hr := desc_trans r hs (child_mem hc)
      have edge : (graph r).Adj ⟨s,hs⟩ ⟨c,hr⟩ := .inl hc
      exact edge.reachable.trans (ih c hc hr hx)

private theorem connected (r : AuxiliaryTree.Tree V) : (graph r).Connected := by
  apply (graph r).connected_iff_exists_forall_reachable.mpr
  exact ⟨⟨r,self_mem _⟩, fun x => reaches_descendant r r (self_mem _) x.property⟩

private def arcEdge (r : AuxiliaryTree.Tree V) (i : Fin (arcs r).length) : (graph r).edgeSet :=
  let pair := (arcs r).get i
  let h := mem_arc.mp ((arcs r).get_mem i)
  let x : Node r := ⟨pair.1, h.1⟩
  let y : Node r := ⟨pair.2, desc_trans r h.1 (child_mem h.2)⟩
  ⟨s(x,y), (graph r).mem_edgeSet.mpr (.inl h.2)⟩

private theorem pair_in_image {r : AuxiliaryTree.Tree V} {x y : Node r}
    (hc : y.val ∈ children x.val) : ∃ i, (arcEdge r i).val = s(x,y) := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp ((mem_arc (r := r) (p := (x.val,y.val))).mpr ⟨x.property,hc⟩)
  refine ⟨i, Sym2.eq_iff.mpr (.inl ⟨?_,?_⟩)⟩
  · exact Subtype.ext (congrArg Prod.fst hi)
  · exact Subtype.ext (congrArg Prod.snd hi)

private theorem edge_surjective (r : AuxiliaryTree.Tree V) : Function.Surjective (arcEdge r) := by
  intro e
  obtain ⟨x, y, hxy⟩ : ∃ x y, e.val = s(x,y) :=
    Sym2.inductionOn e.val fun a b => ⟨a,b,rfl⟩
  have hmem := e.property
  rw [hxy, (graph r).mem_edgeSet] at hmem
  rcases hmem with h | h
  · obtain ⟨i, hi⟩ := pair_in_image h
    exact ⟨i, Subtype.ext (hi.trans hxy.symm)⟩
  · obtain ⟨i, hi⟩ := pair_in_image h
    exact ⟨i, Subtype.ext (hi.trans (Sym2.eq_swap.trans hxy.symm))⟩

/-- Preorder indexes the nodes without repetition when the leaves are distinct. -/
noncomputable def enumeration (r : AuxiliaryTree.Tree V) (hn : (subtrees r).Nodup) :
    Fin (subtrees r).length ≃ Node r :=
  Equiv.ofBijective (fun i => ⟨(subtrees r).get i, (subtrees r).get_mem i⟩)
    ⟨fun _ _ h => List.nodup_iff_injective_get.mp hn (congrArg Subtype.val h),
     fun x => by
       obtain ⟨i, hi⟩ := List.mem_iff_get.mp x.property
       exact ⟨i, Subtype.ext hi⟩⟩

/-- The preorder node graph is connected, and its listed parent-child edges
number one fewer than its nodes. Hence it is a tree. -/
theorem isTree (r : AuxiliaryTree.Tree V) (hn : (subtrees r).Nodup) : (graph r).IsTree := by
  let e := enumeration r hn
  let _ := Fintype.ofEquiv _ e
  have count := Nat.card_le_card_of_surjective _ (edge_surjective r)
  rw [Nat.card_fin] at count
  have nodes_count := Nat.card_congr e.symm
  rw [Nat.card_fin] at nodes_count
  have con := connected r
  apply (graph r).isTree_iff_connected_and_card.mpr
  exact ⟨con, Nat.le_antisymm (by have := arc_count r; omega) con.card_vert_le_card_edgeSet_add_one⟩

end Lax528502Proofs.TreeNodeGraph
