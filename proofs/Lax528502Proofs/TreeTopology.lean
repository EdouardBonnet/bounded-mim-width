import Lax528502.TreeBags
import Mathlib.Data.List.Nodup

namespace Lax528502Proofs.TreeTopology

open Lax528502 Lax528502.AuxiliaryTree Lax528502.TreeBags Lax183560.BranchDecompositions

variable {V : Type}

theorem induction_children {P : AuxiliaryTree.Tree V → Prop}
    (step : ∀ s, (∀ c ∈ children s, P c) → P s) (s : AuxiliaryTree.Tree V) : P s := by
  induction s <;> apply step <;> simp_all [children]

theorem subtrees_eq (s : AuxiliaryTree.Tree V) :
    subtrees s = s :: (children s).flatMap subtrees := by
  cases s <;> simp [subtrees, children, List.append_assoc]

theorem mem_subtrees {r s : AuxiliaryTree.Tree V} :
    s ∈ subtrees r ↔ s = r ∨ ∃ c ∈ children r, s ∈ subtrees c := by
  rw [subtrees_eq r, List.mem_cons, List.mem_flatMap]

theorem self_mem (s : AuxiliaryTree.Tree V) : s ∈ subtrees s := mem_subtrees.mpr (.inl rfl)

theorem below_child {r c s : AuxiliaryTree.Tree V} (hc : c ∈ children r) (hs : s ∈ subtrees c) :
    s ∈ subtrees r := mem_subtrees.mpr (.inr ⟨c, hc, hs⟩)

theorem child_mem {r c : AuxiliaryTree.Tree V} (hc : c ∈ children r) : c ∈ subtrees r :=
  below_child hc (self_mem _)

theorem desc_trans (r : AuxiliaryTree.Tree V) : ∀ {s}, s ∈ subtrees r → ∀ {u}, u ∈ subtrees s → u ∈ subtrees r := by
  induction r using induction_children with
  | step r ih =>
    intro s hs u hu
    rcases mem_subtrees.mp hs with rfl | ⟨c, hc, hcs⟩
    · exact hu
    · exact below_child hc (ih c hc hcs hu)

theorem child_size {s c : AuxiliaryTree.Tree V} (h : c ∈ children s) : sizeOf c < sizeOf s := by
  cases s <;> simp [children] at h <;> rcases h with rfl | h <;>
    first | decreasing_tactic | rcases h with rfl | h <;>
      first | decreasing_tactic | rcases h with rfl | h <;>
        first | decreasing_tactic | rcases h with rfl | rfl <;> decreasing_tactic

theorem desc_size (s : AuxiliaryTree.Tree V) : ∀ {u}, u ∈ subtrees s → sizeOf u ≤ sizeOf s := by
  induction s using induction_children with
  | step s ih =>
    intro u hu
    rcases mem_subtrees.mp hu with rfl | ⟨c, hc, hcu⟩
    · rfl
    · exact (ih c hc hcu).trans (child_size hc).le

variable [DecidableEq V]

theorem support_nonempty (s : AuxiliaryTree.Tree V) : s.support.Nonempty := by
  induction s <;> simp_all [Tree.support, Tree.refine, BinaryTree.leaves, Finset.union_nonempty]

theorem support_child {s c : AuxiliaryTree.Tree V} (hc : c ∈ children s) : c.support ⊆ s.support := by
  cases s <;> simp_all [children, Tree.support, Tree.refine, BinaryTree.leaves,
    Finset.subset_iff] <;> grind

theorem support_desc (s : AuxiliaryTree.Tree V) : ∀ {u}, u ∈ subtrees s → u.support ⊆ s.support := by
  induction s using induction_children with
  | step s ih =>
    intro u hu
    rcases mem_subtrees.mp hu with rfl | ⟨c, hc, hcu⟩
    · rfl
    · exact (ih c hc hcu).trans (support_child hc)

theorem leaf_or_child {s : AuxiliaryTree.Tree V} {v : V} (hv : v ∈ s.support) :
    s = .leaf v ∨ ∃ c ∈ children s, v ∈ c.support := by
  cases s <;> simp_all [children, Tree.support, Tree.refine, BinaryTree.leaves]

theorem leaf_mem {s : AuxiliaryTree.Tree V} {v : V} (hv : v ∈ s.support) : Tree.leaf v ∈ subtrees s := by
  induction s using induction_children with
  | step s ih =>
    rcases leaf_or_child hv with rfl | ⟨c,hc,hv⟩
    · exact self_mem _
    · exact below_child hc (ih c hc hv)

omit [DecidableEq V] in
private theorem children_leaves_nodup {s : AuxiliaryTree.Tree V} (hn : s.refine.leaves.Nodup) :
    ((children s).flatMap fun c => c.refine.leaves).Nodup := by
  cases s <;> simp_all [children, Tree.refine, BinaryTree.leaves, List.append_assoc]

omit [DecidableEq V] in
theorem child_nodup {s c : AuxiliaryTree.Tree V} (hn : s.refine.leaves.Nodup) (hc : c ∈ children s) :
    c.refine.leaves.Nodup :=
  (List.nodup_flatMap.mp (children_leaves_nodup hn)).1 _ hc

theorem children_disjoint {s : AuxiliaryTree.Tree V} (hn : s.refine.leaves.Nodup) :
    (children s).Pairwise (fun a b => Disjoint a.support b.support) := by
  apply (List.nodup_flatMap.mp (children_leaves_nodup hn)).2.imp
  intro a b hab
  exact Finset.disjoint_left.mpr fun v ha hb =>
    List.disjoint_left.mp hab (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb)

theorem siblings {s a b : AuxiliaryTree.Tree V} (hn : s.refine.leaves.Nodup)
    (ha : a ∈ children s) (hb : b ∈ children s) (hne : a ≠ b) : Disjoint a.support b.support := by
  have pw := children_disjoint hn
  rcases List.mem_iff_get.mp ha with ⟨i, rfl⟩
  rcases List.mem_iff_get.mp hb with ⟨j, rfl⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact pw.rel_get_of_lt hij
  · exact (hne rfl).elim
  · exact (pw.rel_get_of_lt hji).symm

theorem subtrees_nodup {s : AuxiliaryTree.Tree V} (hn : s.refine.leaves.Nodup) : (subtrees s).Nodup := by
  induction s using induction_children with
  | step s ih =>
    rw [subtrees_eq, List.nodup_cons, List.nodup_flatMap]
    refine ⟨?_, fun c hc => ih c hc (child_nodup hn hc), ?_⟩
    · intro h
      obtain ⟨c, hc, hs⟩ := List.mem_flatMap.mp h
      exact (child_size hc).not_ge (desc_size c hs)
    · apply (children_disjoint hn).imp
      intro a b hab
      refine List.disjoint_left.mpr fun u hu hv => ?_
      obtain ⟨v, hm⟩ := support_nonempty u
      exact Finset.disjoint_left.mp hab (support_desc a hu hm) (support_desc b hv hm)

end Lax528502Proofs.TreeTopology
