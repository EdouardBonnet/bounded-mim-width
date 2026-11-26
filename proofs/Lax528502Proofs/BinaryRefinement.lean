import Lax528502.BinaryRefinement
import Lax528502Proofs.CutMatching

namespace Lax528502Proofs.BinaryRefinement

open Lax528502 Lax183560.BranchDecompositions.BinaryTree
open Lax528502.AuxiliaryTree

private abbrev Branch := Lax183560.BranchDecompositions.BinaryTree

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

private noncomputable abbrev rootCut (G : SimpleGraph V) (T : Branch V) := MimWidth.cutMim G T.leaves.toFinset
private noncomputable abbrev width (G : SimpleGraph V) (T : Branch V) := T.cutWidth (MimWidth.cutMim G)
private abbrev Covered (G : SimpleGraph V) (h : AuxiliaryTree.Tree V) :=
  h.All fun s => Nonempty (ChainCuts.Cover G s.support 4)

private theorem root_bound {h : AuxiliaryTree.Tree V} (hh : Covered G h) : rootCut G h.refine ≤ 4 := by
  have hc : Nonempty (ChainCuts.Cover G h.support 4) := by
    cases h <;> first | exact hh | exact hh.1
  exact ChainCuts.cutMim_le hc.some

omit [Fintype V] [DecidableEq V] in
private theorem left_nodup {a b : Branch V} (hn : (fork a b).leaves.Nodup) :
    a.leaves.Nodup := (List.nodup_append.mp hn).1

omit [Fintype V] [DecidableEq V] in
private theorem right_nodup {a b : Branch V} (hn : (fork a b).leaves.Nodup) :
    b.leaves.Nodup := (List.nodup_append.mp hn).2.1

private theorem fork_width {a b : Branch V} (h : rootCut G (fork a b) ≤ 8)
    (ha : width G a ≤ 8) (hb : width G b ≤ 8) :
    width G (fork a b) ≤ 8 := max_le h (max_le ha hb)

private theorem pair_cut {a b : Branch V} (ha : rootCut G a ≤ 4) (hb : rootCut G b ≤ 4) :
    rootCut G (fork a b) ≤ 8 := by
  simpa [rootCut, leaves] using
    (CutMatching.union_bound (G := G) a.leaves.toFinset b.leaves.toFinset).trans
      (Nat.add_le_add ha hb)

/-- The cut separating the other 4 children is the union, on its opposite
side, of the first child's leaves and the outside of the original node. -/
private theorem remaining_cut {a b : Branch V} (hn : (fork a b).leaves.Nodup)
    (h : rootCut G (fork a b) ≤ 4) (ha : rootCut G a ≤ 4) : rootCut G b ≤ 8 := by
  have hd := (List.nodup_append.mp hn).2.2
  have sides : (fork a b).leaves.toFinset \ a.leaves.toFinset = b.leaves.toFinset := by
    ext v
    simp only [leaves, List.toFinset_append, Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset]
    exact ⟨fun ⟨hor, hva⟩ => hor.resolve_left hva,
      fun hvb => ⟨Or.inr hvb, fun hva => hd v hva v hvb rfl⟩⟩
  calc
    rootCut G b = MimWidth.cutMim G ((fork a b).leaves.toFinset \ a.leaves.toFinset) := by rw [sides]
    _ ≤ rootCut G (fork a b) + rootCut G a := CutMatching.difference_bound _ _
    _ ≤ 8 := Nat.add_le_add h ha

private theorem refined_width (h : AuxiliaryTree.Tree V) (hc : Covered G h) (hn : h.refine.leaves.Nodup) :
    width G h.refine ≤ 8 := by
  induction h with
  | leaf v =>
    have root8 := (root_bound hc).trans (show 4 ≤ 8 by decide)
    simpa [Tree.refine, width, rootCut, cutWidth, leaves] using root8
  | two a b ia ib =>
    have root8 := (root_bound hc).trans (show 4 ≤ 8 by decide)
    exact fork_width root8 (ia hc.2.1 (left_nodup hn)) (ib hc.2.2 (right_nodup hn))
  | three a b c ia ib ic =>
    have root8 := (root_bound hc).trans (show 4 ≤ 8 by decide)
    obtain ⟨_, ha, hb, hc'⟩ := hc
    exact fork_width root8 (ia ha (left_nodup hn))
      (fork_width (pair_cut (root_bound hb) (root_bound hc'))
        (ib hb (left_nodup (right_nodup hn))) (ic hc' (right_nodup (right_nodup hn))))
  | four a b c d ia ib ic id =>
    have root8 := (root_bound hc).trans (show 4 ≤ 8 by decide)
    obtain ⟨_, ha, hb, hc', hd⟩ := hc
    exact fork_width root8
      (fork_width (pair_cut (root_bound ha) (root_bound hb))
        (ia ha (left_nodup (left_nodup hn))) (ib hb (right_nodup (left_nodup hn))))
      (fork_width (pair_cut (root_bound hc') (root_bound hd))
        (ic hc' (left_nodup (right_nodup hn))) (id hd (right_nodup (right_nodup hn))))
  | five a b c d e ia ib ic id ie =>
    have root8 := (root_bound hc).trans (show 4 ≤ 8 by decide)
    obtain ⟨hparent, ha, hb, hc', hd, he⟩ := hc
    have rest := remaining_cut hn (ChainCuts.cutMim_le hparent.some) (root_bound ha)
    have hbc := left_nodup (right_nodup hn)
    have hde := right_nodup (right_nodup hn)
    exact fork_width root8 (ia ha (left_nodup hn)) (fork_width rest
      (fork_width (pair_cut (root_bound hb) (root_bound hc'))
        (ib hb (left_nodup hbc)) (ic hc' (right_nodup hbc)))
      (fork_width (pair_cut (root_bound hd) (root_bound he))
        (id hd (left_nodup hde)) (ie he (right_nodup hde))))

/--
---
conclusion: Lax528502.BinaryRefinement.width_le_eight
---
An induced matching splits across a union of 2 cut sides. At a node with 5
children, the complement of 4 children consists of the first child and the
outside of the parent. This also gives a sum of at most 2 old cut values.
-/
theorem width_le_eight (G : SimpleGraph V) (h : Option (AuxiliaryTree.Tree V)) (hc : Certified G h) :
    MimWidth.Decomposes G 8 (h.map Tree.refine) := by
  cases h with
  | none => exact hc
  | some h => exact ⟨hc.1, refined_width h hc.2 hc.1.1⟩

end Lax528502Proofs.BinaryRefinement
