import Lax528502Proofs.PartitionHierarchy
import Mathlib.Data.List.Dedup

namespace Lax528502Proofs.HierarchyTree

open Lax528502 Lax528502.Fringes Lax528502.PartitionHierarchy Lax528502.AuxiliaryTree
open Lax228581.TwinWidth Lax183560.BranchDecompositions
open Lax528502Proofs.PartitionStages Lax528502Proofs.RedComponents Lax528502Proofs.AuxiliaryParts
open Lax528502Proofs.FringeTrace Lax528502Proofs.Receivers

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem no_red_aux (S : PartitionSequence G 2) {i : ℕ} (hi : i ≤ S.stepCount)
    (noRed : ∀ {U D}, ¬ Red G (S.partition i) U D) : auxiliary G S i = S.partition i := by
  have same {U D} (l : Linked G (S.partition i) U D) : D = U := by
    rcases l.cases_tail with eq | ⟨_,_,e⟩
    · exact eq
    · exact (noRed e.1).elim
  have reg {R} (hr : R ∈ S.partition i) : region S i R = R := by
    ext v
    constructor
    · intro h
      obtain ⟨Q,⟨U,hu,vu,choice⟩,l⟩ := mem_region.mp h
      rcases choice with ⟨s,_⟩ | ⟨eq,_⟩
      · exact (noRed s.1).elim
      · exact (eq.symm.trans (same l)) ▸ vu
    · intro hv
      exact mem_region.mpr ⟨R,⟨R,hr,hv,.inr ⟨rfl,fun ⟨_,s,_⟩ => noRed s.1⟩⟩,.refl⟩
  ext R
  rw [mem_aux]
  constructor
  · rintro ⟨_,U,hu,rfl⟩
    simpa only [reg hu] using hu
  · intro hr
    exact ⟨((stages S hi).nonempty _ hr).ne_empty,R,hr,reg hr⟩

theorem starts (S : PartitionSequence G 2) : auxiliary G S 0 = singletonPartition V :=
  (no_red_aux S (Nat.zero_le _) (fun h => red_initial_false S h)).trans S.starts

theorem ends (S : PartitionSequence G 2) [Nonempty V] : Finset.univ ∈ auxiliary G S S.stepCount := by
  rw [no_red_aux S le_rfl (fun h => h.2.2.1 (Finset.card_le_one.mp S.ends _ h.1 _ h.2.1))]
  obtain ⟨v⟩ := ‹Nonempty V›
  have parts := stages S (le_refl S.stepCount)
  obtain ⟨R,hr,_⟩ := parts.cover v
  suffices R = Finset.univ by rwa [← this]
  apply Finset.eq_univ_of_forall
  intro u
  obtain ⟨D,hd,ud⟩ := parts.cover u
  exact Finset.card_le_one.mp S.ends D hd R hr ▸ ud

/-- Reading the vertices in input order gives an order on blocks without
ever assigning an independent name to a block. -/
noncomputable def owner (H : Finset (Finset V)) (v : V) : Option (Finset V) := by
  classical
  exact if h : ∃ U ∈ H, v ∈ U then some h.choose else none

omit [Fintype V] in
theorem owner_spec {H : Finset (Finset V)} {v : V} {U : Finset V} (h : owner H v = some U) : U ∈ H ∧ v ∈ U := by
  classical
  unfold owner at h
  split_ifs at h with ex
  · exact Option.some.inj h ▸ ex.choose_spec

omit [Fintype V] in
theorem owner_eq {P H : Finset (Finset V)} (parts : Parts P) (sub : H ⊆ P) {v : V} {U : Finset V}
    (hu : U ∈ H) (vu : v ∈ U) : owner H v = some U := by
  classical
  have ex : ∃ Z ∈ H, v ∈ Z := ⟨U,hu,vu⟩
  simp only [owner,dif_pos ex,Option.some.injEq]
  exact parts.unique (sub ex.choose_spec.1) (sub hu) ex.choose_spec.2 vu

def firstIndex (vs : List V) (U : Finset V) : ℕ := vs.findIdx (fun x => decide (x ∈ U))

noncomputable def ordered (vs : List V) (H : Finset (Finset V)) : List (Finset V) :=
  (vs.filterMap (owner H)).dedup.mergeSort fun U W => decide (firstIndex vs U ≤ firstIndex vs W)

omit [Fintype V] in
theorem ordered_nodup (vs : List V) (H : Finset (Finset V)) : (ordered vs H).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_dedup _)

omit [Fintype V] in
theorem ordered_indices (vs : List V) (H : Finset (Finset V)) :
    (ordered vs H).Pairwise (fun U W => firstIndex vs U ≤ firstIndex vs W) := by
  simpa only [ordered,decide_eq_true_eq] using
    List.pairwise_mergeSort (le := fun U W => decide (firstIndex vs U ≤ firstIndex vs W))
      (by simp; exact fun _ _ _ => Nat.le_trans) (by simp; exact fun _ _ => Nat.le_total ..) ((vs.filterMap (owner H)).dedup)

omit [Fintype V] in
theorem mem_ordered {P H : Finset (Finset V)} (parts : Parts P) (sub : H ⊆ P)
    {vs : List V} (all : ∀ v, v ∈ vs) {U : Finset V} : U ∈ ordered vs H ↔ U ∈ H := by
  simp only [ordered,List.mem_mergeSort,List.mem_dedup,List.mem_filterMap]
  constructor
  · rintro ⟨v,_,h⟩
    exact (owner_spec h).1
  · intro h
    obtain ⟨v,hv⟩ := parts.nonempty _ (sub h)
    exact ⟨v,all v,owner_eq parts sub h hv⟩

/-- Suppress a unary node. Keep the arity of every genuine union. -/
def join : List (AuxiliaryTree.Tree V) → Option (AuxiliaryTree.Tree V)
  | [a] => some a
  | [a,b] => some (.two a b)
  | [a,b,c] => some (.three a b c)
  | [a,b,c,d] => some (.four a b c d)
  | [a,b,c,d,e] => some (.five a b c d e)
  | _ => none

omit [Fintype V] [DecidableEq V] in
theorem join_spec (ts : List (AuxiliaryTree.Tree V)) (lo : 0 < ts.length) (hi : ts.length ≤ 5) :
    ∃ t, join ts = some t ∧ t.refine.leaves = ts.flatMap (fun s => s.refine.leaves) ∧
      ∀ P : AuxiliaryTree.Tree V → Prop, P t → (∀ s ∈ ts, s.All P) → t.All P := by
  match ts with
  | [] => simp at lo
  | [a] => exact ⟨a,rfl,by simp,fun _ _ h => h a (by simp)⟩
  | [a,b] | [a,b,c] | [a,b,c,d] | [a,b,c,d,e] =>
    exact ⟨_,rfl,by simp [Tree.refine,BinaryTree.leaves,List.append_assoc],
      by simp [Tree.All]; tauto⟩
  | _::_::_::_::_::_::_ => simp at hi; omega

noncomputable def stageTree (S : PartitionSequence G 2) (vs : List V) : ℕ → Finset V → Option (AuxiliaryTree.Tree V)
  | 0, X => ((vs.find? (· ∈ X)).map Tree.leaf)
  | i+1, X => join ((ordered vs (constituents G S i X)).filterMap (stageTree S vs i))

def Provenance (S : PartitionSequence G 2) (t : AuxiliaryTree.Tree V) :=
  t.All fun s => ∃ j ≤ S.stepCount, s.support ∈ auxiliary G S j

omit [Fintype V] in
theorem supports_filterMap {f : Finset V → Option (AuxiliaryTree.Tree V)} {ls : List (Finset V)}
    (all : ∀ U ∈ ls, ∃ t, f U = some t ∧ t.support = U) :
    (ls.filterMap f).map Tree.support = ls := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    obtain ⟨t,h,s⟩ := all a (by simp)
    simp [h,s,ih (fun U hu => all U (by simp [hu]))]

theorem stage_correct (S : PartitionSequence G 2) {vs : List V} (all : ∀ v, v ∈ vs) {i : ℕ}
    (hi : i ≤ S.stepCount) {X : Finset V} (hx : X ∈ auxiliary G S i) :
    ∃ t, stageTree S vs i X = some t ∧ t.refine.Valid X ∧ Provenance S t := by
  classical
  induction i generalizing X with
  | zero =>
    have start := starts S ▸ hx
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp start
    have find : vs.find? (fun x => decide (x ∈ ({v} : Finset V))) = some v := by
      cases e : vs.find? (fun x => decide (x ∈ ({v} : Finset V))) with
      | none =>
        have bad := List.find?_eq_none.mp e v (all v)
        simp at bad
      | some z =>
        have h := List.find?_some e
        simpa using h
    exact ⟨.leaf v,by simp only [stageTree,find,Option.map_some],
      by simp [BinaryTree.Valid,Tree.refine,BinaryTree.leaves],
      ⟨0,Nat.zero_le _,hx⟩⟩
  | succ i ih =>
    let H := constituents G S i X
    let blocks := ordered vs H
    let ts := blocks.filterMap (stageTree S vs i)
    have old := auxiliary_parts S (Nat.le_of_succ_le hi)
    have sub : H ⊆ auxiliary G S i := fun _ h => (PartitionHierarchy.mem_constituents.mp h).1
    have mem {U} : U ∈ blocks ↔ U ∈ H := mem_ordered old sub all
    have give {U} (h : U ∈ blocks) := ih (by omega) (sub (mem.mp h))
    have mapEq : ts.map Tree.support = blocks :=
      supports_filterMap (fun _ h => by obtain ⟨t,e,v,_⟩ := give h; exact ⟨t,e,v.2⟩)
    have nodup : blocks.Nodup := ordered_nodup _ _
    have setEq : blocks.toFinset = H := Finset.ext (fun _ => List.mem_toFinset.trans mem)
    have len : ts.length = H.card := by
      have same := congrArg List.length mapEq
      rw [List.length_map] at same
      rw [same,← setEq,List.toFinset_card_of_nodup nodup]
    obtain ⟨bound,cover⟩ := PartitionHierarchy.child_bound G S i hi X hx
    have positive : H.Nonempty := by
      obtain ⟨v,hv⟩ := (auxiliary_parts S hi).nonempty _ hx
      rw [← cover] at hv
      obtain ⟨U,hu,_⟩ := Finset.mem_biUnion.mp hv
      exact ⟨U,hu⟩
    obtain ⟨t,result,leaves,allNodes⟩ := join_spec ts (len ▸ Finset.card_pos.mpr positive) (len ▸ bound)
    have validChild {s : AuxiliaryTree.Tree V} (hs : s ∈ ts) : s.refine.leaves.Nodup ∧ Provenance S s ∧ s.support ∈ H := by
      obtain ⟨U,hu,e⟩ := List.mem_filterMap.mp hs
      obtain ⟨c,ec,valid,prov⟩ := give hu
      obtain rfl : c = s := Option.some.inj (ec.symm.trans e)
      have hs : c.support = U := valid.2
      exact ⟨valid.1,prov,by rw [hs]; exact mem.mp hu⟩
    have diff : ts.Pairwise (fun a b => a.support ≠ b.support) :=
      List.pairwise_map.mp (show (ts.map Tree.support).Nodup by rw [mapEq]; exact nodup)
    have unique : t.refine.leaves.Nodup := by
      rw [leaves,List.nodup_flatMap]
      refine ⟨fun s hs => (validChild hs).1,diff.imp_of_mem ?_⟩
      intro a b ha hb ne
      have dis := old.disjoint (sub (validChild ha).2.2) (sub (validChild hb).2.2) ne
      exact List.disjoint_left.mpr fun v hv hw => Finset.disjoint_left.mp dis
        (List.mem_toFinset.mpr hv) (List.mem_toFinset.mpr hw)
    have supp : t.support = X := by
      ext v
      change v ∈ t.refine.leaves.toFinset ↔ _
      rw [leaves,List.mem_toFinset,List.mem_flatMap,← cover,Finset.mem_biUnion]
      constructor
      · rintro ⟨s,hs,vs⟩
        exact ⟨s.support,(validChild hs).2.2,List.mem_toFinset.mpr vs⟩
      · rintro ⟨U,hu,vu⟩
        have hU : U ∈ ts.map Tree.support := mapEq ▸ mem.mpr hu
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hU
        exact ⟨s,hs,List.mem_toFinset.mp vu⟩
    exact ⟨t,result,⟨unique,supp⟩,allNodes _ ⟨i+1,hi,by rw [supp]; exact hx⟩ (fun _ hs => (validChild hs).2.1)⟩

noncomputable def tree (S : PartitionSequence G 2) (vs : List V) : Option (AuxiliaryTree.Tree V) :=
  if vs = [] then none else stageTree S vs S.stepCount Finset.univ

theorem tree_correct (S : PartitionSequence G 2) {vs : List V} (all : ∀ v, v ∈ vs) :
    FromPartitions G S (tree S vs) := by
  classical
  by_cases empty : vs = []
  · rw [tree,if_pos empty]
    exact ⟨fun v => by simpa [empty] using all v⟩
  · obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil vs empty
    let _ : Nonempty V := ⟨v⟩
    obtain ⟨t,e,valid,prov⟩ := stage_correct S all le_rfl (ends S)
    rw [tree,if_neg empty,e]
    exact ⟨valid,prov⟩

/--
---
conclusion: Lax528502.PartitionHierarchy.exists_tree
---
At each stage put the constituent subtrees together in the order supplied by
the vertices. Retain a single child when a part persists. At the final stage
the root contains all vertices, and each genuine fork has 2 to 5 children.
-/
theorem exists_tree (G : SimpleGraph V) (S : PartitionSequence G 2) : ∃ h, FromPartitions G S h :=
  ⟨_,tree_correct S (vs := Finset.univ.toList) (by simp)⟩

end Lax528502Proofs.HierarchyTree
