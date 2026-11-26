import Lax528502.ChainCuts
import Mathlib.Data.Fintype.Card

namespace Lax528502Proofs.CutMatching

open Lax528502 Lax528502.MimWidth

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {X Y : Finset V}

omit [DecidableEq V] in
theorem cut_le {k : ℕ} (h : ∀ M, InducedMatching G X M → M.card ≤ k) :
    cutMim G X ≤ k := by
  classical
  exact Finset.sup_le fun M hM => h M (Finset.mem_filter.mp hM).2

omit [DecidableEq V] in
theorem matching_le {M : Finset (V × V)} (hM : InducedMatching G X M) :
    M.card ≤ cutMim G X := by
  classical
  exact Finset.le_sup (s := Finset.univ.filter (InducedMatching G X))
    (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ M, hM⟩)

omit [DecidableEq V] in
/--
---
conclusion: Lax528502.ChainCuts.cutMim_le
---
Assign each edge of the matching to a chain that covers it. If two edges
were assigned to the same chain, nested neighborhoods would give a crossing
edge between their endpoints.
-/
theorem chain_bound {r : ℕ} (C : ChainCuts.Cover G X r) : cutMim G X ≤ r := by
  classical
  apply cut_le
  intro M hM
  have choices (e : M) : ∃ j, e.val.1 ∈ C.neighbors j e.val.2 :=
    C.covers _ (hM.sides _ e.property).1 _ (hM.sides _ e.property).2
      ((hM.induced _ e.property _ e.property).2 rfl)
  choose color member using choices
  have inj : Function.Injective color := by
    intro e f he
    have hf := member f
    rw [← he] at hf
    rcases C.nested (color e) e.val.2 f.val.2 with h | h
    · exact Subtype.ext ((hM.induced _ e.property _ f.property).1 (C.sound _ _ _ (h (member e))).2.2)
    · exact Subtype.ext ((hM.induced _ f.property _ e.property).1 (C.sound _ _ _ (h hf)).2.2).symm
  simpa using Fintype.card_le_of_injective color inj

private theorem reverse_le (X : Finset V) : cutMim G Xᶜ ≤ cutMim G X := by
  classical
  apply cut_le
  intro M hM
  let swap := (Equiv.prodComm V V).toEmbedding
  have hrev : InducedMatching G X (M.map swap) := by
    constructor
    · intro e he
      obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp he
      have hs := hM.sides f hf
      change f.2 ∈ X ∧ f.1 ∉ X
      simpa using hs.symm
    · intro e he f hf
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp he
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hf
      change G.Adj a.2 b.1 ↔ swap a = swap b
      rw [G.adj_comm, hM.induced b hb a ha, swap.injective.eq_iff, eq_comm]
  simpa using matching_le hrev

theorem complement (X : Finset V) : cutMim G Xᶜ = cutMim G X :=
  le_antisymm (reverse_le X) (by simpa using (reverse_le (G := G) Xᶜ))

omit [Fintype V] [DecidableEq V] in
private theorem restrict {M N : Finset (V × V)} (h : InducedMatching G X M)
    (sub : N ⊆ M) (sides : ∀ e ∈ N, e.1 ∈ Y ∧ e.2 ∉ Y) :
    InducedMatching G Y N :=
  ⟨sides, fun e he f hf => h.induced e (sub he) f (sub hf)⟩

theorem union_bound (X Y : Finset V) : cutMim G (X ∪ Y) ≤ cutMim G X + cutMim G Y := by
  classical
  apply cut_le
  intro M hM
  let p := fun e : V × V => e.1 ∈ X
  have hx : InducedMatching G X (M.filter p) := by
    apply restrict hM (Finset.filter_subset ..)
    intro e he
    obtain ⟨hm, hp⟩ := Finset.mem_filter.mp he
    exact ⟨hp, fun h => (hM.sides _ hm).2 (Finset.mem_union_left _ h)⟩
  have hy : InducedMatching G Y (M.filter fun e => ¬ p e) := by
    apply restrict hM (Finset.filter_subset ..)
    intro e he
    obtain ⟨hm, hp⟩ := Finset.mem_filter.mp he
    exact ⟨(Finset.mem_union.mp (hM.sides _ hm).1).resolve_left hp,
      fun h => (hM.sides _ hm).2 (Finset.mem_union_right _ h)⟩
  exact (M.card_filter_add_card_filter_not p).symm.trans_le
    (Nat.add_le_add (matching_le hx) (matching_le hy))

theorem difference_bound (X Y : Finset V) : cutMim G (X \ Y) ≤ cutMim G X + cutMim G Y := by
  have halves : (Xᶜ ∪ Y)ᶜ = X \ Y := by ext v; simp
  rw [← halves, complement, ← complement (G := G) X]
  exact union_bound Xᶜ Y

end Lax528502Proofs.CutMatching
