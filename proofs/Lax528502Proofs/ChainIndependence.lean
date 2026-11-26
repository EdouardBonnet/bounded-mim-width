import Lax528502.ChainCuts
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

namespace Lax528502Proofs.ChainIndependence

open Lax528502 Lax528502.ChainCuts
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private theorem covered_card {r k : ℕ} (A : Finset V) (sets : Fin r → Finset V)
    (hcov : ∀ a ∈ A, ∃ j, a ∈ sets j) (hs : ∀ j, (A ∩ sets j).card ≤ k) :
    A.card ≤ r * k := by
  classical
  calc
    A.card ≤ (Finset.univ.biUnion fun j => A ∩ sets j).card := by
      apply Finset.card_le_card
      intro a ha
      obtain ⟨j, hj⟩ := hcov a ha
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_inter.mpr ⟨ha, hj⟩⟩
    _ ≤ ∑ j, (A ∩ sets j).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin r, k := Finset.sum_le_sum fun j _ => hs j
    _ = r * k := by simp

omit [Fintype V] in
private theorem large_piece {r t : ℕ} (A : Finset V) (sets : Fin r → Finset V)
    (hcov : ∀ a ∈ A, ∃ j, a ∈ sets j) (hlarge : r * (t - 1) < A.card) :
    ∃ j, ∃ B ⊆ A ∩ sets j, B.card = t := by
  have h : ∃ j, t ≤ (A ∩ sets j).card := by
    by_contra! small
    exact hlarge.not_ge (covered_card A sets hcov fun j => by have := small j; omega)
  obtain ⟨j, hj⟩ := h
  exact ⟨j, Finset.exists_subset_card_eq hj⟩

omit [Fintype V] [DecidableEq V] in
private theorem small_to_large {G : SimpleGraph V} {X : Finset V} {r : ℕ}
    (C : Cover G X r) (j : Fin r) {v w : V}
    (h : (C.neighbors j v).card ≤ (C.neighbors j w).card) :
    C.neighbors j v ⊆ C.neighbors j w := by
  rcases C.nested j v w with hsub | hsub
  · exact hsub
  · exact (Finset.eq_of_subset_of_card_le hsub h).symm.le

private theorem heavy_bound {G : SimpleGraph V} {X : Finset V} {r t : ℕ}
    (C : Cover G X r) (ht : 2 ≤ t) (hfree : TreeIndependence.InducedBicliqueFree G t)
    (A : Finset V) (hA : A ⊆ heavy G X (r * (t - 1))) (indA : G.IsIndepSet (A : Set V)) :
    A.card ≤ r * (t - 1) := by
  classical
  let good (j : Fin r) := Finset.univ.filter fun v =>
    ∃ B ⊆ C.neighbors j v, B.card = t ∧ G.IsIndepSet (B : Set V)
  have assign (v : V) (hv : v ∈ A) : ∃ j, v ∈ good j := by
    obtain ⟨hout, B, hBX, indB, large, adj⟩ := Finset.mem_filter.mp (hA hv)
    obtain ⟨j, U, hU, size⟩ := large_piece B (fun j => C.neighbors j v)
      (fun u hu => C.covers u (hBX hu) v (Finset.mem_compl.mp hout) (adj u hu)) large
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, U,
      hU.trans Finset.inter_subset_right, size,
      indB.mono (show (U : Set V) ⊆ B from hU.trans Finset.inter_subset_left)⟩⟩
  by_contra! many
  obtain ⟨j, Y, hY, sizeY⟩ := large_piece A good assign many
  have neY : Y.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v, hv, minv⟩ := Y.exists_min_image (fun w => (C.neighbors j w).card) neY
  obtain ⟨B, hB, sizeB, indB⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp (hY hv)).2).2
  have all_adj (u : V) (hu : u ∈ B) (w : V) (hw : w ∈ Y) : G.Adj u w :=
    (C.sound j w u (small_to_large C j (minv w hw) (hB hu))).2.2
  apply hfree
  refine ⟨B, Y, sizeB, sizeY, Finset.disjoint_left.mpr ?_, indB,
    indA.mono (show (Y : Set V) ⊆ A from hY.trans Finset.inter_subset_left), all_adj⟩
  intro u hu hy
  exact G.loopless.irrefl u (all_adj u hu u hy)

private theorem inside_bound {G : SimpleGraph V} {X : Finset V} {r k : ℕ}
    (C : Cover G X r) (A : Finset V) (hA : A ⊆ inside G X k) (indA : G.IsIndepSet (A : Set V)) :
    A.card ≤ r * k := by
  classical
  let L := Xᶜ \ heavy G X k
  let sets (j : Fin r) := L.biUnion (C.neighbors j)
  have assign (u : V) (hu : u ∈ A) : ∃ j, u ∈ sets j := by
    obtain ⟨huX, v, hvX, hvH, huv⟩ := Finset.mem_filter.mp (hA hu)
    obtain ⟨j, hj⟩ := C.covers u huX v hvX huv
    exact ⟨j, Finset.mem_biUnion.mpr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hvX, hvH⟩, hj⟩⟩
  apply covered_card A sets assign
  intro j
  by_cases hL : L.Nonempty
  · obtain ⟨v, hv, maxv⟩ := L.exists_max_image (fun w => (C.neighbors j w).card) hL
    have hsub : A ∩ sets j ⊆ C.neighbors j v := by
      intro u hu
      obtain ⟨w, hw, hwu⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hu).2
      exact small_to_large C j (maxv w hw) hwu
    by_contra! many
    obtain ⟨outside, light⟩ := Finset.mem_sdiff.mp hv
    apply light
    exact Finset.mem_filter.mpr ⟨outside, A ∩ sets j,
      fun u hu => (C.sound j v u (hsub hu)).1,
      indA.mono (show (↑(A ∩ sets j) : Set V) ⊆ A from Finset.inter_subset_left),
      many, fun u hu => (C.sound j v u (hsub hu)).2.2⟩
  · simp [sets, Finset.not_nonempty_iff_eq_empty.mp hL]

/--
---
conclusion: Lax528502.ChainCuts.independence_bounds
---
An oversized independent set in the heavy side supplies $t$ vertices in a
single chain. The smallest of their neighborhoods contains an independent
$t$-set, giving an induced biclique. On the inside, the largest light
neighborhood in each chain suffices to cover the corresponding endpoints.
-/
theorem independence_bounds {G : SimpleGraph V} {X : Finset V} {r t : ℕ}
    (C : Cover G X r) (ht : 2 ≤ t) (hfree : TreeIndependence.InducedBicliqueFree G t) :
    let K := r * (t - 1)
    (∀ A ⊆ heavy G X K, G.IsIndepSet (A : Set V) → A.card ≤ K) ∧
    (∀ A ⊆ inside G X K, G.IsIndepSet (A : Set V) → A.card ≤ r * K) :=
  ⟨heavy_bound C ht hfree, inside_bound C⟩

end Lax528502Proofs.ChainIndependence
