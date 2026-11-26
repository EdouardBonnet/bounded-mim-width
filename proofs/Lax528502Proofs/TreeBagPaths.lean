import Lax528502Proofs.TreeTopology

namespace Lax528502Proofs.TreeBagPaths

open Lax528502 Lax528502.AuxiliaryTree Lax528502.TreeBags Lax528502.ChainCuts
open Lax528502Proofs.TreeTopology

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

private theorem mem_heavy {X : Finset V} {v : V} :
    v ∈ heavy G X k ↔ v ∉ X ∧ ∃ A ⊆ X, G.IsIndepSet (A : Set V) ∧ k < A.card ∧
      ∀ a ∈ A, G.Adj a v := by classical simp [heavy]

private theorem mem_inside {X : Finset V} {v : V} :
    v ∈ inside G X k ↔ v ∈ X ∧ ∃ w ∉ X, w ∉ heavy G X k ∧ G.Adj v w := by
  classical simp [inside]

private theorem heavy_mono {X Y : Finset V} (sub : Y ⊆ X) {v : V} (hv : v ∉ X)
    (hy : v ∈ heavy G Y k) : v ∈ heavy G X k := by
  obtain ⟨_, A, hY, hi, hK, adj⟩ := mem_heavy.mp hy
  exact mem_heavy.mpr ⟨hv, A, hY.trans sub, hi, hK, adj⟩

private theorem inside_down {X Y : Finset V} (sub : Y ⊆ X) {v : V} (hy : v ∈ Y)
    (hx : v ∈ inside G X k) : v ∈ inside G Y k := by
  obtain ⟨_, w, hw, hlight, adj⟩ := mem_inside.mp hx
  exact mem_inside.mpr ⟨hy, w, fun h => hw (sub h), fun h => hlight (heavy_mono sub hw h), adj⟩

private theorem heavy_leaf (hk : 1 ≤ k) (v w : V) : w ∉ heavy G {v} k := by
  rintro hw
  obtain ⟨_, A, hA, _, hK, _⟩ := mem_heavy.mp hw
  have := Finset.card_le_card hA
  simp only [Finset.card_singleton] at this
  omega

private theorem child_labels_mem {cs : List (AuxiliaryTree.Tree V)} {v : V} :
    v ∈ childLabels G k cs ↔ ∃ c ∈ cs, v ∈ inside G c.support k := by
  induction cs with
  | nil => simp [childLabels]
  | cons a cs ih =>
    change v ∈ inside G a.support k ∪ childLabels G k cs ↔ _
    simp [ih]

private theorem internal_bag {s : AuxiliaryTree.Tree V} (hs : children s ≠ []) {v : V} :
    v ∈ bag G k (some s) ↔ v ∈ heavy G s.support k ∨
      ∃ c ∈ children s, v ∈ inside G c.support k := by
  cases s <;> first | contradiction | exact Finset.mem_union.trans (or_congr_right child_labels_mem)

omit [Fintype V] in
private theorem leaf_support (v : V) : (Tree.leaf v).support = {v} := rfl

omit [Fintype V] [DecidableEq V] in
private theorem child_internal {s c : AuxiliaryTree.Tree V} (hc : c ∈ children s) :
    children s ≠ [] := fun h => by simp [h] at hc

omit [Fintype V] [DecidableEq V] in
private theorem leaf_of_no_children {s : AuxiliaryTree.Tree V} (hs : children s = []) :
    ∃ v, s = .leaf v := by cases s <;> simp_all [children]

private theorem heavy_bag (hk : 1 ≤ k) {s : AuxiliaryTree.Tree V} {v : V}
    (hh : v ∈ heavy G s.support k) : v ∈ bag G k (some s) := by
  by_cases hs : children s = []
  · obtain ⟨w, rfl⟩ := leaf_of_no_children hs
    exact (heavy_leaf hk w v (by simpa only [leaf_support] using hh)).elim
  · exact (internal_bag hs).mpr (.inl hh)

private theorem child_inside_bag {s c : AuxiliaryTree.Tree V} {v : V}
    (hc : c ∈ children s) (hv : v ∈ inside G c.support k) : v ∈ bag G k (some s) :=
  (internal_bag (child_internal hc)).mpr (.inr ⟨c,hc,hv⟩)

private theorem inside_bag {s : AuxiliaryTree.Tree V} {v : V}
    (hi : v ∈ inside G s.support k) : v ∈ bag G k (some s) := by
  rcases leaf_or_child (mem_inside.mp hi).1 with rfl | ⟨c,hc,hm⟩
  · simp [bag]
  · exact child_inside_bag hc (inside_down (support_child hc) hm hi)

private theorem outside_bag {s : AuxiliaryTree.Tree V} {v : V} (hout : v ∉ s.support)
    (hb : v ∈ bag G k (some s)) : v ∈ heavy G s.support k := by
  by_cases hs : children s = []
  · obtain ⟨w,rfl⟩ := leaf_of_no_children hs
    exact (hout (by simpa only [leaf_support, bag] using hb)).elim
  · rcases (internal_bag hs).mp hb with hh | ⟨c, hc, hi⟩
    · exact hh
    · exact (hout (support_child hc (mem_inside.mp hi).1)).elim

private theorem heavy_sibling {Y Z : Finset V} (hd : Disjoint Y Z)
    (bound : ∀ A ⊆ heavy G Z k, G.IsIndepSet (A : Set V) → A.card ≤ k)
    {v : V} (hv : v ∈ Z) (hh : v ∈ heavy G Y k) : v ∈ inside G Z k := by
  classical
  obtain ⟨_, A, hA, hi, hK, adj⟩ := mem_heavy.mp hh
  have hnot : ¬ A ⊆ heavy G Z k := fun sub => hK.not_ge (bound A sub hi)
  obtain ⟨a, ha, hlight⟩ := Finset.not_subset.mp hnot
  exact mem_inside.mpr ⟨hv, a, Finset.disjoint_left.mp hd (hA ha), hlight, (adj a ha).symm⟩

/-- An edge into a heavy outside vertex has both ends in a bag of this subtree.
Descend until the outside endpoint stops being heavy in the next child cut. -/
private theorem meet_heavy (hk : 1 ≤ k) {u v : V} (adj : G.Adj u v)
    (s : AuxiliaryTree.Tree V) (hu : u ∈ s.support) (hv : v ∈ heavy G s.support k) :
    ∃ x ∈ subtrees s, u ∈ bag G k (some x) ∧ v ∈ bag G k (some x) := by
  induction s using induction_children with
  | step s ih =>
    rcases leaf_or_child hu with rfl | ⟨c, hc, hcu⟩
    · exact (heavy_leaf hk u v (by simpa only [leaf_support] using hv)).elim
    · by_cases hh : v ∈ heavy G c.support k
      · obtain ⟨x, hx, hm⟩ := ih c hc hcu hh
        exact ⟨x, below_child hc hx, hm⟩
      · have out := (mem_heavy.mp hv).1
        have light := mem_inside.mpr ⟨hcu, v, fun h => out (support_child hc h), hh, adj⟩
        exact ⟨s, self_mem _, child_inside_bag hc light, heavy_bag hk hv⟩

/-- Recursing to the first node that separates u and v either finds a heavy
endpoint in a child, or puts both endpoints into its children's inside labels. -/
theorem edge_bag (hk : 1 ≤ k) {u v : V} (adj : G.Adj u v)
    (s : AuxiliaryTree.Tree V) (hn : s.refine.leaves.Nodup) (hu : u ∈ s.support) (hv : v ∈ s.support) :
    ∃ x ∈ subtrees s, u ∈ bag G k (some x) ∧ v ∈ bag G k (some x) := by
  induction s using induction_children with
  | step s ih =>
    rcases leaf_or_child hu with rfl | ⟨a, ha, hau⟩
    · have e : v = u := by simpa [leaf_support] using hv
      exact (adj.ne e.symm).elim
    rcases leaf_or_child hv with hl | ⟨b, hb, hbv⟩
    · subst s
      simp [children] at ha
    by_cases hab : a = b
    · subst b
      obtain ⟨x, hx, hm⟩ := ih a ha (child_nodup hn ha) hau hbv
      exact ⟨x, below_child ha hx, hm⟩
    have hd := siblings hn ha hb hab
    by_cases vha : v ∈ heavy G a.support k
    · obtain ⟨x, hx, hm⟩ := meet_heavy hk adj a hau vha
      exact ⟨x, below_child ha hx, hm⟩
    by_cases uhb : u ∈ heavy G b.support k
    · obtain ⟨x, hx, hv', hu'⟩ := meet_heavy hk adj.symm b hbv uhb
      exact ⟨x, below_child hb hx, hu', hv'⟩
    exact ⟨s, self_mem _, child_inside_bag ha (mem_inside.mpr
      ⟨hau, v, Finset.disjoint_left.mp hd.symm hbv, vha, adj⟩),
      child_inside_bag hb (mem_inside.mpr ⟨hbv, u, Finset.disjoint_left.mp hd hau, uhb, adj.symm⟩)⟩

section Propagation

variable {r : AuxiliaryTree.Tree V} {v : V} {P : AuxiliaryTree.Tree V → Prop}

/-- Adjacent bags containing v can transmit P in either direction. -/
abbrev Transmits (G : SimpleGraph V) (k : ℕ) (r : AuxiliaryTree.Tree V) (v : V)
    (P : AuxiliaryTree.Tree V → Prop) :=
  ∀ s ∈ subtrees r, ∀ c ∈ children s,
    v ∈ bag G k (some s) → v ∈ bag G k (some c) → (P s ↔ P c)

private theorem from_inside (seed : P (.leaf v)) (step : Transmits G k r v P)
    (s : AuxiliaryTree.Tree V) (hs : s ∈ subtrees r) (hi : v ∈ inside G s.support k) : P s := by
  induction s using induction_children with
  | step s ih =>
    rcases leaf_or_child (mem_inside.mp hi).1 with rfl | ⟨c,hc,hv⟩
    · exact seed
    · have hci := inside_down (support_child hc) hv hi
      exact (step s hs c hc (child_inside_bag hc hci) (inside_bag hci)).mpr
        (ih c hc (desc_trans r hs (child_mem hc)) hci)

private theorem outside_descendants (hk : 1 ≤ k) (step : Transmits G k r v P)
    (s : AuxiliaryTree.Tree V) (hs : s ∈ subtrees r) (out : v ∉ s.support) (ps : P s) :
    ∀ x ∈ subtrees s, v ∈ bag G k (some x) → P x := by
  induction s using induction_children with
  | step s ih =>
    intro x hx hb
    rcases mem_subtrees.mp hx with rfl | ⟨c,hc,hx⟩
    · exact ps
    · have cout : v ∉ c.support := fun hv => out (support_child hc hv)
      have xout : v ∉ x.support := fun hv => cout (support_desc c hx hv)
      have ch := heavy_mono (support_desc c hx) cout (outside_bag xout hb)
      have sh := heavy_mono (support_child hc) out ch
      have pc := (step s hs c hc (heavy_bag hk sh) (heavy_bag hk ch)).mp ps
      exact ih c hc (desc_trans r hs (child_mem hc)) cout pc x hx hb

/-- The bags containing v are connected to its leaf. On the branch of v,
inside labels propagate downwards. In a different child's subtree a heavy
label propagates upwards until it reaches an inside label on the branch of v. -/
theorem propagate (hk : 1 ≤ k) (seed : P (.leaf v)) (step : Transmits G k r v P)
    (bound : ∀ s ∈ subtrees r, ∀ A ⊆ heavy G s.support k, G.IsIndepSet (A : Set V) → A.card ≤ k)
    (s : AuxiliaryTree.Tree V) (hs : s ∈ subtrees r) (hn : s.refine.leaves.Nodup) (hv : v ∈ s.support) :
    ∀ x ∈ subtrees s, v ∈ bag G k (some x) → P x := by
  induction s using induction_children with
  | step s ih =>
    intro x hx hb
    rcases leaf_or_child hv with rfl | ⟨b,hbchild,hbv⟩
    · have eq : x = .leaf v := by simpa [subtrees] using hx
      exact eq ▸ seed
    have br := desc_trans r hs (child_mem hbchild)
    rcases mem_subtrees.mp hx with hx | ⟨c,hc,hcx⟩
    · subst x
      rcases (internal_bag (child_internal hbchild)).mp hb with hh | ⟨d,hd,hi⟩
      · exact ((mem_heavy.mp hh).1 hv).elim
      · exact (step s hs d hd hb (inside_bag hi)).mpr
          (from_inside seed step d (desc_trans r hs (child_mem hd)) hi)
    · have cr := desc_trans r hs (child_mem hc)
      by_cases hbc : b = c
      · subst c
        exact ih b hbchild br (child_nodup hn hbchild) hbv x hcx hb
      have hd := siblings hn hbchild hc hbc
      have cout := Finset.disjoint_left.mp hd hbv
      have xout : v ∉ x.support := fun hm => cout (support_desc c hcx hm)
      have ch := heavy_mono (support_desc c hcx) cout (outside_bag xout hb)
      have bi := heavy_sibling hd.symm (bound b br) hbv ch
      have sb := child_inside_bag hbchild bi
      have ps := (step s hs b hbchild sb (inside_bag bi)).mpr (from_inside seed step b br bi)
      have pc := (step s hs c hc sb (heavy_bag hk ch)).mp ps
      exact outside_descendants hk step c cr cout pc x hcx hb

end Propagation

end Lax528502Proofs.TreeBagPaths
