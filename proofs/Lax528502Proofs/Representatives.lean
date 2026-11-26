import Lax528502Proofs.CutMatching
import Mathlib.Data.List.MinMax

namespace Lax528502Proofs.Representatives

open Lax528502.MimWidth Lax183560.BranchDecompositions
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]
abbrev Row (V : Type) := Finset V

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- A cut label for a solution certifies which partial solutions can
replace its restriction while retaining the same outside completion. -/
structure System (G : SimpleGraph V) (w : ℕ) where
  feasible : Row V → Prop
  score : Row V → ℕ
  extend : ∀ {S R T}, Disjoint S T → Disjoint R T → score S≤score R → score (S∪T)≤score (R∪T)
  labels : ℕ
  eligible : Row V → ℕ → Row V → Prop
  classify : ∀ {A S T}, cutMim G A≤w → S⊆A → T⊆Aᶜ → feasible (S∪T) →
    ∃ q<labels, eligible A q S ∧ ∀ R⊆A, eligible A q R → feasible (R∪T)

namespace System

variable {G : SimpleGraph V} {w : ℕ} (D : System G w)

def contained (A : Row V) (xs : List (Row V)) := ∀ S∈xs, S⊆A

def covers (A : Row V) (xs : List (Row V)) :=
  ∀ S⊆A, ∀ T⊆Aᶜ, D.feasible (S∪T) →
    ∃ R∈xs, D.feasible (R∪T) ∧ D.score S≤D.score R

noncomputable def best (p : Row V → Prop) (xs : List (Row V)) :=
  (xs.filter (fun s => decide (p s))).argmax D.score

noncomputable def thin (A : Row V) (xs : List (Row V)) :=
  (List.range D.labels).filterMap (fun i => D.best (D.eligible A i) xs)

theorem best_mem {p : Row V → Prop} {xs : List (Row V)} {S : Row V}
    (h : S∈D.best p xs) : S∈xs ∧ p S := by simpa [best] using List.argmax_mem h

theorem best_ge {p : Row V → Prop} {xs : List (Row V)} {S : Row V}
    (mem : S∈xs) (can : p S) : ∃ R∈D.best p xs, D.score S≤D.score R := by
  let ys := xs.filter (fun s => decide (p s))
  have ok : S∈ys := by simp [ys,mem,can]
  cases eq : ys.argmax D.score with
  | none => exact False.elim (List.not_mem_nil (List.argmax_eq_none.mp eq ▸ ok))
  | some R =>
    have h : R∈ys.argmax D.score := eq
    exact ⟨R,h,List.le_of_mem_argmax ok h⟩

theorem thin_size (A : Row V) (xs : List (Row V)) : (D.thin A xs).length≤D.labels := by
  simpa [thin] using (List.length_filterMap_le (f := fun i => D.best (D.eligible A i) xs) (l := List.range D.labels))

theorem thin_contained {A : Row V} {xs : List (Row V)} (hc : contained A xs) : contained A (D.thin A xs) := by
  intro S h
  obtain ⟨i,_,sel⟩ := List.mem_filterMap.mp h
  exact hc S (D.best_mem sel).1

theorem thin_covers {A : Row V} {xs : List (Row V)} (lim : cutMim G A≤w)
    (hc : contained A xs) (full : D.covers A xs) : D.covers A (D.thin A xs) := by
  intro S hs T ht doable
  obtain ⟨U,mem,can,le⟩ := full S hs T ht doable
  obtain ⟨q,lim,elig,any⟩ := D.classify lim (hc _ mem) ht can
  obtain ⟨R,top,hge⟩ := D.best_ge mem elig
  exact ⟨R,List.mem_filterMap.mpr ⟨q,List.mem_range.mpr lim,top⟩,
    any R (hc _ (D.best_mem top).1) (D.best_mem top).2,le.trans hge⟩

def pairs (xs ys : List (Row V)) := xs.flatMap fun S => ys.map (fun T => S∪T)

omit [Fintype V] in
theorem pairs_contained {A B : Row V} {xs ys : List (Row V)} (x : contained A xs) (y : contained B ys) :
    contained (A∪B) (pairs xs ys) := by
  intro U h; obtain ⟨S,hS,k⟩ := List.mem_flatMap.mp h
  obtain ⟨T,hT,rfl⟩ := List.mem_map.mp k
  exact Finset.union_subset_union (x S hS) (y T hT)

private theorem outside {A B T : Row V} (apart : Disjoint A B) (h : T⊆(A∪B)ᶜ) :
    B∪T⊆Aᶜ := by
  intro v hv; simp only [Finset.mem_compl]
  rcases Finset.mem_union.mp hv with b|t
  · exact fun a => Finset.disjoint_left.mp apart a b
  · exact fun a => (Finset.mem_compl.mp (h t)) (Finset.mem_union_left _ a)

theorem pairs_cover {A B : Row V} {xs ys : List (Row V)} (apart : Disjoint A B)
    (xc : contained A xs) (yc : contained B ys) (x : D.covers A xs) (y : D.covers B ys) :
    D.covers (A∪B) (pairs xs ys) := by
  intro S hs T ht doable
  let U := S∩A
  let W := S∩B
  have uA : U⊆A := Finset.inter_subset_right
  have wB : W⊆B := Finset.inter_subset_right
  have split : U∪W=S := by
    ext v; simp [U,W]; exact ⟨fun h => h.elim And.left And.left,fun h => (Finset.mem_union.mp (hs h)).elim
      (fun a => Or.inl ⟨h,a⟩) (fun b => Or.inr ⟨h,b⟩)⟩
  have outL : W∪T⊆Aᶜ := (Finset.union_subset_union wB Finset.Subset.rfl).trans (outside apart ht)
  have outR : A∪T⊆Bᶜ := outside apart.symm (by simpa [Finset.union_comm] using ht)
  obtain ⟨P,hP,fP,leP⟩ := x U uA (W∪T) outL (by simpa only [← Finset.union_assoc,split] using doable)
  have hpA := xc P hP
  obtain ⟨Q,hQ,fQ,leQ⟩ := y W wB (P∪T) ((Finset.union_subset_union hpA Finset.Subset.rfl).trans outR)
    (by rwa [Finset.union_left_comm])
  have hqB := yc Q hQ
  refine ⟨P∪Q,List.mem_flatMap.mpr ⟨P,hP,List.mem_map.mpr ⟨Q,hQ,rfl⟩⟩,?_,?_⟩
  · rwa [Finset.union_assoc,Finset.union_left_comm]
  · rw [← split]
    have left := D.extend (apart.mono uA wB) (apart.mono hpA wB) leP
    have right := D.extend (apart.symm.mono wB hpA) (apart.symm.mono hqB hpA) leQ
    exact left.trans (by simpa only [Finset.union_comm W P,Finset.union_comm Q P] using right)

theorem singleton_cover (a : V) : D.covers {a} [∅,{a}] := by
  intro S sub T ht yes
  have choice : S=∅ ∨ S={a} := by
    by_cases hit : a∈S
    · exact Or.inr (Finset.Subset.antisymm sub (Finset.singleton_subset_iff.mpr hit))
    · exact Or.inl (Finset.eq_empty_of_forall_notMem fun v hv => hit ((Finset.mem_singleton.mp (sub hv)) ▸ hv))
  exact ⟨S,by rcases choice with rfl|rfl <;> simp,yes,le_rfl⟩

noncomputable def rows : Lax183560.BranchDecompositions.BinaryTree V → List (Row V)
  | .leaf v => D.thin {v} [∅,{v}]
  | .fork l r => D.thin (l.leaves.toFinset∪r.leaves.toFinset) (pairs (rows l) (rows r))

theorem correct (t : Lax183560.BranchDecompositions.BinaryTree V) (nodup : t.leaves.Nodup) (width : t.cutWidth (cutMim G)≤w) :
    contained t.leaves.toFinset (D.rows t) ∧ D.covers t.leaves.toFinset (D.rows t) := by
  induction t with
  | leaf v =>
    change _ at width
    have lim : cutMim G {v}≤w := by simpa [BinaryTree.cutWidth] using width
    have hc : contained {v} [∅,{v}] := by intro S mem; simp only [List.mem_cons,List.not_mem_nil,or_false] at mem; rcases mem with rfl|rfl <;> simp
    simpa [BinaryTree.leaves,rows] using
      And.intro (D.thin_contained hc) (D.thin_covers lim hc (D.singleton_cover v))
  | fork l r hl hr =>
    let A := l.leaves.toFinset
    let B := r.leaves.toFinset
    have mem := List.nodup_append.mp nodup
    have apart : Disjoint A B := Finset.disjoint_left.mpr fun v a b => mem.2.2 v (List.mem_toFinset.mp a) v (List.mem_toFinset.mp b) rfl
    have wa := (le_max_of_le_right (le_max_left ..)).trans width
    have wb := (le_max_of_le_right (le_max_right ..)).trans width
    have left := hl mem.1 wa
    have right := hr mem.2.1 wb
    have hc := pairs_contained left.1 right.1
    have cut : cutMim G (l.leaves++r.leaves).toFinset≤w := (le_max_left ..).trans width
    have lim : cutMim G (A∪B)≤w := by simpa [A,B] using cut
    simpa only [BinaryTree.leaves,List.toFinset_append,rows] using
      And.intro (D.thin_contained hc) (D.thin_covers lim hc (D.pairs_cover apart left.1 right.1 left.2 right.2))

end System
end Lax528502Proofs.Representatives
