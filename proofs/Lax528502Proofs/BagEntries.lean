import Lax528502Proofs.BagCells

namespace Lax528502Proofs.BagEntries

open Lax528502 Lax528502.AuxiliaryTree Lax528502.TreeBags Lax228581.TwinWidth
open Lax528502Proofs.CountingTerms Lax528502Proofs.CountingLogic Lax528502Proofs.BagTape
open Lax528502Proofs.HeavyQuery Lax528502Proofs.StageMarks Lax528502Proofs.MarkerIndices
open Lax528502Proofs.MarkerEdges Lax528502Proofs.TreeMarkers Lax528502Proofs.BagCells
open Lax528502Proofs.HierarchyTree Lax528502Proofs.HierarchyGeometry

variable {V : Type} [Fintype V] [DecidableEq V] {n k : ℕ} (o : Fin n ≃ V) {G : SimpleGraph V}
variable (S : PartitionSequence G 2) (t : ℕ)

theorem atNode_spec (hn : 0 < n) (i : Term k) (f : Term (k+1)) (ρ : Fin k → ℕ)
    {q : ℕ} {s : AuxiliaryTree.Tree V} (mark : (rootMarks o S)[q]? = some (some s))
    (idx : ev o S t i ρ = rank (rootMarks o S) q) :
    Yes o S t (atNode i f) ρ ↔ Yes o S t f (Fin.cases q ρ) := by
  have size := slot_count o S hn
  change Holds (someBelow rawSlots _) _ _ _ ↔ _
  rw [holds_below _ _ _ _ _ (show rawSlots.eval (data o S t) (domain n t) ρ ≤ _ from slot_bound o S t)]
  change (∃ j < 2*n-1, _) ↔ _
  have parts (j : ℕ) (hj : j < (rootMarks o S).length) :
      Holds (real here * (equal (rankAt here) (lift i) * f)) (data o S t) (domain n t) (Fin.cases j ρ) ↔
      (∃ x, (rootMarks o S)[j]? = some (some x)) ∧
        rank (rootMarks o S) j = rank (rootMarks o S) q ∧ Yes o S t f (Fin.cases j ρ) := by
    let η : Fin (k+1) → ℕ := Fin.cases j ρ
    have test := real_spec' (k := k+1) o S t hn here η hj
    have rnk := rank_value (k := k+1) o S t hn here η hj.le
    change (rankAt (here : Term (k+1))).eval _ _ η = rank _ j at rnk
    simp only [η] at rnk test
    simp only [holds_and,holds_equal,eval_lift,rnk,test]
    change (((rootMarks o S)[j]?).join.isSome = true ∧ _ = ev o S t i ρ ∧ _) ↔ _
    rw [lookup_real,idx]
  constructor
  · rintro ⟨j,hj,yes⟩
    obtain ⟨⟨x,hx⟩,eq,ok⟩ := (parts j (by rwa [size])).mp yes
    have one := rank_at hx
    rw [eq,rank_at mark] at one
    obtain rfl : s = x := Option.some.inj one
    have pos := unique_pos (full_nodup o S) hx mark
    exact pos ▸ ok
  · intro yes
    have len := (List.getElem?_eq_some_iff.mp mark).choose
    exact ⟨q,size ▸ len,(parts q len).mpr ⟨⟨s,mark⟩,rfl,yes⟩⟩

theorem edge_spec (hn : 0 < n) {r : AuxiliaryTree.Tree V} (hr : tree S (vertices o) = some r)
    (a b : Term k) (ρ : Fin k → ℕ) (i j : Position (some r))
    (ha : ev o S t a ρ = i) (hb : ev o S t b ρ = j) :
    Yes o S t (edgeEntry a b) ρ ↔ TreeBags.adjacent ((nodes (some r)).get i) ((nodes (some r)).get j) := by
  obtain ⟨p,s,sp,pi,si⟩ := real_positions o S hr i
  obtain ⟨q,u,uq,qj,uj⟩ := real_positions o S hr j
  rw [si,uj]
  unfold edgeEntry
  rw [atNode_spec o S t hn _ _ _ sp (ha.trans pi.symm)]
  have hb' : ev o S t (lift b) (Fin.cases p ρ) = rank (rootMarks o S) q := by simpa [ev] using hb.trans qj.symm
  rw [atNode_spec o S t hn _ _ _ uq hb']
  let η : Fin (k+2) → ℕ := Fin.cases q (Fin.cases p ρ)
  have down := (child_spec' o S t (lift here) here η).trans (child_iff o S (p := p) (q := q) sp uq)
  have up := (child_spec' o S t here (lift here) η).trans (child_iff o S (p := q) (q := p) uq sp)
  exact (holds_or _ _ _ _ η).trans (or_congr down up)

theorem incidence_spec (hn : 0 < n) {r : AuxiliaryTree.Tree V} (hr : tree S (vertices o) = some r)
    (a b : Term k) (ρ : Fin k → ℕ) (i : Position (some r)) (j : Fin n)
    (ha : ev o S t a ρ = i) (hb : ev o S t b ρ = j) :
    Yes o S t (bagEntry a b) ρ ↔ o j ∈ bag G (4*(t-1)) ((nodes (some r)).get i) := by
  obtain ⟨p,s,sp,pi,si⟩ := real_positions o S hr i
  rw [si,bagEntry,atNode_spec o S t hn _ _ _ sp (ha.trans pi.symm)]
  let η : Fin (k+1) → ℕ := Fin.cases p ρ
  exact bag_spec (k := k+1) o S t hn hr here (lift b) η sp (o j) (by simpa [ev,η] using hb)

theorem has_tree (hn : 0 < n) : ∃ r, tree S (vertices o) = some r := by
  letI : Nonempty V := ⟨o ⟨0,hn⟩⟩
  obtain ⟨r,hr,_,_⟩ := stage_correct S (all_vertices o) le_rfl (ends S)
  have non : vertices o ≠ [] := fun h => by have := congrArg List.length h; simp [vertices] at this; omega
  exact ⟨r,by simpa only [tree,if_neg non] using hr⟩

theorem no_tree (hz : n = 0) : tree S (vertices o) = none := by
  have empty : vertices o = [] := List.length_eq_zero_iff.mp (by simp [vertices,hz])
  rw [tree,if_pos empty]

theorem node_count (ρ : Fin k → ℕ) :
    ev o S t nodesCount ρ = (nodes (tree S (vertices o))).length := by
  by_cases hn : 0 < n
  · obtain ⟨r,main⟩ := has_tree o S hn
    have size := slot_count o S hn
    have lim : ev o S t (rawSlots : Term k) ρ = (rootMarks o S).length := size.symm
    have h := rank_value o S t hn rawSlots ρ lim.le
    rw [lim,rank,List.take_length,full_marks o S main,real_marks] at h
    simpa only [ev,nodesCount,eval_choose,show orderSize.eval (data o S t) (domain n t) ρ = n from rfl,
      if_pos hn,main,nodes,List.length_map] using h
  · have zero := Nat.eq_zero_of_not_pos hn
    simp only [ev,nodesCount,eval_choose,show orderSize.eval (data o S t) (domain n t) ρ = n from rfl,if_neg hn,
      eval_num,no_tree o S zero,nodes,List.length_singleton]

end Lax528502Proofs.BagEntries
