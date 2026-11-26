import Lax528502Proofs.HeavyQuery

namespace Lax528502Proofs.BagCells

open Lax528502 Lax528502.AuxiliaryTree Lax528502.TreeBags Lax228581.TwinWidth
open Lax528502Proofs.CountingTerms Lax528502Proofs.CountingLogic Lax528502Proofs.BagTape
open Lax528502Proofs.HeavyQuery Lax528502Proofs.StageMarks Lax528502Proofs.MarkerIndices
open Lax528502Proofs.MarkerEdges Lax528502Proofs.TreeMarkers Lax528502Proofs.WordPositions
open Lax528502Proofs.HierarchyTree Lax528502Proofs.HierarchyGeometry Lax528502Proofs.TreeTopology

variable {V : Type} {k : ℕ}

def rawSlots : Term k := 2*orderSize-1
def insideTest (p u : Term k) := support p u * someBelow orderSize
  ((1-support (lift p) here) * ((1-heavyTest (lift p) here) * BagTape.adjacent (lift u) here))
def fromChild (p u : Term k) := someBelow rawSlots
  (real here * (child (lift p) here * insideTest here (lift u)))
def bagTest (p u : Term k) := choose (token p) (equal (token p) (u+2)) (heavyTest p u+fromChild p u)
def atNode (i : Term k) (f : Term (k+1)) := someBelow rawSlots (real here * (equal (rankAt here) (lift i) * f))
def edgeEntry (i j : Term k) := atNode i (atNode (lift j) (child (lift here) here + child here (lift here)))
def bagEntry (i v : Term k) := atNode i (bagTest here (lift v))
def nodesCount : Term k := choose orderSize (rankAt rawSlots) 1

theorem holds_choose (xs : List ℕ) (N : ℕ) (ρ : Fin k → ℕ) (p a b : Term k) :
    Holds (choose p a b) xs N ρ ↔ if 0 < p.eval xs N ρ then Holds a xs N ρ else Holds b xs N ρ := by
  simp only [Holds,eval_choose]; split_ifs <;> rfl

variable [Fintype V] [DecidableEq V] {n : ℕ} (o : Fin n ≃ V) {G : SimpleGraph V}
variable (S : PartitionSequence G 2) (t : ℕ)

theorem slot_count (hn : 0 < n) : (rootMarks o S).length = 2*n-1 := by
  rw [← root_length o S hn,← root_labels o S,List.length_map]

include o S in
theorem slot_bound : 2*n-1 ≤ domain n t := (BagQueries.slots_fit o S).trans (input_fits o S t)
include o S in
theorem vertex_bound : n ≤ domain n t := (MatrixRead.dimensions o G S).1.trans (input_fits o S t)

theorem inside_spec (p u : Term k) (ρ : Fin k → ℕ) {s : AuxiliaryTree.Tree V}
    (mark : (rootMarks o S)[ev o S t p ρ]? = some (some s)) (x : V) (ux : ev o S t u ρ = o.symm x) :
    Yes o S t (insideTest p u) ρ ↔ x ∈ ChainCuts.inside G s.support (4*(t-1)) := by
  classical
  have inX := (support_spec' o S t p u ρ x ux).trans (below_iff o S mark x)
  simp only [Yes,insideTest,holds_and,inX,ChainCuts.inside,Finset.mem_filter]
  apply and_congr_right
  intro _
  rw [holds_below _ _ _ _ _ (show orderSize.eval (data o S t) (domain n t) ρ ≤ _ from vertex_bound o S t)]
  change (∃ i < n, _) ↔ _
  have test (i : Fin n) : Yes o S t ((1-support (lift p) here)*((1-heavyTest (lift p) here)*BagTape.adjacent (lift u) here))
      (Fin.cases i.val ρ) ↔ o i ∉ s.support ∧ o i ∉ ChainCuts.heavy G s.support (4*(t-1)) ∧ G.Adj x (o i) := by
    let η : Fin (k+1) → ℕ := Fin.cases i.val ρ
    have m : (rootMarks o S)[ev o S t (lift p) η]? = some (some s) := by simpa [ev,η] using mark
    have index : ev o S t here η = (o.symm (o i)).val := by simp [η,ev]
    have block := (support_spec' o S t (lift p) here η (o i) index).trans (below_iff o S m (o i))
    have heavy := heavy_spec o S t (lift p) here η m (o i) index
    have edge := adj_spec o S t (lift u) here η (o.symm x) i (by simpa [ev,η] using ux) rfl
    simp only [Yes,η] at block heavy edge ⊢
    simp only [holds_and,holds_not,block,heavy,edge,Equiv.apply_symm_apply]
  exact ⟨fun ⟨i,hi,ok⟩ => ⟨_,(test ⟨i,hi⟩).mp ok⟩,fun ⟨v,h⟩ =>
    ⟨_,(o.symm v).isLt,(test (o.symm v)).mpr (by simpa using h)⟩⟩

private theorem child_labels (cs : List (AuxiliaryTree.Tree V)) (k : ℕ) (v : V) :
    v ∈ childLabels G k cs ↔ ∃ c ∈ cs, v ∈ ChainCuts.inside G c.support k := by
  induction cs with
  | nil => simp [childLabels]
  | cons a cs ih =>
    change v ∈ (ChainCuts.inside G a.support k ∪ childLabels G k cs) ↔ _
    simp only [Finset.mem_union,ih,List.mem_cons,exists_eq_or_imp]

theorem lookup_real {α : Type} {xs : List (Option α)} {q : ℕ} :
    (xs[q]?).join.isSome ↔ ∃ a, xs[q]? = some (some a) := by
  cases h : xs[q]? with
  | none => simp
  | some a => cases a <;> simp

theorem marker_exists {r : AuxiliaryTree.Tree V} (h : tree S (vertices o) = some r) {s : AuxiliaryTree.Tree V}
    (hs : s ∈ subtrees r) : ∃ q : ℕ, (rootMarks o S)[q]? = some (some s) := by
  rw [← real_marks,← full_marks o S h] at hs
  obtain ⟨u,hu,e⟩ := List.mem_filterMap.mp hs
  change u = some s at e
  subst u
  exact List.mem_iff_getElem?.mp hu

attribute [local irreducible] real child insideTest heavyTest in
theorem child_test (hn : 0 < n) {r : AuxiliaryTree.Tree V} (hr : tree S (vertices o) = some r)
    (p u : Term k) (ρ : Fin k → ℕ) {s : AuxiliaryTree.Tree V}
    (mark : (rootMarks o S)[ev o S t p ρ]? = some (some s)) (v : V) (uv : ev o S t u ρ = o.symm v) :
    Yes o S t (fromChild p u) ρ ↔ v ∈ childLabels G (4*(t-1)) (children s) := by
  have size := slot_count o S hn
  rw [child_labels]
  change Holds (someBelow rawSlots _) _ _ _ ↔ _
  rw [holds_below _ _ _ _ _ (show rawSlots.eval (data o S t) (domain n t) ρ ≤ _ from slot_bound o S t)]
  change (∃ j < 2*n-1, _) ↔ _
  have one (q : ℕ) (c : AuxiliaryTree.Tree V) (atQ : (rootMarks o S)[q]? = some (some c)) :
      Yes o S t (real here * (child (lift p) here * insideTest here (lift u))) (Fin.cases q ρ) ↔
        c ∈ children s ∧ v ∈ ChainCuts.inside G c.support (4*(t-1)) := by
    let η : Fin (k+1) → ℕ := Fin.cases q ρ
    have len := (List.getElem?_eq_some_iff.mp atQ).choose
    have real := (real_spec' o S t hn here η len).mpr (lookup_real.mpr ⟨c,atQ⟩)
    have edges := (child_spec' o S t (lift p) here η).trans (child_iff o S
      (by simpa only [ev,η,eval_lift] using mark) atQ)
    have ins := inside_spec o S t here (lift u) η atQ v (by simpa only [ev,η,eval_lift] using uv)
    simp only [Yes,η] at real edges ins ⊢
    simp only [holds_and,real,true_and,edges,ins]
  constructor
  · rintro ⟨q,hq,cond⟩
    have conjunction := cond
    rw [holds_and] at conjunction
    have bound : q < (rootMarks o S).length := by rwa [size]
    let η : Fin (k+1) → ℕ := Fin.cases q ρ
    have lookup := (real_spec' (k := k+1) o S t hn here η bound).mp conjunction.1
    change ((rootMarks o S)[q]?).join.isSome at lookup
    obtain ⟨c,atQ⟩ := lookup_real.mp lookup
    exact ⟨c,(one q c atQ).mp cond⟩
  · rintro ⟨c,hc,mem⟩
    have hs : s ∈ subtrees r := by
      rw [← real_marks,← full_marks o S hr]
      exact List.mem_filterMap.mpr ⟨_,List.mem_of_getElem? mark,rfl⟩
    obtain ⟨q,atQ⟩ := marker_exists o S hr (desc_trans r hs (child_mem hc))
    exact ⟨q,size ▸ (List.getElem?_eq_some_iff.mp atQ).choose,(one q c atQ).mpr ⟨hc,mem⟩⟩

theorem bag_spec (hn : 0 < n) {r : AuxiliaryTree.Tree V} (hr : tree S (vertices o) = some r)
    (p u : Term k) (ρ : Fin k → ℕ) {s : AuxiliaryTree.Tree V}
    (mark : (rootMarks o S)[ev o S t p ρ]? = some (some s)) (v : V) (uv : ev o S t u ρ = o.symm v) :
    Yes o S t (bagTest p u) ρ ↔ v ∈ bag G (4*(t-1)) (some s) := by
  have tok := token_value o S t hn p ρ (mark_value o S mark)
  have heavy := heavy_spec o S t p u ρ mark v uv
  have children := child_test o S t hn hr p u ρ mark v uv
  simp only [Yes] at heavy children ⊢
  simp only [bagTest,holds_choose,holds_equal,holds_or]
  simp only [ev] at tok uv
  rw [tok,eval_add,eval_num,uv,heavy,children]
  cases s <;> simp [label,bag,Fin.val_inj,eq_comm]

end Lax528502Proofs.BagCells
