import Lax528502Proofs.Representatives
import Lax528502Proofs.ColorCodes
import Lax528502.GraphProblems

namespace Lax528502Proofs.DominationProfiles

open Lax528502.MimWidth Lax528502.GraphProblems Representatives NeighborProfiles ColorCodes
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n))
abbrev SetN (n : ℕ) := Finset (Fin n)

def locally (self : Bool) (S : SetN n) (v : Fin n) := (self=true ∧ v∈S) ∨ hits G S v
def good (self independent : Bool) (S : SetN n) :=
  (∀ v, locally G self S v) ∧ (independent=true → compatible G S S)

theorem independent_iff (S : SetN n) : compatible G S S ↔ G.IsIndepSet (S : Set (Fin n)) := by
  rw [SimpleGraph.isIndepSet_iff]; constructor
  · intro h a ha b hb _ adj; exact h b hb ⟨a,ha,adj⟩
  · intro h a ha hit; obtain ⟨b,hb,edge⟩ := hit
    exact h hb ha (G.ne_of_adj edge) edge

theorem dom (S : SetN n) : good G true false S ↔ Problem.dominating.Feasible G S := by
  simp [good,locally,Problem.Feasible,Dominates,hits]
theorem total (S : SetN n) : good G false false S ↔ Problem.totalDominating.Feasible G S := by
  simp [good,locally,Problem.Feasible,hits]
theorem indep (S : SetN n) : good G true true S ↔ Problem.independentDominating.Feasible G S := by
  simp [good,locally,independent_iff,Problem.Feasible,Dominates,hits]

def test (self independent : Bool) (A X Y S : SetN n) :=
  Same G A X S ∧
  (∀ v∈A, locally G self S v ∨ hits G Y v) ∧
  (independent=true → compatible G S S ∧ compatible G S Y)

private theorem internal {A S T : SetN n} {self : Bool} (out : T⊆Aᶜ) {v : Fin n} (hin : v∈A) :
    locally G self (S∪T) v ↔ locally G self S v ∨ hits G T v := by
  have h : v∉T := fun ht => Finset.mem_compl.mp (out ht) hin
  simp [locally,union_hits,h,or_assoc]

private theorem local_union {A B : SetN n} {v : Fin n} {self : Bool} :
    locally G self A v → locally G self (A∪B) v := by
  rintro (⟨s,h⟩|h)
  · exact Or.inl ⟨s,Finset.mem_union_left _ h⟩
  · exact Or.inr (hits_mono G Finset.subset_union_left h)

private theorem compatUnion (S T : SetN n) :
    compatible G (S∪T) (S∪T) ↔ compatible G S S ∧ compatible G S T ∧ compatible G T T := by
  constructor
  · intro h
    have part {P Q : SetN n} (hp : P⊆S∪T) (hq : Q⊆S∪T) : compatible G P Q :=
      fun a ha hit => h a (hp ha) (hits_mono G hq hit)
    exact ⟨part Finset.subset_union_left Finset.subset_union_left,part Finset.subset_union_left Finset.subset_union_right,
      part Finset.subset_union_right Finset.subset_union_right⟩
  · rintro ⟨ss,st,tt⟩ a ha hit
    rcases Finset.mem_union.mp ha with hs|ht <;> rcases (union_hits G S T a).mp hit with hS|hT
    · exact ss a hs hS
    · exact st a hs hT
    · exact compatible_symm G st a ht hS
    · exact tt a ht hT

theorem separation {A S T X Y : SetN n} {self independent : Bool}
    (inside : S⊆A) (outside : T⊆Aᶜ) (propX : Same G A X S) (propY : Same G Aᶜ Y T)
    (solution : good G self independent (S∪T)) :
    test G self independent A X Y S ∧
      ∀ R⊆A, test G self independent A X Y R → good G self independent (R∪T) := by
  have eqY (v : Fin n) (mem : v∈A) : hits G Y v ↔ hits G T v := propY v (by simpa using mem)
  refine ⟨⟨propX,?_,?_⟩,?_⟩
  · intro v hv
    exact ((internal G outside hv).mp (solution.1 v)).imp_right (eqY v hv).mpr
  · intro flag
    obtain ⟨ss,st,_⟩ := (compatUnion G S T).mp (solution.2 flag)
    exact ⟨ss,fun v hv h => st v hv ((eqY v (inside hv)).mp h)⟩
  · rintro R sub ⟨rx,domR,indR⟩
    constructor
    · intro v; by_cases hv : v∈A
      · exact (internal G outside hv).mpr ((domR v hv).imp_right (eqY v hv).mp)
      · have hS : v∉S := fun h => hv (inside h)
        have hR : v∉R := fun h => hv (sub h)
        have eq := (propX v hv).symm.trans (rx v hv)
        have h := solution.1 v
        simpa only [locally,Finset.mem_union,hS,hR,false_or,union_hits,eq] using h
    · intro flag
      obtain ⟨rr,ry⟩ := indR flag
      exact (compatUnion G R T).mpr ⟨rr,fun v hv hit => ry v hv ((eqY v (sub hv)).mpr hit),
        ((compatUnion G S T).mp (solution.2 flag)).2.2⟩

theorem extendMin {S R T : SetN n} (a : Disjoint S T) (b : Disjoint R T) (score : n-S.card≤n-R.card) :
    n-(S∪T).card≤n-(R∪T).card := by
  have lim (A : SetN n) : A.card≤n := by simpa using Finset.card_le_univ A
  rw [Finset.card_union_of_disjoint a,Finset.card_union_of_disjoint b]; have := lim S; have := lim R; omega

noncomputable def system (w : ℕ) (self independent : Bool) : System G w where
  feasible := good G self independent
  score S := n-S.card
  extend := extendMin
  labels := count n w 2
  eligible A q := test G self independent A (family n w 2 q 0) (family n w 2 q 1)
  classify := by
    intro A S T lim inside outside solution
    obtain ⟨X,_,sx,hx⟩ := small G A S inside
    obtain ⟨Y,_,sy,hy⟩ := small G Aᶜ T outside
    let names : Fin 2 → SetN n := ![X,Y]
    have cap : ∀ j, (names j).card≤w := by
      intro j; fin_cases j
      · exact sx.trans lim
      · exact sy.trans ((CutMatching.complement A).le.trans lim)
    obtain ⟨q,le,eq⟩ := encodeFamily names cap
    refine ⟨q,le,?_⟩
    rw [eq]
    exact separation G inside outside hx hy solution

end Lax528502Proofs.DominationProfiles
