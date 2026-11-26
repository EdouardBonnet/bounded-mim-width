import Lax528502Proofs.ComponentCounts
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace Lax528502Proofs.EdgeRank

open SimpleGraph BoundaryConnectivity ComponentCounts Relation
open scoped Classical

variable {V : Type} [Fintype V] [LinearOrder V]
noncomputable def components (G : SimpleGraph V) := count G.Adj Finset.univ
noncomputable def edges (G : SimpleGraph V) := G.edgeFinset
noncomputable def rankSum (G : SimpleGraph V) := (edges G).card+components G

private theorem edgeErase (G : SimpleGraph V) (e : Sym2 V) : edges (G.deleteEdges {e})=(edges G).erase e := by
  classical
  ext f; simp [edges,edgeSet_deleteEdges,Finset.mem_erase,and_comm]

private theorem remove (G : SimpleGraph V) (u v : V) (adj : G.Adj u v) :
    components (G.deleteEdges {s(u,v)}) = components G + (if G.IsBridge s(u,v) then 1 else 0) := by
  classical
  let H := G.deleteEdges {s(u,v)}
  have sub : H≤G := G.deleteEdges_le _
  have mono {a b : V} : EqvGen H.Adj a b → EqvGen G.Adj a b :=
    BoundaryConnectivity.map id fun _ _ e => .rel _ _ (sub e)
  have erased {a b : V} (h : G.Adj a b) : H.Adj a b ∨ (a=u ∧ b=v) ∨ (a=v ∧ b=u) := by
    by_cases eq : s(a,b)=s(u,v)
    · exact Or.inr (Sym2.eq_iff.mp eq)
    · exact Or.inl (deleteEdges_adj.mpr ⟨h,eq⟩)
  by_cases bridge : G.IsBridge s(u,v)
  · rw [if_pos bridge]
    have no : ¬EqvGen H.Adj u v := fun h => (isBridge_iff.mp bridge) ((equivReach H).mp h)
    let F := block H.Adj u
    let D := Fᶜ
    have uF : u∈F := by simp [F,block,EqvGen.refl]
    have vD : v∈D := by simpa [D,F,block] using no
    have equiv {a b : V} (ab : EqvGen H.Adj a b) : a∈F ↔ b∈F := by
      simp only [F,block,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨fun h => .trans _ _ _ h ab,fun h => .trans _ _ _ h (.symm _ _ ab)⟩
    let f (a : V) := if a∈D then a else v
    have proj (a b : V) (e : G.Adj a b) : EqvGen H.Adj (f a) (f b) := by
      rcases erased e with ab|⟨ha,hb⟩|⟨ha,hb⟩
      · have link : EqvGen H.Adj a b := .rel _ _ ab
        have same : a∈D ↔ b∈D := by simpa only [D,Finset.mem_compl] using not_congr (equiv link)
        by_cases hb : b∈D
        · simpa [f,hb,same.mpr hb] using link
        · simp only [f,if_neg hb,if_neg (fun h => hb (same.mp h))]; exact .refl _
      · rw [ha,hb]; simp [f,D,uF,show v∉F from Finset.mem_compl.mp vD,EqvGen.refl]
      · rw [ha,hb]; simp [f,D,uF,show v∉F from Finset.mem_compl.mp vD,EqvGen.refl]
    have onD : count G.Adj D=count H.Adj D := by
      apply ComponentCounts.congr; intro a ha b hb
      exact ⟨fun h => by simpa [f,ha,hb] using BoundaryConnectivity.map f proj h,mono⟩
    have onlyD : components G=count G.Adj D := by
      unfold components count; apply congrArg Finset.card; apply images (Finset.subset_univ D)
      intro a _
      by_cases h : a∈D
      · exact ⟨a,h,.refl _⟩
      · have link : EqvGen H.Adj u a := by simpa [D,F,block] using h
        exact ⟨v,vD,.trans _ _ _ (.symm _ _ (mono link)) (.rel _ _ adj)⟩
    have separated : components H=count H.Adj D+count H.Adj F := by
      apply splitCount
      · intro a; exact ⟨a,by simp only [D,Finset.mem_union,Finset.mem_compl]; tauto,.refl _⟩
      · intro a ha b hb path; exact (Finset.mem_compl.mp ha) ((equiv path).mpr hb)
    have one : count H.Adj F=1 := by
      unfold count
      rw [images (T := {u}) (Finset.singleton_subset_iff.mpr uF) (by
        intro a ha; exact ⟨u,Finset.mem_singleton_self _,.symm _ _ (by simpa [F,block] using ha)⟩)]
      simp [classes]
    change components H=components G+1
    rw [separated,one,onlyD,onD]
  · rw [if_neg bridge,Nat.add_zero]
    have alt : EqvGen H.Adj u v := (equivReach H).mpr (not_not.mp (fun h => bridge (isBridge_iff.mpr h)))
    symm; apply ComponentCounts.congr; intro a _ b _
    refine ⟨BoundaryConnectivity.map id ?_,mono⟩
    intro x y e; rcases erased e with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .rel _ _ h
    · exact alt
    · exact .symm _ _ alt

private theorem step (G : SimpleGraph V) {e : Sym2 V} (he : e∈G.edgeSet) :
    rankSum G = rankSum (G.deleteEdges {e}) + (if G.IsBridge e then 0 else 1) := by
  classical
  induction e with | h u v =>
    have one := Finset.card_erase_add_one (show s(u,v)∈edges G from mem_edgeFinset.mpr he)
    have k := remove G u v (G.mem_edgeSet.mp he)
    rw [rankSum,rankSum,edgeErase,k]; split_ifs <;> omega

private theorem smaller {H G : SimpleGraph V} (sub : H≤G) {e : Sym2 V} (he : e∈G.edgeSet) (absent : e∉H.edgeSet) :
    H≤G.deleteEdges {e} ∧ (edges (G.deleteEdges {e})).card<(edges G).card := by
  classical
  constructor
  · intro a b h
    apply deleteEdges_adj.mpr
    exact ⟨sub h,fun eq => absent ((Set.mem_singleton_iff.mp eq) ▸ (H.mem_edgeSet.mpr h))⟩
  · rw [edgeErase]; exact Finset.card_erase_lt_of_mem (mem_edgeFinset.mpr he)

theorem monotone {H G : SimpleGraph V} (sub : H≤G) : rankSum H≤rankSum G := by
  classical
  by_cases eq : H=G
  · simp [eq]
  obtain ⟨e,he,no⟩ := Set.exists_of_ssubset (edgeSet_strict_mono (lt_of_le_of_ne sub eq))
  obtain ⟨le,lt⟩ := smaller sub he no
  have h := monotone le
  rw [step G he]; omega
termination_by (edges G).card
decreasing_by exact lt

theorem unchanged {H G : SimpleGraph V} (sub : H≤G) (bridges : ∀ e∈G.edgeSet, e∉H.edgeSet → G.IsBridge e) :
    rankSum G=rankSum H := by
  classical
  by_cases eq : H=G
  · simp [eq]
  obtain ⟨e,he,no⟩ := Set.exists_of_ssubset (edgeSet_strict_mono (lt_of_le_of_ne sub eq))
  obtain ⟨le,lt⟩ := smaller sub he no
  have ih := unchanged le (fun f hf absent => (bridges f (edgeSet_mono (G.deleteEdges_le _) hf) absent).anti (G.deleteEdges_le _))
  rw [step G he,if_pos (bridges _ he no),Nat.add_zero,ih]
termination_by (edges G).card
decreasing_by exact lt

/-- Relative cycle rank is unchanged precisely when every new edge is a bridge. -/
theorem criterion {H G : SimpleGraph V} (sub : H≤G) :
    rankSum G=rankSum H ↔ ∀ e∈G.edgeSet, e∉H.edgeSet → G.IsBridge e := by
  classical
  refine ⟨?_,unchanged sub⟩
  intro eq e he no
  by_contra bad
  have mono := monotone (smaller sub he no).1
  have grow := step G he
  rw [if_neg bad] at grow
  omega

end Lax528502Proofs.EdgeRank
