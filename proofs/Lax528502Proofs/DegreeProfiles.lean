import Lax528502Proofs.NeighborProfiles

namespace Lax528502Proofs.DegreeProfiles

open Lax528502.MimWidth NeighborProfiles
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

noncomputable def count (S : Finset V) (v : V) := (S.filter (fun u => G.Adj u v)).card

omit [Fintype V] [DecidableEq V] in
theorem positive (S : Finset V) (v : V) : 0<count G S v ↔ hits G S v := by
  classical simp [count,Finset.card_pos,Finset.Nonempty,hits]

omit [Fintype V] in
theorem add {S T : Finset V} (v : V) (apart : Disjoint S T) :
    count G (S∪T) v=count G S v+count G T v := by
  classical unfold count; rw [Finset.filter_union]
  exact Finset.card_union_of_disjoint (apart.mono (Finset.filter_subset ..) (Finset.filter_subset ..))

def Same (d : ℕ) (A R S : Finset V) := ∀ v∉A, min d (count G R v)=min d (count G S v)

/-- Peeling off one neighborhood representative at a time preserves all
outside neighbor counts truncated at (d), with at most (dw) vertices. -/
theorem small (d : ℕ) (A S : Finset V) (sub : S⊆A) :
    ∃ R⊆S, R.card≤d*cutMim G A ∧ Same G d A R S := by
  classical
  induction d generalizing S with
  | zero => exact ⟨∅,Finset.empty_subset _,by simp,fun _ _ => by simp⟩
  | succ d ih =>
    obtain ⟨P,hp,sizeP,one⟩ := NeighborProfiles.small G A S sub
    obtain ⟨Q,hq,sizeQ,rest⟩ := ih (S\P) (Finset.sdiff_subset.trans sub)
    have dis : Disjoint P (S\P) := Finset.disjoint_left.mpr fun v pv t => (Finset.mem_sdiff.mp t).2 pv
    have eq : P∪(S\P)=S := by ext v; simp only [Finset.mem_union,Finset.mem_sdiff]; have h : v∈P → v∈S := fun m => hp m; tauto
    refine ⟨P∪Q,Finset.union_subset hp (hq.trans Finset.sdiff_subset),?_,?_⟩
    · rw [Finset.card_union_of_disjoint (dis.mono_right hq),Nat.succ_mul]; omega
    · intro y hy
      have counts := add G y dis
      rw [eq] at counts
      have first := one y hy
      have same := rest y hy
      rw [add G y (dis.mono_right hq),counts]
      by_cases hit : hits G S y
      · have pos := (positive G P y).mpr (first.mpr hit)
        omega
      · have no : ¬hits G Q y := fun h => hit (hits_mono G (hq.trans Finset.sdiff_subset) h)
        have orig := (positive G S y).not.mpr hit
        have rem := (positive G Q y).not.mpr no
        omega

end Lax528502Proofs.DegreeProfiles
