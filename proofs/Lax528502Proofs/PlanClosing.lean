import Lax528502Proofs.FreePositions
import Lax528502Proofs.RoutingSweep

namespace Lax528502Proofs.PlanClosing

open Lax528502.CliqueConstruction Lax528502.ColoringGadgets CliqueSwitches FreePositions RoutingSweep RoutingSweep.Network

def swaps (l : ℕ) := (List.range l).map fun i => (EdgePattern.swap (2*i) (2*i+1) : Step)

def flip : ℕ → State
  | 0 => Equiv.refl _
  | l+1 => (flip l).trans (Equiv.swap (2*l) (2*l+1))

theorem flip_outside (l x : ℕ) (hx : 2*l≤x) : flip l x=x := by
  induction l with
  | zero => rfl
  | succ l ih =>
    change Equiv.swap (2*l) (2*l+1) (flip l x)=x
    rw [ih (by omega),Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]

theorem flip_pair {i l : ℕ} (hi : i<l) : flip l (2*i)=2*i+1 ∧ flip l (2*i+1)=2*i := by
  induction l with
  | zero => omega
  | succ l ih =>
    change Equiv.swap (2*l) (2*l+1) (flip l (2*i))=2*i+1 ∧ Equiv.swap (2*l) (2*l+1) (flip l (2*i+1))=2*i
    by_cases eq : i=l
    · subst i
      rw [flip_outside _ _ (by omega),flip_outside _ _ (by omega),Equiv.swap_apply_left,Equiv.swap_apply_right]
      exact ⟨rfl,rfl⟩
    · obtain ⟨even,odd⟩ := ih (by omega)
      rw [even,odd,Equiv.swap_apply_of_ne_of_ne (by omega : 2*i+1≠2*l) (by omega),
        Equiv.swap_apply_of_ne_of_ne (by omega : 2*i≠2*l) (by omega)]
      exact ⟨rfl,rfl⟩

theorem swaps_iff (l : ℕ) (P Q : State) : Walk (swaps l) P Q ↔ P=(flip l).trans Q := by
  induction l generalizing Q with
  | zero => exact eq_comm
  | succ l ih =>
    rw [swaps,List.range_succ,List.map_append,append]
    change (∃ T, Walk (swaps l) P T ∧ Walk [.swap (2*l) (2*l+1)] T Q) ↔ _
    rw [show (∃ T, Walk (swaps l) P T ∧ Walk [.swap (2*l) (2*l+1)] T Q) ↔
        Walk (swaps l) P (twist Q (2*l) (2*l+1)) by
      simp only [singleton,Next]
      constructor
      · rintro ⟨T,h,rfl⟩; rwa [twice]
      · intro h; exact ⟨_,h,(twice ..).symm⟩]
    exact ih _

def free (l active : ℕ) := (List.range active).filter fun p => !(p<2*l && p%2==1)

theorem free_order (l active : ℕ) : (free l active).Pairwise (·<·) := List.pairwise_lt_range.filter _

theorem mem_free (l active p : ℕ) : p∈free l active ↔ p<active ∧ ¬(p<2*l ∧ p%2=1) := by
  simp [free,not_and]; omega

theorem outside_route (D : Network) (O : D.Ordered) {P Q : State} (walk : Walk D.route P Q) (p : ℕ)
    (high : D.vertices+D.edges≤p) : Q p=P p := by
  obtain ⟨t⟩ := (trace_iff D P Q).mpr walk
  have fixed := stable O t 0 D.vertices (by omega) le_rfl p (by
    intro j _ lt
    have small := O.position_lt j lt
    exact ⟨by omega,fun h => (Nat.not_lt_of_ge high) (((O.incoming _ lt _).mp h).1.2),
      fun h => (Nat.not_lt_of_ge high) (((O.outgoing _ lt _).mp h).1.2)⟩)
  simpa only [t.initial,t.final] using fixed

theorem closed (D : Network) (O : D.Ordered) (l : ℕ) (bound : 2*l≤D.vertices) :
    Walk (D.route ++ reorder (free l (D.vertices+D.edges)) ++ swaps l) (Equiv.refl _) (Equiv.refl _) ↔
    ∃ Q : State, Walk D.route (Equiv.refl _) Q ∧ ∀ i : Fin l, Q (2*i.val+1)=2*i.val := by
  rw [List.append_assoc,append]
  refine exists_congr fun Q => and_congr_right fun route => ?_
  rw [append]
  constructor
  · rintro ⟨R,arrange,last⟩ i
    have eq : R=flip l := (swaps_iff ..).mp last
    have fixed := (can_reorder _ (free_order ..) Q R).mp arrange (2*i.val+1)
      (by rw [mem_free]; have := i.isLt; omega)
    exact fixed.symm.trans ((DFunLike.congr_fun eq _).trans (flip_pair i.isLt).2)
  · intro deliver
    refine ⟨flip l,(can_reorder _ (free_order ..) ..).mpr ?_,(swaps_iff ..).mpr rfl⟩
    intro x away
    by_cases big : D.vertices+D.edges≤x
    · exact (flip_outside _ _ (by omega)).trans (outside_route D O route x big).symm
    · rw [mem_free] at away
      have privateOdd : x<2*l ∧ x%2=1 := by by_contra h; exact away ⟨by omega,h⟩
      let i : Fin l := ⟨x/2,by omega⟩
      have eq : x=2*i.val+1 := by dsimp [i]; omega
      rw [eq,(flip_pair i.isLt).2,deliver]

end Lax528502Proofs.PlanClosing
