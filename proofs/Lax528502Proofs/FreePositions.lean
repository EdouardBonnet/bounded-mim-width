import Lax528502Proofs.CliqueSwitches

namespace Lax528502Proofs.FreePositions

open Lax528502.CliqueConstruction CliqueSwitches

def star (p : ℕ) (xs : List ℕ) := xs.flatMap (exchange p)
def reorder (xs : List ℕ) := xs.flatMap (fun p => star p (xs.filter (p < ·)))

theorem star_idle (p : ℕ) (xs : List ℕ) (gt : ∀ q∈xs, p<q) (P : State) : Walk (star p xs) P P := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    rw [star,List.flatMap_cons,append]
    exact ⟨P,(exchange_iff _ _ (gt _ (by simp)) _ _).mpr (Or.inl rfl),ih (fun a ha => gt a (by simp [ha]))⟩

theorem star_one (p : ℕ) (xs : List ℕ) (gt : ∀ q∈xs, p<q) {q : ℕ} (mem : q∈xs) (P : State) :
    Walk (star p xs) P (twist P p q) := by
  induction xs with
  | nil => cases mem
  | cons a xs ih =>
    have before := gt a (by simp)
    have tail : ∀ z∈xs,p<z := fun z hz => gt z (List.mem_cons_of_mem a hz)
    rw [star,List.flatMap_cons,append]
    rcases List.mem_cons.mp mem with rfl|inside
    · exact ⟨_,(exchange_iff _ _ before ..).mpr (Or.inr rfl),star_idle _ _ tail _⟩
    · exact ⟨P,(exchange_iff _ _ before ..).mpr (Or.inl rfl),ih tail inside⟩

theorem star_fixed {p : ℕ} {xs : List ℕ} (gt : ∀ q∈xs,p<q) {P Q : State} (walk : Walk (star p xs) P Q)
    (z : ℕ) (other : z≠p) (unused : z∉xs) : Q z=P z := by
  induction xs generalizing P with
  | nil => obtain rfl : Q=P := walk; rfl
  | cons a xs ih =>
    obtain ⟨T,op,tail⟩ := (append _ _ _ _).mp walk
    have pair := (exchange_iff _ _ (gt a (by simp)) P T).mp op
    have e := ih (fun q hq => gt q (List.mem_cons_of_mem a hq)) tail (fun hx => unused (List.mem_cons_of_mem a hx))
    rw [e]
    rcases pair with rfl|rfl
    · rfl
    · have za : z≠a := fun eq => unused (by simp [eq])
      simp [twist,Equiv.swap_apply_of_ne_of_ne other za]

private theorem reorder_cons (p : ℕ) (xs : List ℕ) (before : ∀ q∈xs,p<q) :
    reorder (p::xs) = star p xs ++ reorder xs := by
  simp only [reorder,List.flatMap_cons,List.filter_cons,Nat.lt_irrefl,decide_false,if_false]
  rw [List.filter_eq_self.mpr (fun a ha => decide_eq_true (before a ha))]
  congr 1
  apply List.flatMap_congr
  intro a ha
  simp [Nat.not_lt.mpr (before a ha).le]

/-- Optional exchanges in lexicographic order realize every permutation
of the listed positions while fixing all other positions. -/
theorem can_reorder (xs : List ℕ) (sorted : xs.Pairwise (·<·)) (P Q : State) :
    Walk (reorder xs) P Q ↔ ∀ z∉xs, Q z=P z := by
  induction xs generalizing P Q with
  | nil =>
    change Q=P ↔ _
    simp only [List.not_mem_nil,not_false_eq_true,forall_const]
    exact ⟨fun e z => DFunLike.congr_fun e z,Equiv.ext⟩
  | cons p xs ih =>
    obtain ⟨before,order⟩ := List.pairwise_cons.mp sorted
    rw [reorder_cons _ _ before,append]
    constructor
    · rintro ⟨T,first,rest⟩ z unused
      have zp : z≠p := fun eq => unused (by simp [eq])
      have no : z∉xs := fun mem => unused (List.mem_cons_of_mem p mem)
      exact ((ih order T Q).mp rest z no).trans (star_fixed before first z zp no)
    · intro outside
      let q := P.symm (Q p)
      have color : P q=Q p := P.apply_symm_apply _
      by_cases same : q=p
      · refine ⟨P,star_idle _ _ before _,(ih order P Q).mpr ?_⟩
        intro z unused
        by_cases atP : z=p
        · subst z; exact same ▸ color.symm
        · exact outside z (by simp [atP,unused])
      · have member : q∈xs := by
          by_contra absent
          have eq := outside q (by simp [same,absent])
          exact same (Q.injective (eq.trans color))
        refine ⟨twist P p q,star_one _ _ before member _,(ih order _ Q).mpr ?_⟩
        intro z unused
        by_cases atP : z=p
        · subst z; simpa [twist] using color.symm
        · have zq : z≠q := fun eq => unused (eq ▸ member)
          simpa [twist,Equiv.swap_apply_of_ne_of_ne atP zq] using outside z (by simp [atP,unused])

end Lax528502Proofs.FreePositions
