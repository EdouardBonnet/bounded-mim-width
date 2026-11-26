import Lax528502Proofs.OptimizationTables
import Lax528502Proofs.WordGraph

namespace Lax528502Proofs.JointProfiles

open Lax528502.MimWidth Representatives WordPrograms WordEnumeration OptimizationTables

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {w : ℕ}

/-- The first objective supplies the score. Both sets of cut certificates
must admit the candidate and preserve their respective completions. -/
noncomputable def both (P Q : System G w) : System G w where
  feasible S := P.feasible S ∧ Q.feasible S
  score := P.score
  extend := P.extend
  labels := P.labels*Q.labels
  eligible A i S := P.eligible A (i/Q.labels) S ∧ Q.eligible A (i%Q.labels) S
  classify := by
    rintro A S T width sub out ⟨a,b⟩
    obtain ⟨i,hi,p,allP⟩ := P.classify width sub out a
    obtain ⟨j,hj,q,allQ⟩ := Q.classify width sub out b
    have eq₁ : (j+i*Q.labels)/Q.labels=i := by rw [Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt hj,Nat.zero_add]
    have eq₂ : (j+i*Q.labels)%Q.labels=j := by rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hj]
    refine ⟨j+i*Q.labels,?_,by simpa only [eq₁,eq₂] using And.intro p q,?_⟩
    · exact (show j+i*Q.labels<(i+1)*Q.labels by rw [Nat.succ_mul]; omega).trans_le (Nat.mul_le_mul_right _ hi)
    · simp only [eq₁,eq₂]; rintro R h ⟨ok,yes⟩; exact ⟨allP R h ok,allQ R h yes⟩

variable {X : Type} {src : X → Tape} {n : X → ℕ} {graph : (x : X) → SimpleGraph (Fin (n x))}
variable {P Q : (x : X) → System (graph x) w}

theorem evaluator
    (left : Evaluator src (fun x => ⟨n x,graph x,P x⟩))
    (right : Evaluator src (fun x => ⟨n x,graph x,Q x⟩)) :
    Evaluator src (fun x => ⟨n x,graph x,both (P x) (Q x)⟩) where
  vertices := left.vertices
  profiles := left.profiles.mul right.profiles
  quality := left.quality
  eligible φ input A a _ code S s :=
    WordLogic.and (left.eligible φ input A a _ (div code (right.profiles.recode φ input).scalar) S s)
      (right.eligible φ input A a _ (WordGraph.rem code (right.profiles.recode φ input).scalar) S s)
  feasible φ input S s := WordLogic.and (left.feasible φ input S s) (right.feasible φ input S s)

end Lax528502Proofs.JointProfiles
