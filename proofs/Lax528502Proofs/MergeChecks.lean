import Lax528502.CliqueConstruction
import Lax528502Proofs.SequenceRelations

namespace Lax528502Proofs.MergeChecks

open Lax528502.CliqueConstruction SequenceRelations

variable {V : Type} [Fintype V] [DecidableEq V]
abbrev Label (V : Type) := V → ℕ
abbrev MergeList := List (ℕ × ℕ)
def relation (r : Label V) (x y : V) := r x=r y
def changeLabel (r : Label V) (a b : ℕ) : Label V := fun x => if r x=b then a else r x
def run (r : Label V) (ops : MergeList) : Label V := fun x => representative ops (r x)
def stage (r : Label V) (ops : MergeList) (i : ℕ) : Label V := run r (ops.take i)

omit [Fintype V] [DecidableEq V] in
theorem run_append (r : Label V) (xs ys : MergeList) : run r (xs++ys)=run (run r xs) ys := by
  funext u; simp [run,representative,List.foldl_append]

omit [Fintype V] [DecidableEq V] in
theorem joined_change (r : Label V) (x y : V) (a b : ℕ) (hx : r x=a) (hy : r y=b) (ne : a≠b) :
    SequenceRelations.merges (relation r) (relation (changeLabel r a b)) := by
  refine ⟨x,y,by simp only [relation,hx,hy,ne,not_false_eq_true],?_⟩
  intro u v
  simp only [relation,joined,changeLabel,hx,hy]
  split_ifs <;> grind

structure Certified (G : SimpleGraph V) (r : Label V) (ops : MergeList) (t : Label V) : Prop where
  result : run r ops=t
  steps : ∀ i<ops.length, SequenceRelations.merges (relation (stage r ops i)) (relation (stage r ops (i+1)))
  degrees : ∀ i≤ops.length, degreeOK G.Adj (relation (stage r ops i))

namespace Certified

variable {G : SimpleGraph V} {r s t : Label V} {xs ys : MergeList}

omit [Fintype V] [DecidableEq V] in
theorem nil (h : degreeOK G.Adj (relation r)) : Certified G r [] r :=
  ⟨rfl,by simp,fun i _ => by rw [stage,List.take_nil]; exact h⟩

omit [Fintype V] [DecidableEq V] in
theorem one (a b : ℕ) (x y : V) (hx : r x=a) (hy : r y=b) (ne : a≠b) (eq : changeLabel r a b=t)
    (before : degreeOK G.Adj (relation r)) (after : degreeOK G.Adj (relation t)) : Certified G r [(a,b)] t where
  result := eq
  steps := by
    intro i hi; have zero : i=0 := by simpa using hi
    subst i; exact joined_change r x y a b hx hy ne
  degrees := by
    intro i hi; cases i with
    | zero => exact before
    | succ i =>
      have all : [(a,b)].length ≤ i+1 := by simp
      rw [stage,List.take_of_length_le all]
      change degreeOK G.Adj (relation (changeLabel r a b))
      exact eq ▸ after

omit [Fintype V] [DecidableEq V] in
theorem append (A : Certified G r xs s) (B : Certified G s ys t) : Certified G r (xs++ys) t := by
  have left (i : ℕ) (hi : i≤xs.length) : stage r (xs++ys) i=stage r xs i := by
    simp only [stage,List.take_append_of_le_length hi]
  have right (i : ℕ) (hi : xs.length ≤ i) : stage r (xs++ys) i=stage s ys (i-xs.length) := by
    simp only [stage,List.take_append,List.take_of_length_le hi,run_append,A.result]
  refine ⟨by rw [run_append,A.result,B.result],?_,?_⟩
  · intro i hi
    by_cases small : i<xs.length
    · rw [left i small.le,left (i+1) small]; exact A.steps i small
    · have gap : xs.length ≤ i := by omega
      rw [right i gap,right (i+1) (by omega),show i+1-xs.length=i-xs.length+1 by omega]
      apply B.steps; simp only [List.length_append] at hi; omega
  · intro i hi
    by_cases small : i≤xs.length
    · rw [left i small]; exact A.degrees i small
    · rw [right i (by omega)]; apply B.degrees; simp only [List.length_append] at hi; omega

theorem checks {n : ℕ} {G : SimpleGraph (Fin n)} {ops : MergeList}
    (ok : Certified G Fin.val ops (fun _ => 0)) :
    Checks G (fun i => relation (stage Fin.val ops i)) ops.length where
  starts u v := Fin.val_inj
  ends u v := by simp only [stage,List.take_length,ok.result,relation]
  steps := ok.steps
  degrees := ok.degrees

end Certified
end Lax528502Proofs.MergeChecks
