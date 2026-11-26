import Lax528502Proofs.TaggedLoop
import Lax528502Proofs.CountingOutput

namespace Lax528502Proofs.BoundedIteration

open Lax759944.RamPolytime Lax759944.BinaryWordEncoding TaggedLoop

abbrev tagged (fuel : List ℕ → ℕ) (advance answer : FunctionOnTape) (x : List ℕ) :=
  if fuel x=0 then 2::answer x else 3::advance x

def result (fuel : List ℕ → ℕ) (advance answer : FunctionOnTape) (xs : List ℕ) := answer (advance^[fuel xs] xs)

theorem polynomial (fuel : List ℕ → ℕ) (advance answer : FunctionOnTape)
    (poly : RamPolytime (tagged fuel advance answer))
    (time : ∀ x, fuel x≤x.length) (length : ∀ x, (advance x).length=x.length)
    (decrease : ∀ x, fuel (advance x)=fuel x-1)
    (P : Polynomial ℕ) (size : ∀ x, bitSize (tagged fuel advance answer x)≤P.eval x.length) :
    RamPolytime (result fuel advance answer) := by
  let bound := fun x : List ℕ => (Polynomial.X+P).eval (bitSize x)
  have fits (x : List ℕ) : bitSize x ≤ bound x := by simp [bound]
  have trace (x : List ℕ) (n B : ℕ) (hn : fuel x=n) (hx : bitSize x≤B) (hP : P.eval x.length≤B) :
      Trace (tagged fuel advance answer) B x (result fuel advance answer x) (n+1) := by
    induction n generalizing x with
    | zero =>
      have eq : tagged fuel advance answer x=2::answer x := if_pos hn
      simp only [result,hn,Function.iterate_zero_apply]
      exact Trace.stop eq hx ((size x).trans hP)
    | succ n ih =>
      have eq : tagged fuel advance answer x=3::advance x := if_neg (by omega)
      have tail : fuel (advance x)=n := by rw [decrease,hn]; omega
      have out := (size x).trans hP
      have short : bitSize (advance x)≤B := by
        have w := out; rw [eq,CountingOutput.bit_cons] at w; omega
      have more := ih (advance x) tail short (by rwa [length])
      have same : result fuel advance answer x=result fuel advance answer (advance x) := by
        simp only [result,hn,tail,Function.iterate_succ_apply]
      rw [same]; exact Trace.next eq hx out more
  apply TaggedLoop.polynomial _ _ poly (Polynomial.X+1) (Polynomial.X+P)
  intro x; refine ⟨fuel x+1,?_,trace x _ _ rfl (fits x) ?_⟩
  · simpa using (time x).trans (CountingOutput.length_le_bits x)
  · exact (Lax434930Proofs.PolynomialComposition.eval_mono P (CountingOutput.length_le_bits x)).trans (by simp)

end Lax528502Proofs.BoundedIteration
