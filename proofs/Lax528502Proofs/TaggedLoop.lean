import Lax528502Proofs.ReductionBoundary
import Lax218471.Substitution

set_option backward.isDefEq.respectTransparency false

namespace Lax528502Proofs.TaggedLoop

open Lax759944.BinaryWordEncoding Lax759944.RamPolytime Lax759944.TuringRamPolytimeEquivalence
open Lax218471 Lax218471.PolynomialTime Lax218471.Programs Lax218471.Subroutine

abbrev FunctionOnTape := List ℕ → List ℕ

/-- A round returns a two-bit tag and a new tape. The low bit requests
another round. Traces bound the complete binary call arguments and replies. -/
inductive Trace (step : FunctionOnTape) (B : ℕ) : List ℕ → List ℕ → ℕ → Prop
  | stop {x y} : step x=2::y → bitSize x≤B → bitSize (step x)≤B → Trace step B x y 1
  | next {x y z n} : step x=3::y → bitSize x≤B → bitSize (step x)≤B →
      Trace step B y z n → Trace step B x z (n+1)

private abbrev Prog := Program Unit Symbol Bool Unit
private def store (q : Bool) (s : List Symbol) : Store (fun _ : Unit => Symbol) Bool := ⟨q,fun _ => s⟩
private def rel (step : FunctionOnTape) (_ : Unit) := Graph encode encode step
private def skipSymbol : Prog := .atom (.pop () (fun q _ => q))
private def flag : Prog := .atom (.pop () (fun _ s => match s with | some .one => true | _ => false))
private def tick : Prog := .seq (.call () ()) (.seq skipSymbol (.seq flag skipSymbol))
private def program : Prog := .seq (.loop id tick) (.atom (.load (fun _ => true)))

private theorem change {A : Type} (x : Unit → A) (y : A) : Function.update x () y=fun _ => y := by
  funext j; cases j; simp

private theorem round (step : FunctionOnTape) (B : ℕ) (q : Bool) (x y : List ℕ)
    (eq : step x=(if q then 3 else 2)::y) (small : bitSize x≤B) (out : bitSize (step x)≤B) :
    Executes (rel step) B tick (store true (encode x)) (store q (encode y)) 4 := by
  have tag : encode (step x)=.separator::(if q then .one else .zero)::Symbol.one::encode y := by
    rw [eq]; cases q <;> rfl
  have call := Executes.call (R := rel step) () () (store true (encode x)) (encode (step x)) ⟨x,rfl,rfl⟩ small out
  rw [tag] at call
  unfold tick
  apply Executes.seq (b := 3) call
  apply Executes.seq (b := 2) (Executes.atom _ _)
  apply Executes.seq (b := 1) (Executes.atom _ _)
  have endStep := Executes.atom (R := rel step) (size := B) (.pop () (fun q _ => q))
    (store q (.one :: encode y))
  cases q <;> simpa [skipSymbol,flag,Op.apply,store,change] using endStep

private theorem run {step : FunctionOnTape} {B n : ℕ} {x y : List ℕ} (h : Trace step B x y n) :
    Executes (rel step) B (.loop id tick) (store true (encode x)) (store false (encode y)) (5*n+1) := by
  apply Trace.brecOn (motive := fun x y n _ =>
    Executes (rel step) B (.loop id tick) (store true (encode x)) (store false (encode y)) (5*n+1)) h
  intro x y n history previous
  cases previous with
  | @stop x y eq small out =>
    exact Executes.loop_true (b := id) (a := 4) (c := 1) rfl (round step B false x y eq small out) (Executes.loop_false rfl)
  | @next x z y j eq small out _ _ ih =>
    convert Executes.loop_true (b := id) rfl (round step B true x z eq small out) ih using 1; omega

/-- Adaptive calls to a RAM algorithm are polynomial when the number of
rounds and the sizes of every argument and reply have polynomial bounds. -/
theorem polynomial (step result : FunctionOnTape) (poly : RamPolytime step) (number size : Polynomial ℕ)
    (bounds : ∀ x, ∃ n≤number.eval (bitSize x), Trace step (size.eval (bitSize x)) x (result x) n) :
    RamPolytime result := by
  have library : ∀ tag, Nonempty (Implementation (rel step tag)) := fun _ =>
    Combinators.graph_realizable ((ramPolytime_iff_turingPolytime step).mp poly)
  apply (ramPolytime_iff_turingPolytime _).mpr
  apply Substitution.polytime (rel step) library program () () true encode encode result (5*number+2) size
  intro x
  obtain ⟨n,lim,h⟩ := bounds x
  refine ⟨(5*n+1)+1,by change _≤(5*number+2).eval (bitSize x); simp; omega,?_⟩
  have ex := (run h).seq (Executes.atom (.load (fun _ => true)) (store false (encode (result x))))
  simpa [program,Substitution.ioStore,Op.apply,store,change,bitSize] using ex

private def rename {I J : Type} (tag : I → J) : Program Unit Symbol Bool I → Program Unit Symbol Bool J
  | .atom op => .atom op
  | .call i p => .call (tag i) p
  | .seq a b => .seq (rename tag a) (rename tag b)
  | .branch b a c => .branch b (rename tag a) (rename tag c)
  | .loop b a => .loop b (rename tag a)

private theorem widen {I J : Type} {R : I → List Symbol → List Symbol → Prop} {S : J → List Symbol → List Symbol → Prop}
    (tag : I → J) (impl : ∀ i x y, R i x y → S (tag i) x y) {p : Program Unit Symbol Bool I}
    {s t B M n} (h : Executes R B p s t n) (lim : B≤M) : Executes S M (rename tag p) s t n := by
  induction h with
  | atom => exact Executes.atom _ _
  | call i port s y rule a b => exact Executes.call _ _ _ _ (impl _ _ _ rule) (a.trans lim) (b.trans lim)
  | seq _ _ a b => exact a.seq b
  | branch_true test _ a => exact Executes.branch_true test a
  | branch_false test _ a => exact Executes.branch_false test a
  | loop_false test => exact Executes.loop_false test
  | loop_true test _ _ a b => exact Executes.loop_true test a b

/-- A separate polynomial-time initialization may establish the loop
invariant for every external input, before the first adaptive call. -/
theorem initialized (init step result : FunctionOnTape) (beginPoly : RamPolytime init) (stepPoly : RamPolytime step)
    (number size : Polynomial ℕ) (bounds : ∀ x, ∃ n≤number.eval (bitSize x),
      Trace step (size.eval (bitSize x)) (init x) (result x) n) : RamPolytime result := by
  let func (b : Bool) := if b then step else init
  let R (b : Bool) := Graph encode encode (func b)
  have library (b : Bool) : Nonempty (Implementation (R b)) :=
    Combinators.graph_realizable ((ramPolytime_iff_turingPolytime _).mp (by cases b; exact beginPoly; exact stepPoly))
  let prog := Program.seq (.call false ()) (rename (fun _ => true) program)
  apply (ramPolytime_iff_turingPolytime _).mpr
  apply Substitution.polytime R library prog () () true encode encode result (5*number+3) (size+Polynomial.X)
  intro x
  obtain ⟨n,lim,h⟩ := bounds x
  let B := (size+Polynomial.X).eval (bitSize x)
  have room : size.eval (bitSize x)≤B := by simp [B]
  have initLen : bitSize (init x)≤size.eval (bitSize x) := by cases h <;> assumption
  have first := Executes.call (R := R) (size := B) false () (store true (encode x)) (encode (init x))
    ⟨x,rfl,rfl⟩ (by change bitSize x≤B; simp [B]) (initLen.trans room)
  have done := (run h).seq (Executes.atom (.load (fun _ => true)) (store false (encode (result x))))
  have loop := widen (R := rel step) (S := R) (fun _ => true) (fun _ _ _ h => h) done room
  simp only [store,change] at first
  refine ⟨1+((5*n+1)+1),by change _≤(5*number+3).eval (bitSize x); simp; omega,?_⟩
  simpa [prog,program,Substitution.ioStore,Op.apply,store,change,B,bitSize] using first.seq loop

end Lax528502Proofs.TaggedLoop
