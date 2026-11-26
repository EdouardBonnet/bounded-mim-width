import Lax218471.Substitution
import Lax528502Proofs.ReductionBoundary

set_option backward.isDefEq.respectTransparency false

namespace Lax528502Proofs.ForkProgram

open Lax218471 Lax218471.Programs Lax218471.Subroutine Lax218471.PolynomialTime
open Lax759944.BinaryWordEncoding Lax759944.RamPolytime Lax759944.TuringRamPolytimeEquivalence

set_option genSizeOfSpec false in
inductive Port | a | b | c deriving DecidableEq, Fintype
open Port
abbrev Control := Option Symbol
abbrev Prog := Program Port Symbol Control Bool
abbrev Contract := Bool → List Symbol → List Symbol → Prop

def contents (e : Port ≃ Port) (x y z : List Symbol) (i : Port) : List Symbol := match e.symm i with
  | .a => x | .b => y | .c => z
def frame (e : Port ≃ Port) (q : Control) (x y z : List Symbol) : Store (fun _ : Port => Symbol) Control := ⟨q,contents e x y z⟩

@[simp] theorem at_a (e : Port ≃ Port) (x y z : List Symbol) : contents e x y z (e a)=x := by simp [contents]
@[simp] theorem at_b (e : Port ≃ Port) (x y z : List Symbol) : contents e x y z (e b)=y := by simp [contents]
@[simp] theorem at_c (e : Port ≃ Port) (x y z : List Symbol) : contents e x y z (e c)=z := by simp [contents]

@[simp] theorem put_a (e : Port ≃ Port) (x y z s : List Symbol) : Function.update (contents e x y z) (e a) s=contents e s y z := by
  funext j; obtain ⟨i,rfl⟩ := e.surjective j; cases i <;> simp
@[simp] theorem put_b (e : Port ≃ Port) (x y z s : List Symbol) : Function.update (contents e x y z) (e b) s=contents e x s z := by
  funext j; obtain ⟨i,rfl⟩ := e.surjective j; cases i <;> simp
@[simp] theorem put_c (e : Port ≃ Port) (x y z s : List Symbol) : Function.update (contents e x y z) (e c) s=contents e x y s := by
  funext j; obtain ⟨i,rfl⟩ := e.surjective j; cases i <;> simp

def peek (e : Port ≃ Port) : Prog := .atom (.peek (e a) (fun _ s => s))
def body (e : Port ≃ Port) (both : Bool) : Prog :=
  .seq (.atom (.pop (e a) (fun _ s => s))) (.seq (.atom (.push (e b) (fun q => q.getD .separator)))
    (if both then .seq (.atom (.push (e c) (fun q => q.getD .separator))) (peek e) else peek e))
def pass (e : Port ≃ Port) (both : Bool) : Prog := .seq (peek e) (.loop Option.isSome (body e both))

variable {R : Contract} {B : ℕ}
private theorem one (e : Port ≃ Port) (both : Bool) (s : Symbol) (x y z : List Symbol) :
    Executes R B (body e both) (frame e (some s) (s::x) y z)
      (frame e x.head? x (s::y) (if both then s::z else z)) (if both then 4 else 3) := by
  let st := frame e (some s) (s::x) y z
  have p := Executes.atom (R := R) (size := B) (.pop (e a) (fun _ s => s)) st
  have w := Executes.atom (R := R) (size := B) (.push (e b) (fun q : Control => q.getD .separator)) (frame e (some s) x y z)
  have r := Executes.atom (R := R) (size := B) (.push (e c) (fun q : Control => q.getD .separator)) (frame e (some s) x (s::y) z)
  have look (v : List Symbol) := Executes.atom (R := R) (size := B) (.peek (e a) (fun _ s => s)) (frame e (some s) x (s::y) v)
  simp only [st,frame,Op.apply,at_a,at_b,at_c,List.head?_cons,List.tail_cons,put_a,put_b,put_c,Option.getD_some] at p w r look
  cases both with
  | false => exact p.seq (w.seq (look z))
  | true => exact p.seq (w.seq (r.seq (look (s::z))))

theorem run (e : Port ≃ Port) (both : Bool) (x y z : List Symbol) :
    Executes R B (pass e both) (frame e none x y z)
      (frame e none [] (x.reverse++y) (if both then x.reverse++z else z))
      ((if both then 5 else 4)*x.length+2) := by
  have loop (x y z : List Symbol) : Executes R B (.loop Option.isSome (body e both))
      (frame e x.head? x y z) (frame e none [] (x.reverse++y) (if both then x.reverse++z else z))
      ((if both then 5 else 4)*x.length+1) := by
    induction x generalizing y z with
    | nil => simpa using (Executes.loop_false (R := R) (size := B) (p := body e both) (s := frame e none [] y z) (b := Option.isSome) rfl)
    | cons s xs ih =>
      have h := Executes.loop_true (b := Option.isSome) rfl (one (R := R) (B := B) e both s xs y z)
        (ih (s::y) (if both then s::z else z))
      cases both <;> simp only [Bool.false_eq_true,if_false,if_true,List.length_cons,List.head?_cons,List.reverse_cons,
        List.append_assoc,List.singleton_append,Nat.mul_succ] at h ⊢ <;> convert h using 1 <;> omega
  have p := Executes.atom (R := R) (size := B) (.peek (e a) (fun _ s => s)) (frame e none x y z)
  simp only [Op.apply,frame,at_a] at p
  have eq : 1+((if both then 5 else 4)*x.length+1)=(if both then 5 else 4)*x.length+2 := by omega
  rw [← eq]; exact p.seq (loop x y z)

def idPort := Equiv.refl Port
def exchange := Equiv.swap a b
def cycle : Port ≃ Port :=
  ⟨fun | .a => .b | .b => .c | .c => .a,fun | .a => .c | .b => .a | .c => .b,
    fun v => by cases v <;> rfl,fun v => by cases v <;> rfl⟩

theorem swapFrame (x y z : List Symbol) : frame exchange none x y z=frame idPort none y x z := by
  unfold frame; congr 1; funext i; cases i <;> rfl
theorem cycleFrame (x y z : List Symbol) : frame cycle none x y z=frame idPort none z x y := by
  unfold frame; congr 1; funext i; cases i <;> rfl

def program : Prog := .seq (pass idPort false) (.seq (pass exchange true)
  (.seq (.call false a) (.seq (.call true c) (.seq (pass idPort false) (pass cycle false)))))

theorem append {f g : List ℕ → List ℕ} (hf : RamPolytime f) (hg : RamPolytime g) :
    RamPolytime (fun x => f x++g x) := by
  let funcs (b : Bool) := if b then g else f
  let R (b : Bool) := Graph encode encode (funcs b)
  have fp (b : Bool) : Polytime encode encode (funcs b) :=
    (ramPolytime_iff_turingPolytime _).mp (by cases b; exact hf; exact hg)
  obtain ⟨p,hp⟩ := Combinators.output_size (fp false)
  obtain ⟨q,hq⟩ := Combinators.output_size (fp true)
  let size := Polynomial.X+p+q
  let time := 12*Polynomial.X+8*p+12
  apply (ramPolytime_iff_turingPolytime _).mpr
  apply Substitution.polytime R (fun t => Combinators.graph_realizable (fp t)) program a c none encode encode _ time size
  intro xs
  let x := encode xs
  let y := encode (f xs)
  let z := encode (g xs)
  let B := size.eval x.length
  have by' : y.length≤p.eval x.length := hp xs
  have bz : z.length≤q.eval x.length := hq xs
  have lim : B=x.length+p.eval x.length+q.eval x.length := by simp [B,size]
  have A := run (R := R) (B := B) idPort false x [] []
  have D := run (R := R) (B := B) exchange true x.reverse [] []
  have F := Executes.call (R := R) (size := B) false (idPort a) (frame idPort none x [] x) y ⟨xs,rfl,rfl⟩
    (by change x.length≤B; omega) (by omega)
  have G := Executes.call (R := R) (size := B) true (idPort c) (frame idPort none y [] x) z ⟨xs,rfl,rfl⟩
    (by change x.length≤B; omega) (by omega)
  have M := run (R := R) (B := B) idPort false y [] z
  have N := run (R := R) (B := B) cycle false y.reverse z []
  simp only [Bool.false_eq_true,if_false,if_true,List.append_nil,List.reverse_reverse,List.length_reverse,swapFrame,cycleFrame] at A D M N
  have F' : Executes R B (.call false a) (frame idPort none x [] x) (frame idPort none y [] x) 1 := by
    change Executes R B (.call false (idPort a)) _ _
      1
    simpa only [frame,put_a] using F
  have G' : Executes R B (.call true c) (frame idPort none y [] x) (frame idPort none y [] z) 1 := by
    change Executes R B (.call true (idPort c)) _ _ 1
    simpa only [frame,put_c] using G
  have ex := A.seq (D.seq (F'.seq (G'.seq (M.seq N))))
  refine ⟨4*x.length+2+(5*x.length+2+(1+(1+(4*y.length+2+(4*y.length+2))))),?_,?_⟩
  · change _≤time.eval x.length
    simp only [time,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat]
    omega
  · have i : Substitution.ioStore a (none : Control) (encode xs)=frame idPort none x [] [] := by
      unfold Substitution.ioStore frame; congr 1; funext h; cases h <;> rfl
    have o : Substitution.ioStore c (none : Control) (encode (f xs++g xs))=frame idPort none [] [] (y++z) := by
      simp only [encode,List.flatMap_append]; unfold Substitution.ioStore frame; congr 1; funext h; cases h <;> rfl
    rw [i,o]; exact ex

end Lax528502Proofs.ForkProgram
