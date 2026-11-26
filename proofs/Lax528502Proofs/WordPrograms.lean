import Lax528502Proofs.ForkProgram
import Lax528502Proofs.TableMachine
import Lax528502Proofs.RuleEncoding

set_option backward.isDefEq.respectTransparency false

namespace Lax528502Proofs.WordPrograms

open Lax759944.RamPolytime Lax759944.BinaryWordEncoding ContextNumbers CountingTerms CountingLogic CountingOutput TableMachine
open scoped Classical

abbrev Tape := List ℕ
variable {X Y : Type}
def Realizes (src : X → Tape) (out : X → Tape) :=
  ∃ f : Tape → Tape, RamPolytime f ∧ ∀ x, f (src x)=out x
abbrev Scalar (src : X → Tape) (v : X → ℕ) := Realizes src (fun x => [v x])
abbrev Predicate (src : X → Tape) (p : X → Prop) := Scalar src (fun x => RuleMachine.truth (p x))

variable {src ys zs : X → Tape} {a b : X → ℕ}

namespace Realizes

theorem congr (h : Realizes src ys) (eq : ∀ x, ys x=zs x) : Realizes src zs := (funext eq) ▸ h
theorem comp (h : Realizes src ys) (g : Realizes ys zs) : Realizes src zs := by
  obtain ⟨f,hf,out⟩ := h; obtain ⟨u,hu,read⟩ := g
  exact ⟨u ∘ f,ReductionBoundary.compose hf hu,fun x => (congrArg u (out x)).trans (read x)⟩
theorem pull (h : Realizes src ys) (φ : Y → X) : Realizes (src ∘ φ) (ys ∘ φ) := by
  obtain ⟨f,hf,out⟩ := h; exact ⟨f,hf,fun y => out (φ y)⟩
theorem append (h : Realizes src ys) (g : Realizes src zs) : Realizes src (fun x => ys x++zs x) := by
  obtain ⟨f,hf,eq⟩ := h; obtain ⟨u,hu,eu⟩ := g
  exact ⟨_,ForkProgram.append hf hu,fun x => congrArg₂ List.append (eq x) (eu x)⟩

end Realizes

theorem tabulate (src : X → Tape) (out : X → Tape) (c : Term 0) (e : Term 1)
    (bound : ∀ xs, count c xs xs.length ≤ xs.length+1)
    (result : ∀ x, entries c e (src x) (src x).length=out x) : Realizes src out :=
  ⟨_,polytime c e (Polynomial.X+1) (fun xs => by simp; exact (bound xs).trans (Nat.add_le_add_right (length_le_bits xs) 1)),result⟩

theorem one (src : X → Tape) (v : X → ℕ) (e : Term 0) (eq : ∀ x, count e (src x) (src x).length=v x) : Scalar src v := by
  apply tabulate src _ 1 (lift e) (fun _ => Nat.succ_le_succ (Nat.zero_le _))
  intro x
  change [atIndex (lift e) (src x) (src x).length 0]=[v x]
  apply congrArg List.singleton
  have h := eval_lift (src x) (src x).length 0 e Fin.elim0
  have env : (fun _ : Fin 1 => 0)=Fin.cases 0 Fin.elim0 := by funext j; fin_cases j; rfl
  simpa only [atIndex,env] using h.trans (eq x)

theorem identity (src : X → Tape) : Realizes src src := by
  apply tabulate src src .length (.input (.var 0)) (fun _ => Nat.le_succ _)
  intro x; apply List.ext_getElem (by simp [entries,count,Term.eval])
  intro j ha hb; simp [entries,atIndex,Term.eval,List.getD_eq_getElem?_getD,hb]

theorem literal (src : X → Tape) (u : ℕ) : Scalar src (fun _ => u) := one src _ (.lit u) (fun _ => rfl)
theorem rawLength (src : X → Tape) : Scalar src (fun x => (src x).length) := one src _ .length (fun _ => rfl)
theorem length (h : Realizes src ys) : Scalar src (fun x => (ys x).length) := h.comp (rawLength ys)
theorem head (h : Realizes src ys) : Scalar src (fun x => (ys x).getD 0 0) := h.comp (one ys _ (.input 0) (fun _ => rfl))

theorem binary (a' : Scalar src a) (b' : Scalar src b) (op : Op) :
    Scalar src (fun x => op.machine.apply (a x) (b x)) :=
  (a'.append b').comp (one _ _ (.bin op (.input 0) (.input 1)) (fun _ => rfl))

theorem add (a' : Scalar src a) (b' : Scalar src b) : Scalar src (fun x => a x+b x) := binary a' b' .add
theorem sub (a' : Scalar src a) (b' : Scalar src b) : Scalar src (fun x => a x-b x) := binary a' b' .sub
theorem mul (a' : Scalar src a) (b' : Scalar src b) : Scalar src (fun x => a x*b x) := binary a' b' .mul
theorem div (a' : Scalar src a) (b' : Scalar src b) : Scalar src (fun x => a x/b x) := binary a' b' .div
theorem min (a' : Scalar src a) (b' : Scalar src b) : Scalar src (fun x => Nat.min (a x) (b x)) := by
  apply (a'.append b').comp; apply one _ _ (minimum (.input 0) (.input 1))
  intro x; exact eval_minimum ..

theorem select {p : X → Prop} (h : Predicate src p) (left : Scalar src a) (right : Scalar src b) :
    Scalar src (fun x => if p x then a x else b x) := by
  apply (h.append (left.append right)).comp; apply one _ _ (choose (.input 0) (.input 1) (.input 2))
  intro x; rw [count,eval_choose]
  change (if 0<RuleMachine.truth (p x) then a x else b x)=_
  simp only [RuleEncoding.truth_pos]

theorem compare (a' : Scalar src a) (b' : Scalar src b) : Predicate src (fun x => a x<b x) := by
  apply (a'.append b').comp; apply one _ _ (choose (.input 1-.input 0) 1 0)
  intro x; rw [count,eval_choose]
  change (if 0<b x-a x then 1 else 0)=RuleMachine.truth (a x<b x)
  simp only [Nat.sub_pos_iff_lt]; unfold RuleMachine.truth; split_ifs <;> rfl

theorem read (t : Realizes src ys) (idx : Scalar src a) : Scalar src (fun x => (ys x).getD (a x) 0) := by
  apply (idx.append t).comp; apply one _ _ (.input (.input 0+1))
  intro x; rfl

theorem sliced (t : Realizes src ys) (start : Scalar src a) (limit : Scalar src b) :
    Realizes src (fun x => ((ys x).drop (a x)).take (b x)) := by
  let span : Term 0 := minimum (.input 1) (.length-2-.input 0)
  let item : Term 1 := .input ((2+.input 0)+.var 0)
  apply (start.append (limit.append t)).comp; apply tabulate _ _ span item
  · intro xs; dsimp only [span,count]; rw [eval_minimum]
    exact (Nat.min_le_right ..).trans ((Nat.sub_le ..).trans ((Nat.sub_le ..).trans (Nat.le_succ xs.length)))
  · intro x
    let xs := a x :: b x :: ys x
    have size : count span xs xs.length=Nat.min (b x) ((ys x).length-a x) := by
      simp only [span,count,eval_minimum,eval_sub,eval_num]; rfl
    apply List.ext_getElem (by simp [entries,size,xs] at *)
    intro j hl hr
    change (entries span item xs xs.length)[j]=_
    simp only [entries,List.getElem_map,List.getElem_range,atIndex,item,Term.eval]
    change xs.getD ((2+a x)+j) 0=_
    have pos : a x+j<(ys x).length := by have q := hr; simp only [List.length_take,List.length_drop] at q; omega
    rw [show 2+a x+j=(a x+j+1)+1 by omega]
    change (ys x).getD (a x+j) 0=_
    simp [List.getD_eq_getElem?_getD,pos]

theorem drop (t : Realizes src ys) (start : Scalar src a) : Realizes src (fun x => (ys x).drop (a x)) :=
  (sliced t start (length t)).congr (fun _ => List.take_of_length_le (by simp))

theorem branch {p : X → Prop} (test : Predicate src p) (yes : Realizes src ys) (no : Realizes src zs) :
    Realizes src (fun x => if p x then ys x else zs x) := by
  let first := select test (literal src 0) (length yes)
  let len := select test (length yes) (length no)
  apply (sliced (yes.append no) first len).congr
  intro x; by_cases h : p x <;> simp [h]

end Lax528502Proofs.WordPrograms
