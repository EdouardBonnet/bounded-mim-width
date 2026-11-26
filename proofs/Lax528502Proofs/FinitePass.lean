import Lax434930Proofs.TM2Bounds
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Prod

set_option backward.isDefEq.respectTransparency false

namespace Lax528502Proofs.FinitePass

open Turing Lax434930Proofs.TM2Bounds

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- A finite-state pass emits at most 2 symbols per input letter and an
optional final letter. The second stack pass restores the output order. -/
structure Pass (A B Q : Type) where
  start : Q
  next : Q → A → Q
  first : Q → A → Option B
  second : Q → A → Option B
  finish : Q → Option B

variable {A B Q : Type} (p : Pass A B Q)

def letters (q : Q) (a : A) := (p.first q a).toList ++ (p.second q a).toList
def emit (q : Q) : List A → List B
  | [] => (p.finish q).toList
  | a::xs => letters p q a ++ emit (p.next q a) xs

def finalState (q : Q) : List A → Q
  | [] => q
  | a::xs => finalState (p.next q a) xs

def guarded (ok : Q → Bool) (xs : List A) := if ok (finalState p p.start xs) then emit p p.start xs else []

private theorem short {T : Type} (v : Option T) : v.toList.length ≤ 1 := by cases v <;> simp

theorem length_bound (xs : List A) (q : Q) : (emit p q xs).length ≤ 2*xs.length+1 := by
  induction xs generalizing q with
  | nil => exact short (p.finish q)
  | cons a xs ih =>
    have h := ih (p.next q a)
    have := short (p.first q a)
    have := short (p.second q a)
    simp only [emit,letters,List.length_append,List.length_cons]; omega

set_option genSizeOfSpec false in
inductive Port | input | temp | output deriving DecidableEq, Fintype
private def Alphabet (A B : Type) : Port → Type
  | .input => A
  | .temp | .output => B
private abbrev State (A B Q : Type) := Q × Option A × Option B
private abbrev Instr (A B Q : Type) := TM2.Stmt (Alphabet A B) Bool (State A B Q)
private abbrev Config (A B Q : Type) := TM2.Cfg (Alphabet A B) Bool (State A B Q)

private def portData (xs : List A) (tmp out : List B) : (k : Port) → List (Alphabet A B k)
  | .input => xs
  | .temp => tmp
  | .output => out

private theorem update_input (xs ys : List A) (tmp out : List B) :
    Function.update (portData xs tmp out) .input ys = portData ys tmp out := by funext k; cases k <;> rfl
private theorem update_temp (xs : List A) (tmp out ys : List B) :
    Function.update (portData xs tmp out) .temp ys = portData xs ys out := by funext k; cases k <;> rfl
private theorem update_output (xs : List A) (tmp out ys : List B) :
    Function.update (portData xs tmp out) .output ys = portData xs tmp ys := by funext k; cases k <;> rfl

variable [Inhabited A] [Inhabited B]

private def optionalPush (f : State A B Q → Option B) (body : Instr A B Q) : Instr A B Q :=
  .branch (fun s => (f s).isSome) (.push .temp (fun s => (f s).getD default) body) body

private def program (ok : Q → Bool) : Bool → Instr A B Q
  | false =>
    let consume := fun (s : State A B Q) => s.2.1.getD default
    let advance : Instr A B Q := .load (fun s => (p.next s.1 (consume s),none,none)) (.goto (fun _ => false))
    let stop : Instr A B Q := .load (fun s => (s.1,none,none)) (.goto (fun _ => true))
    .pop .input (fun s a => (s.1,a,none))
      (.branch (fun s => s.2.1.isSome)
        (optionalPush (fun s => p.first s.1 (consume s))
          (optionalPush (fun s => p.second s.1 (consume s)) advance))
        (optionalPush (fun s => p.finish s.1) stop))
  | true =>
    let again : Instr A B Q := .load (fun s => (s.1,none,none)) (.goto (fun _ => true))
    .pop .temp (fun s b => (s.1,none,b))
      (.branch (fun s => s.2.2.isSome)
        (.branch (fun s => ok s.1) (.push .output (fun s => s.2.2.getD default) again) again)
        (.load (fun _ => (p.start,none,none)) .halt))

variable [Fintype A] [Fintype B] [Fintype Q]

private def machine (ok : Q → Bool) : FinTM2 where
  K := Port
  k₀ := .input
  k₁ := .output
  Γ := Alphabet A B
  Γk₀Fin := ‹Fintype A›
  Λ := Bool
  main := false
  σ := State A B Q
  initialState := (p.start,none,none)
  m := program p ok

private def reading (q : Q) (xs : List A) (tmp : List B) : Config A B Q :=
  ⟨some false,(q,none,none),portData xs tmp []⟩
private def writing (q : Q) (tmp out : List B) : Config A B Q :=
  ⟨some true,(q,none,none),portData [] tmp out⟩

variable (ok : Q → Bool)

private theorem read_cons (q : Q) (x : A) (xs : List A) (tmp : List B) :
    (machine p ok).step (reading q (x::xs) tmp) = some (reading (p.next q x) xs ((letters p q x).reverse++tmp)) := by
  cases a : p.first q x <;> cases b : p.second q x <;>
    simp [FinTM2.step,machine,program,optionalPush,reading,letters,TM2.step,TM2.stepAux,
      update_input,update_temp,portData,a,b]

private theorem read_nil (q : Q) (tmp : List B) :
    (machine p ok).step (reading q [] tmp) = some (writing q ((p.finish q).toList.reverse++tmp) []) := by
  cases h : p.finish q <;> simp [FinTM2.step,machine,program,optionalPush,reading,writing,TM2.step,
    TM2.stepAux,update_input,update_temp,portData,h]

private theorem write_cons (q : Q) (b : B) (tmp out : List B) :
    (machine p ok).step (writing q (b::tmp) out) = some (writing q tmp (if ok q then b::out else out)) := by
  cases h : ok q <;> simp [FinTM2.step,machine,program,writing,TM2.step,TM2.stepAux,update_temp,update_output,portData,h]

private theorem write_nil (q : Q) (out : List B) :
    (machine p ok).step (writing q [] out) = some (haltList (machine p ok) out) := by
  simp only [FinTM2.step,machine,program,writing,TM2.step,TM2.stepAux,portData,List.head?_nil,List.tail_nil,
    Option.isSome_none,Bool.cond_false,Option.some.injEq]
  apply cfg_ext
  · rfl
  · rfl
  funext k; cases k <;> rfl

private theorem read_run (q : Q) (xs : List A) (tmp : List B) :
    (fun c : Option (Config A B Q) => c.bind (machine p ok).step)^[xs.length+1] (some (reading q xs tmp)) =
      some (writing (finalState p q xs) ((emit p q xs).reverse++tmp) []) := by
  induction xs generalizing q tmp with
  | nil => exact read_nil p ok q tmp
  | cons x xs ih =>
    rw [List.length_cons,Nat.add_assoc,Function.iterate_succ_apply,Option.bind_some,read_cons,ih]
    simp [emit,finalState,List.append_assoc]

private theorem write_run (q : Q) (tmp out : List B) :
    (fun c : Option (Config A B Q) => c.bind (machine p ok).step)^[tmp.length+1] (some (writing q tmp out)) =
      some (haltList (machine p ok) ((if ok q then tmp.reverse else [])++out)) := by
  induction tmp generalizing out with
  | nil => simpa using write_nil p ok q out
  | cons b tmp ih =>
    rw [List.length_cons,Nat.add_assoc,Function.iterate_succ_apply,Option.bind_some,write_cons,ih]
    cases h : ok q <;> simp

theorem guarded_polytime : Nonempty (TM2ComputableInPolyTime id id (guarded p ok)) := by
  let T := machine p ok
  refine ⟨{ tm := T
            inputAlphabet := Equiv.refl A
            outputAlphabet := Equiv.refl B
            time := 3*Polynomial.X+3
            outputsFun := ?_ }⟩
  intro xs
  let ys := emit p p.start xs
  have init : initList T xs = reading p.start xs ([] : List B) := by
    apply cfg_ext
    · rfl
    · rfl
    funext k; cases k <;> rfl
  have a := read_run p ok p.start xs []
  have b := write_run p ok (finalState p p.start xs) ys.reverse []
  simp only [List.append_nil] at a
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at b
  have path := append_run T.step a b
  refine ⟨⟨xs.length+1+(ys.length+1),?_⟩,?_⟩
  · change (fun c : Option T.Cfg => c.bind T.step)^[xs.length+1+(ys.length+1)]
      (some (initList T (xs.map id))) = some (haltList T ((guarded p ok xs).map id))
    rw [List.map_id,List.map_id,init]
    exact path
  · have := length_bound p xs p.start
    simp only [id_eq,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]
    dsimp only [ys]
    omega

theorem polytime : Nonempty (TM2ComputableInPolyTime id id (emit p p.start)) :=
  guarded_polytime p (fun _ => true)

end Lax528502Proofs.FinitePass
