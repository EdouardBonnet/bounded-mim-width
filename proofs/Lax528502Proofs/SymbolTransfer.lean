import Lax434930Proofs.PolynomialComposition
import Lax759944.BinaryWordEncoding

set_option backward.isDefEq.respectTransparency false

namespace Lax528502Proofs.SymbolTransfer

open Turing Lax759944.BinaryWordEncoding Lax434930Proofs
open TM2Bounds TM2Composition
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

/-- Prefix code for one RAM encoding symbol on the transfer stack. -/
def bits : Symbol → List Bool
  | .separator => [true]
  | .zero => [false,false]
  | .one => [false,true]

variable (M N : FinTM2) (out : M.Γ M.k₁ ≃ Symbol) (inp : N.Γ N.k₀ ≃ Symbol)

private def resetTo (l : Label M N) : Stmt M N :=
  .load (fun v => (v.1,v.2.1,none)) (.goto (fun _ => l))

private def first : Stmt M N :=
  let again := resetTo M N (.inr (.inl false))
  let tmp : Key M N := .inr (.inr ())
  .peek (.inl M.k₁) (fun v z => (v.1,v.2.1,z.map fun a => out a == .separator))
    (.branch (fun v => v.2.2.isSome)
      (.branch (fun v => v.2.2.getD false)
        (.pop (.inl M.k₁) (fun v _ => v) (.push tmp (fun _ => true) again))
        (.pop (.inl M.k₁) (fun v z => (v.1,v.2.1,z.map fun a => out a == .one))
          (.push tmp (fun v => v.2.2.getD false) (.push tmp (fun _ => false) again))))
      (.goto (fun _ => .inr (.inl true))))

private def second : Stmt M N :=
  let again := resetTo M N (.inr (.inl true))
  let tmp : Key M N := .inr (.inr ())
  .pop tmp (fun v b => (v.1,v.2.1,b))
    (.branch (fun v => v.2.2.isSome)
      (.branch (fun v => v.2.2.getD false)
        (.push (.inr (.inl N.k₀)) (fun _ => inp.symm .separator) again)
        (.pop tmp (fun v b => (v.1,v.2.1,b))
          (.push (.inr (.inl N.k₀)) (fun v => inp.symm (if v.2.2.getD false then .one else .zero)) again)))
      (.goto (fun _ => .inr (.inr N.main))))

private def code : Label M N → Stmt M N
  | .inl l => leftStmt M N (M.m l)
  | .inr (.inl false) => first M N out
  | .inr (.inl true) => second M N inp
  | .inr (.inr l) => rightStmt M N (N.m l)

def machine : FinTM2 where
  K := Key M N
  k₀ := .inl M.k₀
  k₁ := .inr (.inl N.k₁)
  Γ := Alphabet M N
  Γk₀Fin := M.Γk₀Fin
  Λ := Label M N
  main := .inl M.main
  σ := State M N
  initialState := (M.initialState,N.initialState,none)
  m := code M N out inp

private theorem first_cons (a : M.Γ M.k₁) (xs : List (M.Γ M.k₁)) (tmp : List Bool) :
    (machine M N out inp).step (firstCfg M N (a::xs) tmp) =
      some (firstCfg M N xs (bits (out a)++tmp)) := by
  cases h : out a <;> simp [FinTM2.step,machine,code,first,resetTo,firstCfg,TM2.step,TM2.stepAux,
    update_left,update_tmp,joinedStacks,single,h,bits] <;> rfl

private theorem first_nil (tmp : List Bool) :
    (machine M N out inp).step (firstCfg M N [] tmp) = some (secondCfg M N tmp []) := by
  simp [FinTM2.step,machine,code,first,firstCfg,secondCfg,TM2.step,TM2.stepAux,joinedStacks,single_nil]

private theorem second_cons (a : Symbol) (tmp : List Bool) (ys : List (N.Γ N.k₀)) :
    (machine M N out inp).step (secondCfg M N (bits a++tmp) ys) =
      some (secondCfg M N tmp (inp.symm a::ys)) := by
  cases a <;> simp [FinTM2.step,machine,code,second,resetTo,secondCfg,TM2.step,TM2.stepAux,
    update_right,update_tmp,joinedStacks,single,bits]

private theorem second_nil (ys : List (N.Γ N.k₀)) :
    (machine M N out inp).step (secondCfg M N [] ys) = some (rightCfg M N (initList N ys)) := by
  simp [FinTM2.step,machine,code,second,secondCfg,rightCfg,TM2.step,TM2.stepAux,update_tmp,joinedStacks,
    single,initList,Function.update]
  congr 2
  funext k
  by_cases hk : k=N.k₀
  · subst k; simp
  · simp [hk]

private theorem first_run (xs : List (M.Γ M.k₁)) (tmp : List Bool) :
    (fun c : Option (Cfg M N) => c.bind (machine M N out inp).step)^[xs.length+1]
      (some (firstCfg M N xs tmp)) = some (secondCfg M N ((xs.map out).reverse.flatMap bits ++ tmp) []) := by
  induction xs generalizing tmp with
  | nil => simpa using first_nil M N out inp tmp
  | cons a xs ih =>
    rw [List.length_cons,Nat.add_assoc,Function.iterate_succ_apply,Option.bind_some,first_cons,ih]
    simp [List.append_assoc]

private theorem second_run (xs : List Symbol) (ys : List (N.Γ N.k₀)) :
    (fun c : Option (Cfg M N) => c.bind (machine M N out inp).step)^[xs.length+1]
      (some (secondCfg M N (xs.flatMap bits) ys)) = some (rightCfg M N (initList N (xs.reverse.map inp.symm ++ ys))) := by
  induction xs generalizing ys with
  | nil => simpa using second_nil M N out inp ys
  | cons a xs ih =>
    rw [List.length_cons,Nat.add_assoc,Function.iterate_succ_apply,Option.bind_some,List.flatMap_cons,second_cons,ih]
    simp

theorem transfer (xs : List (M.Γ M.k₁)) :
    (fun c : Option (Cfg M N) => c.bind (machine M N out inp).step)^[2*xs.length+2]
      (some (leftCfg M N (haltList M xs))) = some (rightCfg M N (initList N ((xs.map out).map inp.symm))) := by
  have a := first_run M N out inp xs []
  have b := second_run M N out inp (xs.map out).reverse []
  simp only [List.append_nil] at a
  simp only [List.length_reverse,List.length_map,List.reverse_reverse,List.append_nil] at b
  rw [left_halt]
  simpa only [show xs.length+1+(xs.length+1)=2*xs.length+2 by omega] using!
    append_run (machine M N out inp).step a b

end Lax528502Proofs.SymbolTransfer
