import Lax528502Proofs.SymbolTransfer

set_option backward.isDefEq.respectTransparency false

namespace Lax528502Proofs.SymbolComposition

open Turing Lax759944.BinaryWordEncoding Lax434930Proofs
open TM2Bounds TM2Composition Polynomial

variable (M N : FinTM2) (out : M.Γ M.k₁ ≃ Symbol) (inp : N.Γ N.k₀ ≃ Symbol)

private abbrev combined := SymbolTransfer.machine M N out inp

private theorem left {c d : M.Cfg} (h : M.step c = some d) :
    (combined M N out inp).step (leftCfg M N c) = some (leftCfg M N d) := by
  obtain ⟨l,v,s⟩ := c
  cases l with
  | none => simp [FinTM2.step,TM2.step] at h
  | some l =>
    obtain rfl : TM2.stepAux (M.m l) v s = d := Option.some.inj h
    exact congrArg some (left_stepAux M N _ _ _)

private theorem right {c d : N.Cfg} (h : N.step c = some d) :
    (combined M N out inp).step (rightCfg M N c) = some (rightCfg M N d) := by
  obtain ⟨l,v,s⟩ := c
  cases l with
  | none => simp [FinTM2.step,TM2.step] at h
  | some l =>
    obtain rfl : TM2.stepAux (N.m l) v s = d := Option.some.inj h
    exact congrArg some (right_stepAux M N _ _ _)

private theorem initial (xs : List (M.Γ M.k₀)) :
    initList (combined M N out inp) xs = leftCfg M N (initList M xs) := by
  apply cfg_ext
  · rfl
  · rfl
  funext k
  cases k with
  | inl k =>
    by_cases h : k = M.k₀ <;> first | subst k; simp [initList,combined,SymbolTransfer.machine,leftCfg,joinedStacks] |
      simp [initList,combined,SymbolTransfer.machine,leftCfg,joinedStacks,h]
  | inr k => cases k <;> simp [initList,combined,SymbolTransfer.machine,leftCfg,joinedStacks]

private theorem terminal (ys : List (N.Γ N.k₁)) :
    rightCfg M N (haltList N ys) = haltList (combined M N out inp) ys := by
  apply cfg_ext
  · rfl
  · rfl
  funext k
  cases k with
  | inl k => simp [haltList,combined,SymbolTransfer.machine,rightCfg,joinedStacks]
  | inr k =>
    cases k with
    | inl k =>
      by_cases h : k = N.k₁ <;> first | subst k; simp [haltList,combined,SymbolTransfer.machine,rightCfg,joinedStacks] |
        simp [haltList,combined,SymbolTransfer.machine,rightCfg,joinedStacks,h]
    | inr k => simp [haltList,combined,SymbolTransfer.machine,rightCfg,joinedStacks]

/-- Join machines whose shared stream uses the RAM separator and two digits. -/
theorem comp {α β γ A C : Type} {ea : α → List A} {eb : β → List Symbol} {ec : γ → List C}
    {f : α → β} {g : β → γ} (first : TM2ComputableInPolyTime ea eb f) (second : TM2ComputableInPolyTime eb ec g) :
    Nonempty (TM2ComputableInPolyTime ea ec (g ∘ f)) := by
  let M := first.tm
  let N := second.tm
  let T := combined M N first.outputAlphabet second.inputAlphabet
  let q : Polynomial ℕ := X + Polynomial.C (factor first.tm) * first.time
  let p := first.time+2*q+2+second.time.comp q
  refine ⟨{ tm := T
            inputAlphabet := first.inputAlphabet
            outputAlphabet := second.outputAlphabet
            time := p
            outputsFun := ?_ }⟩
  intro a
  let A := first.outputsFun a
  let B := second.outputsFun (f a)
  have len : (eb (f a)).length ≤ q.eval (ea a).length := by simpa [q] using output_length M A
  have lastTime := PolynomialComposition.eval_mono second.time len
  have l := lift_run M.step T.step (leftCfg M N) (fun _ _ h => left M N _ _ h) A.steps A.evals_in_steps
  have mid := SymbolTransfer.transfer M N first.outputAlphabet second.inputAlphabet
    ((eb (f a)).map first.outputAlphabet.invFun)
  have middle : (((eb (f a)).map first.outputAlphabet.invFun).map first.outputAlphabet).map second.inputAlphabet.symm =
      (eb (f a)).map second.inputAlphabet.invFun := by simp [List.map_map,Function.comp_def]
  rw [middle] at mid
  have r := lift_run N.step T.step (rightCfg M N) (fun _ _ h => right M N _ _ h) B.steps B.evals_in_steps
  have all := append_run T.step (append_run T.step l mid) r
  refine ⟨⟨A.steps + (2*(eb (f a)).length+2) + B.steps,?_⟩,?_⟩
  · dsimp only [M,N] at all
    simpa only [T,M,N,List.length_map,initial,terminal first.tm second.tm first.outputAlphabet second.inputAlphabet,
      Function.comp_apply,Option.map_some] using! all
  · have h₁ : A.steps ≤ first.time.eval (ea a).length := A.steps_le_m
    have h₂ : B.steps ≤ second.time.eval (eb (f a)).length := B.steps_le_m
    dsimp only [p]
    simp only [eval_add,eval_mul,eval_ofNat,eval_comp]
    omega

end Lax528502Proofs.SymbolComposition
