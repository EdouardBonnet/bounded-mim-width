import Lax528502Proofs.ContextNumbers

namespace Lax528502Proofs.ContextMaps

open ContextNumbers CountingTerms CountingLogic

def subst : {k l : ℕ} → (Fin k → Term l) → Term k → Term l
  | _,_,_,.lit n => .lit n
  | _,_,v,.var j => v j
  | _,_,_,.length => .length
  | _,_,_,.domain => .domain
  | _,_,v,.input a => .input (subst v a)
  | _,_,v,.bin op a b => .bin op (subst v a) (subst v b)
  | _,_,v,.sum a => .sum (subst (Fin.cases here (fun j => lift (v j))) a)

theorem eval_subst {k l : ℕ} (xs : List ℕ) (N : ℕ) (e : Term k) (v : Fin k → Term l) (η : Fin l → ℕ) :
    (subst v e).eval xs N η=e.eval xs N (fun j => (v j).eval xs N η) := by
  induction e generalizing l with
  | lit | var | length | domain => rfl
  | input e ih => exact congrArg (fun j => xs.getD j 0) (ih v η)
  | bin op a b ih jh => exact congrArg₂ op.machine.apply (ih v η) (jh v η)
  | sum a ih =>
    simp only [subst,Term.eval,partialSum]
    apply Finset.sum_congr rfl
    intro i _
    rw [ih]; congr 1
    funext u; exact Fin.cases rfl (fun j => eval_lift ..) u

variable {X Y Z : Type} {k l m : ℕ} {C : Context X k} {D : Context Y l} {E : Context Z m}

/-- Replace the environment of a numerical expression by other computed
indices on the same input tape. -/
structure Map (D : Context Y l) (C : Context X k) (φ : Y → X) : Prop where
  tape : ∀ y, D.tape y=C.tape (φ y)
  components : ∀ j, Computes D (fun y => C.vars (φ y) j)

namespace Map

variable {φ : Y → X} (F : Map D C φ)
include F

theorem base (y : Y) : D.base y=C.base (φ y) := congrArg (fun xs : List ℕ => xs.length+2) (F.tape y)

theorem computes {f : X → ℕ} (h : Computes C f) : Computes D (fun y => f (φ y)) := by
  classical
  obtain ⟨term,d,old⟩ := h
  choose v e lookup using F.components
  let b := Finset.univ.sup e
  refine ⟨subst v term,b+d,fun y N fit => ?_⟩
  have env : (fun j => (v j).eval (D.tape y) N (D.vars y))=C.vars (φ y) := by
    funext j; apply lookup
    have le : e j≤b := Finset.le_sup (f := e) (Finset.mem_univ j)
    exact (D.power y (by omega)).trans fit
  change (subst v term).eval (D.tape y) N (D.vars y)=_
  rw [eval_subst,env,F.tape y]
  exact old (φ y) N ((F.base y) ▸ (D.power y (by omega : d≤b+d)).trans fit)

theorem number {f : X → ℕ} (h : Number C f) : Number D (fun y => f (φ y)) := by
  obtain ⟨d,b⟩ := h.small
  exact ⟨⟨d,fun y => (F.base y).symm ▸ b (φ y)⟩,F.computes h.code⟩

omit F
theorem pull (C : Context X k) (φ : Y → X) : Map (C.pull φ) C φ :=
  ⟨fun _ => rfl,fun j => ⟨.var j,0,fun _ _ _ => rfl⟩⟩
theorem ident (C : Context X k) : Map C C id :=
  ⟨fun _ => rfl,fun j => ⟨.var j,0,fun _ _ _ => rfl⟩⟩
theorem parent (C : Context X k) (bound : X → ℕ) : Map (C.push bound) C Sigma.fst :=
  ⟨fun _ => rfl,fun j => ⟨.var j.succ,0,fun _ _ _ => rfl⟩⟩

include F
theorem comp {ψ : Z → Y} (H : Map E D ψ) : Map E C (φ ∘ ψ) :=
  ⟨fun z => (H.tape z).trans (F.tape _),fun j => H.computes (F.components j)⟩

theorem bindIndex (bound : X → ℕ) (i : Y → ℕ) (num : Computes D i) (fits : ∀ y, i y<bound (φ y)) :
    Map D (C.push bound) (fun y => ⟨φ y,⟨i y,fits y⟩⟩) :=
  ⟨F.tape,Fin.cases num F.components⟩

theorem indexed (bound : X → ℕ) :
    Map (D.push (fun y => bound (φ y))) (C.push bound) (fun z => ⟨φ z.1,z.2⟩) :=
  (F.comp (parent D _)).bindIndex bound (fun z => z.2.val) ⟨here,0,fun _ _ _ => rfl⟩ (fun z => z.2.isLt)

end Map

end Lax528502Proofs.ContextMaps
