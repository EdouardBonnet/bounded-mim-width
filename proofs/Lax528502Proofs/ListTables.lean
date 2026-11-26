import Lax528502Proofs.ContextSums

set_option backward.isDefEq.respectTransparency false

namespace Lax528502Proofs.ListTables

open ContextNumbers ContextMaps ContextSums

variable {X Y A B F H : Type} {k l : ℕ}

/-- The length and each field of a list entry are computed by fixed counting
terms. Fields let one handle words, pairs and clique operations uniformly. -/
structure Table (C : Context X k) (field : F → A → ℕ) (xs : X → List A) : Prop where
  size : Number C (fun x => (xs x).length)
  cell : ∀ f, Number (C.push (fun x => (xs x).length)) (fun z => field f ((xs z.1).get z.2))

variable {C : Context X k} {D : Context Y l} {xs ys : X → List A} {field : F → A → ℕ} {φ : Y → X}

theorem splitNumber {p : X → Prop} [DecidablePred p] {f : X → ℕ} (h : Test C p)
    (yes : Number (C.pull (Subtype.val (p := p))) (fun z => f z.val))
    (no : Number (C.pull (Subtype.val (p := fun x => ¬p x))) (fun z => f z.val)) : Number C f :=
  (chooseNumber h yes no).congr fun _ => by simp

namespace Table

theorem congr (t : Table C field xs) (eq : ∀ x, xs x=ys x) : Table C field ys := (funext eq) ▸ t

theorem reindex (t : Table C field xs) (φ : Y → X) (r : Map D C φ) : Table D field (fun y => xs (φ y)) :=
  ⟨r.number t.size,fun j => (r.indexed _).number (t.cell j)⟩

theorem get (t : Table C field xs) (r : Map D C φ) (i : Y → ℕ) (idx : Number D i)
    (bound : ∀ y, i y<(xs (φ y)).length) (j : F) :
    Number D (fun y => field j ((xs (φ y)).get ⟨i y,bound y⟩)) :=
  (r.bindIndex _ i idx.code bound).number (t.cell j)

theorem nil (C : Context X k) (field : F → A → ℕ) : Table C field (fun _ => []) := by
  refine ⟨Number.const _ 0,fun _ => (Number.const _ 0).congr ?_⟩
  intro z; exact Fin.elim0 z.2

theorem singleton (a : X → A) (words : ∀ j, Number C (fun x => field j (a x))) :
    Table C field (fun x => [a x]) := by
  refine ⟨Number.const _ 1,fun j => ((words j).lift _).congr ?_⟩
  intro z; congr 1; exact (List.get_mem [a z.1] z.2 |> List.mem_singleton.mp).symm

theorem tabulate {b : X → ℕ} (bound : Number C b) (f : Context.Index b → A)
    (values : ∀ j, Number (C.push b) (fun z => field j (f z))) :
    Table C field (fun x => List.ofFn fun i : Fin (b x) => f ⟨x,i⟩) := by
  refine ⟨bound.congr (fun x => List.length_ofFn.symm),fun j => ?_⟩
  let getIndex (z : Context.Index (fun x => (List.ofFn fun i : Fin (b x) => f ⟨x,i⟩).length)) : Context.Index b :=
    ⟨z.1,⟨z.2.val,by simpa only [List.length_ofFn] using z.2.isLt⟩⟩
  have map : Map (C.push _) (C.push b) getIndex := (Map.parent C _).bindIndex b _ ⟨CountingLogic.here,0,fun _ _ _ => rfl⟩
    (fun z => (getIndex z).2.isLt)
  exact (map.number (values j)).congr (fun z => by simp only [List.get_ofFn]; rfl)

theorem append (t : Table C field xs) (u : Table C field ys) : Table C field (fun x => xs x++ys x) := by
  let b (x : X) := (xs x++ys x).length
  let dom := C.push b
  have h := (t.size.add u.size).congr (fun _ => List.length_append.symm)
  refine ⟨h,fun f => ?_⟩
  let i (z : Context.Index b) := z.2.val
  have idx : Number dom i := Number.index h.small
  have cut := t.size.lift b
  apply splitNumber (idx.lt cut)
  · let r := (Map.parent C b).comp (Map.pull dom (Subtype.val (p := fun z => i z<(xs z.1).length)))
    exact (t.get r _ (idx.pull _) (fun z => z.property) f).congr (fun z => by
      exact congrArg (field f) (List.getElem_append_left z.property).symm)
  · let r := (Map.parent C b).comp (Map.pull dom (Subtype.val (p := fun z => ¬i z<(xs z.1).length)))
    have bound (z : {z : Context.Index b // ¬i z<(xs z.1).length}) : i z.val-(xs z.val.1).length<(ys z.val.1).length := by
      have hl := z.val.2.isLt; change i z.val<b z.val.1 at hl; simp only [b,List.length_append] at hl
      exact Nat.sub_lt_left_of_lt_add (Nat.le_of_not_gt z.property) hl
    exact (u.get r _ ((idx.sub cut).pull _) bound f).congr (fun z => by
      exact congrArg (field f) (List.getElem_append_right (Nat.le_of_not_gt z.property)).symm)

theorem conditional {p : X → Prop} [DecidablePred p] (test : Test C p)
    (t : Table C field xs) (u : Table C field ys) : Table C field (fun x => if p x then xs x else ys x) := by
  let b (x : X) := (if p x then xs x else ys x).length
  have len : Number C b := (iteNumber test t.size u.size).congr fun x => by dsimp [b]; split_ifs <;> rfl
  refine ⟨len,fun col => ?_⟩
  let dom := C.push b
  have liftTest : Test dom (fun z => p z.1) := by
    obtain ⟨e,d,ok⟩ := test
    refine ⟨CountingLogic.lift e,d,fun z N fit => ?_⟩
    change 0<(CountingLogic.lift e).eval _ _ (Fin.cases _ _) ↔ _
    rw [CountingLogic.eval_lift]; exact ok z.1 N fit
  have idx := Number.index len.small
  apply splitNumber liftTest
  · let r := (Map.parent C b).comp (Map.pull dom (Subtype.val (p := fun z => p z.1)))
    have eq (z : {z : Context.Index b // p z.1}) : (if p z.val.1 then xs z.val.1 else ys z.val.1)=xs z.val.1 := if_pos z.property
    exact (t.get r _ (idx.pull _) (fun z => by have lim := z.val.2.isLt; simpa only [b,eq z,Function.comp_apply] using lim) col).congr
      (fun z => by simp only [List.get_eq_getElem,eq z,Function.comp_apply])
  · let r := (Map.parent C b).comp (Map.pull dom (Subtype.val (p := fun z => ¬p z.1)))
    have eq (z : {z : Context.Index b // ¬p z.1}) : (if p z.val.1 then xs z.val.1 else ys z.val.1)=ys z.val.1 := if_neg z.property
    exact (u.get r _ (idx.pull _) (fun z => by have lim := z.val.2.isLt; simpa only [b,eq z,Function.comp_apply] using lim) col).congr
      (fun z => by simp only [List.get_eq_getElem,eq z,Function.comp_apply])

end Table
end Lax528502Proofs.ListTables
