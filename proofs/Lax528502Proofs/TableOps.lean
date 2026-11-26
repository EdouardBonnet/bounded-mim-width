import Lax528502Proofs.TableMachine

set_option backward.isDefEq.respectTransparency false

namespace Lax528502Proofs.TableOps

open ContextNumbers ContextMaps ContextSums ListTables FlatTables TableMachine

variable {X Y A B F H : Type} {k : ℕ} {C : Context X k} {xs : X → List A} {field : F → A → ℕ} {out : H → B → ℕ}

abbrev words (C : Context X k) (xs : X → List ℕ) := Table C word xs
abbrev side (d : Bool) (p : ℕ × ℕ) := if d then p.2 else p.1
abbrev pairs (C : Context X k) (xs : X → List (ℕ × ℕ)) := Table C side xs

abbrev wordCell {ws : X → List ℕ} (t : words C ws) := t.cell ()

theorem range {b : X → ℕ} (bound : Number C b) : words C (fun x => List.range (b x)) := by
  let t := Table.tabulate (field := word) bound (fun z => z.2.val) (fun _ => Number.index bound.small)
  exact t.congr (fun x => by apply List.ext_getElem (by simp); intro j hj hr; simp)

theorem mapIndex (source : Table C field xs) (f : X → A → ℕ → B)
    (values : ∀ j, Number (C.push fun x => (xs x).length) (fun z => out j (f z.1 ((xs z.1).get z.2) z.2.val))) :
    Table C out (fun x => (xs x).zipIdx.map fun v => f x v.1 v.2) := by
  apply (Table.tabulate source.size _ values).congr
  intro x; apply List.ext_getElem (by simp)
  intro i hl hr; simp

theorem map (source : Table C field xs) (f : X → A → B)
    (values : ∀ j, Number (C.push fun x => (xs x).length) (fun z => out j (f z.1 ((xs z.1).get z.2)))) :
    Table C out (fun x => (xs x).map (f x)) := by
  apply (Table.tabulate source.size _ values).congr
  intro x; apply List.ext_getElem (by simp)
  intro i hl hr; simp

theorem reverse (t : Table C field xs) : Table C field (fun x => (xs x).reverse) := by
  let f (z : Context.Index (fun x => (xs x).length)) := (xs z.1).get
    ⟨(xs z.1).length-1-z.2.val,by have h : z.2.val < (xs z.1).length := z.2.isLt; omega⟩
  apply (Table.tabulate t.size f (fun col => t.get (Map.parent C _) _
    (((t.size.lift _).sub (Number.const _ 1)).sub (Number.index t.size.small))
    (fun z => by have h : z.2.val < (xs z.1).length := z.2.isLt; omega) col)).congr
  intro x; apply List.ext_getElem (by simp)
  intro j hj ht; simp [List.getElem_reverse,f]

theorem take (t : Table C field xs) {i : X → ℕ} (index : Number C i) : Table C field (fun x => (xs x).take (i x)) := by
  let len (x : X) := min (i x) (xs x).length
  have l : Number C len := (index.sub (index.sub t.size)).congr (fun x => by dsimp [len]; omega)
  let el (z : Context.Index len) := (xs z.1).get ⟨z.2.val,z.2.isLt.trans_le (Nat.min_le_right ..)⟩
  apply (Table.tabulate l el (fun col => t.get (Map.parent C _) _ (Number.index l.small)
    (fun z => z.2.isLt.trans_le (Nat.min_le_right ..)) col)).congr
  intro x; apply List.ext_getElem (by simp [len])
  intro j hj ht; simp [el]

theorem replicate {b : X → ℕ} (count : Number C b) (a : X → A) (valid : ∀ f, Number C (fun x => field f (a x))) :
    Table C field (fun x => List.replicate (b x) (a x)) := by
  apply (Table.tabulate count (fun z => a z.1) (fun f => (valid f).lift _)).congr
  intro x; exact List.ofFn_const (b x) (a x)

theorem filter (t : Table C field xs) (p : X → A → Bool)
    (test : Test (C.push fun x => (xs x).length) (fun z => p z.1 ((xs z.1).get z.2)=true)) :
    Table C field (fun x => (xs x).filter (p x)) := by
  let el (z : Context.Index (fun x => (xs x).length)) := (xs z.1).get z.2
  let keep := (Table.conditional test (Table.singleton el t.cell) (Table.nil _ field))
  apply (FlatTables.flatMap (f := fun x a => if p x a=true then [a] else []) t keep).congr
  intro x; induction xs x with
  | nil => rfl
  | cons a as ih => cases h : p x a <;> simp [h,ih]

theorem getD (t : Table C field xs) {i : X → ℕ} (index : Number C i) (a : A) (f : F) :
    Number C (fun x => field f ((xs x).getD (i x) a)) := by
  apply splitNumber (index.lt t.size)
  · let r := Map.pull C (Subtype.val (p := fun x => i x<(xs x).length))
    exact (t.get r _ (index.pull _) (fun z => z.property) f).congr (fun z =>
      congrArg (field f) (List.getD_eq_getElem _ _ z.property).symm)
  · exact (Number.const _ (field f a)).congr (fun z =>
      congrArg (field f) (List.getD_eq_default _ _ (Nat.le_of_not_gt z.property)).symm)

end Lax528502Proofs.TableOps
