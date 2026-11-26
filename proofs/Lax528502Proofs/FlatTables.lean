import Lax528502Proofs.ListTables
import Lax528502Proofs.FlatRows

set_option backward.isDefEq.respectTransparency false

namespace Lax528502Proofs.FlatTables

open ContextNumbers ContextMaps ContextSums ListTables

variable {X Y A F : Type} {k l : ℕ} {C : Context X k} {D : Context Y l} {φ : Y → X}

def array {b : X → ℕ} (rows : Context.Index b → List A) (x : X) := List.ofFn (fun i : Fin (b x) => rows ⟨x,i⟩)

private theorem startFn {b : ℕ} (r : Fin b → List A) (j : ℕ) :
    (∑ i : Fin b, if i.val<j then (r i).length else 0)=FlatRows.start (List.ofFn r) j := by
  rw [← FlatRows.start_sum]
  apply Fintype.sum_equiv (finCongr List.length_ofFn.symm)
  intro i; simp only [List.get_ofFn]; rfl

def readRow (col : A → ℕ) (r : List A) (s i : ℕ) :=
  if inside : s ≤ i ∧ i-s<r.length then col (r.get ⟨i-s,inside.2⟩) else 0

theorem read_yes (col : A → ℕ) (r : List A) (s i : ℕ) (h : s ≤ i ∧ i-s<r.length) :
    readRow col r s i=col (r.get ⟨i-s,h.2⟩) := dif_pos h
theorem read_no (col : A → ℕ) (r : List A) (s i : ℕ) (h : ¬(s ≤ i ∧ i-s<r.length)) :
    readRow col r s i=0 := dif_neg h

def weight {b : ℕ} (col : A → ℕ) (r : Fin b → List A) (i : ℕ) (j : Fin b) :=
  readRow col (r j) (FlatRows.start (List.ofFn r) j.val) i

private theorem weight_sum {b : ℕ} (col : A → ℕ) (r : Fin b → List A) (i : Fin (List.ofFn r).flatten.length) :
    (∑ j, weight col r i.val j)=col ((List.ofFn r).flatten.get i) := by
  rw [← FlatRows.value col (List.ofFn r) i]
  apply Fintype.sum_equiv (finCongr List.length_ofFn.symm)
  intro j
  change readRow col (r j) _ _=readRow col ((List.ofFn r).get _) _ _
  rw [List.get_ofFn]; rfl

variable {b : X → ℕ} {rows : Context.Index b → List A} {field : F → A → ℕ}

theorem startNumber (bound : Number C b) (sizes : Number (C.push b) (fun z => (rows z).length)) (r : Map D C φ)
    {cut : Y → ℕ} (index : Number D cut) :
    Number D (fun y => FlatRows.start (array rows (φ y)) (cut y)) := by
  let span (y : Y) := b (φ y)
  have outer := r.number bound
  have test := (Number.index outer.small).lt (index.lift span)
  have each := iteNumber test ((r.indexed b).number sizes) (Number.const _ 0)
  exact (sum outer each).congr fun y => startFn (fun j => rows ⟨φ y,j⟩) (cut y)

theorem flatten (bound : Number C b) (t : Table (C.push b) field rows) :
    Table C field (fun x => (array rows x).flatten) := by
  let length (x : X) := (array rows x).flatten.length
  have len : Number C length := (sum bound t.size).congr (fun x => by
    simp only [length,array,List.length_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_def])
  refine ⟨len,fun col => ?_⟩
  let out := C.push length
  let span (z : Context.Index length) := b z.1
  let slots := out.push span
  let Z := Context.Index span
  let x (z : Z) := z.1.1
  let i (z : Z) := z.1.2.val
  let j (z : Z) := z.2.val
  let row (z : Z) : Context.Index b := ⟨x z,z.2⟩
  let s (z : Z) := FlatRows.start (array rows (x z)) (j z)
  have mapRow : Map slots (C.push b) row := (Map.parent C length).indexed b
  have mapInput : Map slots C x := (Map.parent C length).comp (Map.parent out span)
  have outer : Number out span := bound.lift length
  have idJ : Number slots j := Number.index outer.small
  have idI : Number slots i := (Number.index len.small).lift span
  have beg : Number slots s := startNumber bound t.size mapInput idJ
  have localIndex := idI.sub beg
  let inside (z : Z) := s z ≤ i z ∧ i z-s z<(rows (row z)).length
  have test : Test slots inside := (beg.le idI).and (localIndex.lt (mapRow.number t.size))
  let val (z : Z) := weight (field col) (fun v => rows ⟨x z,v⟩) (i z) z.2
  have each : Number slots val := by
    apply splitNumber test
    · let r := mapRow.comp (Map.pull slots (Subtype.val (p := inside)))
      have read := t.get r _ (localIndex.pull _) (fun z => z.property.2) col
      exact read.congr fun z => (read_yes (field col) (rows (row z.val)) (s z.val) (i z.val) z.property).symm
    · exact (Number.const _ 0).congr fun z => (read_no (field col) (rows (row z.val)) (s z.val) (i z.val) z.property).symm
  exact (sum outer each).congr fun z => weight_sum (field col) (fun v => rows ⟨z.1,v⟩) z.2

theorem flatMap {xs : X → List A} {B H : Type} {out : H → B → ℕ} {f : X → A → List B}
    (source : Table C field xs) (body : Table (C.push fun x => (xs x).length) out
      (fun z => f z.1 ((xs z.1).get z.2))) : Table C out (fun x => (xs x).flatMap (f x)) := by
  apply (flatten source.size body).congr
  intro x
  change (List.ofFn (f x ∘ (xs x).get)).flatten=_
  rw [← List.map_ofFn (f := (xs x).get) (g := f x),List.ofFn_get]
  induction xs x with
  | nil => rfl
  | cons a as ih => simp [ih]

end Lax528502Proofs.FlatTables
