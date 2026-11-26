import Lax528502Proofs.PlanTables

set_option backward.isDefEq.respectTransparency false

namespace Lax528502Proofs.GraphTables

open Lax528502 Lax528502.CliqueConstruction Lax528502.ColoringGadgets
open ContextNumbers ContextMaps ContextSums ListTables TableMachine TableOps PlanTables

variable {X : Type} {l : ℕ} {C : Context X l}
abbrev grid (C : Context X l) (m n : X → ℕ) := (C.push m).push (fun z => n z.1)
abbrev origin {m n : X → ℕ} (z : Context.Index (fun z : Context.Index m => n z.1)) := z.1.1

theorem gridMap (C : Context X l) (m n : X → ℕ) : Map (grid C m n) C origin :=
  (Map.parent C m).comp (Map.parent (C.push m) _)

theorem matrix {m n : X → ℕ} (rows : Number C m) (cols : Number C n) (R : ∀ x, Fin (m x) → Fin (n x) → Prop)
    (test : Test (grid C m n) (fun z => R z.1.1 z.1.2 z.2)) :
    words C (fun x => ContractionInput.matrix (m x) (n x) (R x)) := by
  classical
  let p (z : Context.Index (fun z : Context.Index m => n z.1)) := R z.1.1 z.1.2 z.2
  exact FlatTables.flatten rows (Table.tabulate (field := word) (cols.lift m)
    (fun z => if p z then (1 : ℕ) else 0) (fun _ => ContextSums.bit (p := p) test))

theorem rowNumber {m n : X → ℕ} (h : Number C m) : Number (grid C m n) (fun z => z.1.2.val) :=
  (Number.index h.small).lift _
theorem colNumber {m n : X → ℕ} (h : Number C n) : Number (grid C m n) (fun z => z.2.val) :=
  Number.index (h.lift m).small

theorem crossing {p q : X → ℕ} {op : X → Step}
    (h : ∀ f, Number C (fun x => value f (op x))) (a : Number C p) (b : Number C q) :
    Test C (fun x => (op x).Edge (p x) (q x)) := by
  let kind := h .kind
  let left := h .left
  let right := h .right
  let allowed := (a.lt b).and ((kind.eq (Number.const _ 0)).or ((a.eq left).and (b.eq right)).neg)
  let diagonal := ((kind.eq (Number.const _ 1)).and (a.eq left)).and (b.eq left)
  apply (allowed.or diagonal).congr
  intro x; cases (op x) <;> simp [EdgePattern.Edge,value,Prod.ext_iff]

def column (k v : ℕ) := (v+1)/k
def position (k v : ℕ) := k-1-((v+1)%k)
def forward (k : ℕ) (xs : List Step) (u v : ℕ) :=
  (column k v=column k u+1 ∧ (xs.getD (column k u) .copy).Edge (position k u) (position k v)) ∨
  (column k u=xs.length ∧ column k v=0 ∧ position k u<position k v)
def adjacent (k : ℕ) (xs : List Step) (u v : ℕ) := u≠v ∧ (column k u=column k v ∨ forward k xs u v ∨ forward k xs v u)

variable {k u v : X → ℕ} {ss : X → List Step}

theorem forwardTest (colors : Number C k) (t : steps C ss) (a : Number C u) (b : Number C v) :
    Test C (fun x => forward (k x) (ss x) (u x) (v x)) := by
  let one := Number.const C 1
  let au := a.add one
  let bv := b.add one
  let i := au.div colors
  let j := bv.div colors
  let p := (colors.sub one).sub (au.mod colors)
  let q := (colors.sub one).sub (bv.mod colors)
  let edge := crossing (fun f => TableOps.getD t i .copy f) p q
  exact ((j.eq (i.add one)).and edge).or ((i.eq t.size).and ((j.eq (Number.const _ 0)).and (p.lt q)))

theorem graphMatrix (colors : Number C k) (t : steps C ss) :
    words C (fun x => ContractionInput.matrix (vertexCount (k x) (ss x)) (vertexCount (k x) (ss x))
      (graph (k x) (ss x)).Adj) := by
  let n := fun x => vertexCount (k x) (ss x)
  let size : Number C n := (colors.mul (t.size.add (Number.const _ 1))).sub (Number.const _ 1)
  let r := gridMap C n n
  let a := rowNumber (n := n) size
  let b := colNumber (m := n) size
  let w := r.number colors
  let ts := t.reindex _ r
  let colA := (a.add (Number.const _ 1)).div w
  let colB := (b.add (Number.const _ 1)).div w
  apply matrix size size
  apply ((a.eq b).neg.and ((colA.eq colB).or ((forwardTest w ts a b).or (forwardTest w ts b a)))).congr
  intro z
  simp only [graph,forward,column,position,List.getD_eq_getElem?_getD,ne_eq,Fin.ext_iff,origin]

end Lax528502Proofs.GraphTables
