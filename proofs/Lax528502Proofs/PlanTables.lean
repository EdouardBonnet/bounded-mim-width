import Lax528502Proofs.SourceTables
import Lax528502Proofs.PlanColoring

set_option backward.isDefEq.respectTransparency false

namespace Lax528502Proofs.PlanTables

open Lax528502.ColoringGadgets Lax528502.CliqueConstruction PlanLayout
open ContextNumbers ContextMaps ListTables TableMachine TableOps

set_option genSizeOfSpec false in
inductive Field | kind | left | right
def value : Field → Step → ℕ
  | .kind,.copy => 0
  | .kind,.swap .. => 1
  | .kind,.choice .. => 2
  | .left,.swap p _ | .left,.choice p _ => p
  | .right,.swap _ q | .right,.choice _ q => q
  | _,.copy => 0

variable {X : Type} {k : ℕ} {C : Context X k}
abbrev steps (C : Context X k) (xs : X → List Step) := Table C value xs

theorem copyValue (C : Context X k) (d : Field) : Number C (fun _ => value d .copy) := Number.const _ _
theorem swapValue {p q : X → ℕ} (a : Number C p) (b : Number C q) (d : Field) :
    Number C (fun x => value d (.swap (p x) (q x))) := by cases d; exact Number.const _ 1; exact a; exact b
theorem choiceValue {p q : X → ℕ} (a : Number C p) (b : Number C q) (d : Field) :
    Number C (fun x => value d (.choice (p x) (q x))) := by cases d; exact Number.const _ 2; exact a; exact b

theorem exchanges {p q : X → ℕ} (a : Number C p) (b : Number C q) : steps C (fun x => exchange (p x) (q x)) := by
  let rs := TableOps.range ((b.sub a).sub (Number.const C 1))
  have p' := (a.lift _).add (rs.cell ())
  let move := TableOps.map rs (fun x i => EdgePattern.swap (p x+i) (p x+i+1))
    (swapValue p' (p'.add (Number.const _ 1)))
  let opt := Table.singleton (fun x => EdgePattern.choice (q x-1) (q x)) (choiceValue (b.sub (Number.const C 1)) b)
  exact (move.append opt).append (TableOps.reverse move)

theorem stars {p : X → ℕ} {qs : X → List ℕ} (a : Number C p) (t : words C qs) :
    steps C (fun x => FreePositions.star (p x) (qs x)) :=
  FlatTables.flatMap t (exchanges (a.lift _) (t.cell ()))

theorem permutations {xs : X → List ℕ} (t : words C xs) :
    steps C (fun x => FreePositions.reorder (xs x)) := by
  let inner := t.reindex _ (Map.parent C (fun x => (xs x).length))
  let a := t.cell ()
  let test := (a.lift _).lt (inner.cell ())
  apply FlatTables.flatMap t
  apply stars a
  apply TableOps.filter inner
  exact test.congr (fun z => by simp)

theorem free {l m : X → ℕ} (len : Number C l) (bound : Number C m) :
    words C (fun x => PlanClosing.free (l x) (m x)) := by
  let t := TableOps.range bound
  let pos := t.cell ()
  apply TableOps.filter t
  have early := pos.lt ((Number.const _ 2).mul (len.lift _))
  have odd := (pos.mod (Number.const _ 2)).eq (Number.const _ 1)
  exact (early.and odd).neg.congr (fun z => by simp [word]; omega)

theorem lastSwaps {l : X → ℕ} (len : Number C l) :
    steps C (fun x => PlanClosing.swaps (l x)) := by
  let t := TableOps.range len
  let p := (Number.const _ 2).mul (t.cell ())
  exact TableOps.map t (fun _ i => EdgePattern.swap (2*i) (2*i+1)) (swapValue p (p.add (Number.const _ 1)))

theorem vertices {n : X → ℕ} {ts : X → List Pair} (dim : Number C n) (t : pairs C ts) :
    words C (fun x => labels (n x) (ts x)) := by
  let i := Number.index t.size.small
  let twice := (Number.const _ 2).mul i
  let a := TableOps.mapIndex (out := word) t (fun _ _ h => 2*h) (fun _ => twice)
  let rr := TableOps.range dim
  let mid := TableOps.map (out := word) rr (fun x v => old (ts x).length v)
    (fun _ => ((Number.const _ 2).mul (t.size.lift _)).add (rr.cell ()))
  let b := TableOps.mapIndex (out := word) t (fun _ _ h => 2*h+1) (fun _ => twice.add (Number.const _ 1))
  exact (a.append mid).append b

theorem pairValue {p q : X → ℕ} (a : Number C p) (b : Number C q) (d : Bool) :
    Number C (fun x => side d (p x,q x)) := by cases d; exact a; exact b

theorem edges {aa ts : X → List Pair} (a : pairs C aa) (t : pairs C ts) :
    pairs C (fun x => augmented (ts x).length (aa x) (ts x)) := by
  let twice := (Number.const C 2).mul t.size
  let i := (Number.const _ 2).mul (Number.index t.size.small)
  let left := TableOps.mapIndex t (fun x e h => (2*h,old (ts x).length e.1))
    (pairValue i ((twice.lift _).add (t.cell false)))
  let mid := TableOps.map a (fun x e => (old (ts x).length e.1,old (ts x).length e.2))
    (pairValue ((twice.lift _).add (a.cell false)) ((twice.lift _).add (a.cell true)))
  let right := TableOps.mapIndex t (fun x e h => (old (ts x).length e.2,2*h+1))
    (pairValue ((twice.lift _).add (t.cell true)) (i.add (Number.const _ 1)))
  exact (left.append mid).append right

def edgeField (d : Option Bool) (e : Pair × ℕ) := match d with
  | none => e.2
  | some f => side f e.1

theorem indexedEdges {es : X → List Pair} (t : pairs C es) :
    Table C edgeField (fun x => (es x).zipIdx) := by
  let h := TableOps.mapIndex (out := edgeField) t (fun _ e h => (e,h)) (fun d => by
    cases d with
    | none => exact Number.index t.size.small
    | some d => exact t.cell d)
  exact h.congr (fun x => by simp)

theorem portsAt {m p : X → ℕ} {es : X → List Pair} (nv : Number C m) (v : Number C p) (t : pairs C es) (d : Bool) :
    words C (fun x => ports (m x) (es x) (side d) (p x)) := by
  let indexed := indexedEdges t
  let good := ((indexed.cell (some d)).eq (v.lift _)).congr (fun z => beq_iff_eq.symm)
  let sel := TableOps.filter indexed (fun x e => side d e.1 == p x) good
  exact TableOps.map sel (fun x e => m x+e.2) (fun _ => (nv.lift _).add (sel.cell none))

def specials (n : ℕ) (aa ts : List Pair) : List Step :=
  let vs := labels n ts
  let es := augmented ts.length aa ts
  let path := vs.flatMap fun v => FreePositions.star v (ports vs.length es Prod.snd v) ++
    FreePositions.star v (ports vs.length es Prod.fst v)
  path ++ FreePositions.reorder (PlanClosing.free ts.length (vs.length+es.length)) ++ PlanClosing.swaps ts.length

theorem plan_steps (n : ℕ) (aa ts : List Pair) : (plan n aa ts).steps = .copy :: specials n aa ts := by
  unfold plan specials
  simp only [ports,FreePositions.star,List.flatMap_map,PlanClosing.swaps,labels,augmented,indexed,old,
    List.length_zipIdx]
  rw [indices ts (fun i => EdgePattern.swap (2*i) (2*i+1))]
  rfl

theorem specialTable {n : X → ℕ} {aa ts : X → List Pair} (dim : Number C n) (a : pairs C aa) (t : pairs C ts) :
    steps C (fun x => specials (n x) (aa x) (ts x)) := by
  let vs := vertices dim t
  let es := edges a t
  let p := vs.cell ()
  let nv := fun x => (labels (n x) (ts x)).length
  let m := vs.size.lift nv
  let ee := es.reindex _ (Map.parent C nv)
  let path := FlatTables.flatMap (f := fun x v =>
    FreePositions.star v (ports (nv x) (augmented (ts x).length (aa x) (ts x)) Prod.snd v) ++
    FreePositions.star v (ports (nv x) (augmented (ts x).length (aa x) (ts x)) Prod.fst v)) vs
    ((stars p (portsAt m p ee true)).append (stars p (portsAt m p ee false)))
  exact (path.append (permutations (free t.size (vs.size.add es.size)))).append (lastSwaps t.size)

theorem colors : Number SourceTables.input (fun I => (PlanColoring.construction I).colors) :=
  (((vertices SourceTables.dim SourceTables.terminals).size.add (edges SourceTables.arcs SourceTables.terminals).size).add (Number.const _ 1))

theorem operations : steps SourceTables.input (fun I => specials I.n (PlanInstance.arcs I) (PlanInstance.pairs I)) :=
  specialTable SourceTables.dim SourceTables.arcs SourceTables.terminals

end Lax528502Proofs.PlanTables
