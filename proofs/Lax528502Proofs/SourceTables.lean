import Lax528502Proofs.TableOps
import Lax528502Proofs.PathSchema
import Lax528502Proofs.PlanInstance

set_option backward.isDefEq.respectTransparency false

namespace Lax528502Proofs.SourceTables

open Lax528502.DisjointPaths ContextNumbers ContextMaps ListTables TableMachine TableOps
noncomputable abbrev input := root PathWords.words

theorem readAs {X : Type} {k : ℕ} {C : Context X k} {addr val : X → ℕ}
    (index : Number C addr) (size : Small C val) (h : ∀ x, (C.tape x).getD (addr x) 0=val x) :
    Number C val := (index.read (size.mono fun x => (h x).le)).congr h

theorem dim : Number input Instance.n := by
  apply readAs (Number.const input 0) _ PathWords.first
  apply (Number.length input).small.mono
  intro I; change I.n≤(PathWords.words I).length
  rw [PathWords.length]; have := Nat.le_mul_self I.n; omega

theorem terminalCount : Number input (fun I => I.terminals.length) := by
  apply readAs ((Number.const input 1).add (dim.mul dim)) _ PathWords.count
  apply (Number.length input).small.mono
  intro I; change I.terminals.length≤(PathWords.words I).length
  rw [PathWords.length]; omega

theorem terminals : pairs input PlanInstance.pairs := by
  let C := input.push fun I => I.terminals.length
  let T := Context.Index fun I : Instance => I.terminals.length
  let entry (z : T) := ((z.1.terminals.get z.2).1.val,(z.1.terminals.get z.2).2.val)
  have n := dim.lift (fun I => I.terminals.length)
  have i := Number.index terminalCount.small
  have value (d : Bool) : Number C (fun z => side d (entry z)) := by
    let tag : Fin 2 := if d then 1 else 0
    have idx := ((Number.const C 2).add (n.mul n)).add ((i.mul (Number.const C 2)).add (Number.const C tag.val))
    apply readAs idx (n.small.mono fun z => by cases d <;> exact Fin.isLt _ |>.le)
    intro z
    have eq := PathSchema.terminal_fields z.1 z.2 tag
    cases d <;> exact eq
  apply (Table.tabulate terminalCount entry value).congr
  intro I; apply List.ext_getElem (by simp [PlanInstance.pairs])
  intro j hj hi; simp [PlanInstance.pairs,entry,List.get_eq_getElem]

private theorem row_eq {n : ℕ} (p : Fin n → Prop) [DecidablePred p] (u : ℕ) :
    (List.ofFn fun v : Fin n => if p v then [(u,v.val)] else []).flatten =
      (List.ofFn id).filterMap (fun v : Fin n => if p v then some (u,v.val) else none) := by
  let f (v : Fin n) : List (ℕ × ℕ) := if p v then [(u,v.val)] else []
  change (List.ofFn (f ∘ id)).flatten=_
  rw [← List.map_ofFn]
  induction List.ofFn (@id (Fin n)) with
  | nil => rfl
  | cons v vs ih => by_cases h : p v <;> simp [f,h,ih]

theorem arcs : pairs input PlanInstance.arcs := by
  classical
  let U := Context.Index Instance.n
  let size (z : U) := z.1.n
  let V := Context.Index size
  let C := (input.push Instance.n).push size
  let u (z : V) := z.1.2
  let v (z : V) := z.2
  let edge (z : V) := z.1.1.arc (u z) (v z)
  have n := (dim.lift Instance.n).lift size
  have i := (Number.index dim.small).lift size
  have j := Number.index (dim.lift Instance.n).small
  have addr := (Number.const C 1).add ((i.mul n).add j)
  have val : Number C (fun z => if edge z then 1 else 0) :=
    readAs addr ((Small.const C 1).mono fun z => by split_ifs <;> decide)
      (fun z => PathWords.cell z.1.1 (u z) (v z))
  have test : Test C edge := (val.eq (Number.const C 1)).congr (fun z => by by_cases h : edge z <;> simp [h])
  let point (z : V) := ((u z).val,(v z).val)
  have pt : pairs C (fun z => [point z]) := Table.singleton point (fun d => by cases d; exact i; exact j)
  have entries := Table.conditional test pt (Table.nil _ side)
  apply (FlatTables.flatten dim (FlatTables.flatten (dim.lift Instance.n) entries)).congr
  intro I; unfold PlanInstance.arcs
  apply congrArg List.flatten
  apply congrArg List.ofFn; funext a
  exact row_eq (I.arc a) a.val

end Lax528502Proofs.SourceTables
