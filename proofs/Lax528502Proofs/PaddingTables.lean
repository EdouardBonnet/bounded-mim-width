import Lax528502Proofs.PlanTables
import Lax528502Proofs.CliqueConstruction

set_option backward.isDefEq.respectTransparency false

namespace Lax528502Proofs.PaddingTables

open Lax528502.CliqueConstruction Lax528502.ColoringGadgets ContextNumbers ContextMaps
open TableMachine ListTables TableOps PlanTables

def copies (m : ℕ) (a b : Step) :=
  1 + (value .left b % m + (m - (value .left a+2) % m)) % m

def run (m : ℕ) (a b : Step) := List.replicate (copies m a b) .copy ++ [b]
def previous (s : Step) (xs : List Step) (i : ℕ) : Step := (s::xs).getD i .copy

theorem expansion (m : ℕ) (hm : 0<m) (xs : List Step) (special : .copy∉xs)
    (s : Step) (prev : ℕ) (start : prev%m=(value .left s+2)%m) :
    pad m prev xs = ((s::xs).zip xs).flatMap (fun t => run m t.1 t.2) ++
      List.replicate (m-(value .left (previous s xs xs.length)+2)%m) .copy := by
  induction xs generalizing prev s with
  | nil => simp [pad,previous,start]
  | cons b bs ih =>
    have rest : .copy∉bs := fun h => special (List.mem_cons_of_mem _ h)
    have head : b≠.copy := fun h => special (h ▸ List.mem_cons_self)
    have next : (prev+copies m s b+1)%m=(value .left b+2)%m := by
      unfold copies; rw [← start]; exact Lax528502Proofs.CliqueConstruction.next_column m prev (value .left b) hm
    have tailEq := ih rest b _ next
    have eq : pad m prev (b::bs)=List.replicate (copies m s b) .copy ++ b::pad m (prev+copies m s b+1) bs := by
      cases b with
      | copy => exact False.elim (head rfl)
      | choice p q | swap p q => rw [pad.eq_def]; simp only [copies,value,start]
    rw [eq,tailEq]
    simp [run,previous,List.append_assoc]

private theorem noCopies (n : ℕ) (aa ts : List PlanLayout.Pair) : .copy ∉ specials n aa ts := by
  simp [specials,FreePositions.reorder,FreePositions.star,PlanClosing.swaps,exchange]

private theorem neighborList (s : Step) (xs : List Step) :
    List.ofFn (fun j : Fin xs.length => (previous s xs j.val,xs.get j)) = (s::xs).zip xs := by
  apply List.ext_getElem (by simp)
  intro i hl hr
  have lt : i<xs.length := by simpa using hl
  simp [previous,List.get_eq_getElem]

variable {X : Type} {k : ℕ} {C : Context X k} {xs : X → List Step} {m : X → ℕ}

theorem expandedTable (width : Number C m) (t : steps C xs) :
    steps C (fun x => ((EdgePattern.copy::xs x).zip (xs x)).flatMap
      (fun e => run (m x) e.1 e.2) ++
      List.replicate (m x-(value .left (previous .copy (xs x) (xs x).length)+2)%m x) .copy) := by
  let len := fun x => (xs x).length
  let D := C.push len
  let extended := (Table.singleton (fun _ => EdgePattern.copy) (copyValue C)).append t
  let all := extended.reindex _ (Map.parent C len)
  let before := TableOps.getD all (Number.index t.size.small) .copy Field.left
  let current := t.cell Field.left
  let w := width.lift len
  let cnt := (Number.const D 1).add (((current.mod w).add (w.sub ((before.add (Number.const D 2)).mod w))).mod w)
  let padding := TableOps.replicate cnt (fun _ => EdgePattern.copy) (copyValue D)
  let op := Table.singleton (fun z : Context.Index len => (xs z.1).get z.2) t.cell
  let rows := FlatTables.flatten t.size (padding.append op)
  let last := TableOps.getD extended t.size .copy Field.left
  let endCount := width.sub ((last.add (Number.const C 2)).mod width)
  let close := TableOps.replicate endCount (fun _ => EdgePattern.copy) (copyValue C)
  apply (rows.append close).congr
  intro x
  apply congrArg₂ List.append _ rfl
  change (List.ofFn (fun i : Fin (xs x).length => run (m x) (previous .copy (xs x) i.val) ((xs x).get i))).flatten=_
  rw [← neighborList,List.flatMap_def,List.map_ofFn]
  rfl

theorem width_positive (I : Lax528502.DisjointPaths.Instance) : 0<(PlanColoring.construction I).colors-1 := by
  rw [PlanColoring.color_count]
  have := PlanColoring.terminal_bound I
  have := List.length_pos_iff.mpr I.nonempty
  dsimp [PlanColoring.active]; omega

theorem padded : steps SourceTables.input PlanColoring.operations := by
  let C := SourceTables.input
  let body := expandedTable (PlanTables.colors.sub (Number.const C 1)) PlanTables.operations
  let two := TableOps.replicate (Number.const C 2) (fun _ => EdgePattern.copy) (copyValue C)
  apply (two.append body).congr
  intro I
  let m := (PlanColoring.construction I).colors-1
  let xs := specials I.n (PlanInstance.arcs I) (PlanInstance.pairs I)
  change List.replicate 2 .copy ++ _=pad m 0 (plan _ _ _).steps
  rw [plan_steps,pad.eq_def]
  have eq := expansion m (width_positive I) xs (noCopies I.n (PlanInstance.arcs I) (PlanInstance.pairs I)) .copy 2 rfl
  change .copy :: .copy :: _ = .copy :: .copy :: pad m 2 xs
  rw [eq]; rfl

end Lax528502Proofs.PaddingTables
