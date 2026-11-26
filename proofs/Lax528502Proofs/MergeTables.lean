import Lax528502Proofs.MergePhases
import Lax528502Proofs.GraphTables

set_option backward.isDefEq.respectTransparency false

namespace Lax528502Proofs.MergeTables

open Lax528502 Lax528502.CliqueConstruction
open ContextNumbers ContextMaps ContextSums ListTables TableMachine TableOps GraphTables MergePhases

variable {X : Type} {k : ℕ} {C : Context X k}
variable {m M v i : X → ℕ} {xs : X → List Pair}

theorem grow (w : Number C m) (b : Number C M) : pairs C (fun x => early (m x) (M x)) := by
  let outer := TableOps.range (w.sub (Number.const C 1))
  let nrows := fun x => (List.range (m x-1)).length
  let inner := TableOps.reverse (TableOps.range (b.lift nrows))
  let base := ((w.lift nrows).lift _).mul (inner.cell ())
  let right := (base.add ((outer.cell ()).lift _)).add (Number.const _ 1)
  apply FlatTables.flatMap outer
  exact TableOps.map inner (fun z c => (m z.1*c,m z.1*c+(List.range (m z.1-1)).get z.2+1)) (PlanTables.pairValue base right)

theorem finish (w : Number C m) (b : Number C M) : pairs C (fun x => late (m x) (M x)) := by
  let t := TableOps.range (b.sub (Number.const C 1))
  exact TableOps.map t (fun x i => (0,m x*(i+1)))
    (PlanTables.pairValue (Number.const _ 0) ((w.lift _).mul ((t.cell ()).add (Number.const _ 1))))

theorem moves (t : pairs C xs) (num : Number C v) : Test C (fun x => moved (xs x) (v x)) := by
  apply (existsIndex t.size ((t.cell true).eq (num.lift _))).congr
  intro x; constructor
  · rintro ⟨j,hit⟩; exact ⟨(xs x).get j,List.get_mem _ _,hit⟩
  · rintro ⟨e,mem,eq⟩
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp mem
    exact ⟨j,eq⟩

theorem phase {dest : X → ℕ → ℕ} (t : pairs C xs) (safe : ∀ x, Safe (xs x) (dest x))
    (num : Number C v) (new : Number C (fun x => dest x (v x))) :
    Number C (fun x => representative (xs x) (v x)) := by
  classical
  exact (iteNumber (moves t num) new num).congr fun x => (evaluate (xs x) (dest x) (safe x) (v x)).symm

theorem representativeNumber (width : Number C m) (blocks : Number C M) (pos : ∀ x, 0<m x)
    (stage : Number C i) (num : Number C v) :
    Number C (fun x => representative ((merges (m x) (M x)).take (i x)) (v x)) := by
  let a := grow width blocks
  let b := finish width blocks
  have first := phase (TableOps.take a stage)
    (fun x => restrict (early_safe (M x) (pos x)) (List.take_subset ..)) num (width.mul (num.div width))
  have last := phase (TableOps.take b (stage.sub a.size))
    (fun x => restrict (late_safe (M x) (pos x)) (List.take_subset ..)) first (Number.const C 0)
  exact last.congr (fun x => (phases ..).symm)

theorem partitions {n : X → ℕ} (width : Number C m) (blocks : Number C M) (order : Number C n)
    (pos : ∀ x, 0<m x) :
    words C (fun x => (List.range ((merges (m x) (M x)).length+1)).flatMap fun i =>
      ContractionInput.matrix (n x) (n x) (fun u v => representative ((merges (m x) (M x)).take i) u.val =
        representative ((merges (m x) (M x)).take i) v.val)) := by
  let ms := (grow width blocks).append (finish width blocks)
  let stages := TableOps.range (ms.size.add (Number.const C 1))
  let bound := fun x => (List.range ((merges (m x) (M x)).length+1)).length
  let D := C.push bound
  let size := order.lift bound
  let span := fun z : Context.Index bound => n z.1
  let r := gridMap D span span
  let w := r.number (width.lift bound)
  let count := r.number (blocks.lift bound)
  let stage := r.number (stages.cell ())
  have positive (z : Context.Index (fun z : Context.Index span => span z.1)) : 0<m z.1.1.1 := pos _
  apply FlatTables.flatMap stages
  exact matrix size size _ ((representativeNumber w count positive stage (rowNumber size)).eq
    (representativeNumber w count positive stage (colNumber size)))

end Lax528502Proofs.MergeTables
