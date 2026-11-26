import Lax528502Proofs.PaddingTables
import Lax528502Proofs.MergeTables
import Lax528502Proofs.PathNormalize

set_option backward.isDefEq.respectTransparency false

namespace Lax528502Proofs.ReductionProgram

open Lax528502 Lax528502.ColoringInstances Lax434930.PolynomialTime
open Lax759944.RamPolytime ContextNumbers ListTables TableMachine TableOps

theorem output : words SourceTables.input CliqueConstruction.words := by
  let C := SourceTables.input
  let k := PlanTables.colors
  let ss := PaddingTables.padded
  let width := k.sub (Number.const C 1)
  let n := (k.mul (ss.size.add (Number.const C 1))).sub (Number.const C 1)
  let blocks := n.div width
  let moves := (MergeTables.grow width blocks).append (MergeTables.finish width blocks)
  let color := Table.singleton (field := word) (fun I => (PlanColoring.construction I).colors) (fun _ => k)
  let order := Table.singleton (field := word) _ (fun _ => n)
  let count := Table.singleton (field := word) _ (fun _ => moves.size)
  let parts := MergeTables.partitions width blocks n PaddingTables.width_positive
  let graph := GraphTables.graphMatrix k ss
  exact ((color.append (order.append graph)).append count).append parts

/--
---
conclusion: Lax528502.ColoringReduction.reduce
---
The word RAM writes the padded cliques and all prefix partition matrices.
Counting expressions generate the transfers and padding in order. In each
merge phase a vertex changes its representative at most once. Binary parsing
and normalization extend the construction to malformed inputs.
-/
theorem reduce :
    ∃ (ram : List ℕ → List ℕ) (f : Word → Word), RamPolytime ram ∧ BinaryBridge.FP id id f ∧
      (∀ I : DisjointPaths.Instance, ram (I.bits.map Bool.toNat)=CliqueConstruction.words I) ∧
      ∀ x, (∃ I : ColoringInstances.Instance, ram (x.map Bool.toNat)=I.words ∧ f x=I.bits) ∧
        (x∈DisjointPaths.language ↔ f x∈minimumColoring) := by
  obtain ⟨build,poly,eq⟩ := TableMachine.compile output
  exact PathNormalize.reduce_of_program build poly eq

end Lax528502Proofs.ReductionProgram
