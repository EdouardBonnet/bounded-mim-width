import Lax528502Proofs.ColorRules
import Lax528502Proofs.ForkProgram
import Lax528502.BoundedMimAlgorithms

set_option backward.isDefEq.respectTransparency false

namespace Lax528502Proofs.FixedColoring

open Lax759944.RamPolytime Lax528502 Lax528502.MimWidth Lax183560
open ContextNumbers ContextMaps ContextSums ListTables TableMachine TableOps
open DecompositionTape IntervalColors RuleEncoding

theorem rules (w k : ℕ) : words input (fun s => ColorDerivations.programInput (layout w k s) s.G) := by
  let C := input
  let number := ColorRules.facts (Map.ident C) w k
  let wanted := ColorRules.goal (Map.ident C) w k
  let n := fun s => (layout w k s).size
  let rr := number.mul number |>.mul number
  let seed := TestBuilders.array number (fun s a => RuleMachine.truth ((layout w k s).base s.G a))
    (RuleMachine.truthNum (ColorRules.base (Map.parent C n) w k (Number.index number.small)))
  let count := fun s => n s*n s*n s
  let j := Number.index rr.small
  let width := number.lift count
  let vals := RuleMachine.truthNum (ColorRules.clause (Map.parent C count) w k ((j.div width).div width)
    ((j.div width).mod width) (j.mod width))
  let edges := TestBuilders.array rr (fun s a => RuleMachine.truth ((layout w k s).clause s.G (a/n s/n s)
    (a/n s%n s) (a%n s))) vals
  let nodes := Table.singleton (field := word) n (fun _ => number)
  let goal := Table.singleton (field := word) _ (fun _ => wanted)
  exact (nodes.append nodes).append (goal.append (seed.append edges))

/--
---
conclusion: Lax528502.BoundedMimAlgorithms.fixedColoring
---
Every cut profile has a representative of size at most the cut mim-width.
A state gives one such representative for each color. A fixed polynomial
number of word-RAM rounds combines compatible child states over intervals
of the branch-tree word, including the empty graph and zero colors.
-/
theorem fixedColoring (w k : ℕ) (branch : List ℕ → List ℕ) (hb : RamPolytime branch) :
    ∃ solve : List ℕ → List ℕ, RamPolytime solve ∧
      ∀ (x : List ℕ) (n : ℕ) (G : SimpleGraph (Fin n)) (T : Option (BranchDecompositions.BinaryTree (Fin n))),
        (ContractionInput.graph (Equiv.refl _) G).IsPrefix x →
        branch x=encode (Equiv.refl _) T → Decomposes G w T →
        ∃ b : Bool, solve x=[b.toNat] ∧ (b=true ↔ G.Colorable k) := by
  classical
  obtain ⟨build,poly,written⟩ := TableMachine.compile (rules w k)
  let prepare (xs : List ℕ) := padded 0 xs++branch xs
  let solve := RuleMachine.solve ∘ build ∘ prepare
  have hp : RamPolytime prepare := ForkProgram.append (padded_poly 0) hb
  refine ⟨solve,ReductionBoundary.compose (ReductionBoundary.compose hp poly) RuleMachine.polynomial,?_⟩
  intro x n G T pref branchWord valid
  let s : Sample := ⟨n,G,x,pref,T⟩
  have inputWord : prepare x=tape s := by simp only [prepare,branchWord,tape,labels,s]
  have ok := ColorDerivations.decision (layout w k s) G T rfl valid
  have result : solve x=[RuleMachine.truth (G.Colorable k)] := by
    change RuleMachine.solve (build (prepare x))=_
    rw [inputWord,written s]; exact ok
  refine ⟨decide (G.Colorable k),?_,by simp⟩
  rw [result]; by_cases yes : G.Colorable k <;> simp [RuleMachine.truth,yes]

end Lax528502Proofs.FixedColoring
