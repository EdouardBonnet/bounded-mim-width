import Lax528502Proofs.RelationPrograms
import Lax528502Proofs.JointProfiles
import Lax528502Proofs.DominationProgram
import Lax528502.BoundedMimAlgorithms

namespace Lax528502Proofs.ConnectedDomination

open Lax528502 Lax528502.DecompositionAlgorithms Lax528502.MimWidth Lax528502.GraphProblems Lax759944.RamPolytime
open WordPrograms WordEnumeration RowEncoding WordGraph OptimizationTables OptimizationProgram
open ConnectivityProfiles RelationPrograms
open scoped Classical

variable {X : Type} {src : X → Tape} {n : X → ℕ} {G : (x : X) → SimpleGraph (Fin (n x))}

theorem eligible (g : Graph src n G) (w : ℕ) {A S : Family n} {q : X → ℕ}
    (code : Scalar src q) (s : Mask src S) :
    Predicate src (fun x => (ConnectivityProfiles.system (G x) w).eligible (A x) (q x) (S x)) := by
  let k := ConnectionPorts.capacity w
  let N := g.vertices
  let mask (i : Fin (k+2)) := sparse N k (k+2) i code
  let blocks (i : Fin k) (x : X) := ColorCodes.family (n x) k (k+2) (q x) i.succ.succ
  let inside := Query.side g s (mask 1)
  let conn := (inside.either (Query.blocks blocks (fun i => mask i.succ.succ))).closure N
  exact WordLogic.and (subset N (mask 0) s) (WordLogic.and (nonempty N (RowEncoding.union N (mask 0) (mask 1)))
    (allPairs N (RowEncoding.union N s (mask 1)) conn))

theorem connectedEvaluator (g : Graph src n G) (w : ℕ) :
    Evaluator src (fun x => ⟨n x,G x,ConnectivityProfiles.system (G x) w⟩) where
  vertices := g.vertices
  profiles := ((g.vertices.add (Number.const src 1)).pow (ConnectionPorts.capacity w)).pow (ConnectionPorts.capacity w+2)
  quality φ r _ m := sub (g.vertices.recode φ r).scalar (card m)
  eligible φ r A _ _ hq _ hs := eligible (A := A) (g.recode φ r) w hq hs
  feasible φ r _ m :=
    let graph := g.recode φ r
    RelationPrograms.spans graph.vertices m (Query.within graph m)

noncomputable def instanceFor {k : ℕ} (w : ℕ) (G : SimpleGraph (Fin k)) : Instance w :=
  ⟨k,G,JointProfiles.both (DominationProfiles.system G w true false) (ConnectivityProfiles.system G w)⟩

theorem evaluator (g : Graph src n G) (w : ℕ) : Evaluator src (fun x => instanceFor w (G x)) :=
  JointProfiles.evaluator (DominationProgram.evaluator g w true false) (connectedEvaluator g w)

theorem spec {k : ℕ} (G : SimpleGraph (Fin k)) (w : ℕ) (S : Finset (Fin k)) :
    (instanceFor w G).problem.feasible S ↔ Problem.connectedDominating.Feasible G S :=
  and_congr (DominationProfiles.dom G S) (BoundaryConnectivity.connected G S)

/--
---
conclusion: Lax528502.BoundedMimAlgorithms.connectedDominating
---
At a cut, a bounded set of named vertices covers enough crossing edges
to keep every connected solution connected. Component labels of the
remaining outside graph record how its named vertices are joined.
The RAM checks the induced connectivity constraints on an auxiliary
graph using the archive's component search, and retains minimum witnesses.
-/
theorem solve (w : ℕ) (decomposition : PolynomialTimeAlgorithm) :
    ∃ algorithm : PolynomialTimeAlgorithm,
      GivenBranchDecomposition w decomposition fun G input =>
        Problem.connectedDominating.Answer G (algorithm.run input) := by
  obtain ⟨branch, hb⟩ := decomposition
  let I (s : DominationProgram.Sample) := instanceFor w s.G
  obtain ⟨run,poly,out⟩ := OptimizationProgram.program (I := I) (evaluator DominationProgram.inputGraph w)
    DecompositionTape.Sample.tree DominationProgram.readTree
  let prepare (xs : Tape) := TableMachine.padded 0 xs++branch xs
  have pp : RamPolytime prepare := ForkProgram.append (TableMachine.padded_poly 0) hb
  refine ⟨⟨run ∘ prepare,ReductionBoundary.compose pp poly⟩, ?_⟩
  intro x n G T pref tree width
  change branch x = MimWidth.encode (Equiv.refl _) T at tree
  let s : DominationProgram.Sample := ⟨n,G,x,pref,T⟩
  have raw : prepare x=DominationProgram.data s := by
    simp [prepare,tree,DominationProgram.data,DecompositionTape.tape,DecompositionTape.labels,s]
  change Problem.connectedDominating.Answer G (run (prepare x))
  rw [raw,out]
  rcases OptimizationProgram.answer (I s) T width with h|⟨S,output,can,best⟩
  · exact Or.inl ⟨h.1,fun ⟨R,hR⟩ => h.2 ⟨R,(spec G w R).mpr hR⟩⟩
  · refine Or.inr ⟨S,output,(spec G w S).mp can,?_⟩
    intro T hT; have le := best T ((spec G w T).mpr hT)
    change n-T.card≤n-S.card at le
    have ht : T.card≤n := by simpa using Finset.card_le_univ T
    have hs : S.card≤n := (Finset.card_le_univ (S : Finset (Fin n))).trans_eq (Fintype.card_fin n)
    change S.card≤T.card; omega

end Lax528502Proofs.ConnectedDomination
