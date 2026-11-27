import Lax528502Proofs.PathProfiles
import Lax528502Proofs.ConnectedDomination

namespace Lax528502Proofs.PathProgram

open Lax528502 Lax528502.DecompositionAlgorithms Lax528502.MimWidth Lax528502.GraphProblems Lax759944.RamPolytime
open WordPrograms WordEnumeration WordGraph RowEncoding WordLogic OptimizationTables

variable {X : Type} {src : X → Tape} {n : X → ℕ} {G : (x : X) → SimpleGraph (Fin (n x))}

theorem degree (g : Graph src n G) {S : Family n} (s : Mask src S) (v : Vertex n) (i : Scalar src (fun x => (v x).val)) :
    Scalar src (fun x => DegreeProfiles.count (G x) (S x) (v x)) := by
  let test := WordLogic.and (member (lift n s) (fun t => t.2) (index n))
    ((g.lift n).edge (fun t => t.2) (fun t => v t.1) (index n) (lift n i))
  let vec := arrayFin n (fun x u => RuleMachine.truth (u∈S x ∧ (G x).Adj u (v x))) g.vertices test
  apply (sumWords vec).congr
  intro x; classical
  simp only [List.sum_ofFn,RuleMachine.truth,DegreeProfiles.count]
  apply congrArg List.singleton
  let P (u : Fin (n x)) := u∈S x ∧ (G x).Adj u (v x)
  trans (Finset.univ.filter P).card
  · refine (Finset.sum_congr rfl ?_).trans (Finset.card_filter P Finset.univ).symm
    intro u _; by_cases h : P u <;> simp_all [P]
  · apply congrArg Finset.card; ext u; simp [P]

theorem truncated (g : Graph src n G) {A S T : Family n} (d : ℕ) (side : Mask src A) (a : Mask src S) (b : Mask src T) :
    Predicate src (fun x => DegreeProfiles.Same (G x) d (A x) (S x) (T x)) := by
  let graph := g.lift n
  let v := fun t : Index n => t.2
  let cap := literal (indexed src n) d
  let left := WordPrograms.min cap (degree graph (lift n a) v (index n))
  let right := WordPrograms.min cap (degree graph (lift n b) v (index n))
  have test := WordLogic.or (member (lift n side) v (index n)) (WordLogic.eq left right)
  apply propCongr (allIndex n (fun x u => u∈A x ∨ min d (DegreeProfiles.count (G x) (S x) u)=min d (DegreeProfiles.count (G x) (T x) u)) g.vertices test)
  intro x; unfold DegreeProfiles.Same; apply forall_congr'; intro u; tauto

theorem feasible (g : Graph src n G) {S : Family n} (s : Mask src S) :
    Predicate src (fun x => PathDegrees.degrees (G x) (S x)) := by
  let v := fun t : Index n => t.2
  let m := member (lift n s) v (index n)
  let d := degree (g.lift n) (lift n s) v (index n)
  let top := allIndex n (fun x u => u∉S x ∨ DegreeProfiles.count (G x) (S x) u≤2)
    g.vertices (WordLogic.or (WordLogic.neg m) (WordLogic.le d (literal _ 2)))
  let endp := someIndex n (fun x u => u∈S x ∧ DegreeProfiles.count (G x) (S x) u≤1)
    g.vertices (WordLogic.and m (WordLogic.le d (literal _ 1)))
  apply propCongr (WordLogic.and top endp)
  intro x; unfold PathDegrees.degrees; apply and_congr_left'; apply forall_congr'; intro u; tauto

theorem eligible (g : Graph src n G) (w : ℕ) {A S : Family n} {q : X → ℕ}
    (a : Mask src A) (code : Scalar src q) (s : Mask src S) :
    Predicate src (fun x => (PathProfiles.system (G x) w).eligible (A x) (q x) (S x)) := by
  let mask (i : Fin 3) := sparse g.vertices (3*w+1) 3 i code
  let Q (x : X) := ColorCodes.family (n x) (3*w+1) 3 (q x) 1
  let E (x : X) := ColorCodes.family (n x) (3*w+1) 3 (q x) 2
  let v := fun t : Index n => t.2
  let m := member (lift n s) v (index n)
  let endpoint := member (lift n (mask 2)) v (index n)
  let adj := g.lift n
  let d (x : X) (u : Fin (n x)) := DegreeProfiles.count (G x) (S x) u+DegreeProfiles.count (G x) (Q x) u
  let sum := add (degree adj (lift n s) v (index n)) (degree adj (lift n (mask 1)) v (index n))
  let upper := allIndex n (fun x u => u∉S x ∨ d x u≤2) g.vertices
    (WordLogic.or (WordLogic.neg m) (WordLogic.le sum (literal _ 2)))
  let e := allIndex n (fun x u => u∉E x ∨ u∈S x ∧ d x u≤1) g.vertices
    (WordLogic.or (WordLogic.neg endpoint) (WordLogic.and m (WordLogic.le sum (literal _ 1))))
  apply propCongr (WordLogic.and (truncated g 3 a (mask 0) s) (WordLogic.and upper e))
  intro x
  change (_ ∧ (∀ u, u∉S x ∨ d x u≤2) ∧ (∀ u, u∉E x ∨ u∈S x ∧ d x u≤1)) ↔
    (_ ∧ (∀ u∈S x, d x u≤2) ∧ (∀ u∈E x, u∈S x ∧ d x u≤1))
  simp only [Classical.or_iff_not_imp_left,not_not]

theorem degreesEvaluator (g : Graph src n G) (w : ℕ) : Evaluator src (fun x => ⟨n x,G x,PathProfiles.system (G x) w⟩) where
  vertices := g.vertices
  profiles := ((g.vertices.add (Number.const src 1)).pow (3*w+1)).pow 3
  quality _ _ _ m := card m
  eligible φ r _ a _ h _ s := eligible (g.recode φ r) w a h s
  feasible φ r _ s := feasible (g.recode φ r) s

noncomputable def instanceFor {k : ℕ} (w : ℕ) (G : SimpleGraph (Fin k)) : Instance w :=
  ⟨k,G,JointProfiles.both (PathProfiles.system G w) (ConnectivityProfiles.system G w)⟩

theorem evaluator (g : Graph src n G) (w : ℕ) : Evaluator src (fun x => instanceFor w (G x)) :=
  JointProfiles.evaluator (degreesEvaluator g w) (ConnectedDomination.connectedEvaluator g w)

/--
---
conclusion: Lax528502.BoundedMimAlgorithms.longestInducedPath
---
A connected graph is a path precisely when all degrees are at most 2
and some vertex has degree at most 1. Sparse representatives preserve
degrees truncated at 3 across a cut. The table maximizes the number
of selected vertices and returns their incidence vector.
-/
theorem solve (w : ℕ) (decomposition : PolynomialTimeAlgorithm) :
    ∃ algorithm : PolynomialTimeAlgorithm,
      GivenBranchDecomposition w decomposition fun G input =>
        Problem.longestInducedPath.Answer G (algorithm.run input) := by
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
  change Problem.longestInducedPath.Answer G (run (prepare x))
  rw [raw,out]
  rcases OptimizationProgram.answer (I s) T width with h|⟨S,output,can,best⟩
  · exact Or.inl ⟨h.1,fun ⟨R,hR⟩ => h.2 ⟨R,PathDegrees.forward G hR⟩⟩
  · exact Or.inr ⟨S,output,PathDegrees.backward G can.1 can.2,fun T hT => best T (PathDegrees.forward G hT)⟩

end Lax528502Proofs.PathProgram
