import Lax528502Proofs.FeedbackProfiles
import Lax528502Proofs.DominationProgram
import Lax528502.BoundedMimAlgorithms

namespace Lax528502Proofs.FeedbackProgram

open Lax528502 Lax528502.GraphProblems Lax528502.MimWidth Lax759944.RamPolytime
open WordPrograms WordEnumeration WordGraph RowEncoding WordLogic OptimizationTables
open scoped Classical

set_option genInjectivity false in
set_option genSizeOfSpec false in
inductive Extra (n : ℕ) where
  | weighted (cost : Fin n → ℕ)
  | subset (marked : Finset (Fin n))

def Extra.problem {n : ℕ} : Extra n → Problem n
  | .weighted c => .weightedFeedback c
  | .subset m => .subsetFeedback m

def Extra.cost {n : ℕ} : Extra n → Fin n → ℕ
  | .weighted c => c
  | .subset _ => fun _ => 1

def Extra.marked {n : ℕ} : Extra n → Finset (Fin n)
  | .weighted _ => Finset.univ
  | .subset m => m

theorem Extra.spec {n : ℕ} (e : Extra n) (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) :
    MarkedCycles.safe G e.marked U ↔ e.problem.Feasible G Uᶜ := by
  cases e with
  | weighted c => exact MarkedCycles.weighted G c U
  | subset m => exact MarkedCycles.subset G m U

theorem Extra.optimal {n : ℕ} (e : Extra n) {S R : Finset (Fin n)} (h : Rᶜ.sum e.cost≤S.sum e.cost) :
    e.problem.AtLeastAsGood Sᶜ R := by
  have a := Finset.sum_add_sum_compl R e.cost
  have b := Finset.sum_add_sum_compl S e.cost
  change R.sum e.cost+Rᶜ.sum e.cost=Finset.univ.sum e.cost at a
  change S.sum e.cost+Sᶜ.sum e.cost=Finset.univ.sum e.cost at b
  have lower : Sᶜ.sum e.cost≤R.sum e.cost := by omega
  cases e with
  | weighted c => exact lower
  | subset m => simpa [Extra.problem,Problem.AtLeastAsGood,Extra.cost] using lower

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure Sample where
  base : DecompositionTape.Sample
  extra : Extra base.n

abbrev words (s : Sample) := s.extra.problem.words
def prepared (s : Sample) := pack (DominationProgram.data s.base) (words s)
def framed (s : Sample) := input s.base.raw s.extra.problem

theorem complementOutput : ∃ f : Tape → Tape, RamPolytime f ∧ ∀ n (S : Finset (Fin n)), f (mark S)=mark Sᶜ := by
  let X := (k : ℕ) × Finset (Fin k)
  let src (p : X) := mark p.2
  have bits : Mask src (n := Sigma.fst) (fun p => p.2) := WordPrograms.drop (identity src) (literal src 1)
  have N : Number src Sigma.fst := by simpa only [incidence,List.length_ofFn] using Number.length bits
  obtain ⟨f,h,out⟩ := marked (RowEncoding.compl N bits)
  exact ⟨f,h,fun n S => out ⟨n,S⟩⟩

private theorem fields :
    Mask prepared (fun s => s.extra.marked) ∧ Realizes prepared (fun s => List.ofFn s.extra.cost) := by
  let base : Realizes prepared (DominationProgram.data ∘ Sample.base) := first (identity prepared)
  let g := DominationProgram.inputGraph.recode Sample.base base
  let extra : Realizes prepared words := rest (identity prepared)
  let payload := WordPrograms.drop extra (literal prepared 1)
  let test := WordLogic.eq (head extra) (literal prepared 4)
  let ones := arrayFin _ (fun (s : Sample) (_ : Fin s.base.n) => 1) g.vertices (literal _ 1)
  constructor
  · apply (WordPrograms.branch test (EdgeCountProgram.whole g.vertices) payload).congr
    rintro ⟨s,e⟩; cases e <;> simp [words,Extra.problem,Problem.words,Extra.marked]
  · apply (WordPrograms.branch test payload ones).congr
    rintro ⟨s,e⟩; cases e <;> simp [words,Extra.problem,Problem.words,Extra.cost]

/--
---
conclusion: Lax528502.BoundedMimAlgorithms.feedback
---
The RAM counts surviving marked edges and components before and after
removing the marked vertices. The cut certificates preserve their relative
cycle rank. Maximizing the binary weight of retained vertices minimizes
the weight of the returned deletion set. Unit weights give the minimum
subset feedback vertex set.
-/
theorem solve (w : ℕ) (branch : Tape → Tape) (hb : RamPolytime branch) :
    ∃ f : Tape → Tape, RamPolytime f ∧ ∀ x n (G : SimpleGraph (Fin n)) (T : Option (OptimizationStack.Tree n)),
      (ContractionInput.graph (Equiv.refl _) G).IsPrefix x → branch x=MimWidth.encode (Equiv.refl _) T →
      Decomposes G w T →
      (∀ cost : Fin n → ℕ, (Problem.weightedFeedback cost).Answer G (f (input x (.weightedFeedback cost)))) ∧
      (∀ marked : Finset (Fin n), (Problem.subsetFeedback marked).Answer G (f (input x (.subsetFeedback marked)))) := by
  let base : Realizes prepared (DominationProgram.data ∘ Sample.base) := first (identity prepared)
  let I (s : Sample) : Instance w := ⟨s.base.n,s.base.G,FeedbackProfiles.system s.base.G s.extra.marked s.extra.cost w⟩
  have eval : Evaluator prepared I := FeedbackProfiles.evaluator (DominationProgram.inputGraph.recode Sample.base base) fields.1 fields.2 w
  let tree (s : Sample) := s.base.tree
  let computation := OptimizationProgram.program eval tree (base.comp (DominationProgram.readTree.pull Sample.base))
  let Y := {s : Sample // branch s.base.raw=DecompositionTape.labels s.base}
  let src := fun y : Y => framed y.val
  let raw : Realizes src (fun y => y.val.base.raw) := first (identity src)
  let extra : Realizes src (fun y => words y.val) := rest (identity src)
  have padded : Realizes src (fun y => TableMachine.padded 0 y.val.base.raw) :=
    raw.comp ⟨_,TableMachine.padded_poly 0,fun _ => rfl⟩
  have labels : Realizes src (fun y => DecompositionTape.labels y.val.base) :=
    raw.comp ⟨branch,hb,fun y => y.property⟩
  have prepare : Realizes src (prepared ∘ Subtype.val) := packed (padded.append labels) extra
  obtain ⟨run,hr,result⟩ := prepare.comp (computation.pull Subtype.val)
  obtain ⟨flip,hf,flipEq⟩ := complementOutput
  refine ⟨flip ∘ run,ReductionBoundary.compose hr hf,?_⟩
  intro x n G T pref eq valid
  have answer (e : Extra n) : e.problem.Answer G (flip (run (input x e.problem))) := by
    let s : Sample := ⟨⟨n,G,x,pref,T⟩,e⟩
    let y : Y := ⟨s,eq⟩
    have machine := result y
    change run (input x e.problem)=OptimizationProgram.solution (I s) T at machine
    rw [machine]
    rcases OptimizationProgram.answer (I s) T valid with h|⟨R,out,can,best⟩
    · exact (h.2 ⟨∅,fun _ hu => (Finset.notMem_empty _ hu).elim⟩).elim
    · refine Or.inr ⟨Rᶜ,out ▸ flipEq n R,(e.spec G R).mp can,?_⟩
      intro S feas
      apply e.optimal
      exact best Sᶜ ((e.spec G Sᶜ).mpr (by simpa using feas))
  exact ⟨fun c => answer (.weighted c),fun m => answer (.subset m)⟩

end Lax528502Proofs.FeedbackProgram
