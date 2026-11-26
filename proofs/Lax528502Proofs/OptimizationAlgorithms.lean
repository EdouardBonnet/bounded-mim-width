import Lax528502.BoundedMimAlgorithms
import Lax528502Proofs.WordLogic
import Lax528502Proofs.OptimizationStack

namespace Lax528502Proofs.OptimizationAlgorithms

open Lax528502 Lax528502.GraphProblems Lax528502.MimWidth Lax759944.RamPolytime
open WordPrograms WordEnumeration

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure Request where
  n : ℕ
  raw : Tape
  problem : Problem n

def frame (r : Request) := input r.raw r.problem

def dispatch (dom connected path feedback : Tape → Tape) (x : Request) :=
  match x.problem with
  | .dominating | .totalDominating | .independentDominating => dom (frame x)
  | .connectedDominating => connected x.raw
  | .longestInducedPath => path x.raw
  | .weightedFeedback _ | .subsetFeedback _ => feedback (frame x)

/--
---
conclusion: Lax528502.BoundedMimAlgorithms.optimization
---
The program reads the problem tag and invokes the corresponding
polynomial-time word RAM with the graph, its computed decomposition,
and any weights or marked vertices supplied on the tape.
-/
theorem optimization (w : ℕ) (branch : Tape → Tape) (hb : RamPolytime branch) :
    ∃ f : Tape → Tape, RamPolytime f ∧ ∀ x n (G : SimpleGraph (Fin n)) (T : Option (OptimizationStack.Tree n)),
      (ContractionInput.graph (Equiv.refl _) G).IsPrefix x → branch x=MimWidth.encode (Equiv.refl _) T →
      Decomposes G w T → ∀ P : Problem n, P.Answer G (f (input x P)) := by
  obtain ⟨dom,hd,d⟩ := BoundedMimAlgorithms.domination w branch hb
  obtain ⟨con,hc,c⟩ := BoundedMimAlgorithms.connectedDominating w branch hb
  obtain ⟨path,hp,p⟩ := BoundedMimAlgorithms.longestInducedPath w branch hb
  obtain ⟨feedback,hf,b⟩ := BoundedMimAlgorithms.feedback w branch hb
  let raw : Realizes frame Request.raw := first (identity frame)
  let problem : Realizes frame (fun r => r.problem.words) := rest (identity frame)
  let tag := head problem
  have dRun : Realizes frame (fun r => dom (frame r)) := ⟨dom,hd,fun _ => rfl⟩
  have bRun : Realizes frame (fun r => feedback (frame r)) := ⟨feedback,hf,fun _ => rfl⟩
  have cRun : Realizes frame (fun r => con r.raw) := raw.comp ⟨con,hc,fun _ => rfl⟩
  have pRun : Realizes frame (fun r => path r.raw) := raw.comp ⟨path,hp,fun _ => rfl⟩
  let tail := WordPrograms.branch (WordLogic.eq tag (literal frame 6)) pRun bRun
  let larger := WordPrograms.branch (WordLogic.eq tag (literal frame 3)) cRun tail
  have run : Realizes frame (dispatch dom con path feedback) := by
    apply (WordPrograms.branch (WordPrograms.compare tag (literal frame 3)) dRun larger).congr
    rintro ⟨n,x,P⟩; cases P <;> simp [dispatch,Problem.words]
  obtain ⟨f,poly,eq⟩ := run
  refine ⟨f,poly,?_⟩
  intro x n G T pref tree dec P
  rw [show f (input x P)=dispatch dom con path feedback ⟨n,x,P⟩ from eq ⟨n,x,P⟩]
  cases P with
  | dominating => exact d x n G T pref tree dec _ (Or.inl rfl)
  | totalDominating => exact d x n G T pref tree dec _ (Or.inr (Or.inl rfl))
  | independentDominating => exact d x n G T pref tree dec _ (Or.inr (Or.inr rfl))
  | connectedDominating => exact c x n G T pref tree dec
  | longestInducedPath => exact p x n G T pref tree dec
  | weightedFeedback cost => exact (b x n G T pref tree dec).1 cost
  | subsetFeedback marked => exact (b x n G T pref tree dec).2 marked

end Lax528502Proofs.OptimizationAlgorithms
