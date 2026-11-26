import Lax528502Proofs.WordGraph
import Lax271696Proofs.CCSweep
import Lax759944.RamToTuringGenericTime
import Lax808846Proofs.Transfer

set_option backward.isDefEq.respectTransparency false

namespace Lax528502Proofs.ArchiveComponents

open Lax271696.GraphEncoding Lax271696.ConnectedComponents Lax271696Proofs.CC
open Lax759944.BinaryWordEncoding Lax759944.RamPolytime Lax759944.RamToTuringGenericTime
open Lax808846.Ram Lax808846Proofs.Imp Lax808846Proofs.Compile Lax808846Proofs.Reasoning
open Lax808846Proofs.Simulation Lax808846Proofs.Transfer CountingOutput Lax218471.PolynomialTime

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- A compressed sparse row presentation accepted by the archive's
linear-time connected-components program. -/
structure CSR where
  n : ℕ
  graph : SimpleGraph (Fin n)
  words : List ℕ
  valid : EncodesGraph words n graph

/-- Discard the length header used by the RAM/Turing equivalence and
restore the register before entering the archived breadth-first search. -/
private def counted := Com.seq (.read "n") (.seq (.assign "n" (.lit 0)) ccCom)

private theorem compiled : Com.Ok layout counted := by
  simp [counted,Com.Ok,layout,Expr.Ok]; exact ccCom_ok

private theorem run (v : CSR) (w : ℕ) (space : 1000*(bitSize v.words+2)≤w) :
    ∃ t≤1000*(bitSize v.words+2), RunsTo w (compileProgram layout counted) (v.words.length::v.words) (ccLabels v.graph) t := by
  let xs := v.words
  let B := xs.length+2
  let ext := ccExt v.n (edgeCount xs)
  let st := initEnv ext (xs.length::xs)
  let cut : Env := {st.setVar "n" xs.length with inp := xs}
  have head : Run B (.read "n") st cut 1 := Run.read rfl
  have eq : cut.setVar "n" 0=initEnv ext xs := by
    simp [cut,st,initEnv,Env.setVar]; funext y; by_cases h : y="n" <;> simp [h]
  have reset := Run.assign (x := "n") (σ := cut) (evalB_lit (show 0<B by simp [B]))
  rw [eq] at reset
  obtain ⟨τ,K,body,cost,out⟩ := ccCom_run v.valid rfl (show v.words.length≤B by simp [B,xs])
  obtain ⟨k,hk,steps⟩ := head.seq (reset.seq body)
  have small := length_le_bits v.words
  have fits : layout.FitsWords B w := by
    apply fitsWords_of_max_le (by simp [B])
    apply (show max B (layout.span B)≤1000*(bitSize v.words+2) from ?_).trans (space.trans (Nat.lt_two_pow_self.le))
    simp [layout,Layout.span,B,xs]; omega
  have input (a : ℕ) (mem : a∈xs.length::xs) : a<B := by
    rcases List.mem_cons.mp mem with rfl|hit
    · simp [B]
    · exact (mem_lt_length v.valid hit).trans_le (Nat.le_add_right _ 2)
  obtain ⟨t,ct,rt⟩ := compileProgram_runsTo fits compiled input steps
  refine ⟨t,?_,out ▸ rt⟩
  have c : layout.const=10 := rfl
  rw [c] at ct
  simp [Expr.size] at hk
  omega

private theorem wordsFit (v : CSR) : FitsInWords (1000*(bitSize v.words+2))
    ((v.words.length::v.words)++ccLabels v.graph) := by
  have len := length_le_bits v.words
  have nBound : v.n≤v.words.length := by have h := v.valid.length_eq; omega
  intro a mem; apply (show a≤1000*(bitSize v.words+2) from ?_).trans_lt Nat.lt_two_pow_self
  rcases List.mem_append.mp mem with inp|lab
  · rcases List.mem_cons.mp inp with rfl|h
    · omega
    · have := mem_lt_length v.valid h; omega
  · obtain ⟨j,hj⟩ := List.mem_ofFn.mp lab
    change label v.graph j=a at hj
    have := label_le (G := v.graph) j
    have := j.isLt; omega

/-- The archived RAM implementation acts as a polynomial-time
subroutine on the type of valid compressed sparse row inputs. -/
theorem polytime : Polytime (fun v : CSR => encode v.words) encode (fun v => ccLabels v.graph) := by
  let W : Polynomial ℕ := 1000*(Polynomial.X+2)
  obtain ⟨tm,P,Q,hp,hq⟩ := ramInTime_to_turingInPolynomialOverhead (compileProgram layout counted) W
  refine ⟨{ toTM2ComputableAux := tm, time := Q.comp (Polynomial.X+W), outputsFun := ?_ }⟩
  intro v
  apply Classical.choice
  let m := bitSize v.words
  have cap : W.eval m=1000*(m+2) := by simp [W]
  obtain ⟨t,lim,rt⟩ := run v (P.eval m) (cap ▸ hp m)
  have fit : FitsInWords (W.eval m) ((v.words.length::v.words)++ccLabels v.graph) := cap ▸ wordsFit v
  obtain ⟨h⟩ := hq v.words (ccLabels v.graph) t fit rt
  refine ⟨⟨h.toTM2Outputs,?_⟩⟩
  apply h.steps_le_m.trans
  rw [Polynomial.eval_comp]
  apply Lax434930Proofs.PolynomialComposition.eval_mono
  change m+t≤(Polynomial.X+W).eval m; simp [cap,m] at *; omega

theorem label_eq {n : ℕ} (G : SimpleGraph (Fin n)) (v u : Fin n) : label G v=label G u ↔ G.Reachable v u := by
  constructor
  · intro eq; obtain ⟨a,hv,ea⟩ := label_mem (G := G) v; obtain ⟨b,hu,eb⟩ := label_mem (G := G) u
    have same : a=b := Fin.ext (ea.trans (eq.trans eb.symm))
    exact hv.symm.trans (same ▸ hu)
  · exact label_eq_of_reachable

end Lax528502Proofs.ArchiveComponents
