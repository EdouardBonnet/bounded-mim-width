import Lax528502Proofs.GeometricBounds
import Lax528502Proofs.PowerBuffer

namespace Lax528502Proofs.BagMachine

open Lax528502 Lax228581.TwinWidth Lax808846.Ram
open Lax528502Proofs.CountingTerms Lax528502Proofs.CountingProgram Lax528502Proofs.CountingOutput
open Lax528502Proofs.CountingBuffer Lax528502Proofs.BagTape Lax528502Proofs.GeometricBounds
open Lax808846Proofs.Imp Lax808846Proofs.Compile Lax808846Proofs.Simulation Lax808846Proofs.Transfer
open Lax808846Proofs.Reasoning Lax109476Proofs Polynomial

def command (c : Term 0) (e : Term 1) := Com.seq load (.seq PowerBuffer.prepare (tabulate c e))

noncomputable def timePoly (c : Term 0) (e : Term 1) : Polynomial ℕ :=
  12*(X+1)+12+(20*X+60)+(c.cost+(e.cost+10)*basePoly+6)

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (o : Fin n ≃ V) {G : SimpleGraph V}
variable (S : PartitionSequence G 2) (t : ℕ)

private theorem structured (c : Term 0) (e : Term 1)
    (cnt : count c (data o S t) (domain n t) < base (domain n t)) :
    let raw := t::ContractionInput.encode o G S
    let N := domain n t
    let B := (base N)^valueExponent c e
    (∀ a ∈ ContractionInput.tape raw, a < B) ∧
      ∃ τ, Run B (command c e) (initEnv (fun _ => raw.length+rounds t+1) (ContractionInput.tape raw)) τ
        ((timePoly c e).eval N) ∧ τ.out = entries c e (data o S t) N := by
  let raw := t::ContractionInput.encode o G S
  let rest := (ContractionInput.encode o G S).tail
  let N := domain n t
  let B := (base N)^valueExponent c e
  let cap := raw.length+rounds t+1
  have D := data_bound o S t
  have width : base N ≤ B := one_power D.two (Nat.add_pos_left c.exponent_pos e.exponent)
  have nd : n ≤ N := (MatrixRead.dimensions o G S).1.trans (input_fits o S t)
  have length : raw.length ≤ N+1 := Nat.succ_le_succ (input_fits o S t)
  have roundsN : rounds t < N := rounds_fit n t
  have enough := room N
  have capacity : cap < B := by dsimp [cap]; omega
  have rawB : raw.length < B := by omega
  have val (v : ℕ) (hv : v ∈ raw) : v < B := (input_values o S t v hv).trans_lt (D.domain.trans_le width)
  refine ⟨fun a ha => ?_,?_⟩
  · exact (List.mem_cons.mp ha).elim (fun h => h ▸ rawB) (val a)
  obtain ⟨σ,read,ready,empty,space⟩ := load_with_capacity (capacity := cap) raw
    (by dsimp [cap]; omega) rawB val
  have tB := val t (List.mem_cons_self ..)
  obtain ⟨ν,prep,window,out⟩ := PowerBuffer.prepare_run rest n t B σ ready space capacity
    (D.domain.trans_le width) tB (nd.trans_lt (D.domain.trans_le width))
  obtain ⟨τ,write,done⟩ := tabulate_run c e D (le_refl B) cnt window (out.trans empty)
  refine ⟨τ,(read.seq (prep.seq write)).mono ?_,done⟩
  have dataTime := Nat.mul_le_mul_left (e.cost.eval N+10) cnt.le
  simp only [timePoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,
    Polynomial.eval_one,eval_base]
  change 12*raw.length+12+(20*rounds t+60+(c.cost.eval N+(e.cost.eval N+10)*count c (data o S t) N+6)) ≤ _
  dsimp only [N] at length roundsN dataTime ⊢
  omega

/-- Allocate the tuple powers and execute a fixed pair of counting terms
on the word RAM. One exponent covers both running time and address space. -/
theorem compile (c : Term 0) (e : Term 1) :
    ∃ (p : Program) (C : ℕ), 0 < C ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (o : Fin n ≃ V) {G : SimpleGraph V}
        (S : PartitionSequence G 2) (t : ℕ), 2 ≤ t →
        count c (data o S t) (domain n t) < base (domain n t) →
        ∀ w, (n+2)^(C*t) < 2^w → ∃ steps ≤ (n+2)^(C*t),
          RunsTo w p (ContractionInput.tape (t::ContractionInput.encode o G S))
            (entries c e (data o S t) (domain n t)) steps := by
  let L := RamAutomaticLayout.layout (command c e)
  let bp := basePoly^valueExponent c e
  let C₀ := L.temps+2+L.scalars.length
  let P : Polynomial ℕ := bp+(Polynomial.C C₀+Polynomial.C L.arrays.length*bp)+
    (Polynomial.C L.const*timePoly c e+1)
  obtain ⟨C,hC,bound⟩ := xp_bound P
  refine ⟨compileProgram L (command c e),C,hC,?_⟩
  intro V _ _ n o G S t ht cnt w hw
  let N := domain n t
  let B := (base N)^valueExponent c e
  have maxBound : B+(L.span B)+(L.const*(timePoly c e).eval N+1) ≤ (n+2)^(C*t) := by
    simpa only [P,bp,B,C₀,Layout.span,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_one,Polynomial.eval_pow,eval_base] using bound n t ht
  have bpos : 1 < B := lt_of_lt_of_le (by have := room N; omega : 1 < base N)
    (one_power (data_bound o S t).two (Nat.add_pos_left c.exponent_pos e.exponent))
  have fit : L.FitsWords B w := fitsWords_of_max_le bpos (max_le (by omega) (by omega))
  obtain ⟨input,τ,⟨k,cost,trace⟩,out⟩ := structured o S t c e cnt
  obtain ⟨steps,time,run⟩ := compileProgram_runsTo fit (RamAutomaticLayout.layout_ok _) input trace
  have time' := time.trans (Nat.add_le_add_right (Nat.mul_le_mul_left L.const cost) 1)
  dsimp only [N] at maxBound
  exact ⟨steps,time'.trans (by omega),out ▸ run⟩

end Lax528502Proofs.BagMachine
