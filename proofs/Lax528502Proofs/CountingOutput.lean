import Lax528502Proofs.CountingBuffer
import Lax109476Proofs.RamAutomaticLayout
import Lax759944.BinaryWordEncoding
import Mathlib.Data.Nat.Size

namespace Lax528502Proofs.CountingOutput

open Lax528502Proofs.CountingTerms Lax528502Proofs.CountingProgram Lax528502Proofs.CountingBuffer
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning Lax109476Proofs
open Lax759944.BinaryWordEncoding Lax759944.RamPolytime Polynomial

def count (e : Term 0) (xs : List ℕ) (N : ℕ) := e.eval xs N Fin.elim0

def atIndex (e : Term 1) (xs : List ℕ) (N i : ℕ) := e.eval xs N fun _ => i

def entries (c : Term 0) (e : Term 1) (xs : List ℕ) (N : ℕ) :=
  (List.range (count c xs N)).map (atIndex e xs N)

private def emit (e : Term 1) := Com.seq (compile e (fun _ => 3) 4) (.seq (.write (.var (reg 4)))
  (.assign (reg 3) (.add (.var (reg 3)) (.lit 1))))

def tabulate (c : Term 0) (e : Term 1) := Com.seq (compile c Fin.elim0 2)
  (.seq (.assign (reg 3) (.lit 0)) (.while (.lt (.var (reg 3)) (.var (reg 2))) (emit e)))

def command (c : Term 0) (e : Term 1) := Com.seq load (tabulate c e)

def valueExponent (c : Term 0) (e : Term 1) := c.exponent + e.exponent

theorem tabulate_run {xs : List ℕ} {N base B : ℕ} (c : Term 0) (e : Term 1)
    (h : Bounded base xs N) (fits : base^(valueExponent c e) ≤ B) (cnt : count c xs N < base)
    {σ : Env} (ready : Ready xs N σ) (empty : σ.out = []) :
    ∃ τ, Run B (tabulate c e) σ τ (c.cost.eval N + (e.cost.eval N+10)*count c xs N + 6) ∧
      τ.out = entries c e xs N := by
  let M := count c xs N
  have pos : 0 < base := by have := h.two; omega
  have fc := (Nat.pow_le_pow_right pos (Nat.le_add_right c.exponent e.exponent)).trans fits
  have fe := (Nat.pow_le_pow_right pos (Nat.le_add_left e.exponent c.exponent)).trans fits
  have baseB := (one_power h.two c.exponent_pos).trans fc
  have cntB := cnt.trans_le baseB
  have onelt : 1 < B := by have := h.two; omega
  obtain ⟨ν,rc,frame,nc⟩ := run c h fc Fin.elim0 Fin.elim0 2 le_rfl (fun j => j.elim0)
    (fun j => j.elim0) σ ready (fun j => j.elim0)
  let I (τ : Env) := Ready xs N τ ∧ τ.vars (reg 2) = M ∧ τ.vars (reg 3) ≤ M ∧
    τ.out = (List.range (τ.vars (reg 3))).map (atIndex e xs N)
  have step : Spec B (fun τ => I τ ∧ τ.vars (reg 3) < M) (emit e)
      (fun τ μ => I μ ∧ μ.vars (reg 3) = τ.vars (reg 3) + 1) (e.cost.eval N + 6) := by
    rintro τ ⟨⟨ready',size,_,written⟩,lt⟩
    let j := τ.vars (reg 3)
    have jSmall : j < base := lt.trans cnt
    obtain ⟨μ,body,preserve,result⟩ := run e h fe (fun _ => j) (fun _ => 3) 4 (by decide)
      (fun _ => jSmall) (fun _ => by decide) τ ready' (fun _ => rfl)
    have word := (e.eval_lt h (fun _ => j) (fun _ => jSmall)).trans_le fe
    let ο : Env := {μ with out := μ.out ++ [atIndex e xs N j]}
    have write : Run B (.write (.var (reg 4))) μ ο 2 := Run.write (readVar result word)
    have idx : ο.vars (reg 3) = j := preserve.lower 3 (by decide)
    have incr := Run.assign (x := reg 3) (evalB_bin (op := .add) (readVar idx (lt.trans cntB))
      (evalB_lit onelt) (show j+1 < B from (Nat.succ_le_of_lt lt).trans_lt cntB))
    have kept := preserve.ready (by decide) ready'
    have writtenReady : Ready xs N ο := ⟨kept.domain,kept.length,kept.data⟩
    refine ⟨_,(body.seq (write.seq incr)).mono (by simp [Expr.size]),?_,by simp [j]⟩
    refine ⟨(frame_set ο (j+1) (s := 2) (by decide)).ready le_rfl writtenReady,
      by simpa [ο] using (preserve.lower 2 (by decide)).trans size,by simpa using (show j+1 ≤ M from lt),?_⟩
    simp [ο,atIndex,List.range_succ,j,preserve.out,written]
  have init : I (ν.setVar (reg 3) 0) := by
    refine ⟨(frame_set ν 0 (s := 2) (by decide)).ready le_rfl (frame.ready le_rfl ready),?_,by simp,?_⟩
    · simpa [M,count] using nc
    · simp [frame.out,empty]
  obtain ⟨τ,loop,good,last⟩ := (Spec.forRangeZero (reg 3) (reg 2) I M _ cntB
    (fun _ q => q.2.2.1) (fun _ q => q.2.1) step).run init
  exact ⟨τ,(rc.seq loop).mono (by simp [M,Nat.add_assoc]),by simpa only [last,entries,M] using good.2.2.2⟩

theorem command_run (c : Term 0) (e : Term 1) (xs : List ℕ) {base B : ℕ} (h : Bounded base xs xs.length)
    (fits : base^(valueExponent c e) ≤ B) (cnt : count c xs xs.length < base) :
    ∃ τ, Run B (command c e) (initEnv (fun _ => xs.length+1) (xs.length::xs)) τ
      (12*xs.length + 12 + (c.cost.eval xs.length + (e.cost.eval xs.length+10)*count c xs xs.length + 6)) ∧
      τ.out = entries c e xs xs.length := by
  have expPos : 0 < valueExponent c e := Nat.add_pos_left c.exponent_pos _
  have baseB := (one_power h.two expPos).trans fits
  obtain ⟨σ,load,ready,empty⟩ := load_run xs (h.length.trans_le baseB) (fun v hv => (h.entries v hv).trans_le baseB)
  obtain ⟨τ,ev,out⟩ := tabulate_run c e h fits cnt ready empty
  exact ⟨τ,load.seq ev,out⟩

theorem bit_cons (a : ℕ) (xs : List ℕ) : bitSize (a::xs) = a.size + 1 + bitSize xs := by
  simp [bitSize,encode,encodeNat,Nat.size_eq_bits_len]; omega

theorem length_le_bits (xs : List ℕ) : xs.length ≤ bitSize xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [bit_cons,List.length_cons]; omega

theorem word_lt_bits {xs : List ℕ} {a : ℕ} (ha : a ∈ xs) : a < 2^(bitSize xs) := by
  apply (Nat.lt_size_self a).trans_le
  apply Nat.pow_le_pow_right (by decide)
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    rw [bit_cons]
    rcases List.mem_cons.mp ha with rfl | hin
    · omega
    · have := ih hin; omega

theorem cost_mono {k : ℕ} (e : Term k) {i j : ℕ} (h : i ≤ j) : e.cost.eval i ≤ e.cost.eval j := by
  induction e with
  | lit | var | length | domain => simp [Term.cost]
  | input _ ih => simpa [Term.cost] using ih
  | bin _ _ _ ha hb => simp [Term.cost]; omega
  | sum _ ih =>
    simp [Term.cost]
    exact Nat.mul_le_mul (by omega) h

/-- Any fixed table of counting terms with polynomially many output words
has one polynomial-time word RAM, including its behavior on malformed inputs. -/
theorem polytime (c : Term 0) (e : Term 1) (P : Polynomial ℕ)
    (hP : ∀ xs, count c xs xs.length ≤ P.eval (bitSize xs)) :
    RamPolytime (fun xs => entries c e xs xs.length) := by
  let E := valueExponent c e
  let W : Polynomial ℕ := (X + P + 2) * C E
  let T : Polynomial ℕ := 12*X + 12 + (c.cost + (e.cost+10)*P + 6)
  let b (xs : List ℕ) := bitSize xs + P.eval (bitSize xs) + 2
  have wt (xs) : W.eval (bitSize xs) = b xs * E := by simp [W,b]
  have pos : 0 < E := Nat.add_pos_left c.exponent_pos _
  have hb (xs) : 0 < b xs := by simp [b]
  have data (xs : List ℕ) : Bounded (2^(b xs)) xs xs.length := by
    have len : xs.length < 2^(b xs) := (length_le_bits xs).trans_lt
      ((show bitSize xs < b xs by simp [b]; omega).trans (Nat.lt_two_pow_self))
    refine ⟨Nat.one_lt_pow (hb xs).ne' (by decide),len,len,fun x hx =>
      (word_lt_bits hx).trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [b]; omega))⟩
  have countFit (xs : List ℕ) : count c xs xs.length < 2^(b xs) :=
    ((hP xs).trans_lt (by simp [b]; omega : P.eval (bitSize xs) < b xs)).trans (Nat.lt_two_pow_self)
  have fits (xs) : (2^(b xs))^E ≤ 2^(W.eval (bitSize xs)) := by rw [wt,pow_mul]
  have tape (xs : List ℕ) : FitsInWords (W.eval (bitSize xs)) (xs.length::xs) := by
    have baseB := (one_power (data xs).two pos).trans (fits xs)
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact (data xs).length.trans_le baseB
    · exact ((data xs).entries a ha).trans_le baseB
  apply RamTransfer.ramPolytime_of_solves (RamAutomaticLayout.layout _) (command c e) _ W T
  · intro xs; rw [wt]; exact Nat.mul_pos (hb xs) pos
  · intro xs a ha
    rcases List.mem_append.mp ha with h | h
    · exact tape xs a h
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      apply (e.eval_lt (data xs) (fun _ => i) (fun _ => (List.mem_range.mp hi).trans (countFit xs))).trans_le
      exact (Nat.pow_le_pow_right (by positivity) (Nat.le_add_left e.exponent c.exponent)).trans (fits xs)
  · refine ⟨RamAutomaticLayout.layout_ok _,?_,?_⟩
    · rintro tape' ⟨xs,rfl⟩; exact tape xs
    · rintro tape' ⟨xs,rfl⟩
      obtain ⟨τ,run,out⟩ := command_run c e xs (data xs) (fits xs) (countFit xs)
      refine ⟨_,τ,run.mono ?_,out⟩
      have len := length_le_bits xs
      have hc := cost_mono c len
      have he := cost_mono e len
      have hz := Nat.mul_le_mul (Nat.add_le_add_right he 10) (hP xs)
      simp [T]; omega

end Lax528502Proofs.CountingOutput
