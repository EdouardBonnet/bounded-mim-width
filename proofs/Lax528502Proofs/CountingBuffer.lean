import Lax528502Proofs.CountingProgram
import Lax808846Proofs.Lib.Fill

namespace Lax528502Proofs.CountingBuffer

open Lax528502Proofs.CountingProgram Lax808846Proofs.Imp Lax808846Proofs.Reasoning

private def readWord := Com.seq (.read "word") (Lib.Fill.put "words" "index" (.var "word"))

/-- Load the physical length prefix and all the words it counts. Set the
domain to the input length and put zero at the sentinel address. -/
def load : Com :=
  .seq (.read (reg 1)) (.seq (.seq (.assign "index" (.lit 0))
    (.while (.lt (.var "index") (.var (reg 1))) readWord))
    (.seq (.store "words" (.var (reg 1)) (.lit 0)) (.assign (reg 0) (.var (reg 1)))))

private def Reading (capacity : ℕ) (xs : List ℕ) (σ : Env) :=
  σ.vars (reg 1) = xs.length ∧ σ.vars "index" ≤ xs.length ∧ σ.inp = xs.drop (σ.vars "index") ∧
    Lib.Fill.Below "words" "index" capacity (fun j => xs.getD j 0) σ

private theorem next {B capacity : ℕ} (xs : List ℕ) (size : xs.length < capacity)
    (len : xs.length < B) (fits : ∀ v ∈ xs, v < B) :
    Spec B (fun σ => Reading capacity xs σ ∧ σ.vars "index" < xs.length) readWord
      (fun σ τ => Reading capacity xs τ ∧ τ.vars "index" = σ.vars "index" + 1) 8 := by
  rintro σ ⟨⟨header,_,input,fill⟩,hi⟩
  have head : σ.inp = xs[σ.vars "index"] :: xs.drop (σ.vars "index" + 1) :=
    input.trans List.cons_getElem_drop_succ.symm
  have word : σ.inp.headD 0 = xs.getD (σ.vars "index") 0 := by simp [head,List.getD_eq_getElem?_getD,hi]
  have val : σ.inp.headD 0 < B := by rw [head]; exact fits _ (List.getElem_mem hi)
  have room : σ.vars "index" < (σ.arrs "words").length := by rw [fill.length]; omega
  have indexNe : reg 1 ≠ "index" := by decide
  have wordNe : reg 1 ≠ "word" := by decide
  unfold readWord Lib.Fill.put
  run_vcg
  · refine ⟨⟨by simp [indexNe,wordNe,header],by simpa using hi,by simp [head],?_⟩,by simp⟩
    exact (fill.step (by omega) word).of_eq (by simp) (by simp)
  · simpa using val

theorem load_with_capacity {B capacity : ℕ} (xs : List ℕ) (space : xs.length < capacity)
    (len : xs.length < B) (fits : ∀ v ∈ xs, v < B) :
    ∃ τ, Run B load (initEnv (fun _ => capacity) (xs.length::xs)) τ (12*xs.length+12) ∧
      Ready xs xs.length τ ∧ τ.out = [] ∧ (τ.arrs "words").length = capacity := by
  let start := initEnv (fun _ => capacity) (xs.length :: xs)
  let header : Env := {start.setVar (reg 1) xs.length with inp := xs}
  have rhead : Run B (.read (reg 1)) start header 1 := Run.read rfl
  have init : Reading capacity xs (header.setVar "index" 0) := by
    refine ⟨by simp [header,show reg 1 ≠ "index" by decide],by simp,by simp [header],?_⟩
    apply Lib.Fill.below_zero (g := fun _ => 0) _ (by simp)
    simp [header,start,initEnv,arrOf]
  obtain ⟨σ,loop,⟨size,_,_,g,filled⟩,last⟩ :=
    (Spec.forRangeZero "index" (reg 1) (Reading capacity xs) xs.length 8 len
      (fun _ h => h.2.1) (fun _ h => h.1) (next xs space len fits)).run init
  have room : xs.length < (σ.arrs "words").length := by rw [filled.length]; omega
  have store := Run.store (a := "words") (readVar size len) (evalB_lit (by omega : 0 < B)) room
  let ν := σ.setArr "words" xs.length 0
  let τ := ν.setVar (reg 0) xs.length
  have endRun : Run B (.assign (reg 0) (.var (reg 1))) ν τ 2 := Run.assign (readVar size len)
  have run : Run B load start τ (12*xs.length + 12) :=
    (rhead.seq (loop.seq (store.seq endRun))).mono (by simp [Expr.size]; omega)
  refine ⟨τ,run,⟨by simp [τ],by simp [τ,ν,size],?_⟩,run.out_eq (by decide),by simpa [τ,ν] using filled.length⟩
  intro j hj
  rcases lt_or_eq_of_le hj with h | rfl
  · have hh := filled.cell (j := j) (last ▸ h)
    have hj' : j < (arrOf capacity g).length := by simp; omega
    simp [τ,ν,Env.setArr,List.getElem?_set_ne (by omega : xs.length ≠ j),filled.arr,
      List.getElem?_eq_getElem hj',hh]
  · simp [τ,ν,Env.setArr,List.getElem?_set_self room,List.getD_eq_getElem?_getD]

theorem load_run {B : ℕ} (xs : List ℕ) (len : xs.length < B) (fits : ∀ v ∈ xs, v < B) :
    ∃ τ, Run B load (initEnv (fun _ => xs.length+1) (xs.length::xs)) τ (12*xs.length+12) ∧
      Ready xs xs.length τ ∧ τ.out = [] := by
  obtain ⟨τ,hr,rd,out,_⟩ := load_with_capacity xs (Nat.lt_succ_self _) len fits
  exact ⟨τ,hr,rd,out⟩

end Lax528502Proofs.CountingBuffer
