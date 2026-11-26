import Lax528502Proofs.CountingTerms

namespace Lax528502Proofs.CountingProgram

open Lax528502Proofs.CountingTerms
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning Polynomial

def reg (i : ℕ) := String.ofList (List.replicate i 'r')

@[simp] theorem reg_eq {i j : ℕ} : reg i = reg j ↔ i = j := by
  constructor
  · intro e
    simpa [reg] using congrArg (fun s : String => s.toList.length) e
  · rintro rfl
    rfl

/-- Registers 0 and 1 hold the domain and tape length. The input buffer
contains a zero sentinel at the first out-of-range index. -/
structure Ready (xs : List ℕ) (N : ℕ) (σ : Env) : Prop where
  domain : σ.vars (reg 0) = N
  length : σ.vars (reg 1) = xs.length
  data : ∀ j ≤ xs.length, (σ.arrs "words")[j]? = some (xs.getD j 0)

structure Frame (s : ℕ) (σ τ : Env) : Prop where
  lower : ∀ j < s, τ.vars (reg j) = σ.vars (reg j)
  data : τ.arrs "words" = σ.arrs "words"
  out : τ.out = σ.out

theorem Frame.refl (s : ℕ) (σ : Env) : Frame s σ σ := ⟨fun _ _ => rfl,rfl,rfl⟩

theorem Frame.trans {s : ℕ} {σ τ ν : Env} (h : Frame s σ τ) (j : Frame s τ ν) : Frame s σ ν :=
  ⟨fun i hi => (j.lower i hi).trans (h.lower i hi),j.data.trans h.data,j.out.trans h.out⟩

theorem Frame.mono {s t : ℕ} {σ τ : Env} (h : Frame t σ τ) (st : s ≤ t) : Frame s σ τ :=
  ⟨fun i hi => h.lower i (hi.trans_le st),h.data,h.out⟩

theorem frame_set {s j : ℕ} (σ : Env) (v : ℕ) (sj : s ≤ j) : Frame s σ (σ.setVar (reg j) v) :=
  ⟨fun i hi => by simp [show i ≠ j by omega],rfl,rfl⟩

theorem Frame.ready {s N : ℕ} {xs : List ℕ} {σ τ : Env} (h : Frame s σ τ) (s2 : 2 ≤ s)
    (ready : Ready xs N σ) : Ready xs N τ :=
  ⟨(h.lower 0 (by omega)).trans ready.domain,(h.lower 1 (by omega)).trans ready.length,
    fun j hj => h.data ▸ ready.data j hj⟩

def compile : {k : ℕ} → Term k → (Fin k → ℕ) → ℕ → Com
  | _, .lit n, _, s => .assign (reg s) (.lit n)
  | _, .var j, names, s => .assign (reg s) (.var (reg (names j)))
  | _, .length, _, s => .assign (reg s) (.var (reg 1))
  | _, .domain, _, s => .assign (reg s) (.var (reg 0))
  | _, .input a, names, s =>
    let len := Expr.var (reg 1)
    .seq (compile a names s) (.assign (reg s) (.get "words" (.sub len (.sub len (.var (reg s))))))
  | _, .bin op a b, names, s =>
    .seq (compile a names s) (.seq (compile b names (s+1))
      (.assign (reg s) (.bin op.machine (.var (reg s)) (.var (reg (s+1))))))
  | _, .sum a, names, s =>
    let counter := reg (s+1)
    let body := compile a (Fin.cases (s+1) names) (s+2)
    .seq (.assign (reg s) (.lit 0)) (.seq (.assign counter (.lit 0))
      (.while (.lt (.var counter) (.var (reg 0))) (.seq body
        (.seq (.assign (reg s) (.add (.var (reg s)) (.var (reg (s+2)))))
          (.assign counter (.add (.var counter) (.lit 1)))))))

theorem readVar {σ : Env} {x : String} {v B : ℕ} (eq : σ.vars x = v) (bound : v < B) :
    (Expr.var x).evalB B σ = some v := evalB_var_iff.mpr ⟨eq.symm,eq ▸ bound⟩

private theorem assignResult (e : Expr) (s v B K : ℕ) (σ : Env) (eval : e.evalB B σ = some v)
    (cost : 1+e.size ≤ K) : ∃ τ, Run B (.assign (reg s) e) σ τ K ∧ Frame s σ τ ∧ τ.vars (reg s) = v :=
  ⟨_,(Run.assign eval).mono cost,frame_set σ v le_rfl,by simp⟩

private theorem get_clamp (xs : List ℕ) (i : ℕ) :
    xs.getD (xs.length - (xs.length-i)) 0 = xs.getD i 0 := by
  by_cases h : i ≤ xs.length
  · rw [show xs.length - (xs.length-i) = i by omega]
  · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (show xs.length ≤ i by omega),
      Nat.sub_eq_zero_of_le (show xs.length ≤ i by omega)]

theorem run {k : ℕ} (e : Term k) {base N B : ℕ} {xs : List ℕ} (h : Bounded base xs N)
    (fits : base^e.exponent ≤ B) (values names : Fin k → ℕ) (s : ℕ) (s2 : 2 ≤ s)
    (small : ∀ j, values j < base) (low : ∀ j, names j < s)
    (σ : Env) (ready : Ready xs N σ) (env : ∀ j, σ.vars (reg (names j)) = values j) :
    ∃ τ, Run B (compile e names s) σ τ (e.cost.eval N) ∧ Frame s σ τ ∧ τ.vars (reg s) = e.eval xs N values := by
  have hbase := (one_power h.two e.exponent_pos).trans fits
  have hval := (e.eval_lt h values small).trans_le fits
  induction e generalizing s σ with
  | lit n => exact assignResult _ _ _ _ _ _ (evalB_lit hval) (by simp [Term.cost])
  | var j =>
    exact assignResult _ _ _ _ _ _ (readVar (env j) hval) (by simp [Term.cost])
  | length =>
    exact assignResult _ _ _ _ _ _ (readVar ready.length hval) (by simp [Term.cost])
  | domain =>
    exact assignResult _ _ _ _ _ _ (readVar ready.domain hval) (by simp [Term.cost])
  | input a ih =>
    have fitA : base^a.exponent ≤ B := (Nat.pow_le_pow_right (by have := h.two; omega)
      (Nat.le_succ a.exponent)).trans fits
    obtain ⟨τ,hr,frame,res⟩ := ih fitA values names s s2 small low σ ready env
      ((a.eval_lt h values small).trans_le fitA)
    have rt := frame.ready s2 ready
    let j := a.eval xs N values
    have hj : ((Expr.var (reg s)).evalB B τ) = some j :=
      readVar res ((a.eval_lt h values small).trans_le fitA)
    have hl : ((Expr.var (reg 1)).evalB B τ) = some xs.length :=
      readVar rt.length (h.length.trans_le hbase)
    have sub := evalB_bin (op := .sub) hl hj ((Nat.sub_le ..).trans_lt (h.length.trans_le hbase))
    have addr := evalB_bin (op := .sub) hl sub ((Nat.sub_le ..).trans_lt (h.length.trans_le hbase))
    have get := rt.data (xs.length - (xs.length-j)) (Nat.sub_le ..)
    rw [get_clamp] at get
    have read := evalB_get addr get ((h.read j).trans_le hbase)
    refine ⟨_,(hr.seq (Run.assign read)).mono ?_,frame.trans (frame_set τ _ le_rfl),by simp; rfl⟩
    simp [Term.cost,Expr.size]
  | bin op a b iha ihb =>
    have exps : a.exponent ≤ (Term.bin op a b).exponent ∧ b.exponent ≤ (Term.bin op a b).exponent := by
      simp [Term.exponent]; omega
    have pos : 0 < base := by have := h.two; omega
    have fa := (Nat.pow_le_pow_right pos exps.1).trans fits
    have fb := (Nat.pow_le_pow_right pos exps.2).trans fits
    have va := (a.eval_lt h values small).trans_le fa
    have vb := (b.eval_lt h values small).trans_le fb
    obtain ⟨τ,hr,frame,left⟩ := iha fa values names s s2 small low σ ready env va
    obtain ⟨ν,hr',frame',right⟩ := ihb fb values names (s+1) (by omega) small (fun j => (low j).trans_le (by omega))
      τ (frame.ready s2 ready) (fun j => (frame.lower _ (low j)).trans (env j)) vb
    have he := evalB_bin (op := op.machine)
      (readVar ((frame'.lower s (by omega)).trans left) va)
      (readVar right vb) hval
    refine ⟨_,(hr.seq (hr'.seq (Run.assign he))).mono ?_,(frame.trans (frame'.mono (by omega))).trans
      (frame_set ν _ le_rfl),by simp; rfl⟩
    simp [Term.cost,Expr.size]; omega
  | sum a ih =>
    let counter := reg (s+1)
    let vv (j : ℕ) : Fin _ → ℕ := Fin.cases j values
    let nn : Fin _ → ℕ := Fin.cases (s+1) names
    let f := fun j => a.eval xs N (vv j)
    let body := compile a (Fin.cases (s+1) names) (s+2)
    let finish := Com.seq (.assign (reg s) (.add (.var (reg s)) (.var (reg (s+2)))))
      (.assign counter (.add (.var counter) (.lit 1)))
    let I (τ : Env) := Frame s σ τ ∧ τ.vars counter ≤ N ∧ τ.vars (reg s) = partialSum f (τ.vars counter)
    have fa : base^a.exponent ≤ B := (Nat.pow_le_pow_right (by have := h.two; omega) (Nat.le_succ a.exponent)).trans fits
    have Nfit := h.domain.trans_le hbase
    have one : 1 < B := by have := h.two; omega
    have localRun : Spec B (fun τ => I τ ∧ τ.vars counter < N) (.seq body finish)
        (fun τ ν => I ν ∧ ν.vars counter = τ.vars counter+1) (a.cost.eval N + 8) := by
      rintro τ ⟨⟨frame,_,total⟩,lt⟩
      let j := τ.vars counter
      have small' : ∀ q, vv j q < base := Fin.cases (lt.trans h.domain) small
      have low' : ∀ q, nn q < s+2 := by
        intro q
        refine Fin.cases ?_ (fun z => ?_) q
        · exact Nat.lt_succ_self (s+1)
        · exact (low z).trans (by omega : s < s+2)
      have env' : ∀ q, τ.vars (reg (nn q)) = vv j q :=
        Fin.cases rfl (fun q => (frame.lower _ (low q)).trans (env q))
      have val := (a.eval_lt h _ small').trans_le fa
      obtain ⟨ν,hr,fr,res⟩ := ih fa _ _ (s+2) (by omega) small' low' τ (frame.ready s2 ready) env' val
      have idx : ν.vars counter = j := fr.lower (s+1) (by omega)
      have acc : ν.vars (reg s) = partialSum f j := (fr.lower s (by omega)).trans total
      have bound : partialSum f (j+1) < B := ((prefix_mono f) lt).trans_lt hval
      have accLt := ((prefix_mono f) (Nat.le_succ j)).trans_lt bound
      have add := evalB_bin (op := .add) (readVar acc accLt)
        (readVar res val) (by simpa only [prefix_succ,f,Bop.apply_add] using bound)
      let μ := ν.setVar (reg s) (partialSum f j + f j)
      have mid : μ.vars counter = j := by simpa [μ,counter] using idx
      have inc := evalB_bin (op := .add) (readVar mid (lt.trans Nfit))
        (evalB_lit one) (show j+1 < B from (Nat.succ_le_of_lt lt).trans_lt Nfit)
      refine ⟨_,(hr.seq ((Run.assign add).seq (Run.assign inc))).mono ?_,?_,?_⟩
      · simp [Expr.size]
      · refine ⟨((frame.trans (fr.mono (by omega))).trans (frame_set ν _ le_rfl)).trans
          (frame_set μ _ (by omega)),?_,?_⟩
        · simpa [counter] using (show j+1 ≤ N from lt)
        · simp [counter,f,j]
      · simp [counter,j]
    let τ := σ.setVar (reg s) 0
    have init : I (τ.setVar counter 0) := by
      refine ⟨(frame_set σ 0 le_rfl).trans (frame_set τ 0 (by omega)),by simp [counter],?_⟩
      simp [τ,counter]
    obtain ⟨ν,hr,⟨frame,_,sum⟩,last⟩ := (Spec.forRangeZero counter (reg 0) I N _ Nfit (fun _ q => q.2.1)
      (fun _ q => (q.1.ready s2 ready).domain) localRun).run init
    refine ⟨ν,((Run.assign (x := reg s) (evalB_lit (σ := σ) (show 0 < B by omega))).seq hr).mono ?_,frame,?_⟩
    · simp [Term.cost,Expr.size,Nat.add_assoc]; omega
    · change ν.vars (reg s) = partialSum f N
      rwa [last] at sum

end Lax528502Proofs.CountingProgram
