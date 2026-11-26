import Lax528502Proofs.BagQueries
import Lax528502Proofs.TapeWindow
import Lax528502Proofs.TupleWitness

namespace Lax528502Proofs.BagTape

open Lax528502 Lax228581.TwinWidth
open Lax528502Proofs.CountingTerms Lax528502Proofs.CountingLogic Lax528502Proofs.GraphQueries
open Lax528502Proofs.MatrixRead Lax528502Proofs.PartitionStages
open Lax528502Proofs.VertexScans Lax528502Proofs.BagQueries Lax528502Proofs.StageMarks

def tupleLength (t : ℕ) := 4*(t-1)+1
def rounds (t : ℕ) := tupleLength t+6
def domain (n t : ℕ) := (n+2)^rounds t
def powers (n t : ℕ) := (List.range (rounds t)).map (fun j => (n+2)^j)
def prepared (xs : List ℕ) (n t : ℕ) := (t::xs) ++ powers n t

variable {k l : ℕ}

def orderSize : Term k := .input 1
def parameter : Term k := .input 0
def tupleSize : Term k := 4*(parameter-1)+1
def tapeLength : Term k := 2+orderSize*orderSize+(.input (2+orderSize*orderSize)+1)*(orderSize*orderSize)
def onInput (a : Term l) (vars : Fin l → Term k) := TapeWindow.translate a 1 tapeLength tapeLength vars
def digitAt (z j : Term k) := remainder (z / .input (1+tapeLength+j)) (orderSize+2)
def adjacent (a b : Term k) : Term k := .input (2+(a*orderSize+b))
def bothVars (a b : Term k) : Fin 2 → Term k := Fin.cases a (fun _ => b)
def support (p v : Term k) := onInput (inSupport (.var 0) (.var 1)) (bothVars p v)
def child (p q : Term k) := onInput (isChild (.var 0) (.var 1)) (bothVars p q)
def real (p : Term k) := onInput (l := 1) (realNode here) (fun _ => p)
def rankAt (p : Term k) := onInput (l := 1) (nodeRank here) (fun _ => p)
def token (p : Term k) := onInput (l := 1) (HierarchyProgram.symbol here) (fun _ => p)

theorem tuple_fits (n t : ℕ) : (n+2)^tupleLength t ≤ domain n t :=
  Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)

theorem rounds_fit (n t : ℕ) : rounds t < domain n t :=
  Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by omega) _)

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (o : Fin n ≃ V) {G : SimpleGraph V}
variable (S : PartitionSequence G 2) (t : ℕ)

noncomputable abbrev data := prepared (words o G S) n t
noncomputable abbrev ev (a : Term k) (ρ : Fin k → ℕ) := a.eval (data o S t) (domain n t) ρ

theorem input_fits : (words o G S).length ≤ domain n t := by
  have cnt := stage_count S (i := S.stepCount) le_rfl
  rw [← Fintype.card_congr o,Fintype.card_fin] at cnt
  have e : (S.stepCount+1)*(n*n) ≤ (n+1)*(n*n) := Nat.mul_le_mul_right _ (by omega)
  calc
    _ = 2+n*n+(S.stepCount+1)*(n*n) := input_length ..
    _ ≤ (n+2)^4 := by nlinarith
    _ ≤ domain n t := Nat.pow_le_pow_right (by omega) (by simp [rounds,tupleLength])

theorem read_word (j : ℕ) (hj : j < (words o G S).length) :
    (data o S t).getD (1+j) 0 = (words o G S).getD j 0 := by
  change ((t::words o G S)++powers n t).getD (1+j) 0 = _
  rw [get_left _ _ _ _ (by simp; omega),Nat.add_comm 1]
  rfl

@[simp] theorem order_value (ρ : Fin k → ℕ) : ev o S t orderSize ρ = n := rfl
@[simp] theorem parameter_value (ρ : Fin k → ℕ) : ev o S t parameter ρ = t := rfl
@[simp] theorem tuple_value (ρ : Fin k → ℕ) : ev o S t tupleSize ρ = tupleLength t := rfl

theorem length_value (ρ : Fin k → ℕ) : ev o S t tapeLength ρ = (words o G S).length := by
  have count : (data o S t).getD (2+n*n) 0 = S.stepCount := by
    rw [show 2+n*n = 1+(1+n*n) by omega,read_word o S t _ (by rw [words,input_length]; omega),words,read_count]
  change 2+n*n+((data o S t).getD (2+n*n) 0+1)*(n*n) = _
  rw [count,words,input_length]

theorem input_value (a : Term l) (vars : Fin l → Term k) (ρ : Fin k → ℕ) (η : Fin l → ℕ)
    (env : ∀ j, ev o S t (vars j) ρ = η j) :
    ev o S t (onInput a vars) ρ = GraphQueries.read o G S a η :=
  TapeWindow.value a _ _ _ _ 1 (input_fits o S t) (read_word o S t) _ _ _ _ ρ η rfl
    (length_value o S t ρ) (length_value o S t ρ) env

theorem digit_value (z j : Term k) (ρ : Fin k → ℕ) (hj : ev o S t j ρ < rounds t) :
    ev o S t (digitAt z j) ρ = TupleWitness.digit (n+2) (ev o S t z ρ) (ev o S t j ρ) := by
  let m := ev o S t j ρ
  have h : (data o S t).getD (1+(words o G S).length+m) 0 = (n+2)^m := by
    rw [show 1+(words o G S).length+m = (t::words o G S).length+m by simp; omega,
      data,prepared,get_right]
    simp [powers,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show m < (List.range (rounds t)).length by simpa using hj)]
  change (remainder _ _).eval _ _ ρ = _
  rw [eval_remainder,eval_div,eval_add]
  change _ / (data o S t).getD (1 + ev o S t tapeLength ρ + m) 0 % (n+2) = _
  rw [length_value,h]
  rfl

theorem adj_spec (x y : Term k) (ρ : Fin k → ℕ) (a b : Fin n) (hx : ev o S t x ρ = a) (hy : ev o S t y ρ = b) :
    Holds (adjacent x y) (data o S t) (domain n t) ρ ↔ G.Adj (o a) (o b) := by
  classical
  have bound := Nat.mul_le_mul_right n a.isLt
  rw [Nat.succ_mul] at bound
  change 0 < (data o S t).getD (2+(ev o S t x ρ*n+ev o S t y ρ)) 0 ↔ _
  rw [hx,hy,show 2+(a.val*n+b.val) = 1+(1+(a.val*n+b.val)) by omega,read_word o S t _
    (by rw [words,input_length]; omega),words,read_adj]
  split_ifs <;> simp_all

theorem support_spec' (p x : Term k) (ρ : Fin k → ℕ) (v : V) (hv : ev o S t x ρ = o.symm v) :
    Holds (support p x) (data o S t) (domain n t) ρ ↔ Below o S (ev o S t p ρ) v := by
  let vals : Fin 2 → ℕ := Fin.cases (ev o S t p ρ) (fun _ => ev o S t x ρ)
  have eq := input_value o S t (inSupport (.var 0) (.var 1)) (bothVars p x) ρ vals
    (by intro i; refine Fin.cases rfl (fun _ => rfl) i)
  exact (show Holds (support p x) _ _ ρ ↔ Holds (inSupport (.var 0) (.var 1)) _ _ vals from
    (congrArg (0 < ·) eq).to_iff).trans (support_spec o S vals _ _ v hv)

theorem child_spec' (p q : Term k) (ρ : Fin k → ℕ) :
    Holds (child p q) (data o S t) (domain n t) ρ ↔ MarkerEdges.ChildAt o S (ev o S t p ρ) (ev o S t q ρ) := by
  let vals : Fin 2 → ℕ := Fin.cases (ev o S t p ρ) (fun _ => ev o S t q ρ)
  have eq := input_value o S t (isChild (.var 0) (.var 1)) (bothVars p q) ρ vals
    (by intro i; refine Fin.cases rfl (fun _ => rfl) i)
  exact ((congrArg (0 < ·) eq).to_iff).trans (child_spec o S vals _ _)

theorem real_spec' (hn : 0 < n) (p : Term k) (ρ : Fin k → ℕ) (bound : ev o S t p ρ < (rootMarks o S).length) :
    Holds (real p) (data o S t) (domain n t) ρ ↔ ((rootMarks o S)[ev o S t p ρ]?).join.isSome := by
  let vals := fun _ : Fin 1 => ev o S t p ρ
  have eq := input_value o S t (realNode here) (fun _ : Fin 1 => p) ρ vals (fun _ => rfl)
  exact ((congrArg (0 < ·) eq).to_iff).trans (real_spec o S vals hn here bound)

theorem rank_value (hn : 0 < n) (p : Term k) (ρ : Fin k → ℕ) (bound : ev o S t p ρ ≤ (rootMarks o S).length) :
    ev o S t (rankAt p) ρ = MarkerIndices.rank (rootMarks o S) (ev o S t p ρ) := by
  let vals := fun _ : Fin 1 => ev o S t p ρ
  exact (input_value o S t (nodeRank here) (fun _ : Fin 1 => p) ρ vals (fun _ => rfl)).trans
    (rank_spec o S vals hn here bound)

theorem token_value (hn : 0 < n) (p : Term k) (ρ : Fin k → ℕ) {z : ℕ}
    (hit : (StageWords.root o S)[ev o S t p ρ]? = some z) : ev o S t (token p) ρ = z := by
  let vals := fun _ : Fin 1 => ev o S t p ρ
  exact (input_value o S t (HierarchyProgram.symbol here) (fun _ : Fin 1 => p) ρ vals (fun _ => rfl)).trans
    (HierarchyProgram.symbol_correct o S vals hn here hit)

end Lax528502Proofs.BagTape
