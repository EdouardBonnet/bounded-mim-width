import Lax528502Proofs.MatrixRead
import Lax528502Proofs.CountingLogic

namespace Lax528502Proofs.GraphQueries

noncomputable section

open Lax528502.ContractionInput Lax228581.TwinWidth
open Lax528502Proofs.CountingTerms Lax528502Proofs.CountingLogic Lax528502Proofs.MatrixRead

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- The two sorts of variables in a contraction sequence are stage indices and vertices. -/
inductive Query : Type → Type → Type 1 where
  | adj {α β} (a b : β) : Query α β
  | same {α β} (i : α) (a b : β) : Query α β
  | earlier {α β} (i j : α) : Query α β
  | before {α β} (v w : β) : Query α β
  | neg {α β} (p : Query α β) : Query α β
  | both {α β} (p q : Query α β) : Query α β
  | vertex {α β} (p : Query α (Option β)) : Query α β
  | stage {α β} (p : Query (Option α) β) : Query α β

variable {α β V : Type} {k : ℕ}

def either (p q : Query α β) := (p.neg.both q.neg).neg

def extend {γ : Type} (x : γ) (f : α → γ) : Option α → γ
  | none => x
  | some a => f a

abbrev exVertex (f : (β → Option β) → Option β → Query α (Option β)) : Query α β :=
  .vertex (f some none)
abbrev exStage (f : (α → Option α) → Option α → Query (Option α) β) : Query α β :=
  .stage (f some none)

def vertexCount : Term k := minimum (.input 0) .length
def stagesCount : Term k := minimum (.input (1+vertexCount*vertexCount) + 1) .length

def compiled : {α β : Type} → Query α β → {k : ℕ} → (α → Term k) → (β → Term k) → Term k
  | _, _, .adj a b, _, _, v => .input (1 + (v a * vertexCount + v b))
  | _, _, .same i a b, _, t, v =>
    .input (2 + vertexCount*vertexCount + t i*(vertexCount*vertexCount) + (v a*vertexCount+v b))
  | _, _, .earlier i j, _, t, _ => t j - t i
  | _, _, .before a b, _, _, v => v b - v a
  | _, _, .neg p, _, t, v => 1 - compiled p t v
  | _, _, .both p q, _, t, v => compiled p t v * compiled q t v
  | _, _, .vertex p, _, t, v => someBelow vertexCount (compiled p (lift ∘ t) (extend here (lift ∘ v)))
  | _, _, .stage p, _, t, v => someBelow stagesCount (compiled p (extend here (lift ∘ t)) (lift ∘ v))

variable [Fintype V] [DecidableEq V] {n d : ℕ} (o : Fin n ≃ V) (G : SimpleGraph V) (S : PartitionSequence G d)

abbrev Stage {H : SimpleGraph V} (seq : PartitionSequence H d) := Fin (seq.stepCount+1)

def meaning : {α β : Type} → Query α β → (α → Stage S) → (β → V) → Prop
  | _, _, .adj a b, _, v => G.Adj (v a) (v b)
  | _, _, .same i a b, t, v => block G S (t i) (v a) = block G S (t i) (v b)
  | _, _, .earlier i j, t, _ => t i < t j
  | _, _, .before a b, _, v => o.symm (v a) < o.symm (v b)
  | _, _, .neg p, t, v => ¬ meaning p t v
  | _, _, .both p q, t, v => meaning p t v ∧ meaning q t v
  | _, _, .vertex p, t, v => ∃ a : V, meaning p t (extend a v)
  | _, _, .stage p, t, v => ∃ i : Stage S, meaning p (extend i t) v

@[simp] theorem meaning_either (p q : Query α β) (t : α → Stage S) (v : β → V) :
    meaning o G S (either p q) t v ↔ meaning o G S p t v ∨ meaning o G S q t v := by
  classical
  change (¬ (¬ _ ∧ ¬ _)) ↔ _
  tauto

abbrev words := encode o G S
abbrev read (a : Term k) (ρ : Fin k → ℕ) := a.eval (words o G S) (words o G S).length ρ

@[simp] theorem read_vertices (ρ : Fin k → ℕ) : vertexCount.eval (words o G S) (words o G S).length ρ = n := by
  simp only [vertexCount,eval_minimum]
  change min ((encode o G S).getD 0 0) (encode o G S).length = n
  rw [read_order,min_eq_left (dimensions o G S).1]

@[simp] theorem read_stages (ρ : Fin k → ℕ) : stagesCount.eval (words o G S) (words o G S).length ρ = S.stepCount+1 := by
  simp only [stagesCount,eval_minimum,eval_add,eval_num]
  change min ((words o G S).getD ((1+(vertexCount:Term k)*vertexCount).eval _ _ ρ) 0 + 1)
    (words o G S).length = _
  simp only [eval_add,eval_num,eval_mul,read_vertices,words,read_count,min_eq_left (dimensions o G S).2]

/-- The compiled counting term tests the formula on the actual input tape.
Both quantifiers range only over objects of their respective sort. -/
theorem correct (p : Query α β) (t : α → Stage S) (v : β → V) (t' : α → Term k) (v' : β → Term k)
    (ρ : Fin k → ℕ) (ht : ∀ i, read o G S (t' i) ρ = t i) (hv : ∀ a, read o G S (v' a) ρ = o.symm (v a)) :
    Holds (compiled p t' v') (words o G S) (words o G S).length ρ ↔ meaning o G S p t v := by
  classical
  simp only [read] at ht hv
  induction p generalizing k with
  | adj a b =>
    change 0 < (words o G S).getD ((1+(v' a*vertexCount+v' b)).eval _ _ ρ) 0 ↔ G.Adj _ _
    simp only [eval_add,eval_num,eval_mul,read_vertices,hv,words,read_adj,Equiv.apply_symm_apply]
    split_ifs <;> simp_all
  | same i a b =>
    change 0 < (words o G S).getD ((2+vertexCount*vertexCount+t' i*(vertexCount*vertexCount)+
      (v' a*vertexCount+v' b)).eval _ _ ρ) 0 ↔ block G S _ _ = block G S _ _
    simp only [eval_add,eval_num,eval_mul,read_vertices,ht,hv,words,
      read_same o G S _ (Nat.le_of_lt_succ (t i).isLt),Equiv.apply_symm_apply]
    split_ifs <;> simp_all
  | earlier i j =>
    delta meaning
    rw [Query.brecOn.eq (motive := fun α β _ => (α → Stage S) → (β → V) → Prop)
      (.earlier i j) (meaning._f o G S)]
    simp only [compiled,holds_lt,ht]
    rfl
  | before a b => simp only [compiled,meaning,holds_lt,hv]; rfl
  | neg p ih => exact (holds_not ..).trans (not_congr (ih t v t' v' ρ ht hv))
  | both p q ih jh => exact (holds_and ..).trans (and_congr (ih t v t' v' ρ ht hv) (jh t v t' v' ρ ht hv))
  | vertex p ih =>
    rw [compiled,holds_below _ _ _ _ _ (by simpa only [read_vertices] using (dimensions o G S).1)]
    rw [read_vertices]
    have one (i : Fin n) := ih t (extend (o i) v) (lift ∘ t') (extend here (lift ∘ v')) (Fin.cases i.val ρ)
      (fun j => by simpa [read] using ht j) (fun a => by cases a <;> simp [extend,← hv])
    exact ⟨fun ⟨i,hi,h⟩ => ⟨_,(one ⟨i,hi⟩).mp h⟩,fun ⟨a,h⟩ =>
      ⟨_,(o.symm a).isLt,(one (o.symm a)).mpr (by simpa using h)⟩⟩
  | stage p ih =>
    rw [compiled,holds_below _ _ _ _ _ (by simpa only [read_stages] using (dimensions o G S).2)]
    rw [read_stages]
    have one (i : Stage S) := ih (extend i t) v (extend here (lift ∘ t')) (lift ∘ v') (Fin.cases i.val ρ)
      (fun a => by cases a <;> simp [extend,← ht]) (fun j => by simpa [read] using hv j)
    exact ⟨fun ⟨i,hi,h⟩ => ⟨_,(one ⟨i,hi⟩).mp h⟩,fun ⟨i,h⟩ => ⟨_,i.isLt,(one i).mpr h⟩⟩

end
end Lax528502Proofs.GraphQueries
