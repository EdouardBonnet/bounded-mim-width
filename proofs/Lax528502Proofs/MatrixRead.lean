import Lax528502.ContractionInput
import Lax528502Proofs.PartitionStages

namespace Lax528502Proofs.MatrixRead

open Lax528502.ContractionInput Lax228581.TwinWidth Lax528502Proofs.PartitionStages

variable {α β V : Type}

theorem get_left (xs ys : List α) (i : ℕ) (d : α) (h : i < xs.length) :
    (xs++ys).getD i d = xs.getD i d := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left h]

theorem get_right (xs ys : List α) (i : ℕ) (d : α) :
    (xs++ys).getD (xs.length+i) d = ys.getD i d := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_append_right]

theorem flat_length (f : α → List β) (xs : List α) (m : ℕ) (h : ∀ x ∈ xs, (f x).length = m) :
    (xs.flatMap f).length = xs.length*m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [h x (by simp),ih (fun y hy => h y (by simp [hy])),Nat.add_mul,Nat.add_comm]

theorem flat_get (f : α → List β) (xs : List α) (m : ℕ) (h : ∀ x ∈ xs, (f x).length = m)
    (i j : ℕ) (hi : i < xs.length) (hj : j < m) (d : β) :
    (xs.flatMap f).getD (i*m+j) d = (f xs[i]).getD j d := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have len := h x (by simp)
    rw [List.flatMap_cons]
    cases i with
    | zero => simpa [zero_mul] using get_left (f x) (xs.flatMap f) j d (len ▸ hj)
    | succ i =>
      rw [show (i+1)*m+j = (f x).length+(i*m+j) by rw [len,Nat.add_mul]; omega,get_right]
      exact ih (fun y hy => h y (by simp [hy])) i (by simpa using hi)

theorem matrix_length (m n : ℕ) (R : Fin m → Fin n → Prop) : (matrix m n R).length = m*n := by
  classical
  unfold matrix
  rw [List.flatten_eq_flatMap]
  rw [flat_length _ _ n (by intro x hx; obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hx; simp)]
  simp

theorem matrix_get {m n : ℕ} (R : Fin m → Fin n → Prop) [DecidableRel R] (i : Fin m) (j : Fin n) :
    (matrix m n R).getD (i.val*n+j.val) 0 = if R i j then 1 else 0 := by
  classical
  unfold matrix
  rw [List.flatten_eq_flatMap]
  rw [flat_get _ _ n (by intro x hx; obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hx; simp) i.val j.val (by simp) j.isLt]
  simp [List.getD_eq_getElem?_getD]

variable [Fintype V] [DecidableEq V] {n d : ℕ} (order : Fin n ≃ V) (G : SimpleGraph V) (S : PartitionSequence G d)

theorem input_length :
    (encode order G S).length = 2 + n*n + (S.stepCount+1)*(n*n) := by
  let f (k : ℕ) := matrix n n fun i j => ∃ B ∈ S.partition k, order i ∈ B ∧ order j ∈ B
  have h := flat_length f (List.range (S.stepCount+1)) (n*n) (by simp [f,matrix_length])
  simp only [encode,graph,List.length_append,List.length_cons,List.length_nil,matrix_length]
  change n*n+1 + (0+1 + ((List.range (S.stepCount+1)).flatMap f).length) = _
  rw [h,List.length_range]
  omega

theorem read_order : (encode order G S).getD 0 0 = n := by rfl

theorem dimensions :
    n ≤ (encode order G S).length ∧ S.stepCount+1 ≤ (encode order G S).length := by
  have sq : n ≤ n*n := Nat.le_mul_self n
  have card := stage_count S (i := S.stepCount) le_rfl
  rw [← Fintype.card_congr order,Fintype.card_fin] at card
  rw [input_length]
  omega

theorem read_count : (encode order G S).getD (1+n*n) 0 = S.stepCount := by
  rw [encode,show 1+n*n = (graph order G).length+0 by simp [graph,matrix_length,Nat.add_comm],get_right]
  rfl

theorem read_adj (i j : Fin n) [DecidableRel G.Adj] :
    (encode order G S).getD (1+(i.val*n+j.val)) 0 = if G.Adj (order i) (order j) then 1 else 0 := by
  have idx : i.val*n+j.val < n*n := by
    have := Nat.mul_le_mul_right n i.isLt
    rw [Nat.succ_mul] at this
    omega
  rw [encode,get_left _ _ _ _ (by simp [graph,matrix_length]; omega),graph,Nat.add_comm 1]
  change (matrix n n _).getD (i.val*n+j.val) 0 = _
  exact matrix_get _ i j

noncomputable def block (S : PartitionSequence G d) (k : ℕ) (v : V) : Finset V :=
  if h : ∃ A ∈ S.partition k, v ∈ A then h.choose else ∅

theorem block_spec {k : ℕ} (hk : k ≤ S.stepCount) (v : V) :
    block G S k v ∈ S.partition k ∧ v ∈ block G S k v := by
  have h := (stages S hk).cover v
  simp only [block,dif_pos h]
  exact h.choose_spec

theorem block_eq {k : ℕ} (hk : k ≤ S.stepCount) {U : Finset V} (h : U ∈ S.partition k) {v : V} (hv : v ∈ U) :
    block G S k v = U := (stages S hk).unique (block_spec G S hk v).1 h (block_spec G S hk v).2 hv

theorem read_same (k : ℕ) (hk : k ≤ S.stepCount) (i j : Fin n) :
    (encode order G S).getD (2+n*n+k*(n*n)+(i.val*n+j.val)) 0 =
      if block G S k (order i) = block G S k (order j) then 1 else 0 := by
  classical
  let row (l : ℕ) := matrix n n fun u v => ∃ A ∈ S.partition l, order u ∈ A ∧ order v ∈ A
  have idx : i.val*n+j.val < n*n := by
    have bound := Nat.mul_le_mul_right n i.isLt
    rw [Nat.succ_mul] at bound
    omega
  rw [encode,show 2+n*n+k*(n*n)+(i.val*n+j.val) = (graph order G).length+((k*(n*n)+(i.val*n+j.val))+1) by
    simp [graph,matrix_length]; omega,get_right]
  change ((List.range (S.stepCount+1)).flatMap row).getD (k*(n*n)+(i.val*n+j.val)) 0 = _
  rw [flat_get row _ (n*n) (by simp [row,matrix_length]) k _ (by simp; omega) idx]
  simp only [List.getElem_range,row,matrix_get]
  congr 1
  apply propext
  exact ⟨fun ⟨U,hu,ui,uj⟩ => (block_eq G S hk hu ui).trans (block_eq G S hk hu uj).symm,fun e =>
    ⟨_,(block_spec G S hk _).1,(block_spec G S hk _).2,e ▸ (block_spec G S hk _).2⟩⟩

end Lax528502Proofs.MatrixRead
