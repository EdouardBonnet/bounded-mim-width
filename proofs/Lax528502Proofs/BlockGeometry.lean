import Lax528502Proofs.CliqueCoordinates
import Lax528502Proofs.CliquePalette
import Lax528502Proofs.CliqueConstruction

namespace Lax528502Proofs.BlockGeometry

open Lax528502.CliqueConstruction Lax528502.ColoringGadgets CliqueCoordinates CliquePalette

/-- Away from the two possible changes at the first offset of a block,
the edge test is the ordinary forward or closing distance test. -/
def Regular {n : ℕ} (m : ℕ) (G : SimpleGraph (Fin n)) := ∀ u v : Fin n, u<v →
  (u.val%m=0 ∧ (v.val=u.val+m ∨ v.val=u.val+m+1)) ∨
  (G.Adj u v ↔ v.val≤u.val+m ∨ n+u.val<v.val+m)

def atResidue (m r : ℕ) : Step → Prop
  | .copy => True
  | .swap p _ | .choice p _ => r%m=(p+2)%m

theorem aligned_end {m : ℕ} (xs : List Step) (a : ℕ) (h : Aligned m a xs) : (a+xs.length)%m=0 := by
  induction xs generalizing a with
  | nil => exact h
  | cons op xs ih =>
    have tail : Aligned m (a+1) xs := by cases op <;> first | exact h | exact h.2
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih _ tail

theorem aligned_at {m : ℕ} (xs : List Step) (a : ℕ) (h : Aligned m a xs) (i : ℕ) (hi : i<xs.length) :
    atResidue m (a+i+1) xs[i] := by
  induction xs generalizing a i with
  | nil => simp at hi
  | cons op xs ih =>
    cases i with
    | zero => cases op <;> first | trivial | exact h.1
    | succ i =>
      have tail : Aligned m (a+1) xs := by cases op <;> first | exact h | exact h.2
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih _ tail i (by simpa using hi)

variable {m : ℕ} {ops : List Step}
abbrev V (m : ℕ) (ops : List Step) := Vertex (m+1) ops
abbrev col (u : V m ops) := (column (Nat.zero_lt_succ m) u).val
abbrev slot (u : V m ops) := (position (Nat.zero_lt_succ m) u).val

theorem place (u : V m ops) : u.val+slot u+2=(m+1)*(col u+1) := by
  have h := raw_place (Nat.zero_lt_succ m) u
  change (m+1)*col u+(m+1-1-slot u)=u.val+1 at h
  have lim := (position (Nat.zero_lt_succ m) u).isLt
  change slot u<m+1 at lim
  rw [Nat.mul_succ]; omega

theorem size (m : ℕ) (ops : List Step) : vertexCount (m+1) ops=(m+1)*ops.length+m := by
  unfold vertexCount; rw [Nat.mul_succ]; omega

private theorem column_le {u v : V m ops} (lt : u<v) : col u≤col v :=
  Nat.div_le_div_right (by change u.val+1≤v.val+1; have := lt.le; exact Nat.add_le_add_right this 1)

private theorem linear {u v : V m ops} (lt : u<v) :
    (col u=col v ∨ col v=col u+1 ∧ slot u<slot v) ↔ v.val≤u.val+m := by
  have hu := place u
  have hv := place v
  have pu : slot u<m+1 := (position _ u).isLt
  have pv : slot v<m+1 := (position _ v).isLt
  have ordered := column_le lt
  by_cases eq : col u=col v
  · rw [← eq] at hv
    simp only [eq,true_or,true_iff]; omega
  by_cases step : col v=col u+1
  · rw [step,Nat.mul_succ (m+1) (col u+1)] at hv
    simp only [eq,false_or,step,true_and]; omega
  have apart : col u+1+1≤col v := by omega
  have gap := Nat.mul_le_mul_left (m+1) apart
  rw [Nat.mul_succ (m+1) (col u+1)] at gap
  rw [Nat.mul_succ] at hv
  simp only [eq,false_or,step,false_and,false_iff]; omega

private theorem wrap {u v : V m ops} :
    (col v=ops.length ∧ col u=0 ∧ slot v<slot u) ↔ vertexCount (m+1) ops+u.val<v.val+m := by
  have hu := place u
  have hv := place v
  have pu : slot u<m+1 := (position _ u).isLt
  have pv : slot v<m+1 := (position _ v).isLt
  have cu : col u<ops.length+1 := (column _ u).isLt
  have cv : col v<ops.length+1 := (column _ v).isLt
  have vu := u.isLt
  have vv := v.isLt
  have order := size m ops
  rw [Nat.mul_succ] at hu hv
  constructor
  · rintro ⟨last,first,h⟩
    rw [first,Nat.mul_zero] at hu; rw [last] at hv; omega
  · intro h
    have first : col u=0 := by
      by_contra ne
      have bound := Nat.mul_le_mul_left (m+1) (by omega : 1≤col u)
      rw [Nat.mul_one] at bound; omega
    have last : col v=ops.length := by
      by_contra ne
      have bound := Nat.mul_le_mul_left (m+1) (by omega : col v+1≤ops.length)
      rw [Nat.mul_succ] at bound; omega
    rw [first,Nat.mul_zero] at hu; rw [last] at hv
    exact ⟨last,first,by omega⟩

private theorem aligned_offset (u : V m ops) (h : (col u+1)%m=(slot u+2)%m) : u.val%m=0 := by
  have sum : u.val+(slot u+2) ≡ 0+(slot u+2) [MOD m] := by
    calc u.val+(slot u+2) = (m+1)*(col u+1) := by simpa only [Nat.add_assoc] using place u
         _ ≡ col u+1 [MOD m] := by simp [Nat.ModEq,Nat.add_mul]
         _ ≡ 0+(slot u+2) [MOD m] := by simpa only [Nat.zero_add,Nat.ModEq] using h
  exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) sum

private theorem crossing {u v : V m ops} (step : col v=col u+1) (op : Step)
    (residue : atResidue m (col u+1) op) (legal : Legal (m+1) op) :
    (u.val%m=0 ∧ (v.val=u.val+m ∨ v.val=u.val+m+1)) ∨ (op.Edge (slot u) (slot v) ↔ slot u<slot v) := by
  have hu := place u
  have hv := place v
  rw [step,Nat.mul_succ (m+1) (col u+1)] at hv
  cases op with
  | copy => exact Or.inr Iff.rfl
  | choice p q =>
    by_cases pair : (slot u,slot v)=(p,q)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
      exact Or.inl ⟨aligned_offset u residue,Or.inl (by have := legal.1; omega)⟩
    · exact Or.inr (by simp [EdgePattern.Edge,pair])
  | swap p q =>
    by_cases pair : (slot u,slot v)=(p,q)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
      exact Or.inl ⟨aligned_offset u residue,Or.inl (by have := legal.1; omega)⟩
    by_cases added : (slot u,slot v)=(p,p)
    · obtain ⟨left,right⟩ := Prod.mk.inj added
      exact Or.inl ⟨aligned_offset u (left ▸ residue),Or.inr (by omega)⟩
    · exact Or.inr (by simp [EdgePattern.Edge,pair,added])

theorem regular (hs : 0<ops.length) (aligned : Aligned m 0 ops) (legal : ∀ op∈ops, Legal (m+1) op) :
    Regular m (graph (m+1) ops) := by
  intro u v lt
  have le := column_le lt
  have ne : u≠v := lt.ne
  have rev : ¬col u=col v+1 := by omega
  have noWrap : ¬(col u=ops.length ∧ col v=0 ∧ slot u<slot v) := by omega
  rw [adjacency (Nat.zero_lt_succ m)]
  simp only [forward,Fin.ext_iff]
  change _ ∨ ((u≠v ∧ (col u=col v ∨
    ((col v=col u+1 ∧ (ops[col u]?.getD .copy).Edge (slot u) (slot v)) ∨ (col u=ops.length ∧ col v=0 ∧ slot u<slot v)) ∨
    ((col u=col v+1 ∧ _) ∨ (col v=ops.length ∧ col u=0 ∧ slot v<slot u)))) ↔ _)
  rw [and_iff_right ne]
  simp only [rev,false_and,noWrap,false_or,or_false]
  by_cases step : col v=col u+1
  · have lim := (column (Nat.zero_lt_succ m) v).isLt
    change col v<ops.length+1 at lim
    have idx : col u<ops.length := by omega
    have res := aligned_at ops 0 aligned (col u) idx
    simp only [Nat.zero_add] at res
    rcases crossing step ops[(col u)] res (legal _ (List.getElem_mem idx)) with ex|ok
    · exact Or.inl ex
    · right
      rw [← linear lt,← wrap]
      simp only [step,List.getElem?_eq_getElem idx,Option.getD_some,ok,or_assoc]
  · right
    rw [← linear lt,← wrap]
    simp only [step,false_and,false_or,or_assoc]

end Lax528502Proofs.BlockGeometry
