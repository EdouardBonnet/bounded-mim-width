import Lax528502.ChainCuts

namespace Lax528502Proofs.TupleWitness

open Lax528502.ChainCuts

def pack (base : ℕ) : (m : ℕ) → (Fin m → ℕ) → ℕ
  | 0, _ => 0
  | m+1, f => f 0 + base*pack base m (fun i => f i.succ)

def digit (base z i : ℕ) := z / base^i % base

theorem pack_lt {base : ℕ} (_pos : 0 < base) (m : ℕ) (f : Fin m → ℕ) (bounds : ∀ i, f i < base) :
    pack base m f < base^m := by
  induction m with
  | zero => simp [pack]
  | succ m ih =>
    have tail := ih (fun i => f i.succ) (fun i => bounds i.succ)
    have add := Nat.mul_le_mul_left base tail
    rw [Nat.mul_succ] at add
    rw [pack,pow_succ',Nat.add_comm]
    exact (Nat.add_lt_add_left (bounds 0) _).trans_le add

theorem unpack {base : ℕ} (pos : 0 < base) (m : ℕ) (f : Fin m → ℕ) (bounds : ∀ i, f i < base) (j : Fin m) :
    digit base (pack base m f) j = f j := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [digit,pack,Nat.mod_eq_of_lt (bounds 0)]
    · have div : pack base (m+1) f / base = pack base m (fun i => f i.succ) := by
        simp [pack,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt (bounds 0)]
      simp only [digit,Fin.val_succ,pow_succ',← Nat.div_div_eq_div_mul,div]
      exact ih _ (fun i => bounds i.succ) j

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (o : Fin n ≃ V) (G : SimpleGraph V)

def Valid (X : Finset V) (u : V) {m : ℕ} (f : Fin m → Fin n) :=
  (∀ j, o (f j) ∈ X ∧ G.Adj (o (f j)) u) ∧
    ∀ i j, i ≠ j → f i ≠ f j ∧ ¬ G.Adj (o (f i)) (o (f j))

theorem heavy_iff (X : Finset V) (u : V) (k : ℕ) :
    u ∈ heavy G X k ↔ u ∉ X ∧ ∃ f : Fin (k+1) → Fin n, Valid o G X u f := by
  classical
  simp only [heavy,Finset.mem_filter,Finset.mem_compl]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨A,sub,ind,large,edge⟩
    obtain ⟨B,ba,size⟩ := Finset.exists_subset_card_eq large
    let e : Fin (k+1) ≃ B := (Fintype.equivFinOfCardEq (by simpa using size)).symm
    let f (i : Fin (k+1)) := o.symm (e i).val
    have inj : Function.Injective f := fun _ _ h => e.injective (Subtype.ext (o.symm.injective h))
    refine ⟨f,fun j => by simpa [f] using And.intro (sub (ba (e j).property)) (edge _ (ba (e j).property)),?_⟩
    intro i j ij
    refine ⟨fun h => ij (inj h),?_⟩
    simpa [f] using ind (ba (e i).property) (ba (e j).property) (fun h => ij (e.injective (Subtype.ext h)))
  · rintro ⟨f,each,pair⟩
    let g := o ∘ f
    have inj : Function.Injective g := fun i j h => by
      by_contra ne
      exact (pair i j ne).1 (o.injective h)
    refine ⟨Finset.univ.image g,?_,?_,?_,?_⟩
    · intro a ha; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha; exact (each j).1
    · intro a ha b hb ab
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
      exact (pair i j (fun e => ab (congrArg g e))).2
    · simp [Finset.card_image_of_injective _ inj]
    · intro a ha; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha; exact (each j).2

/-- A single bounded natural represents the list of neighbors, with the
least significant digit first. Extra codes in the search range are harmless. -/
theorem heavy_codes (X : Finset V) (u : V) (k D : ℕ) (fits : (n+2)^(k+1) ≤ D) :
    u ∈ heavy G X k ↔ u ∉ X ∧ ∃ z < D, ∃ f : Fin (k+1) → Fin n,
      (∀ j : Fin (k+1), digit (n+2) z j = f j) ∧ Valid o G X u f := by
  rw [heavy_iff]
  apply and_congr_right
  intro _
  refine ⟨?_,fun ⟨_,_,f,_,v⟩ => ⟨f,v⟩⟩
  rintro ⟨f,hf⟩
  have bounds (j) : (f j).val < n+2 := by have := (f j).isLt; omega
  exact ⟨_,(pack_lt (by omega) _ _ bounds).trans_le fits,f,unpack (by omega) _ _ bounds,hf⟩

end Lax528502Proofs.TupleWitness
