import Lax528502Proofs.JointProfiles

namespace Lax528502Proofs.CutCodes

open WordPrograms WordEnumeration RowEncoding WordGraph WordLogic

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure Code (V : Type) where
  size : ℕ
  accepts : Finset V → ℕ → Finset V → Prop

variable {V : Type} [DecidableEq V] {A S : Finset V}

def Carries (c : Code V) (A S : Finset V) (P : Finset V → Prop) :=
  ∃ q<c.size, c.accepts A q S ∧ ∀ R⊆A, c.accepts A q R → P R

theorem pairIndex {i I j J : ℕ} (hi : i<I) (hj : j<J) :
    ∃ q<I*J, q/J=i ∧ q%J=j := by
  refine ⟨j+i*J,?_,?_,?_⟩
  · exact (show j+i*J<(i+1)*J by rw [Nat.succ_mul]; omega).trans_le (Nat.mul_le_mul_right _ hi)
  · rw [Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt hj,Nat.zero_add]
  · rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hj]

def both (a b : Code V) : Code V :=
  ⟨a.size*b.size,fun A q S => a.accepts A (q/b.size) S ∧ b.accepts A (q%b.size) S⟩

omit [DecidableEq V] in
theorem Carries.both {a b : Code V} {P Q : Finset V → Prop} (p : Carries a A S P) (h : Carries b A S Q) :
    Carries (CutCodes.both a b) A S (fun R => P R ∧ Q R) := by
  obtain ⟨i,hi,ok,left⟩ := p
  obtain ⟨j,hj,yes,right⟩ := h
  obtain ⟨q,hq,i',j'⟩ := pairIndex hi hj
  exact ⟨q,hq,by simpa [CutCodes.both,i',j'] using And.intro ok yes,
    fun R sub h => by simp only [CutCodes.both,i',j'] at h; exact ⟨left R sub h.1,right R sub h.2⟩⟩

def restrict (c : Code V) (F : Finset V → Finset V) : Code V :=
  ⟨c.size,fun A q S => c.accepts A q (F S)⟩

omit [DecidableEq V] in
theorem Carries.restrict {c : Code V} {F : Finset V → Finset V} (sub : ∀ R, F R⊆R) {P : Finset V → Prop}
    (h : Carries c A (F S) P) : Carries (CutCodes.restrict c F) A S (fun R => P (F R)) := by
  obtain ⟨q,hq,ok,all⟩ := h
  exact ⟨q,hq,ok,fun R rA can => all (F R) ((sub R).trans rA) can⟩

variable {X : Type} {t : X → Tape} {n : X → ℕ}
structure Readable (t : X → Tape) (n : X → ℕ) (c : (x : X) → Code (Fin (n x))) : Prop where
  size : Number t (fun x => (c x).size)
  test : ∀ {A S : Family n} {q : X → ℕ}, Mask t A → Scalar t q → Mask t S →
    Predicate t (fun x => (c x).accepts (A x) (q x) (S x))

theorem Readable.both {a b : (x : X) → Code (Fin (n x))} (p : Readable t n a) (h : Readable t n b) :
    Readable t n (fun x => CutCodes.both (a x) (b x)) where
  size := p.size.mul h.size
  test cut q s := WordLogic.and (p.test cut (div q h.size.scalar) s) (h.test cut (rem q h.size.scalar) s)

theorem Readable.restrict {a : (x : X) → Code (Fin (n x))} (r : Readable t n a)
    {F : (x : X) → Finset (Fin (n x)) → Finset (Fin (n x))} (f : ∀ {S : Family n}, Mask t S → Mask t (fun x => F x (S x))) :
    Readable t n (fun x => CutCodes.restrict (a x) (F x)) where
  size := r.size
  test cut q s := r.test cut q (f s)

end Lax528502Proofs.CutCodes
