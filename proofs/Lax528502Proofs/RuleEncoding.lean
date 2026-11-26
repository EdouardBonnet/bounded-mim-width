import Lax528502Proofs.RuleMachine

namespace Lax528502Proofs.RuleEncoding

open RuleMachine MatrixRead
open scoped Classical

abbrev Marks := ℕ → Prop
abbrev Clauses := ℕ → ℕ → ℕ → Prop

def update (n : ℕ) (r : Clauses) (s : Marks) (h : ℕ) := s h ∨ ∃ i j : Fin n, s i.val ∧ s j.val ∧ r h i.val j.val
def address (n h i j : ℕ) := (h*n+i)*n+j

noncomputable def flags (n : ℕ) (s : Marks) := (List.range n).map (fun i => truth (s i))
noncomputable def entries (n : ℕ) (r : Clauses) :=
  (List.range (n*n*n)).map (fun a => truth (r (a/n/n) ((a/n)%n) (a%n)))

noncomputable def state (n f g : ℕ) (s : Marks) (r : Clauses) : Tape := f::n::g::(flags n s++entries n r)

@[simp] theorem size (n f g : ℕ) (s : Marks) (r : Clauses) : (state n f g s r).length=n+n*n*n+3 := by
  simp [state,flags,entries]

@[simp] theorem order_eq (n f g : ℕ) (s : Marks) (r : Clauses) : order (state n f g s r)=n := by
  simp only [order,header,size]; change min n (n+n*n*n+3)=n; omega
@[simp] theorem fuel_eq {n f g : ℕ} (s : Marks) (r : Clauses) (h : f≤n) : fuel (state n f g s r)=f := by
  simp [fuel,header]; change min f (n+n*n*n+3)=f; omega
@[simp] theorem target_eq {n f g : ℕ} (s : Marks) (r : Clauses) (h : g<n) : target (state n f g s r)=g := by
  simp [target,header]; change min g (n+n*n*n+3)=g; omega

theorem flag_at {n : ℕ} (f g : ℕ) (s : Marks) (r : Clauses) (i : ℕ) (bound : i<n) :
    (state n f g s r).getD (3+i) 0=truth (s i) := by
  rw [show 3+i=((i+1)+1)+1 by omega]
  change (flags n s++entries n r).getD i 0=_
  rw [MatrixRead.get_left _ _ _ _ (by simpa [flags] using bound)]; simp [flags,List.getD_eq_getElem?_getD,bound]

theorem atEntry {n : ℕ} (f g : ℕ) (s : Marks) (r : Clauses) (a : ℕ) (bound : a<n*n*n) :
    (state n f g s r).getD (3+n+a) 0=truth (r (a/n/n) (a/n%n) (a%n)) := by
  rw [show 3+n+a=((n+a+1)+1)+1 by omega]
  change (flags n s++entries n r).getD (n+a) 0=_
  have eq : (flags n s).length=n := by simp [flags]
  rw [show n+a=(flags n s).length+a by rw [eq],MatrixRead.get_right]
  simp [entries,List.getD_eq_getElem?_getD,bound]

@[simp] theorem truth_pos (p : Prop) : 0<truth p ↔ p := by by_cases h : p <;> simp [truth,h]
@[simp] theorem truth_again (p : Prop) : truth (0<truth p)=truth p := congrArg truth (propext (truth_pos p))

theorem rule_eq {n : ℕ} (f g : ℕ) (s : Marks) (r : Clauses) (h i j : Fin n) :
    rule (state n f g s r) h i j ↔ r h i j := by
  have ni : 0<n := (Nat.zero_le _).trans_lt j.isLt
  have ij : h.val*n+i.val<n*n := calc
    _ < (h.val+1)*n := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left i.isLt _
    _ ≤ _ := Nat.mul_le_mul_right _ h.isLt
  have small : (h.val*n+i.val)*n+j.val<n*n*n := calc
    _ < (h.val*n+i.val+1)*n := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left j.isLt _
    _ ≤ _ := Nat.mul_le_mul_right _ ij
  rw [rule,order_eq,atEntry _ _ _ _ _ small,truth_pos]
  simp [Nat.add_comm (_*n) _,Nat.add_mul_div_right _ _ ni,Nat.div_eq_of_lt i.isLt,Nat.div_eq_of_lt j.isLt,
    Nat.add_mod,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt]

theorem enabled_eq {n : ℕ} (f g : ℕ) (s : Marks) (r : Clauses) (h : Fin n) :
    enabled (state n f g s r) h.val ↔ update n r s h.val := by
  unfold enabled; rw [order_eq]; unfold update marked
  simp only [flag_at f g s r h.val h.isLt,truth_pos]
  apply or_congr_right
  exact exists_congr fun i => exists_congr fun j => by
    rw [flag_at _ _ _ _ _ i.isLt,flag_at _ _ _ _ _ j.isLt,truth_pos,truth_pos,rule_eq f g s r h i j]

theorem advance_eq {n f g : ℕ} (sf : f≤n) (sg : g<n) (s : Marks) (r : Clauses) :
    advance (state n f g s r)=state n (f-1) g (update n r s) r := by
  apply List.ext_getElem (by simp)
  intro i hl hr
  rw [@List.getElem_eq_getD _ _ _ hl 0,@List.getElem_eq_getD _ _ _ hr 0,advance_get _ _ (by simpa using hl)]
  rcases i with _|i
  · simp only [cell,if_true,fuel_eq _ _ sf]; rfl
  rcases i with _|i
  · simp only [cell,show ¬1=0 by decide,if_false,if_true,order_eq]; rfl
  rcases i with _|i
  · simp only [cell,show ¬2=0 by decide,show ¬2=1 by decide,if_false,if_true,target_eq _ _ sg]; rfl
  unfold cell
  simp only [Nat.succ_ne_zero,Nat.succ.injEq,if_false,order_eq]
  by_cases small : i<n
  · have e : ((i+1)+1)+1=3+i := by omega
    have t := enabled_eq f g s r ⟨i,small⟩
    rw [if_pos (by omega),e,flag_at _ _ _ _ _ small]
    simp only [Nat.add_sub_cancel_left]; exact congrArg truth (propext t)
  · let j := i-n
    have bound : j<n*n*n := by simp only [size] at hr; dsimp [j]; omega
    have eq : ((i+1)+1)+1=3+n+j := by dsimp [j]; omega
    rw [if_neg (by omega),eq,atEntry _ _ _ _ _ bound,atEntry _ _ _ _ _ bound,truth_again]

theorem solve_eq {n f g : ℕ} (sf : f≤n) (sg : g<n) (s : Marks) (r : Clauses) :
    solve (state n f g s r)=[truth (((update n r)^[f] s) g)] := by
  have iterate (j : ℕ) (lim : j≤n) (t : Marks) :
      advance^[j] (state n j g t r)=state n 0 g ((update n r)^[j] t) r := by
    induction j generalizing t with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply,advance_eq lim sg,Function.iterate_succ_apply]; exact ih (by omega) _
  simp only [solve,BoundedIteration.result,fuel_eq _ _ sf,iterate f sf,answer,target_eq _ _ sg,marked,flag_at _ _ _ _ _ sg,truth_again]

end Lax528502Proofs.RuleEncoding
