import Lax528502.CliqueConstruction
import Mathlib.Data.List.Range

namespace Lax528502Proofs.CliqueSwitches

open Lax528502.CliqueConstruction Lax528502.ColoringGadgets

/-- A permutation records the label present at each position. Exchanges
precompose it with a transposition of positions. -/
abbrev State := Equiv.Perm ℕ
def twist (P : State) (a b : ℕ) : State := (Equiv.swap a b).trans P

def Next (op : Step) (P Q : State) :=
  match op with
  | .copy => Q=P
  | .swap a b => Q=twist P a b
  | .choice a b => Q=P ∨ Q=twist P a b

def Walk : List Step → State → State → Prop
  | [],P,Q => Q=P
  | op::rest,P,Q => ∃ T, Next op P T ∧ Walk rest T Q

theorem append (xs ys : List Step) (P Q : State) :
    Walk (xs++ys) P Q ↔ ∃ T, Walk xs P T ∧ Walk ys T Q := by
  induction xs generalizing P with
  | nil => simp [Walk]
  | cons x xs ih => simp only [List.cons_append,Walk,ih]; aesop

@[simp] theorem singleton (op : Step) (P Q : State) : Walk [op] P Q ↔ Next op P Q := by simp [Walk]
@[simp] theorem skip (xs : List Step) (P Q : State) : Walk (.copy::xs) P Q ↔ Walk xs P Q := by simp [Walk,Next]
theorem copies (n : ℕ) (xs : List Step) (P Q : State) :
    Walk (List.replicate n .copy ++ xs) P Q ↔ Walk xs P Q := by
  induction n with
  | zero => simp
  | succ n ih => simpa [List.replicate_succ] using ih

theorem padding (m previous : ℕ) (xs : List Step) (P Q : State) :
    Walk (pad m previous xs) P Q ↔ Walk xs P Q := by
  induction xs generalizing P previous with
  | nil => simpa [pad] using copies (m-previous%m) [] P Q
  | cons op xs ih => rw [pad.eq_def,copies]; simp only [Walk,ih]

private def moves (p n : ℕ) := (List.range n).map fun i => (EdgePattern.swap (p+i) (p+i+1) : Step)
private theorem moves_step (p n : ℕ) : moves p (n+1) = .swap p (p+1) :: moves (p+1) n := by
  rw [moves,List.range_succ_eq_map,List.map_cons,List.map_map]
  simp only [Nat.add_zero,moves]
  congr 1
  apply List.map_congr_left
  intro i _; simp [Function.comp_def]; omega

private theorem exchange_base (p : ℕ) : exchange p (p+1)=[.choice p (p+1)] := by simp [exchange]
private theorem exchange_step (p n : ℕ) :
    exchange p (p+n+2) = .swap p (p+1) :: (exchange (p+1) (p+n+2) ++ [.swap p (p+1)]) := by
  change moves p (p+n+2-p-1) ++ [.choice (p+n+2-1) (p+n+2)] ++ (moves p (p+n+2-p-1)).reverse =
    _ :: ((moves (p+1) (p+n+2-(p+1)-1) ++ [_] ++ (moves (p+1) (p+n+2-(p+1)-1)).reverse) ++ [_])
  rw [show p+n+2-p-1=n+1 by omega,show p+n+2-(p+1)-1=n by omega,moves_step]
  simp [List.append_assoc]

@[simp] theorem twice (P : State) (a b : ℕ) : twist (twist P a b) a b=P := by ext x; simp [twist]

private theorem around (P : State) (p q : ℕ) (h : p+1<q) :
    twist (twist (twist P p (p+1)) (p+1) q) p (p+1) = twist P p q := by
  let e := Equiv.swap p (p+1)
  have conj := Equiv.symm_trans_swap_trans (p+1) q e
  have eq : e q=q := Equiv.swap_apply_of_ne_of_ne (by omega) h.ne'
  have endp : e (p+1)=p := Equiv.swap_apply_right ..
  rw [eq,endp] at conj
  exact congrArg (fun A : State => A.trans P) conj

private theorem exchange_dist (n p : ℕ) (P Q : State) :
    Walk (exchange p (p+1+n)) P Q ↔ Q=P ∨ Q=twist P p (p+1+n) := by
  induction n generalizing p P Q with
  | zero => simp only [Nat.add_zero,exchange_base,singleton,Next]
  | succ n ih =>
    let q := p+n+2
    have eq : p+1+(n+1)=q := by dsimp [q]; omega
    have dist : q=(p+1)+1+n := by dsimp [q]; omega
    have mid (U V : State) : Walk (exchange (p+1) q) U V ↔ V=U ∨ V=twist U (p+1) q := by
      rw [dist]; exact ih ..
    rw [eq,exchange_step]
    change (∃ T, T=twist P p (p+1) ∧ Walk (exchange (p+1) q ++ [.swap p (p+1)]) T Q) ↔ _
    simp only [exists_eq_left,append,mid,singleton,Next]
    rw [show (∃ T, (T=twist P p (p+1) ∨ T=twist (twist P p (p+1)) (p+1) q) ∧ Q=twist T p (p+1)) ↔
      Q=twist (twist P p (p+1)) p (p+1) ∨ Q=twist (twist (twist P p (p+1)) (p+1) q) p (p+1) by aesop]
    rw [twice,around _ _ _ (by dsimp [q]; omega)]

theorem exchange_iff (p q : ℕ) (h : p<q) (P Q : State) : Walk (exchange p q) P Q ↔ Q=P ∨ Q=twist P p q := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  exact exchange_dist n p P Q

theorem preserves {ops : List Step} {P Q : State} (h : Walk ops P Q) (x : ℕ)
    (fixed : ∀ op ∈ ops, match op with | .copy => True | .swap a b | .choice a b => x≠a ∧ x≠b) : Q x=P x := by
  induction ops generalizing P with
  | nil => obtain rfl : Q=P := h; rfl
  | cons op ops ih =>
    obtain ⟨T,step,tail⟩ := h
    rw [ih tail (fun s hs => fixed s (List.mem_cons_of_mem _ hs))]
    have free := fixed op (List.mem_cons_self)
    cases op with
    | copy => exact congrArg (fun S : State => S x) step
    | swap a b =>
      obtain rfl : T=twist P a b := step
      simp [twist,Equiv.swap_apply_of_ne_of_ne free.1 free.2]
    | choice a b =>
      rcases step with rfl|rfl
      · rfl
      · simp [twist,Equiv.swap_apply_of_ne_of_ne free.1 free.2]

end Lax528502Proofs.CliqueSwitches
