import Lax528502Proofs.CountingLogic

namespace Lax528502Proofs.ContextNumbers

open CountingTerms CountingLogic

/-- A fixed number of numerical variables accompanies the input tape.
The summation domain may be any sufficiently large polynomial in its length. -/
structure Context (X : Type) (k : ℕ) where
  tape : X → List ℕ
  vars : X → Fin k → ℕ

variable {X Y : Type} {k l : ℕ}

namespace Context

def base (C : Context X k) (x : X) := (C.tape x).length+2
def eval (C : Context X k) (e : Term k) (x : X) (N : ℕ) := e.eval (C.tape x) N (C.vars x)
def pull (C : Context X k) (φ : Y → X) : Context Y k := ⟨C.tape ∘ φ,C.vars ∘ φ⟩
abbrev Index (f : X → ℕ) := (x : X) × Fin (f x)
def push (C : Context X k) (f : X → ℕ) : Context (Index f) (k+1) :=
  ⟨fun z => C.tape z.1,fun z => Fin.cases z.2.val (C.vars z.1)⟩
theorem power (C : Context X k) (x : X) {a b : ℕ} (h : a≤b) : C.base x^a≤C.base x^b :=
  Nat.pow_le_pow_right (by simp [base]) h
end Context

def Small (C : Context X k) (f : X → ℕ) := ∃ d : ℕ, ∀ x, f x≤C.base x^d
def Computes (C : Context X k) (f : X → ℕ) :=
  ∃ (e : Term k) (d : ℕ), ∀ x N, C.base x^d≤N → C.eval e x N=f x
structure Number (C : Context X k) (f : X → ℕ) : Prop where
  small : Small C f
  code : Computes C f

def Test (C : Context X k) (p : X → Prop) :=
  ∃ (e : Term k) (d : ℕ), ∀ x N, C.base x^d≤N → (0<C.eval e x N ↔ p x)

namespace Small

variable {C : Context X k} {f g : X → ℕ}
theorem mono (h : Small C g) (le : ∀ x, f x≤g x) : Small C f := by
  obtain ⟨d,bd⟩ := h; exact ⟨d,fun x => (le x).trans (bd x)⟩
theorem const (C : Context X k) (a : ℕ) : Small C (fun _ => a) :=
  ⟨a,fun x => (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (by simp [Context.base] : 2≤C.base x) a)⟩
theorem add (hf : Small C f) (hg : Small C g) : Small C (fun x => f x+g x) := by
  obtain ⟨i,bi⟩ := hf; obtain ⟨j,bj⟩ := hg
  refine ⟨max i j+1,fun x => ?_⟩
  have fB := (bi x).trans (C.power x (le_max_left i j))
  have gB := (bj x).trans (C.power x (le_max_right i j))
  rw [pow_succ]
  exact (by omega : f x+g x≤C.base x^(max i j)*2).trans
    (Nat.mul_le_mul_left _ (by simp [Context.base]))
theorem mul (hf : Small C f) (hg : Small C g) : Small C (fun x => f x*g x) := by
  obtain ⟨i,bi⟩ := hf; obtain ⟨j,bj⟩ := hg
  exact ⟨i+j,fun x => by rw [pow_add]; exact Nat.mul_le_mul (bi x) (bj x)⟩
end Small

namespace Number

variable {C : Context X k} {f g : X → ℕ}

theorem congr (h : Number C f) (eq : ∀ x, f x=g x) : Number C g := (funext eq) ▸ h
theorem const (C : Context X k) (a : ℕ) : Number C (fun _ => a) := ⟨Small.const C a,.intro (.lit a) ⟨0,fun _ _ _ => rfl⟩⟩
theorem length (C : Context X k) : Number C (fun x => (C.tape x).length) :=
  ⟨⟨1,fun _ => by simp [Context.base]⟩,⟨.length,0,fun _ _ _ => rfl⟩⟩

theorem bin (op : Op) (hf : Number C f) (hg : Number C g) (small : Small C (fun x => op.machine.apply (f x) (g x))) :
    Number C (fun x => op.machine.apply (f x) (g x)) := by
  obtain ⟨e,i,he⟩ := hf.code; obtain ⟨t,j,ht⟩ := hg.code
  refine ⟨small,⟨.bin op e t,max i j,fun x N enough => ?_⟩⟩
  exact congrArg₂ op.machine.apply (he x N ((C.power x (le_max_left ..)).trans enough))
    (ht x N ((C.power x (le_max_right ..)).trans enough))

theorem add (hf : Number C f) (hg : Number C g) : Number C (fun x => f x+g x) := bin .add hf hg (hf.small.add hg.small)
theorem sub (hf : Number C f) (hg : Number C g) : Number C (fun x => f x-g x) := bin .sub hf hg (hf.small.mono fun x => Nat.sub_le ..)
theorem mul (hf : Number C f) (hg : Number C g) : Number C (fun x => f x*g x) := bin .mul hf hg (hf.small.mul hg.small)
theorem div (hf : Number C f) (hg : Number C g) : Number C (fun x => f x/g x) := bin .div hf hg (hf.small.mono fun x => Nat.div_le_self ..)
theorem mod (hf : Number C f) (hg : Number C g) : Number C (fun x => f x%g x) :=
  (hf.sub ((hf.div hg).mul hg)).congr fun x => by have := Nat.mod_add_div (f x) (g x); rw [Nat.mul_comm] at this; omega

theorem read (hf : Number C f) (small : Small C (fun x => (C.tape x).getD (f x) 0)) :
    Number C (fun x => (C.tape x).getD (f x) 0) := by
  obtain ⟨e,d,h⟩ := hf.code; exact ⟨small,⟨.input e,d,fun x N fit => congrArg (fun i => (C.tape x).getD i 0) (h x N fit)⟩⟩

theorem pull (hf : Number C f) (φ : Y → X) : Number (C.pull φ) (fun y => f (φ y)) := by
  obtain ⟨i,bi⟩ := hf.small; obtain ⟨e,j,h⟩ := hf.code
  exact ⟨⟨i,fun y => bi (φ y)⟩,⟨e,j,fun y => h (φ y)⟩⟩

theorem lift (hf : Number C f) (bound : X → ℕ) : Number (C.push bound) (fun z => f z.1) := by
  obtain ⟨i,bi⟩ := hf.small; obtain ⟨e,j,h⟩ := hf.code
  refine ⟨⟨i,fun z => bi z.1⟩,⟨CountingLogic.lift e,j,fun z N fit => ?_⟩⟩
  exact (eval_lift ..).trans (h z.1 N fit)

theorem index (hf : Small C f) : Number (C.push f) (fun z => z.2.val) := by
  obtain ⟨d,h⟩ := hf; exact ⟨⟨d,fun z => z.2.isLt.le.trans (h z.1)⟩,⟨here,0,fun _ _ _ => rfl⟩⟩

private theorem compare (hf : Number C f) (hg : Number C g) (p : ℕ → ℕ → Prop)
    (op : Term k → Term k → Term k) (ok : ∀ a b x N, 0<C.eval (op a b) x N ↔ p (C.eval a x N) (C.eval b x N)) :
    Test C (fun x => p (f x) (g x)) := by
  obtain ⟨e,i,he⟩ := hf.code; obtain ⟨t,j,ht⟩ := hg.code
  exact ⟨op e t,max i j,fun x N enough => (ok ..).trans (by rw [he _ _ ((C.power x (le_max_left ..)).trans enough),
    ht _ _ ((C.power x (le_max_right ..)).trans enough)])⟩

theorem lt (hf : Number C f) (hg : Number C g) : Test C (fun x => f x<g x) :=
  compare hf hg (·<·) (fun a b => b-a) (fun _ _ _ _ => Nat.sub_pos_iff_lt)
theorem le (hf : Number C f) (hg : Number C g) : Test C (fun x => f x≤g x) :=
  compare hf hg (·≤·) leq (fun _ _ _ _ => holds_le ..)
theorem eq (hf : Number C f) (hg : Number C g) : Test C (fun x => f x=g x) :=
  compare hf hg Eq equal (fun _ _ _ _ => holds_equal ..)

end Number

namespace Test
variable {C : Context X k} {p q : X → Prop}
theorem congr (h : Test C p) (e : ∀ x, p x↔q x) : Test C q := (funext fun x => propext (e x)) ▸ h
theorem neg (h : Test C p) : Test C (fun x => ¬p x) := by
  obtain ⟨e,d,ok⟩ := h
  exact ⟨1-e,d,fun x N enough => (holds_not ..).trans (not_congr (ok x N enough))⟩
theorem and (hp : Test C p) (hq : Test C q) : Test C (fun x => p x ∧ q x) := by
  obtain ⟨e,i,he⟩ := hp; obtain ⟨t,j,ht⟩ := hq
  exact ⟨e*t,max i j,fun x N fit => (holds_and ..).trans (and_congr
    (he x N ((C.power x (le_max_left ..)).trans fit)) (ht x N ((C.power x (le_max_right ..)).trans fit)))⟩
theorem or (hp : Test C p) (hq : Test C q) : Test C (fun x => p x ∨ q x) :=
  (hp.neg.and hq.neg).neg.congr fun x => by tauto
theorem pull (hp : Test C p) (φ : Y → X) : Test (C.pull φ) (fun y => p (φ y)) := by
  obtain ⟨e,d,h⟩ := hp; exact ⟨e,d,fun y => h (φ y)⟩
end Test

theorem chooseNumber {C : Context X k} {p : X → Prop} [DecidablePred p] {f g : X → ℕ} (test : Test C p)
    (yes : Number (C.pull (Subtype.val (p := p))) (fun z => f z.val))
    (no : Number (C.pull (Subtype.val (p := fun x => ¬p x))) (fun z => g z.val)) :
    Number C (fun x => if p x then f x else g x) := by
  obtain ⟨a,i,ha⟩ := test
  obtain ⟨⟨b,hb⟩,e,j,he⟩ := yes
  obtain ⟨⟨c,hc⟩,t,k',ht⟩ := no
  refine ⟨⟨max b c,fun x => ?_⟩,⟨choose a e t,i+j+k',fun x N fit => ?_⟩⟩
  · dsimp only; split_ifs with h
    · exact (hb ⟨x,h⟩).trans (C.power x (le_max_left ..))
    · exact (hc ⟨x,h⟩).trans (C.power x (le_max_right ..))
  · change (choose a e t).eval _ _ _=_
    rw [eval_choose]
    change (if 0<C.eval a x N then _ else _)=_
    have testIff := ha x N ((C.power x (by omega : i ≤ i+j+k')).trans fit)
    by_cases h : p x
    · simp only [if_pos h,if_pos (testIff.mpr h)]
      exact he ⟨x,h⟩ N ((C.power x (by omega)).trans fit)
    · simp only [if_neg h,if_neg (fun e => h (testIff.mp e))]
      exact ht ⟨x,h⟩ N ((C.power x (by omega)).trans fit)

end Lax528502Proofs.ContextNumbers
