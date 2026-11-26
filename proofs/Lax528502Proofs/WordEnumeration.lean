import Lax528502Proofs.BudgetIteration

set_option backward.isDefEq.respectTransparency false

namespace Lax528502Proofs.WordEnumeration

open Lax759944.BinaryWordEncoding Lax759944.RamPolytime Lax759944.TuringRamPolytimeEquivalence
open Lax434930Proofs Lax218471 WordPrograms BudgetIteration CountingOutput
open scoped Classical

variable {X : Type} {src : X → Tape} {a b : X → ℕ}
abbrev Index (n : X → ℕ) := (x : X) × Fin (n x)
abbrev indexed (src : X → Tape) (n : X → ℕ) (t : Index n) := t.2.val::src t.1

def Small (src : X → Tape) (n : X → ℕ) := ∃ p : Polynomial ℕ, ∀ x, n x≤p.eval (bitSize (src x))

structure Number (src : X → Tape) (n : X → ℕ) : Prop where
  scalar : Scalar src n
  small : Small src n

namespace Number

theorem const (src : X → Tape) (v : ℕ) : Number src (fun _ => v) :=
  ⟨literal src v,Polynomial.C v,fun _ => by simp⟩

theorem length {out : X → Tape} (o : Realizes src out) : Number src (fun x => (out x).length) := by
  obtain ⟨f,h,eq⟩ := o
  obtain ⟨p,bound⟩ := Combinators.output_size ((ramPolytime_iff_turingPolytime _).mp h)
  refine ⟨WordPrograms.length ⟨_,h,eq⟩,p,fun x => (length_le_bits _).trans ?_⟩
  rw [← eq x]; exact bound (src x)

theorem add (h : Number src a) (k : Number src b) : Number src (fun x => a x+b x) := by
  obtain ⟨p,hp⟩ := h.small; obtain ⟨q,hq⟩ := k.small
  exact ⟨WordPrograms.add h.scalar k.scalar,p+q,fun x => by simpa using Nat.add_le_add (hp x) (hq x)⟩

theorem mul (h : Number src a) (k : Number src b) : Number src (fun x => a x*b x) := by
  obtain ⟨p,hp⟩ := h.small; obtain ⟨q,hq⟩ := k.small
  exact ⟨WordPrograms.mul h.scalar k.scalar,p*q,fun x => by simpa using Nat.mul_le_mul (hp x) (hq x)⟩

theorem pow (h : Number src a) (k : ℕ) : Number src (fun x => a x^k) := by
  induction k with
  | zero => simpa using const src 1
  | succ k ih => simpa only [pow_succ] using ih.mul h

theorem bound (h : Number src b) (v : Scalar src a) (le : ∀ x, a x≤b x) : Number src a := by
  obtain ⟨p,hp⟩ := h.small; exact ⟨v,p,fun x => (le x).trans (hp x)⟩

theorem recode {Y : Type} {t : Y → Tape} (h : Number src a) (φ : Y → X) (input : Realizes t (src ∘ φ)) :
    Number t (a ∘ φ) := by
  obtain ⟨p,hp⟩ := h.small
  obtain ⟨f,poly,ok⟩ := input
  obtain ⟨q,hq⟩ := Combinators.output_size ((ramPolytime_iff_turingPolytime _).mp poly)
  refine ⟨Realizes.comp ⟨f,poly,ok⟩ (h.scalar.pull φ),p.comp q,fun y => ?_⟩
  rw [Polynomial.eval_comp]; apply (hp (φ y)).trans; apply PolynomialComposition.eval_mono
  change bitSize ((src ∘ φ) y)≤_; rw [← ok y]; exact hq _

end Number

theorem prior (n : X → ℕ) : Realizes (indexed src n) (fun t => src t.1) :=
  WordPrograms.drop (identity _) (literal _ 1)

theorem index (n : X → ℕ) : Scalar (indexed src n) (fun t => t.2.val) := head (identity _)

theorem lift {out : X → Tape} (n : X → ℕ) (h : Realizes src out) :
    Realizes (indexed src n) (fun t => out t.1) := (prior n).comp (h.pull Sigma.fst)

theorem liftNumber (n : X → ℕ) (h : Number src a) : Number (indexed src n) (fun t => a t.1) := by
  obtain ⟨p,hp⟩ := h.small
  refine ⟨lift n h.scalar,p,fun t => (hp t.1).trans (PolynomialComposition.eval_mono _ ?_)⟩
  simp [indexed,bit_cons]

theorem indexNumber (h : Number src a) : Number (indexed src a) (fun t => t.2.val) :=
  (liftNumber a h).bound (index a) (fun t => t.2.isLt.le)

def pack (xs ys : Tape) : Tape := xs.length::(xs++ys)

theorem packed {raw rest : X → Tape} (r : Realizes src raw) (s : Realizes src rest) :
    Realizes src (fun x => pack (raw x) (rest x)) := (WordPrograms.length r).append (r.append s)

theorem first {raw rest : X → Tape} (r : Realizes src (fun x => pack (raw x) (rest x))) :
    Realizes src raw := by
  apply (sliced r (literal src 1) (head r)).congr
  intro x; simp [pack]

theorem rest {raw tail : X → Tape} (r : Realizes src (fun x => pack (raw x) (tail x))) :
    Realizes src tail := by
  apply (WordPrograms.drop r (add (head r) (literal src 1))).congr
  intro x; simp [pack]

private def scanned (row : X → ℕ → Tape) (x : X) (j : ℕ) := (List.range j).flatMap (row x)

private theorem snoc (row : X → ℕ → Tape) (x : X) (j : ℕ) :
    scanned row x (j+1)=scanned row x j++row x j := by simp [scanned,List.range_succ]

/-- Compute and concatenate a polynomial number of independently
programmed RAM outputs. Their word magnitudes can be arbitrary. -/
theorem flatMap (n : X → ℕ) (row : X → ℕ → Tape) (count : Number src n)
    (body : Realizes (indexed src n) (fun t => row t.1 t.2.val)) :
    Realizes src (fun x => (List.range (n x)).flatMap (row x)) := by
  let stage (x : X) (j : ℕ) := pack (src x) (scanned row x j)
  let word (t : Index n) := t.2.val::stage t.1 t.2.val
  have words : Realizes word (fun t => stage t.1 t.2.val) := WordPrograms.drop (identity word) (literal word 1)
  have raw : Realizes word (fun t => src t.1) := first words
  have old : Realizes word (fun t => scanned row t.1 t.2.val) := rest words
  have i : Scalar word (fun t => t.2.val) := head (identity word)
  have get := (i.append raw).comp body
  have step : Realizes word (fun t => stage t.1 (t.2.val+1)) :=
    (packed raw (old.append get)).congr (fun x => congrArg (pack _) (snoc row x.1 x.2.val).symm)
  have zero : Realizes src (fun x => stage x 0) := packed (identity src) (empty src)
  obtain ⟨p,hp⟩ := count.small
  obtain ⟨f,hf,done⟩ := body
  obtain ⟨q,hq⟩ := Combinators.output_size ((ramPolytime_iff_turingPolytime _).mp hf)
  let v := q.comp (p+Polynomial.X+1)
  have each (x : X) (i : ℕ) (hi : i<n x) : bitSize (row x i)≤v.eval (bitSize (src x)) := by
    have eq := done ⟨x,⟨i,hi⟩⟩
    change f (i::src x)=row x i at eq
    rw [← eq]
    apply (hq _).trans
    rw [show v=q.comp (p+Polynomial.X+1) by rfl,Polynomial.eval_comp]
    apply PolynomialComposition.eval_mono
    change bitSize (i::src x)≤(p+Polynomial.X+1).eval (bitSize (src x))
    simp only [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,bit_cons]
    have := hp x; have := Nat.size_le.mpr (Nat.lt_two_pow_self (n := i)); omega
  have storage (x : X) (j : ℕ) (le : j≤n x) : bitSize (scanned row x j)≤j*v.eval (bitSize (src x)) := by
    induction j with
    | zero => simp [scanned,bitSize,encode]
    | succ j ih =>
      rw [snoc,bit_append,Nat.succ_mul]; exact Nat.add_le_add (ih (by omega)) (each x j le)
  let room := p*v+2*Polynomial.X+2
  have fits (x : X) (j : ℕ) (hj : j≤n x) : bitSize (stage x j)≤room.eval (bitSize (src x)) := by
    simp only [stage,pack,bit_cons,bit_append,room,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]
    have bound := (storage x j hj).trans (Nat.mul_le_mul_right _ (hj.trans (hp x)))
    have len := length_le_bits (src x)
    have := Nat.size_le.mpr (Nat.lt_two_pow_self (n := (src x).length)); omega
  exact rest (fold n stage count.scalar zero step p room hp fits)

theorem array (n : X → ℕ) (row : X → ℕ → ℕ) (count : Number src n)
    (body : Scalar (indexed src n) (fun t => row t.1 t.2.val)) :
    Realizes src (fun x => (List.range (n x)).map (row x)) :=
  (flatMap n (fun x i => [row x i]) count body).congr (fun _ => List.map_eq_flatMap.symm)

end Lax528502Proofs.WordEnumeration
