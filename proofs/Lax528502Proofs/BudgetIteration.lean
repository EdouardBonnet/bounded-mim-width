import Lax528502Proofs.WordPrograms
import Lax528502Proofs.TaggedLoop

set_option backward.isDefEq.respectTransparency false

namespace Lax528502Proofs.BudgetIteration

open Lax759944.BinaryWordEncoding Lax759944.RamPolytime Lax759944.TuringRamPolytimeEquivalence
open WordPrograms CountingOutput FinitePass BinaryBridge
open Lax434930Proofs
open scoped Classical

variable {X : Type}

private def zeros : Pass Symbol Symbol Unit :=
  ⟨(),fun _ _ => (),fun _ _ => some .separator,fun _ _ => none,fun _ => none⟩

private theorem zeros_emit (xs : List Symbol) :
    emit zeros () xs=encode (List.replicate xs.length 0) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.length_cons,List.replicate_succ]
    exact congrArg (Symbol.separator :: ·) ih

theorem bitLength (src : X → Tape) : Scalar src (fun x => bitSize (src x)) := by
  have f : RamPolytime (fun xs => List.replicate (bitSize xs) 0) :=
    (ramPolytime_iff_turingPolytime _).mpr (changeIO (polytime zeros) encode (fun _ => rfl) (fun xs => zeros_emit (encode xs)))
  exact (WordPrograms.length (show Realizes src (fun x => List.replicate (bitSize (src x)) 0) from
    ⟨_,f,fun _ => rfl⟩)).congr (fun _ => by simp)

theorem bit_append (xs ys : Tape) : bitSize (xs++ys)=bitSize xs+bitSize ys := by
  simp [bitSize,encode]

theorem polyValue {src : X → Tape} {v : X → ℕ} (h : Scalar src v) (p : Polynomial ℕ) :
    Scalar src (fun x => p.eval (v x)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact (WordPrograms.add hp hq).congr (fun x => by simp)
  | monomial n a =>
    have powers (k : ℕ) : Scalar src (fun x => v x^k) := by
      induction k with
      | zero => exact (literal src 1).congr (fun _ => by simp)
      | succ k ih => exact (mul ih h).congr (fun _ => by simp [pow_succ])
    exact (mul (literal src a) (powers n)).congr (fun _ => by simp)

theorem empty (src : X → Tape) : Realizes src (fun _ => []) :=
  (sliced (identity src) (literal src 0) (literal src 0)).congr (fun _ => by simp)

set_option genInjectivity false in
set_option genSizeOfSpec false in
private structure State where
  index : ℕ
  number : ℕ
  space : ℕ
  data : Tape

private def frame (s : State) : Tape := s.index::s.number::s.space::s.data
private def limit (space : ℕ) (xs : Tape) : Tape := if space<bitSize xs then [] else xs

private theorem limited {src : X → Tape} {v : X → ℕ} {out : X → Tape}
    (s : Scalar src v) (o : Realizes src out) : Realizes src (fun x => limit (v x) (out x)) :=
  (branch (compare s (o.comp (bitLength out))) (empty src) o).congr
    (fun x => by by_cases h : v x<bitSize (out x) <;> simp [limit,h])

private theorem fit (m : ℕ) (xs : Tape) : bitSize (limit m xs)≤m := by
  unfold limit; split_ifs with h
  · exact Nat.zero_le _
  · omega

private theorem word (src : X → Tape) (i : ℕ) : Scalar src (fun x => (src x).getD i 0) :=
  read (identity src) (literal src i)

private def init (p q : Polynomial ℕ) (xs : Tape) : State :=
  let n := Nat.min (xs.getD 0 0) (p.eval (bitSize xs))
  let m := Nat.min (xs.getD 1 0) (q.eval (bitSize xs))
  ⟨0,n,m,limit m ((xs.drop 3).take (xs.getD 2 0))⟩

private theorem beginPoly (p q : Polynomial ℕ) : RamPolytime (fun xs => frame (init p q xs)) := by
  let src : Tape → Tape := id
  let n := WordPrograms.min (word src 0) (polyValue (bitLength src) p)
  let m := WordPrograms.min (word src 1) (polyValue (bitLength src) q)
  let dat := limited m (sliced (identity src) (literal src 3) (word src 2))
  obtain ⟨f,h,eq⟩ := (literal src 0).append (n.append (m.append dat))
  exact (funext eq) ▸ h

private def advance (f : Tape → Tape) (s : State) : State :=
  {s with index := s.index+1, data := limit s.space (f (s.index::s.data))}

private theorem step {f : Tape → Tape} (hf : RamPolytime f) :
    Realizes frame (fun s => if s.index<s.number then 3::frame (advance f s) else 2::s.data) := by
  let i : Scalar frame State.index := word frame 0
  let n : Scalar frame State.number := word frame 1
  let m : Scalar frame State.space := word frame 2
  let dat : Realizes frame State.data := WordPrograms.drop (identity frame) (literal frame 3)
  let arg := i.append dat
  let result := arg.comp (show Realizes _ (fun s : State => f (s.index::s.data)) from ⟨f,hf,fun _ => rfl⟩)
  let next := (add i (literal frame 1)).append (n.append (m.append (limited m result)))
  apply (branch (compare i n) ((literal frame 3).append next) ((literal frame 2).append dat)).congr
  intro s; by_cases h : s.index<s.number <;> simp [h,frame,advance]

private def stages (f : Tape → Tape) (s : State) : ℕ → Tape
  | 0 => s.data
  | j+1 => limit s.space (f (j::stages f s j))

private theorem boundedStages (f : Tape → Tape) (s : State) (h : bitSize s.data≤s.space) (j : ℕ) :
    bitSize (stages f s j)≤s.space := by cases j with | zero => exact h | succ j => exact fit ..

private theorem size_word (n : ℕ) : n.size≤n := Nat.size_le.mpr Nat.lt_two_pow_self

/-- Every call is followed by a binary size check. Arbitrary inputs and
subroutine replies therefore preserve the polynomial resource bounds. -/
private theorem engine (p q : Polynomial ℕ) {f : Tape → Tape} (hf : RamPolytime f) :
    RamPolytime (fun xs => let s := init p q xs; stages f s s.number) := by
  obtain ⟨single,poly,eq⟩ := step hf
  apply TaggedLoop.initialized _ single _ (beginPoly p q) poly (p+1) (2*p+2*q+10)
  intro xs
  let m := bitSize xs
  let s := init p q xs
  let B := (2*p+2*q+10).eval m
  have budget : B=2*p.eval m+2*q.eval m+10 := by simp [B]
  have hn : s.number≤p.eval m := Nat.min_le_right ..
  have hs : s.space≤q.eval m := Nat.min_le_right ..
  have good : bitSize s.data≤s.space := fit ..
  let atRound (j : ℕ) : State := ⟨j,s.number,s.space,stages f s j⟩
  have size (j : ℕ) (hj : j≤s.number) : bitSize (frame (atRound j))+4≤B := by
    simp only [frame,atRound,bit_cons]
    have := boundedStages f s good j
    have := size_word j; have := size_word s.number; have := size_word s.space
    omega
  have loop (j r : ℕ) (total : j+r=s.number) :
      TaggedLoop.Trace single B (frame (atRound j)) (stages f s s.number) (r+1) := by
    induction r generalizing j with
    | zero =>
      have e : j=s.number := by omega
      subst j
      have stop := eq (atRound s.number)
      simp only [atRound,lt_self_iff_false,if_false] at stop
      apply TaggedLoop.Trace.stop stop (by exact (Nat.le_add_right _ 4).trans (size s.number le_rfl))
      rw [stop,bit_cons]; have := boundedStages f s good s.number
      change 2+1+_≤B; omega
    | succ r ih =>
      have tick := eq (atRound j)
      have lt : j<s.number := by omega
      simp only [atRound,lt,if_true] at tick
      change single (frame (atRound j))=3::frame (atRound (j+1)) at tick
      apply TaggedLoop.Trace.next tick (by have := size j lt.le; omega) _ (ih (j+1) (by omega))
      rw [tick,bit_cons]; have := size (j+1) lt
      change 2+1+_≤B; omega
  exact ⟨s.number+1,by simp; exact hn,loop 0 s.number (by simp)⟩

/-- Iterate a verified subroutine over a specified family of tapes. The
count and the sizes of the actual intermediate words are measured against
the original binary input. The compiled program is total on all tapes. -/
theorem fold {src : X → Tape} (n : X → ℕ) (row : X → ℕ → Tape)
    (counted : Scalar src n) (initial : Realizes src (fun x => row x 0))
    (body : Realizes (fun t : (x : X) × Fin (n x) => t.2.val::row t.1 t.2.val)
      (fun t => row t.1 (t.2.val+1)))
    (p q : Polynomial ℕ) (rounds : ∀ x, n x≤p.eval (bitSize (src x)))
    (space : ∀ x j, j≤n x → bitSize (row x j)≤q.eval (bitSize (src x))) :
    Realizes src (fun x => row x (n x)) := by
  obtain ⟨f,poly,ok⟩ := body
  let m (x : X) := q.eval (bitSize (src x))
  let data (x : X) := row x 0
  let tape (x : X) := n x :: m x :: (data x).length :: (data x++src x)
  let prepare : Realizes src tape := counted.append ((polyValue (bitLength src) q).append
    ((WordPrograms.length initial).append (initial.append (identity src))))
  apply prepare.comp
  refine ⟨_,engine p q poly,fun x => ?_⟩
  have big : bitSize (src x)≤bitSize (tape x) := by simp only [tape,bit_cons,bit_append]; omega
  have number := (rounds x).trans (PolynomialComposition.eval_mono p big)
  have cap : m x≤q.eval (bitSize (tape x)) := PolynomialComposition.eval_mono q big
  have initialFits : bitSize (data x)≤m x := space x 0 (Nat.zero_le _)
  have zero : init p q (tape x)=⟨0,n x,m x,data x⟩ := by
    simp [init,tape,List.getD,limit,Nat.min_eq_left number,Nat.min_eq_left cap,data,show ¬m x<bitSize (data x) by omega]
  rw [zero]
  let s : State := ⟨0,n x,m x,data x⟩
  have all (j : ℕ) (le : j≤n x) : stages f s j=row x j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have next := ok ⟨x,⟨j,le⟩⟩
      change f (j::row x j)=row x (j+1) at next
      change limit (m x) (f (j::stages f s j))=_
      rw [ih (by omega),next]
      exact if_neg (Nat.not_lt.mpr (space x (j+1) le))
  exact all _ le_rfl

end Lax528502Proofs.BudgetIteration
