import Lax528502Proofs.SatMarks
import Mathlib.Data.List.GetD

namespace Lax528502Proofs.SatWindows

open SatMarks Lax429075.CNF

abbrev Stream := ℕ → Tag
def read (ts : List Tag) : Stream := fun j => ts.getD j .blank
def shift (f : Stream) (p : ℕ) : Stream := fun j => f (p+j)
def prepend (tag : Tag) (f : Stream) : Stream
  | 0 => tag
  | i+1 => f i

def chunk (d : ℕ) (s : Bool) (f : Stream) : Stream := fun j =>
  if j < d then .blank else if j = d then .literal s else f (j-(d+1))

def Starts (f : Stream) (p : ℕ) := p = 0 ∨ ∃ b, f (p-1) = .literal b
def NoClause (f : Stream) (p : ℕ) := ∀ j < p, f j ≠ .clause
def MatchAt (f : Stream) (i : ℕ) (b : Bool) :=
  f (i+2) = .literal b ∧ ∀ j < i+2, f j = .blank

/-- A literal can start at the beginning of the clause or after a preceding
literal. Its unary field ends at the first subsequent sign. -/
def Has (f : Stream) (i : ℕ) (b : Bool) :=
  ∃ p, Starts f p ∧ NoClause f p ∧ MatchAt (shift f p) i b

def Accepts (f : Stream) (ρ : Assignment) :=
  ∀ h, f h = .clause → ∃ i, Has (shift f (h+1)) i (ρ i)

@[simp] theorem shift_zero (f : Stream) : shift f 0 = f := by funext i; simp [shift]
theorem shift_add (f : Stream) (a b : ℕ) : shift f (a+b) = shift (shift f a) b := by
  funext i; simp [shift,Nat.add_assoc]
@[simp] theorem shift_prepend (tag : Tag) (f : Stream) (j : ℕ) :
    shift (prepend tag f) (j+1) = shift f j := by funext i; simp [shift,Nat.succ_add,prepend]
@[simp] theorem shift_chunk (d : ℕ) (s : Bool) (f : Stream) (j : ℕ) :
    shift (chunk d s f) (d+1+j) = shift f j := by
  funext i
  simp [shift,chunk,show ¬d+1+j+i<d by omega,show d+1+j+i ≠ d by omega,
    show d+1+j+i-(d+1)=j+i by omega]

private theorem body_match (d : ℕ) (s : Bool) (f : Stream) (i : ℕ) (b : Bool) :
    MatchAt (chunk d s f) i b ↔ d=i+2 ∧ s=b := by
  constructor
  · rintro ⟨endp,quiet⟩
    rcases lt_trichotomy d (i+2) with h|rfl|h
    · have := quiet d h; simp [chunk] at this
    · simpa [chunk] using endp
    · simp [chunk,h] at endp
  · rintro ⟨rfl,rfl⟩
    exact ⟨by simp [chunk],fun j hj => by simp [chunk,hj]⟩

private theorem starts_tail (d : ℕ) (s : Bool) (f : Stream) (p : ℕ) :
    Starts (chunk d s f) (d+1+p) ↔ Starts f p := by
  cases p with
  | zero => simp [Starts,chunk]
  | succ p =>
    have a : ¬d+1+p<d := by omega
    have b : d+1+p≠d := by omega
    simp only [Starts,show d+1+(p+1)≠0 by omega,Nat.succ_ne_zero,false_or,Nat.succ_sub_one,
      show d+1+(p+1)-1=d+1+p by omega,chunk,if_neg a,if_neg b,show d+1+p-(d+1)=p by omega]

private theorem quiet_tail (d : ℕ) (s : Bool) (f : Stream) (p : ℕ) :
    NoClause (chunk d s f) (d+1+p) ↔ NoClause f p := by
  constructor
  · intro h j hj
    have := h (d+1+j) (by omega)
    simpa [chunk,show ¬ d+1+j<d by omega,show d+1+j ≠ d by omega] using this
  · intro h j hj
    rcases lt_trichotomy j d with lt|rfl|gt
    · simp [chunk,lt]
    · simp [chunk]
    · simpa [chunk,Nat.not_lt.mpr gt.le,gt.ne'] using h (j-(d+1)) (by omega)

theorem has_chunk (d : ℕ) (s : Bool) (f : Stream) (i : ℕ) (b : Bool) :
    Has (chunk d s f) i b ↔ (d=i+2 ∧ s=b) ∨ Has f i b := by
  constructor
  · rintro ⟨p,start,quiet,hit⟩
    by_cases zero : p=0
    · subst p; rw [shift_zero] at hit; exact Or.inl ((body_match ..).mp hit)
    have past : d+1 ≤ p := by
      by_contra! h
      obtain ⟨b,e⟩ := start.resolve_left zero
      simp [chunk,show p-1<d by omega] at e
    obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le past
    exact Or.inr ⟨q,(starts_tail ..).mp start,(quiet_tail ..).mp quiet,by simpa using hit⟩
  · rintro (h|⟨p,start,quiet,hit⟩)
    · exact ⟨0,Or.inl rfl,fun _ hj => by omega,by simpa using (body_match d s f i b).mpr h⟩
    · exact ⟨d+1+p,(starts_tail ..).mpr start,(quiet_tail ..).mpr quiet,by simpa using hit⟩

theorem accepts_prepend (tag : Tag) (f : Stream) (ρ : Assignment) :
    Accepts (prepend tag f) ρ ↔ (tag = .clause → ∃ i, Has f i (ρ i)) ∧ Accepts f ρ := by
  constructor
  · intro ok
    exact ⟨fun eq => by simpa using ok 0 eq,fun j hj => by simpa using ok (j+1) hj⟩
  · rintro ⟨a,b⟩ (zero|j) hj
    · simpa using a hj
    · simpa using b j hj

theorem accepts_chunk (d : ℕ) (s : Bool) (f : Stream) (ρ : Assignment) :
    Accepts (chunk d s f) ρ ↔ Accepts f ρ := by
  constructor
  · intro h j hj
    have here : chunk d s f (d+1+j) = .clause := by
      simpa [chunk,show ¬d+1+j<d by omega,show d+1+j≠d by omega] using hj
    have := h (d+1+j) here
    rwa [show d+1+j+1=d+1+(j+1) by omega,shift_chunk] at this
  · intro h j hj
    have gt : d < j := by
      by_contra! le
      rcases le.lt_or_eq with lt|rfl <;> simp_all [chunk]
    let q := j-(d+1)
    have eq : j = d+1+q := by dsimp [q]; omega
    have hq : f q = .clause := by simpa [q,chunk,gt.ne',Nat.not_lt.mpr gt.le] using hj
    rw [show j+1=d+1+(q+1) by omega,shift_chunk]
    exact h q hq

private theorem read_cons (tag : Tag) (ts : List Tag) : read (tag::ts) = prepend tag (read ts) := by
  funext j; cases j <;> rfl

private theorem read_block (l : Literal) (ts : List Tag) :
    read (litBlock l ++ ts) = chunk (l.index+2) l.positive (read ts) := by
  funext j
  simp only [litBlock,List.append_assoc,List.cons_append,List.nil_append,read,chunk]
  split_ifs with lo eq
  · rw [List.getD_append _ _ _ _ (by simpa using lo),List.getD_replicate _ lo]
  · subst j
    rw [List.getD_append_right _ _ _ _ (by simp)]
    simp
  · have lt : l.index+2<j := by omega
    rw [List.getD_append_right _ _ _ _ (by simpa using lt.le)]
    rw [List.length_replicate,show j-(l.index+2)=(j-(l.index+2+1))+1 by omega]
    rfl

private theorem no_after_blank (f : Stream) (head : f 0 = .clause) (i : ℕ) (b : Bool) :
    ¬ Has (prepend .blank f) i b := by
  rintro ⟨p,start,quiet,hit⟩
  rcases p with _|(_|p)
  · have := hit.2 1 (by omega)
    change f 0 = .blank at this; simp_all
  · obtain ⟨s,eq⟩ := start.resolve_left (by decide); cases eq
  · exact quiet 1 (by omega) head

private theorem no_quiet (i : ℕ) (b : Bool) : ¬ Has (fun _ => .blank) i b := by
  rintro ⟨_,_,_,hit⟩; cases hit.1

theorem has_clause (C : Clause) (F : Formula) (i : ℕ) (b : Bool) :
    Has (read (C.flatMap litBlock ++ .blank :: tape F)) i b ↔ (⟨i,b⟩ : Literal) ∈ C := by
  induction C with
  | nil =>
    simp only [List.flatMap_nil,List.nil_append,List.not_mem_nil,iff_false,read_cons]
    cases F with
    | nil =>
      have eq : prepend .blank (read (tape [])) = fun _ => .blank := by funext j; rcases j with _|(_|j) <;> rfl
      rw [eq]; exact no_quiet i b
    | cons C F => exact no_after_blank _ rfl i b
  | cons l C ih =>
    rw [List.flatMap_cons,List.append_assoc,read_block,has_chunk,ih,List.mem_cons]
    cases l; simp [Literal.mk.injEq,eq_comm]

private theorem accepts_body (C : Clause) (F : Formula) (ρ : Assignment) :
    Accepts (read (C.flatMap litBlock ++ .blank :: tape F)) ρ ↔ Accepts (read (tape F)) ρ := by
  induction C with
  | nil => simp [read_cons,accepts_prepend]
  | cons l C ih => rw [List.flatMap_cons,List.append_assoc,read_block,accepts_chunk,ih]

theorem accepts_tape (F : Formula) (ρ : Assignment) :
    Accepts (read (tape F)) ρ ↔ eval F ρ = true := by
  induction F with
  | nil =>
    refine ⟨fun _ => rfl,fun _ j hj => ?_⟩
    have e : read (tape []) j = .blank := by cases j <;> rfl
    simp [e] at hj
  | cons C F ih =>
    have eq : tape (C::F) = .clause :: (C.flatMap litBlock ++ .blank :: tape F) := by
      simp [tape,clauseBlock,List.append_assoc]
    rw [eq,read_cons,accepts_prepend,accepts_body,ih]
    simp only [true_implies,has_clause,eval,List.all_cons,Bool.and_eq_true,List.any_eq_true]
    apply and_congr_left; intro _
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨⟨i,ρ i⟩,hi,by cases e : ρ i <;> simp [Literal.eval,e]⟩
    · rintro ⟨⟨i,b⟩,mem,ok⟩
      have e : b=ρ i := by cases b <;> cases h : ρ i <;> simp_all [Literal.eval]
      exact ⟨i,e ▸ mem⟩

end Lax528502Proofs.SatWindows
