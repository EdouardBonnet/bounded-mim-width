import Lax528502Proofs.QueryArithmetic
import Lax528502Proofs.SatOccurrences

namespace Lax528502Proofs.SatQueries

open FiniteQueries QueryArithmetic CountingTerms CountingLogic SatOccurrences SatMarks SatWindows

private abbrev X := Expr.var
private def hi (a : Expr) := Expr.read (2*a)
private def lo (a : Expr) := Expr.read (2*a+1)
private def head (a : Expr) := (Formula.eq (hi a) 0).and (.eq (lo a) 1)
private def blank (a : Expr) := (Formula.eq (hi a) 0).and (.eq (lo a) 0)
private def signed (a s : Expr) := (Formula.eq (hi a) 1).and (.eq (lo a) s)
private def literal (a : Expr) := Formula.eq (hi a) 1

private def offset := X "head"+1
private def p := X "p"
private def q := X "q"
private def index := X "index"
private def starts := disj (.eq p 0) (literal (offset+(p-1)))
private def quiet := all "q" p (head (offset+q)).neg
private def endp := signed (offset+(p+(index+2))) (X "sign")
private def digits := all "q" (index+2) (blank (offset+(p+q)))

private def window := Formula.existsBelow "p" .len (starts.and (quiet.and (endp.and digits)))
def query := (Formula.lt 0 .len).and (disj (head (X "head")).neg window)

private def BoundedWindow (ts : List Tag) (h i : ℕ) (b : Bool) :=
  let f := shift (read ts) (h+1)
  let n := (native ts).length
  ∃ p<n, Starts f p ∧ (∀ q<min p n, f q ≠ .clause) ∧
    f (p+(i+2))=.literal b ∧ ∀ q<min (i+2) n, f (p+q)=.blank

private theorem bounded (ts : List Tag) (h i : ℕ) (b : Bool) :
    BoundedWindow ts h i b ↔ Has (shift (read ts) (h+1)) i b := by
  constructor
  · rintro ⟨p,small,start,quiet,hit,ones⟩
    have lim : h+1+(p+(i+2)) < ts.length := tag_bound (by simp) hit
    have tapeSize := native_length ts
    rw [min_eq_left small.le] at quiet
    rw [min_eq_left (by omega : i+2 ≤ (native ts).length)] at ones
    exact ⟨p,start,quiet,hit,ones⟩
  · rintro ⟨p,start,quiet,hit,ones⟩
    have lim : h+1+(p+(i+2)) < ts.length := tag_bound (by simp) hit
    have tapeSize := native_length ts
    exact ⟨p,by omega,start,fun q hq => quiet q (lt_of_lt_of_le hq (min_le_left ..)),hit,
      fun q hq => ones q (lt_of_lt_of_le hq (min_le_left ..))⟩

variable (ts : List Tag)

@[local simp] private theorem hi_val (ρ : Val) (a : Expr) :
    val (native ts) ρ (hi a) = high (read ts (val (native ts) ρ a)) :=
  (native_read ts _).1

@[local simp] private theorem lo_val (ρ : Val) (a : Expr) :
    val (native ts) ρ (lo a) = low (read ts (val (native ts) ρ a)) :=
  (native_read ts _).2

@[local simp] private theorem head_val (ρ : Val) (a : Expr) :
    holds (native ts) ρ (head a) ↔ read ts (val (native ts) ρ a)=.clause := by simp [head,head_iff]

@[local simp] private theorem blank_val (ρ : Val) (a : Expr) :
    holds (native ts) ρ (blank a) ↔ read ts (val (native ts) ρ a)=.blank := by simp [blank,blank_iff]

@[local simp] private theorem lit_val (ρ : Val) (a : Expr) :
    holds (native ts) ρ (literal a) ↔ ∃ b, read ts (val (native ts) ρ a)=.literal b := by simp [literal,literal_iff]

private theorem window_spec (ρ : Val) (b : Bool) (sg : ρ "sign" = b.toNat) :
    holds (native ts) ρ window ↔ Has (shift (read ts) (ρ "head"+1)) (ρ "index") b := by
  rw [← bounded]
  simp (config := {decide := true}) only [window,exists_value,length_value,min_self,and_value,starts,true_disj,equal_value,
    lit_val,quiet,true_all,neg_value,head_val,endp,signed,hi_val,lo_val,digits,blank_val,offset,p,q,index,
    add_value,sub_value,numeral_value,variable_value,assign,↓reduceIte,sg,sign_iff,BoundedWindow,Starts,shift]

theorem correct (ρ : Val) (b : Bool) (sg : ρ "sign" = b.toNat) :
    holds (native ts) ρ query ↔ occurs ts (ρ "head") (ρ "index") b := by
  rw [query,and_value,lt_value,numeral_value,length_value,true_disj,neg_value,head_val,variable_value,window_spec ts ρ b sg,native_length]
  simp [occurs,List.length_pos_iff_ne_nil]

def term {k : ℕ} (h i s : Term k) : Term k :=
  compile query (fun a => if a="head" then h else if a="index" then i else s)

theorem term_spec {k : ℕ} (h i s : Term k) (η : Fin k → ℕ) (b : Bool)
    (sg : s.eval (native ts) (native ts).length η = b.toNat) :
    Holds (term h i s) (native ts) (native ts).length η ↔
      occurs ts (h.eval (native ts) (native ts).length η) (i.eval (native ts) (native ts).length η) b := by
  let σ : Code k := fun a => if a="head" then h else if a="index" then i else s
  let ρ : Val := fun a => (σ a).eval (native ts) (native ts).length η
  have e := (compile_spec query (native ts) σ η ρ (fun _ => rfl)).trans
    (correct ts ρ b (by simpa [ρ,σ] using sg))
  simpa [term,σ,ρ] using e

end Lax528502Proofs.SatQueries
