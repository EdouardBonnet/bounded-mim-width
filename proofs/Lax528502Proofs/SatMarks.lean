import Lax429075.Satisfiability
import Lax528502Proofs.BinaryBridge
import Lax434930Proofs.PolynomialComposition

set_option backward.isDefEq.respectTransparency false

namespace Lax528502Proofs.SatMarks

open Lax429075.CNF Lax429075.Encoding Lax434930.PolynomialTime FinitePass BinaryBridge

set_option genSizeOfSpec false in
inductive Tag | blank | clause | literal (sign : Bool) deriving DecidableEq, Inhabited
set_option genSizeOfSpec false in
inductive Stage | clause | literal | unary | sign | done | junk deriving DecidableEq, Fintype

def code : Tag → Word
  | .blank => [false,false]
  | .clause => [false,true]
  | .literal b => [true,b]

def next : Stage → Bool → Stage
  | .clause,true => .literal
  | .clause,false => .done
  | .literal,true => .unary
  | .literal,false => .clause
  | .unary,true => .unary
  | .unary,false => .sign
  | .sign,_ => .literal
  | .done,_ | .junk,_ => .junk

def mark : Stage → Bool → Tag
  | .clause,true => .clause
  | .sign,b => .literal b
  | _,_ => .blank

def scan : Pass Bool Bool Stage :=
  ⟨.clause,next,fun s b => (code (mark s b)).head?,fun s b => (code (mark s b))[1]?,fun _ => none⟩

def trace (s : Stage) : Word → List Tag
  | [] => []
  | b::w => mark s b :: trace (next s b) w

theorem emit_trace (s : Stage) (w : Word) : emit scan s w = (trace s w).flatMap code := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih =>
    change letters scan s b ++ emit scan (next s b) w = code (mark s b) ++ _
    rw [ih]
    congr 1
    change (code (mark s b)).head?.toList ++ (code (mark s b))[1]?.toList = _
    cases mark s b <;> rfl

def litBlock (l : Literal) : List Tag := List.replicate (l.index+2) .blank ++ [.literal l.positive]
def clauseBlock (C : Clause) : List Tag := .clause :: (C.flatMap litBlock ++ [.blank])
def tape (F : Formula) : List Tag := F.flatMap clauseBlock ++ [.blank]

private theorem run_unary (n : ℕ) (b : Bool) (w : Word) :
    trace .unary (encodeNat n ++ b::w) =
      List.replicate (n+1) .blank ++ .literal b :: trace .literal w ∧
    finalState scan .unary (encodeNat n ++ b::w) = finalState scan .literal w := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    change Tag.blank :: trace .unary (encodeNat n ++ b::w) = _ ∧ finalState scan .unary (encodeNat n ++ b::w) = _
    exact ⟨congrArg (Tag.blank :: ·) ih.1,ih.2⟩

private theorem run_clause (C : Clause) (w : Word) :
    trace .literal (encodeClause C ++ w) = C.flatMap litBlock ++ .blank :: trace .clause w ∧
    finalState scan .literal (encodeClause C ++ w) = finalState scan .clause w := by
  induction C with
  | nil => exact ⟨rfl,rfl⟩
  | cons l C ih =>
    obtain ⟨a,b⟩ := run_unary l.index l.positive (encodeClause C ++ w)
    change trace .literal (true :: ((encodeNat l.index ++ [l.positive]) ++ encodeClause C) ++ w) = _ ∧ _
    constructor
    · simp only [List.append_assoc,List.cons_append,List.nil_append,trace,mark,next] at *
      rw [a,ih.1]
      simp only [List.flatMap_cons,litBlock,List.append_assoc,List.singleton_append]
      rfl
    · change finalState scan .unary (((encodeNat l.index ++ [l.positive]) ++ encodeClause C) ++ w) = _
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using b.trans ih.2

theorem run_cnf (F : Formula) (w : Word) :
    trace .clause (encodeCNF F ++ w) = F.flatMap clauseBlock ++ .blank :: trace .done w ∧
    finalState scan .clause (encodeCNF F ++ w) = finalState scan .done w := by
  induction F with
  | nil => exact ⟨rfl,rfl⟩
  | cons C F ih =>
    obtain ⟨a,b⟩ := run_clause C (encodeCNF F ++ w)
    change Tag.clause :: trace .literal ((encodeClause C ++ encodeCNF F) ++ w) = _ ∧
      finalState scan .literal ((encodeClause C ++ encodeCNF F) ++ w) = _
    rw [List.append_assoc,a,b,ih.1,ih.2]
    simp [clauseBlock,List.append_assoc]

private def Parses (s : Stage) (w : Word) : Prop :=
  match s with
  | .clause => ∃ F, encodeCNF F = w
  | .literal => ∃ C F, encodeClause C ++ encodeCNF F = w
  | .unary => ∃ l C F, encodeLiteral l ++ (encodeClause C ++ encodeCNF F) = w
  | .sign => ∃ b C F, b :: (encodeClause C ++ encodeCNF F) = w
  | .done => w = []
  | .junk => False

private theorem step_parses (s : Stage) (b : Bool) (w : Word) (h : Parses (next s b) w) : Parses s (b::w) := by
  cases s with
  | clause =>
    cases b with
    | false => obtain rfl : w = [] := h; exact ⟨[],rfl⟩
    | true => obtain ⟨C,F,rfl⟩ := h; exact ⟨C::F,rfl⟩
  | literal =>
    cases b with
    | false => obtain ⟨F,rfl⟩ := h; exact ⟨[],F,rfl⟩
    | true =>
      obtain ⟨l,C,F,rfl⟩ := h
      exact ⟨l::C,F,by simp [encodeClause,encodeList,List.append_assoc]⟩
  | unary =>
    cases b with
    | false => obtain ⟨b,C,F,rfl⟩ := h; exact ⟨⟨0,b⟩,C,F,rfl⟩
    | true => obtain ⟨l,C,F,rfl⟩ := h; exact ⟨⟨l.index+1,l.positive⟩,C,F,by rfl⟩
  | sign => obtain ⟨C,F,rfl⟩ := h; exact ⟨b,C,F,rfl⟩
  | done | junk => cases b <;> exact False.elim h

private theorem parses_of_done (w : Word) (s : Stage) (h : finalState scan s w = .done) : Parses s w := by
  induction w generalizing s with
  | nil => obtain rfl : s = .done := h; rfl
  | cons b w ih => exact step_parses s b w (ih (next s b) h)

/-- The empty trace flags a malformed binary formula. Every valid formula,
including the empty conjunction, has a final blank symbol. -/
def parse (w : Word) : List Tag := if finalState scan .clause w = .done then trace .clause w else []

@[simp] theorem parse_cnf (F : Formula) : parse (encodeCNF F) = tape F := by
  obtain ⟨a,b⟩ := run_cnf F []
  simpa [parse,List.append_nil,finalState,trace,tape] using
    (show (if finalState scan .clause (encodeCNF F ++ []) = .done then trace .clause (encodeCNF F ++ []) else []) = _ from
      by rw [a,b]; rfl)

theorem parse_cases (w : Word) :
    (∃ F, encodeCNF F = w ∧ parse w = tape F) ∨ (parse w = [] ∧ ¬ ∃ F, encodeCNF F = w) := by
  by_cases good : finalState scan .clause w = .done
  · obtain ⟨F,rfl⟩ := parses_of_done w .clause good
    exact Or.inl ⟨F,rfl,parse_cnf F⟩
  · refine Or.inr ⟨by simp [parse,good],?_⟩
    rintro ⟨F,rfl⟩
    have h := (run_cnf F []).2
    exact good (by simpa [finalState] using h)

def native (ts : List Tag) : List ℕ := (ts.flatMap code).map Bool.toNat

theorem polynomial : FP id Lax759944.BinaryWordEncoding.encode (fun w => native (parse w)) := by
  have pass : FP id id (fun w => (parse w).flatMap code) := by
    apply changeIO (guarded_polytime scan (fun s => decide (s = .done))) id (fun _ => rfl)
    intro w
    change (if decide (finalState scan .clause w = .done) then emit scan .clause w else []) = _
    by_cases good : finalState scan .clause w = .done <;> simp [parse,good,emit_trace]
  obtain ⟨a⟩ := pass
  obtain ⟨b⟩ := input_poly
  exact Lax434930Proofs.PolynomialComposition.comp a b

end Lax528502Proofs.SatMarks
