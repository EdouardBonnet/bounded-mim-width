import Lax528502Proofs.WordParsing

namespace Lax528502Proofs.BitParsing

open Lax759944.BinaryWordEncoding Lax528502.ColoringInstances Lax434930.PolynomialTime
open FinitePass WordParsing BinaryBridge

/-- Decode pairs beginning with 0, and single-bit separators. The flag
records an incomplete final pair. -/
def lex : Word → List Symbol × Bool
  | [] => ([],false)
  | true::xs => let z := lex xs; (.separator::z.1,z.2)
  | [false] => ([],true)
  | false::b::xs => let z := lex xs; (digit b::z.1,z.2)

theorem lex_codes (ss : List Symbol) : lex (ss.flatMap SymbolTransfer.bits) = (ss,false) := by
  induction ss with
  | nil => rfl
  | cons a ss ih => cases a <;> simp [List.flatMap_cons,SymbolTransfer.bits,lex,ih,digit]

theorem codes_lex : ∀ x : Word, (lex x).2 = false → (lex x).1.flatMap SymbolTransfer.bits = x
  | [],_ => rfl
  | true::xs,h => congrArg (true :: ·) (codes_lex xs h)
  | [false],h => by cases h
  | false::b::xs,h => by
    have rest := codes_lex xs h
    cases b <;> simpa [lex,digit,SymbolTransfer.bits] using rest

abbrev State := Bool × Mode
def initial : State := (false,.start)
def valid (s : State) := !s.1 && accepts s.2

def symbol (s : State) (b : Bool) : Option Symbol :=
  if s.1 then some (digit b) else if b then some .separator else none

def feed (s : State) (b : Bool) : State :=
  match symbol s b with
  | none => (true,s.2)
  | some a => (false,next s.2 a)

def scanning : Pass Bool Symbol State := ⟨initial,feed,symbol,fun _ _ => none,fun _ => none⟩

theorem scan_trace (m : Mode) : ∀ x : Word,
    emit scanning (false,m) x = (lex x).1 ∧
      finalState scanning (false,m) x = ((lex x).2,(lex x).1.foldl next m)
  | [] => ⟨rfl,rfl⟩
  | true::xs => by
    obtain ⟨word,state⟩ := scan_trace (next m .separator) xs
    exact ⟨congrArg (List.cons Symbol.separator) word,state⟩
  | [false] => ⟨rfl,rfl⟩
  | false::b::xs => by
    obtain ⟨word,state⟩ := scan_trace (next m (digit b)) xs
    exact ⟨congrArg (digit b :: ·) word,state⟩

def parse (xs : Word) : Option (List ℕ) :=
  let z := lex xs
  if valid (z.2,z.1.foldl next .start) then some (unwords z.1) else none

theorem binary_def (ws : List ℕ) : binary ws = (encode ws).flatMap SymbolTransfer.bits := rfl

theorem parse_binary (ws : List ℕ) : parse (binary ws) = some ws := by
  simp only [parse,binary_def,lex_codes,valid,Bool.not_false,Bool.true_and,accepted_encode,if_true,unwords_encode]

theorem parse_sound {x : Word} {ws : List ℕ} (h : parse x = some ws) : binary ws = x := by
  simp only [parse] at h
  split_ifs at h with good
  obtain rfl : unwords (lex x).1 = ws := Option.some.inj h
  have flags := Bool.and_eq_true_iff.mp good
  exact (congrArg (List.flatMap SymbolTransfer.bits) (encode_of_accepted flags.2)).trans
    (codes_lex x (by simpa using flags.1))

theorem parse_poly : FP id encode (fun x => (parse x).getD []) := by
  apply changeIO (guarded_polytime scanning valid) id (fun _ => rfl)
  intro x
  obtain ⟨raw,state⟩ := scan_trace .start x
  change (if valid (finalState scanning initial x) then emit scanning initial x else []) = _
  unfold initial; rw [state,raw]
  simp only [parse]
  split_ifs with good
  · exact (encode_of_accepted (Bool.and_eq_true_iff.mp good).2).symm
  · rfl

end Lax528502Proofs.BitParsing
