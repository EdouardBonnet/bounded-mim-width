import Lax528502Proofs.BitParsing
import Lax434930.Certificates

set_option backward.isDefEq.respectTransparency false

namespace Lax528502Proofs.CertificateTape

open Lax434930.PolynomialTime Lax434930.Certificates Lax759944.BinaryWordEncoding Lax528502.ColoringInstances
open FinitePass WordParsing BitParsing BinaryBridge

/-- Odd entries encode the two lists. The unique zero marks the boundary. -/
def tag (v : ℕ) := 2*v+1
def pack (xs ys : List ℕ) := xs.map tag ++ 0 :: ys.map tag
def tagSymbol (s : Symbol) : List Symbol :=
  match s with | .separator => [.separator,.one] | s => [s]
def extra (z : Option Symbol) : Option Symbol :=
  match z with | some .separator => some .one | _ => none

private theorem map_digits (ds : List Bool) : (ds.map digit).flatMap tagSymbol = ds.map digit := by
  induction ds with
  | nil => rfl
  | cons b ds ih => cases b <;> simp [digit,tagSymbol,ih] at ih ⊢

theorem tag_words (xs : List ℕ) : (encode xs).flatMap tagSymbol = encode (xs.map tag) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (encodeNat a++encode xs).flatMap tagSymbol = encodeNat (tag a)++encode (xs.map tag)
    rw [List.flatMap_append,ih]
    congr 1
    change tagSymbol .separator ++ (a.bits.map digit).flatMap tagSymbol = .separator :: ((2*a+1).bits.map digit)
    rw [map_digits,Nat.bit1_bits]; rfl

theorem append_words (xs ys : List ℕ) : encode (pack xs ys) =
    (encode xs).flatMap tagSymbol ++ .separator :: (encode ys).flatMap tagSymbol := by
  rw [tag_words,tag_words]; simp [pack,encode,encodeNat]

set_option genInjectivity false in
set_option genSizeOfSpec false in
inductive Phase | mark (s : BitParsing.State) | payload (s : BitParsing.State) | right (leftOK : Bool) (s : BitParsing.State)
  deriving DecidableEq, Fintype, Inhabited

def pass : Pass Bool Symbol Phase where
  start := .mark initial
  next
    | .mark s,b => if b then .right (valid s) initial else .payload s
    | .payload s,b => .mark (feed s b)
    | .right ok s,b => .right ok (feed s b)
  first
    | .mark _,b => if b then some .separator else none
    | .payload s,b | .right _ s,b => symbol s b
  second
    | .mark _,_ => none
    | .payload s,b | .right _ s,b => extra (symbol s b)
  finish := fun _ => none

def acceptsPair : Phase → Bool
  | .right ok s => ok && valid s
  | _ => false

private def stateAfter (m : Mode) (x : Word) : BitParsing.State := ((lex x).2,(lex x).1.foldl WordParsing.next m)
private def escaped (x : Word) := x.flatMap fun b => [false,b]

private theorem pair_eq (x y : Word) : pair x y = escaped x ++ true::y := by
  induction x with | nil => rfl | cons b x ih => exact congrArg (fun w => false::b::w) ih

private theorem right_trace (ok : Bool) (m : Mode) : ∀ x : Word,
    emit pass (.right ok (false,m)) x = (lex x).1.flatMap tagSymbol ∧
      finalState pass (.right ok (false,m)) x = .right ok (stateAfter m x)
  | [] => ⟨rfl,rfl⟩
  | true::xs => by
    obtain ⟨word,state⟩ := right_trace ok (WordParsing.next m .separator) xs
    exact ⟨congrArg (fun w => Symbol.separator :: Symbol.one :: w) word,state⟩
  | [false] => ⟨rfl,rfl⟩
  | false::b::xs => by
    obtain ⟨word,state⟩ := right_trace ok (WordParsing.next m (digit b)) xs
    cases b <;> exact ⟨congrArg (List.cons _) word,state⟩

private theorem left_trace (m : Mode) (tail : Word) : ∀ x : Word,
    emit pass (.mark (false,m)) (escaped x++tail) =
      (lex x).1.flatMap tagSymbol ++ emit pass (.mark (stateAfter m x)) tail ∧
    finalState pass (.mark (false,m)) (escaped x++tail) = finalState pass (.mark (stateAfter m x)) tail
  | [] => ⟨rfl,rfl⟩
  | true::xs => by
    obtain ⟨word,state⟩ := left_trace (WordParsing.next m .separator) tail xs
    exact ⟨congrArg (fun w => Symbol.separator :: Symbol.one :: w) word,state⟩
  | [false] => ⟨rfl,rfl⟩
  | false::b::xs => by
    obtain ⟨word,state⟩ := left_trace (WordParsing.next m (digit b)) tail xs
    cases b <;> exact ⟨congrArg (List.cons _) word,state⟩

def unpack (x y : Word) : List ℕ :=
  match parse x,parse y with
  | some a,some b => pack a b
  | _,_ => []

theorem checked_pair (x y : Word) : guarded pass acceptsPair (pair x y) = encode (unpack x y) := by
  let l := stateAfter .start x
  let r := stateAfter .start y
  obtain ⟨lw,ls⟩ := left_trace .start (true::y) x
  obtain ⟨rw,rs⟩ := right_trace (valid l) .start y
  unfold guarded
  rw [pair_eq]
  change (if acceptsPair (finalState pass (.mark (false,.start)) _) then emit pass (.mark (false,.start)) _ else _) = _
  rw [ls,lw]
  change (if acceptsPair (finalState pass (.right (valid l) (false,.start)) y) then
    (lex x).1.flatMap tagSymbol ++ .separator :: emit pass (.right (valid l) (false,.start)) y else []) = _
  rw [rs,rw]
  change (if valid l && valid r then _ else _) = _
  have px : parse x = (if valid l then some (unwords (lex x).1) else none) := rfl
  have py : parse y = (if valid r then some (unwords (lex y).1) else none) := rfl
  cases a : valid l <;> cases b : valid r <;> simp only [a,b,Bool.false_and,Bool.true_and,Bool.false_eq_true,
    if_false,if_true,unpack,px,py,encode] <;> try rfl
  have ca := encode_of_accepted (Bool.and_eq_true_iff.mp a).2
  have cb := encode_of_accepted (Bool.and_eq_true_iff.mp b).2
  exact (by rw [append_words,ca,cb] : _ = encode (pack (unwords (lex x).1) (unwords (lex y).1)))

private theorem pair_unpair : ∀ {w x y : Word}, unpair w = some (x,y) → pair x y = w
  | [],_,_,h => by cases h
  | true::rest,_,_,h => by cases h; rfl
  | [false],_,_,h => by cases h
  | false::b::rest,x,y,h => by
    cases u : unpair rest with
    | none => simp [unpair,u] at h
    | some p =>
      rcases p with ⟨a,z⟩
      obtain ⟨rfl,rfl⟩ : b::a=x ∧ z=y := by simpa [unpair,u] using h
      exact congrArg (fun w => false::b::w) (pair_unpair u)

private theorem reject (s : BitParsing.State) : ∀ {w : Word}, unpair w = none →
    acceptsPair (finalState pass (.mark s) w) = false
  | [],_ => rfl
  | true::_,h => by cases h
  | [false],_ => rfl
  | false::b::w,h => by
    apply reject (feed s b)
    cases u : unpair w <;> simp_all [unpair]

def readPair (w : Word) := (unpair w).elim [] fun p => unpack p.1 p.2

theorem polynomial : FP id encode readPair := by
  apply changeIO (guarded_polytime pass acceptsPair) id (fun _ => rfl)
  intro w
  cases eq : unpair w with
  | none => simp [guarded,show pass.start = .mark initial from rfl,reject initial eq,readPair,eq,encode]
  | some p =>
    rcases p with ⟨x,y⟩
    change guarded pass acceptsPair w = encode (readPair w)
    rw [readPair,eq,Option.elim_some,← pair_unpair eq]
    exact checked_pair x y

end Lax528502Proofs.CertificateTape
