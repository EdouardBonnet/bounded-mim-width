import Lax528502Proofs.BinaryBridge

set_option backward.isDefEq.respectTransparency false

namespace Lax528502Proofs.WordParsing

open Lax759944.BinaryWordEncoding Lax528502.ColoringInstances Lax528502Proofs.FinitePass

def digit (b : Bool) : Symbol := if b then .one else .zero
def value (bs : List Bool) := bs.foldr Nat.bit 0
def Good (bs : List Bool) := bs = [] ∨ bs.getLast? = some true

theorem value_bits (n : ℕ) : value n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h]
    exact congrArg (Nat.bit b) ih

theorem bits_good (n : ℕ) : Good n.bits := by
  induction n using Nat.binaryRec' with
  | zero => exact .inl rfl
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h]
    apply Or.inr
    rcases ih with empty | last
    · have eq : n = 0 := (value_bits n).symm.trans (by rw [empty]; rfl)
      simp [empty,h eq]
    · cases eq : n.bits with
      | nil => simp [eq] at last
      | cons a as => simpa [eq] using last

theorem bits_value {bs : List Bool} (good : Good bs) : (value bs).bits = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have last := good.resolve_left (List.cons_ne_nil b bs)
    cases bs with
    | nil =>
      have hb : b = true := by simpa using last
      subst b; rfl
    | cons a as =>
      have tailGood : Good (a::as) := Or.inr (by simpa using last)
      have tail := ih tailGood
      have nz : value (a::as) ≠ 0 := by intro z; rw [z,Nat.zero_bits] at tail; cases tail
      change (Nat.bit b (value (a::as))).bits = _
      rw [Nat.bits_append_bit _ _ (fun eq => (nz eq).elim),tail]

def popDigit (a : Symbol) (tail : ℕ × List ℕ) : ℕ × List ℕ :=
  match a with
  | .separator => (0,tail.1 :: tail.2)
  | .zero => (Nat.bit false tail.1,tail.2)
  | .one => (Nat.bit true tail.1,tail.2)

def unwords (xs : List Symbol) := (xs.foldr popDigit (0,[])).2

theorem digit_fold (ds : List Bool) (n : ℕ) (xs : List ℕ) :
    (ds.map digit).foldr popDigit (n,xs) = (ds.foldr Nat.bit n,xs) := by
  induction ds with
  | nil => rfl
  | cons b ds ih => cases b <;> simp [digit,popDigit,ih]

theorem unwords_encode (xs : List ℕ) : unwords (encode xs) = xs := by
  suffices pair : (encode xs).foldr popDigit (0,[]) = (0,xs) from congrArg Prod.snd pair
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (encodeNat a++encode xs).foldr popDigit (0,[]) = _
    rw [List.foldr_append,ih]
    change popDigit .separator ((a.bits.map digit).foldr popDigit (0,xs)) = _
    rw [digit_fold]; change (0,value a.bits :: xs) = _
    rw [value_bits]

set_option genSizeOfSpec false in
inductive Mode | start | ready | zero | bad deriving DecidableEq, Inhabited

instance : Fintype Mode := Fintype.ofSurjective (fun i : Fin 4 => Mode.ofNat i) fun m =>
  ⟨⟨m.ctorIdx, by cases m <;> decide⟩, m.ofNat_ctorIdx⟩

def next : Mode → Symbol → Mode
  | .bad,_ => .bad
  | .start,.separator | .ready,.separator => .ready
  | .start,_ | .zero,.separator => .bad
  | _,.zero => .zero
  | _,.one => .ready

def accepts : Mode → Bool
  | .start | .ready => true
  | _ => false

def chunk (ws : List ℕ) (ds : List Bool) := encode ws ++ .separator :: ds.map digit

private def Shape : Mode → List Symbol → Prop
  | .start,xs => xs = []
  | .ready,xs => ∃ ws ds, xs = chunk ws ds ∧ Good ds
  | .zero,xs => ∃ ws ds, xs = chunk ws ds ∧ ds.getLast? = some false
  | .bad,_ => True

private theorem commit {ds : List Bool} (h : Good ds) (ws : List ℕ) :
    chunk ws ds = encode (ws++[value ds]) := by
  simp [chunk,encode,encodeNat,digit,bits_value h]

private theorem extend (s : Mode) (xs : List Symbol) (a : Symbol) (h : Shape s xs) :
    Shape (next s a) (xs++[a]) := by
  have push (ws : List ℕ) (ds : List Bool) (b : Bool) : chunk ws ds ++ [digit b] = chunk ws (ds++[b]) := by
    simp [chunk,List.append_assoc]
  cases s with
  | start =>
    obtain rfl : xs = [] := h
    cases a <;> first | trivial | exact ⟨[],[],rfl,Or.inl rfl⟩
  | bad => cases a <;> trivial
  | ready =>
    obtain ⟨ws,ds,rfl,good⟩ := h
    cases a with
    | separator => exact ⟨ws++[value ds],[],by rw [commit good]; rfl,Or.inl rfl⟩
    | zero => exact ⟨ws,ds++[false],push ws ds false,by simp⟩
    | one => exact ⟨ws,ds++[true],push ws ds true,Or.inr (by simp)⟩
  | zero =>
    obtain ⟨ws,ds,rfl,_⟩ := h
    cases a with
    | separator => trivial
    | zero => exact ⟨ws,ds++[false],push ws ds false,by simp⟩
    | one => exact ⟨ws,ds++[true],push ws ds true,Or.inr (by simp)⟩

private theorem shape (xs : List Symbol) : Shape (xs.foldl next .start) xs := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs a ih => simpa using extend _ xs a ih

private theorem read_digits (ds : List Bool) (s : Mode) (initial : s = .ready ∨ s = .zero) :
    (ds.map digit).foldl next s = (ds.getLast?.map (fun b => if b then Mode.ready else .zero)).getD s := by
  induction ds using List.reverseRecOn with
  | nil => rfl
  | append_singleton ds b ih =>
    simp only [List.map_append,List.map_singleton,List.foldl_append,List.foldl_cons,List.foldl_nil,ih]
    rw [List.getLast?_concat]
    cases h : ds.getLast? with
    | none => rcases initial with rfl | rfl <;> cases b <;> rfl
    | some c => cases c <;> cases b <;> rfl

theorem accepted_encode (xs : List ℕ) : accepts ((encode xs).foldl next .start) = true := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs a ih =>
    let s := (encode xs).foldl next .start
    have sep : next s .separator = .ready := by
      change accepts s = true at ih
      cases h : s <;> rw [h] at ih <;> first | rfl | cases ih
    change accepts (((xs++[a]).flatMap encodeNat).foldl next .start) = true
    rw [List.flatMap_append,List.foldl_append]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,encodeNat,List.foldl_cons]
    change accepts ((a.bits.map digit).foldl next (next s .separator)) = true
    rw [sep,read_digits _ _ (.inl rfl)]
    rcases bits_good a with empty | last
    · rw [empty]; rfl
    · rw [last]; rfl

theorem encode_of_accepted {xs : List Symbol} (h : accepts (xs.foldl next .start) = true) :
    encode (unwords xs) = xs := by
  have inv := shape xs
  suffices hex : ∃ ws, xs = encode ws by
    obtain ⟨ws,rfl⟩ := hex
    rw [unwords_encode]
  cases state : xs.foldl next .start <;> rw [state] at inv h
  · exact ⟨[],inv⟩
  · obtain ⟨ws,ds,rfl,good⟩ := inv
    exact ⟨_,commit good ws⟩
  · cases h
  · cases h

end Lax528502Proofs.WordParsing
