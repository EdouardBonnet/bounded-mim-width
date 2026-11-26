import Lax528502.ColoringInstances
import Lax528502Proofs.FinitePass
import Lax528502Proofs.SymbolComposition
import Lax759944.TuringRamPolytimeEquivalence

namespace Lax528502Proofs.BinaryBridge

open Turing Lax528502.ColoringInstances Lax759944.BinaryWordEncoding Lax759944.RamPolytime
open Lax759944.TuringRamPolytimeEquivalence Lax434930.PolynomialTime FinitePass

abbrev FP {α β A B : Type} (ea : α → List A) (eb : β → List B) (f : α → β) :=
  Nonempty (TM2ComputableInPolyTime ea eb f)

theorem changeIO {α β α' β' A B : Type} {ea : α → List A} {eb : β → List B} {f : α → β}
    {ea' : α' → List A} {eb' : β' → List B} {g : α' → β'} (h : FP ea eb f) (rep : α' → α)
    (source : ∀ a, ea (rep a) = ea' a) (target : ∀ a, eb (f (rep a)) = eb' (g a)) : FP ea' eb' g := by
  obtain ⟨m⟩ := h
  exact ⟨{ toTM2ComputableAux := m.toTM2ComputableAux
           time := m.time
           outputsFun := fun a => (source a ▸ target a ▸ m.outputsFun (rep a)) }⟩

private def toWords : Pass Bool Symbol Unit :=
  ⟨(),fun _ _ => (),fun _ _ => some .separator,fun _ b => if b then some .one else none,fun _ => none⟩

private def toBits : Pass Symbol Bool Unit :=
  ⟨(),fun _ _ => (),fun _ s => some (match s with | .separator => true | _ => false),
    fun _ s => match s with | .separator => none | .zero => some false | .one => some true,fun _ => none⟩

theorem encode_bit_words (x : Word) : emit toWords () x = encode (x.map Bool.toNat) := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    cases b <;> simp [emit,letters,toWords,encode,encodeNat] at ih ⊢ <;> exact ih

theorem binary_symbols (xs : List Symbol) : emit toBits () xs = xs.flatMap SymbolTransfer.bits := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a <;> simp [emit,letters,toBits,SymbolTransfer.bits] <;> exact ih

theorem input_poly : FP id encode (fun x : Word => x.map Bool.toNat) :=
  changeIO (polytime toWords) id (fun _ => rfl) encode_bit_words

theorem output_poly : FP encode id binary :=
  changeIO (polytime toBits) encode (fun _ => rfl) (fun xs => binary_symbols (encode xs))

/-- A native RAM whose input is one natural per input bit yields a binary
many-one transformation with the target word encoding of the paper. -/
theorem reduction_poly {f : List ℕ → List ℕ} (h : RamPolytime f) :
    FP id id (fun x : Word => binary (f (x.map Bool.toNat))) := by
  obtain ⟨a⟩ := input_poly
  obtain ⟨b⟩ := (ramPolytime_iff_turingPolytime _).mp h
  obtain ⟨c⟩ := output_poly
  obtain ⟨ab⟩ := SymbolComposition.comp a b
  exact SymbolComposition.comp (f := f ∘ (fun x : Word => x.map Bool.toNat)) (g := binary) ab c

private def readDecision : Pass Symbol Bool Bool :=
  ⟨false,fun q x => q || x == .one,fun _ _ => none,fun _ _ => none,fun q => some q⟩

theorem decision_one (b : Bool) :
    emit readDecision false (encode [b.toNat]) = Computability.encodeBool b := by cases b <;> rfl

/-- A RAM that writes the single truth bit decides the same binary language
on a polynomial-time stack machine. -/
theorem decision_from {read : Word → List ℕ} (front : FP id encode read)
    {f : List ℕ → List ℕ} (h : RamPolytime f) (v : Word → Bool)
    (correct : ∀ x, f (read x) = [(v x).toNat]) :
    FP id Computability.encodeBool v := by
  obtain ⟨a⟩ := front
  obtain ⟨b⟩ := (ramPolytime_iff_turingPolytime _).mp h
  obtain ⟨ab⟩ := SymbolComposition.comp a b
  have post : FP encode id (fun xs => emit readDecision false (encode xs)) :=
    changeIO (polytime readDecision) encode (fun _ => rfl) (fun _ => rfl)
  obtain ⟨c⟩ := post
  exact changeIO (SymbolComposition.comp ab c) id (fun _ => rfl) (fun x => by
    change emit readDecision false (encode (f (read x))) = _
    rw [correct,decision_one])

theorem decision_poly {f : List ℕ → List ℕ} (h : RamPolytime f) (v : Word → Bool)
    (correct : ∀ x, f (x.map Bool.toNat) = [(v x).toNat]) :
    FP id Computability.encodeBool v := decision_from input_poly h v correct

end Lax528502Proofs.BinaryBridge
