import Lax528502.ColoringReduction
import Lax528502Proofs.ColoringWitness
import Lax528502Proofs.ColoringTests
import Lax528502Proofs.CertificateLength

namespace Lax528502Proofs.ColoringMembership

open Lax528502 Lax528502.ColoringInstances Lax434930.PolynomialTime
open Lax434930.NondeterministicPolynomialTime Lax434930.Certificates
open ColoringFields CertificateTape BitParsing CertificateLength

def verifier : Language := {w | Valid (readPair w)}

theorem inP : verifier ∈ P := by
  classical
  let verdict (w : Word) := decide (Valid (readPair w))
  refine ⟨verdict,fun w => by simp [verdict,verifier],BinaryBridge.decision_from polynomial
    (FiniteQueries.bit_poly ColoringTests.test) verdict ?_⟩
  intro w
  rw [FiniteQueries.bit_value,ColoringTests.correct]
  by_cases h : Valid (readPair w) <;> simp [verdict,h]

private theorem small_colors (I : Instance) (h : I.graph.Colorable I.colors) :
    ∃ colors : Fin I.n → ℕ, (∀ v, colors v < I.n) ∧ (∀ v, colors v < I.colors) ∧
      ∀ a b, I.graph.Adj a b → colors a ≠ colors b := by
  by_cases small : I.colors ≤ I.n
  · obtain ⟨c⟩ := h
    exact ⟨fun v => (c v).val,fun v => (c v).isLt.trans_le small,fun v => (c v).isLt,
      fun _ _ e eq => c.valid e (Fin.ext eq)⟩
  · exact ⟨Fin.val,Fin.isLt,fun v => v.isLt.trans_le (by omega),fun _ _ e eq => e.ne (Fin.ext eq)⟩

private theorem read_pair (x y : Word) : readPair (pair x y) = unpack x y := by
  rw [readPair,unpair_pair]; rfl

/--
---
conclusion: Lax528502.ColoringReduction.membership
---
Decode the input and certificate into native words. The verifier checks every
partition matrix, each two-part merge and every red degree, then checks the
vertex colors on all edges. Numbering the colors used by at most the order
of the graph gives a polynomial bound on certificate length.
-/
theorem membership : minimumColoring ∈ NP := by
  refine ⟨verifier,inP,2*Polynomial.X*(Polynomial.X+1),?_⟩
  intro x
  constructor
  · rintro ⟨I,rfl,h⟩
    obtain ⟨color,small,palette,proper⟩ := small_colors I h
    let cs := List.ofFn color
    have nle : I.n ≤ I.bits.length := (MatrixRead.dimensions (Equiv.refl _) I.graph I.sequence).1.trans
      ((Nat.le_succ _).trans (binary_lower I.words))
    have len := binary_upper cs I.n (fun v hv => by
      obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hv; exact small a)
    refine ⟨binary cs,?_,?_⟩
    · have fit := Nat.mul_le_mul nle (Nat.succ_le_succ nle)
      simp only [cs,List.length_ofFn] at len
      simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_one,Polynomial.eval_X]
      rw [Nat.mul_assoc]; exact len.trans (Nat.mul_le_mul_left 2 fit)
    · change Valid (readPair (pair (binary I.words) (binary cs)))
      rw [read_pair,unpack,parse_binary,parse_binary]
      exact ColoringWitness.complete I color palette proper
  · rintro ⟨y,_,witness⟩
    change Valid (readPair (pair x y)) at witness
    rw [read_pair,unpack] at witness
    cases hx : parse x with
    | none => rw [hx] at witness; exact (neq_empty witness).elim
    | some ws =>
      cases hy : parse y with
      | none => rw [hx,hy] at witness; exact (neq_empty witness).elim
      | some cs =>
        rw [hx,hy] at witness
        obtain ⟨I,eq,color⟩ := ColoringWitness.sound ws cs witness
        exact ⟨I,(congrArg binary eq).trans (parse_sound hx),color⟩

end Lax528502Proofs.ColoringMembership
