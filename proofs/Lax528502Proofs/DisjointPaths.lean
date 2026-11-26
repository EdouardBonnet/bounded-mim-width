import Lax528502Proofs.PathFormatQuery
import Lax528502Proofs.CertificateLength
import Lax528502Proofs.RailMachine
import Lax218471.Combinators

namespace Lax528502Proofs.DisjointPaths

open Lax528502.DisjointPaths Lax528502.ColoringInstances Lax434930.PolynomialTime
open Lax434930.NondeterministicPolynomialTime Lax434930.Certificates Lax429075.Reductions
open FiniteQueries QueryArithmetic PathSchema PathFormatQuery PathCertificate CertificateTape

private def cut := Expr.sum "position" ((1-Expr.read (V "position"))*V "position")
private def data (a : Expr) := (1-(1-(cut-a)))*(Expr.read a/2)
private def owner (a : Expr) := Expr.read (cut+1+a)/2

private def test :=
  (le 2 .len).and ((le (n data) .len).and ((le (m data) .len).and
    ((Formula.eq cut (bytes data)).and ((Formula.eq .len (cut+1+n data)).and
      ((format data).and (owned data owner))))))

private theorem cut_val (xs : List ℕ) (ρ : Val) : val xs ρ cut=split xs := by
  simp only [cut,val,CountingTerms.partialSum,split]
  rfl

private theorem data_val (xs : List ℕ) : Reads xs data (front xs) := by
  intro ρ a
  simp (config := {implicitDefEqProofs := false}) only [data,mul_value,sub_value,numeral_value,cut_val,div_value,read_value,front,ColoringFields.field]
  split_ifs with small
  · rw [show 1-(1-(split xs-val xs ρ a))=1 by omega,one_mul]
  · rw [show split xs-val xs ρ a=0 by omega]; simp

private theorem owner_val (xs : List ℕ) : Reads xs owner (label xs) := by
  intro ρ a
  simp (config := {implicitDefEqProofs := false}) only [owner,div_value,read_value,add_value,cut_val,numeral_value,label,ColoringFields.field]

private theorem test_spec (xs : List ℕ) (ρ : Val) : holds xs ρ test ↔ PathCertificate.Valid xs := by
  let f := front xs
  have F := data_val xs
  simp only [test,and_value,le_val,numeral_value,length_value,n_val xs data _ F,m_val xs data _ F,
    equal_value,cut_val,bytes_val xs data _ F,add_value]
  by_cases dt : 2≤xs.length
  · by_cases nt : order (front xs)≤xs.length
    · by_cases mt : count (front xs)≤xs.length
      · simp only [dt,nt,mt,true_and,format_spec xs data _ F _ nt mt dt,
          owned_spec xs data _ F owner _ (owner_val xs) _ nt mt]
        exact ⟨fun ⟨s,l,w,c⟩ => ⟨dt,nt,mt,s,l,w,c⟩,fun h => ⟨h.boundary,h.sizeEq,h.schema,h.ownership⟩⟩
      · exact iff_of_false (fun h => mt h.2.2.1) (fun h => mt h.countFit)
    · exact iff_of_false (fun h => nt h.2.1) (fun h => nt h.orderFit)
  · exact iff_of_false (fun h => dt h.1) (fun h => dt h.twoFit)

private def verifier : Language := {w | PathCertificate.Valid (readPair w)}

private theorem inP : verifier ∈ P := by
  classical
  let verdict (w : Word) := decide (PathCertificate.Valid (readPair w))
  refine ⟨verdict,fun w => by simp [verdict,verifier],BinaryBridge.decision_from CertificateTape.polynomial
    (bit_poly test) verdict ?_⟩
  intro w
  rw [bit_value,test_spec]
  by_cases h : PathCertificate.Valid (readPair w) <;> simp [verdict,h]

private theorem membership : language ∈ NP := by
  refine ⟨verifier,inP,2*Polynomial.X*(Polynomial.X+2),?_⟩
  intro x
  constructor
  · rintro ⟨I,rfl,yes⟩
    obtain ⟨f,bound,routes⟩ := PathOwners.complete I yes
    let cs := List.ofFn f
    have lower := CertificateLength.binary_lower (PathWords.words I)
    rw [PathWords.binary,PathWords.length] at lower
    have dim := Nat.le_mul_self I.n
    have nle : I.n≤I.bits.length := by omega
    have mle : I.terminals.length≤I.bits.length := by omega
    have len := CertificateLength.binary_upper cs (I.terminals.length+1) (fun v hv => by
      obtain ⟨u,rfl⟩ := List.mem_ofFn.mp hv; exact Nat.lt_succ_of_le (bound u))
    refine ⟨binary cs,?_,?_⟩
    · simp only [cs,List.length_ofFn] at len
      simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]
      rw [Nat.mul_assoc]; exact len.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul nle (by omega)))
    · change PathCertificate.Valid (readPair (pair I.bits (binary cs)))
      rw [← PathWords.binary,readPair,unpair_pair]
      change PathCertificate.Valid (unpack (binary (PathWords.words I)) (binary cs))
      rw [unpack,BitParsing.parse_binary,BitParsing.parse_binary]
      exact PathCertificate.complete I f routes
  · rintro ⟨y,_,h⟩
    change PathCertificate.Valid (readPair (pair x y)) at h
    rw [readPair,unpair_pair] at h
    change PathCertificate.Valid (unpack x y) at h
    unfold unpack at h
    cases hx : BitParsing.parse x with
    | none => rw [hx] at h; have bad := h.twoFit; contradiction
    | some ws =>
      cases hy : BitParsing.parse y with
      | none => rw [hx,hy] at h; have bad := h.twoFit; contradiction
      | some cs =>
        rw [hx,hy] at h
        obtain ⟨I,eq,yes⟩ := PathCertificate.sound ws cs h
        exact ⟨I,(PathWords.binary I).symm.trans ((congrArg binary eq).trans (BitParsing.parse_sound hx)),yes⟩

/--
---
conclusion: Lax528502.DisjointPaths.np_complete
---
Reduce archive CNF satisfiability to disjoint paths. Each variable path
occupies one rail, and each clause must visit a literal on an unused rail.
For membership, give one path label per vertex. The verifier checks
successors against the directed adjacency matrix and the topological order.
-/
theorem np_complete : NPComplete language := by
  refine ⟨membership,?_⟩
  intro A hA
  obtain ⟨f,hf,corr⟩ := Lax429075.CookLevin.np_complete.2 A hA
  obtain ⟨g,hg,corr'⟩ := RailMachine.manyOne
  exact ⟨g ∘ f,Lax218471.Combinators.comp hf hg,fun x => (corr x).trans (corr' (f x))⟩

end Lax528502Proofs.DisjointPaths
