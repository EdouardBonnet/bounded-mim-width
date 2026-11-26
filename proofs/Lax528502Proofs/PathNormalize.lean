import Lax528502Proofs.ReductionBoundary
import Lax528502.ColoringReduction

namespace Lax528502Proofs.PathNormalize

open Lax528502 Lax528502.DisjointPaths Lax528502.ColoringInstances Lax434930.PolynomialTime
open Lax759944.RamPolytime Lax759944.BinaryWordEncoding
open CountingTerms CountingLogic CountingOutput FiniteQueries QueryArithmetic PathFormatQuery PathSchema
open scoped Classical

def noInstance : DisjointPaths.Instance where
  n := 2
  arc _ _ := False
  forward _ _ h := h.elim
  terminals := [(0,1)]
  nonempty := by decide
  distinct := by decide

theorem no_path : ¬noInstance.Routable := by
  rintro ⟨p,ends,_⟩
  let first : Fin noInstance.terminals.length := ⟨0,by decide⟩
  obtain ⟨start,stop,chain⟩ := ends first
  rcases PathOwners.next_edge (p first) stop (List.mem_of_mem_head? start) chain with eq|⟨_,_,impossible⟩
  · exact (by decide : (0 : Fin 2)≠1) eq
  · exact impossible

private def atWord : Reader := .read
private def good : Formula :=
  (le 2 .len).and ((le (n atWord) .len).and ((le (m atWord) .len).and ((Formula.eq .len (bytes atWord)).and (format atWord))))

private theorem accepted (xs : List ℕ) : holds xs (fun _ => 0) good ↔ ∃ I, xs=PathWords.words I := by
  let f := fun i => xs.getD i 0
  have reads : Reads xs atWord f := fun _ _ => rfl
  simp only [good,and_value,le_val,n_val xs atWord f reads,m_val xs atWord f reads,bytes_val xs atWord f reads,
    equal_value,length_value,numeral_value]
  constructor
  · rintro ⟨two,nt,mt,len,test⟩
    let S := (format_spec xs atWord f reads _ nt mt two).mp test
    exact ⟨instanceOf S,of_schema S xs len (fun _ _ => rfl)⟩
  · rintro ⟨I,rfl⟩
    have len := PathWords.length I
    have dim := Nat.le_mul_self I.n
    have nt : I.n≤(PathWords.words I).length := by omega
    have mt : I.terminals.length≤(PathWords.words I).length := by omega
    have two : 2≤(PathWords.words I).length := by omega
    change 2≤_ ∧ order (fields I)≤_ ∧ count (fields I)≤_ ∧ _=span (fields I) ∧ _
    refine ⟨two,by simpa using nt,by simpa using mt,(span_fields I).symm,?_⟩
    apply (format_spec _ atWord (fields I) (fun _ _ => rfl) _ (by simpa using nt) (by simpa using mt) two).mpr
    exact of_instance I

private def literal {k : ℕ} (idx : Term k) : List ℕ → Term k
  | [] => 0
  | v::vs => choose (equal idx 0) (.lit v) (literal (idx-1) vs)

private theorem lookup {k : ℕ} (ws : List ℕ) (idx : Term k) (xs : List ℕ) (η : Fin k → ℕ) :
    (literal idx ws).eval xs xs.length η=ws.getD (idx.eval xs xs.length η) 0 := by
  induction ws generalizing idx with
  | nil => simp [literal,List.getD]
  | cons v vs ih =>
    simp only [literal,eval_choose,equal_pos,eval_num,ih,eval_sub]
    cases eq : idx.eval xs xs.length η with
    | zero => simp [Term.eval]
    | succ j => simp [eq,List.getD_cons_succ]

private noncomputable def len : Term 0 :=
  choose (compile good (fun _ => 0)) .length (.lit (PathWords.words noInstance).length)
private noncomputable def entry : Term 1 :=
  choose (compile good (fun _ => 0)) (.input (.var 0)) (literal (.var 0) (PathWords.words noInstance))

noncomputable def normalize (xs : List ℕ) := entries len entry xs xs.length

private theorem good_test {k : ℕ} (xs : List ℕ) (η : Fin k → ℕ) :
    0<(compile good (fun _ => (0 : Term k))).eval xs xs.length η ↔ ∃ I, xs=PathWords.words I :=
  (compile_spec good xs _ η (fun _ => 0) (fun _ => rfl)).trans (accepted xs)

theorem normalization (xs : List ℕ) : normalize xs = if ∃ I, xs=PathWords.words I then xs else PathWords.words noInstance := by
  classical
  let bad := PathWords.words noInstance
  have select (t : List ℕ) : (List.range t.length).map (fun j => t.getD j 0)=t := by
    apply List.ext_getElem (by simp)
    intro i hi ht
    simp [List.getElem?_eq_getElem ht]
  change (List.range (CountingOutput.count len xs xs.length)).map (atIndex entry xs xs.length)=_
  change (List.range (CountingOutput.count len xs xs.length)).map (fun j => entry.eval xs xs.length (fun _ => j))=_
  simp only [CountingOutput.count,len,eval_choose,good_test,Term.eval,entry,lookup]
  split_ifs <;> exact select _

theorem polynomial : RamPolytime normalize := by
  apply polytime len entry (Polynomial.X+Polynomial.C (PathWords.words noInstance).length)
  intro xs
  simp only [CountingOutput.count,len,eval_choose,Term.eval,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
  have := length_le_bits xs
  split_ifs <;> omega

noncomputable def decode := normalize ∘ ReductionBoundary.parse

theorem poly_decode : RamPolytime decode := ReductionBoundary.compose ReductionBoundary.parse_poly polynomial

theorem source (I : DisjointPaths.Instance) : decode (I.bits.map Bool.toNat)=PathWords.words I := by
  classical
  rw [decode,Function.comp_apply,ReductionBoundary.parse,ReductionBoundary.bits_back,← PathWords.binary I,BitParsing.parse_binary,
    Option.getD_some,normalization,if_pos ⟨I,rfl⟩]

theorem semantics (x : Word) : ∃ I : DisjointPaths.Instance, decode (x.map Bool.toNat)=PathWords.words I ∧
    (x∈DisjointPaths.language ↔ I.Routable) := by
  classical
  by_cases h : ∃ I : DisjointPaths.Instance, I.bits=x
  · obtain ⟨I,rfl⟩ := h; exact ⟨I,source I,PathWords.language_iff I⟩
  · have reject : x∉DisjointPaths.language := fun ⟨I,e,_⟩ => h ⟨I,e⟩
    refine ⟨noInstance,?_,iff_of_false reject no_path⟩
    rw [decode,Function.comp_apply,ReductionBoundary.parse,ReductionBoundary.bits_back,normalization,if_neg]
    rintro ⟨I,e⟩
    cases scanned : BitParsing.parse x with
    | none =>
      rw [scanned] at e
      change []=I.n :: _ at e
      cases e
    | some ws =>
      rw [scanned] at e
      exact h ⟨I,(PathWords.binary I).symm.trans ((congrArg binary e.symm).trans (BitParsing.parse_sound scanned))⟩

/-- A word-RAM program for the list of output words completes the binary
reduction, including its behavior on every malformed binary input. -/
theorem reduce_of_program (build : List ℕ → List ℕ) (poly : RamPolytime build)
    (outputs : ∀ I : DisjointPaths.Instance, build (PathWords.words I)=CliqueConstruction.words I) :
    ∃ (ram : List ℕ → List ℕ) (f : Word → Word), RamPolytime ram ∧ BinaryBridge.FP id id f ∧
      (∀ I : DisjointPaths.Instance, ram (I.bits.map Bool.toNat)=CliqueConstruction.words I) ∧
      ∀ x, (∃ I : ColoringInstances.Instance, ram (x.map Bool.toNat)=I.words ∧ f x=I.bits) ∧
        (x∈DisjointPaths.language ↔ f x∈minimumColoring) := by
  let ram := build ∘ decode
  let f := fun x : Word => binary (ram (x.map Bool.toNat))
  have hp := ReductionBoundary.compose poly_decode poly
  refine ⟨ram,f,hp,BinaryBridge.reduction_poly hp,fun I => by simp only [ram,Function.comp_apply,source,outputs],?_⟩
  intro x
  obtain ⟨I,read,meaning⟩ := semantics x
  obtain ⟨J,written,answer⟩ := ColoringReduction.correct I
  have out : ram (x.map Bool.toNat)=J.words := by simp only [ram,Function.comp_apply,read,outputs,written]
  have bits : f x=J.bits := congrArg binary out
  exact ⟨⟨J,out,bits⟩,bits ▸ meaning.trans (answer.symm.trans (ReductionBoundary.target_iff J).symm)⟩

end Lax528502Proofs.PathNormalize
