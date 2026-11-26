import Lax528502Proofs.BitParsing
import Lax528502Proofs.ColoringMatrices
import Lax528502Proofs.PathFormatQuery
import Lax759944.TuringRamPolytimeEquivalence
import Lax218471.Combinators

namespace Lax528502Proofs.ReductionBoundary

open Lax528502 Lax528502.DisjointPaths Lax528502.ColoringInstances Lax434930.PolynomialTime
open Lax759944.BinaryWordEncoding Lax759944.RamPolytime Lax759944.TuringRamPolytimeEquivalence
open FinitePass BinaryBridge WordParsing

theorem compose {f g : List ℕ → List ℕ} (hf : RamPolytime f) (hg : RamPolytime g) : RamPolytime (g ∘ f) := by
  exact (ramPolytime_iff_turingPolytime _).mpr (Lax218471.Combinators.comp (ea := encode) (eb := encode)
    (ec := encode) ((ramPolytime_iff_turingPolytime _).mp hf) ((ramPolytime_iff_turingPolytime _).mp hg))

private def reader : Pass Symbol Bool (Option Bool) :=
  ⟨none,fun _ s => some (match s with | .separator => false | _ => true),
    fun q s => match s with | .separator => q | _ => none,fun _ _ => none,id⟩

private theorem digits (bs : List Bool) (q : Bool) (xs : List Symbol) :
    emit reader (some q) (bs.map digit++xs)=emit reader (some (q || !bs.isEmpty)) xs := by
  induction bs generalizing q with
  | nil => simp
  | cons b bs ih =>
    cases b <;> simp [digit,emit,reader,letters] <;> simpa [reader] using ih true

private theorem nonzero (x : ℕ) : (!x.bits.isEmpty)=(x != 0) := by
  cases e : x.bits with
  | nil =>
    have z : x=0 := (value_bits x).symm.trans (by rw [e]; rfl)
    simp [z]
  | cons b bs =>
    have nz : x≠0 := by rintro rfl; cases e
    simp [nz]

private theorem read_words (xs : List ℕ) (q : Option Bool) :
    emit reader q (encode xs)=q.toList++xs.map (·!=0) := by
  induction xs generalizing q with
  | nil => simp [encode,emit,reader]
  | cons a xs ih =>
    change emit reader q (.separator :: (a.bits.map digit++encode xs))=_
    simp only [emit,reader,letters,Option.toList_none,List.append_nil]
    change q.toList++emit reader (some false) (a.bits.map digit++encode xs)=_
    rw [digits,ih]; simp [nonzero]

def parse (xs : List ℕ) := (BitParsing.parse (xs.map (·!=0))).getD []

theorem parse_poly : RamPolytime parse := by
  have bools : FP encode id (fun xs : List ℕ => xs.map (·!=0)) :=
    changeIO (polytime reader) encode (fun _ => rfl) (fun xs => read_words xs none)
  obtain ⟨a⟩ := bools; obtain ⟨b⟩ := BitParsing.parse_poly
  -- The intermediate alphabet is binary, as in the original word reduction.
  apply (ramPolytime_iff_turingPolytime _).mpr
  exact Lax434930Proofs.PolynomialComposition.comp a b

@[simp] theorem bits_back (x : Word) : (x.map Bool.toNat).map (·!=0)=x := by
  induction x with
  | nil => rfl
  | cons b x ih => cases b <;> simp [ih]

theorem binary_inj {xs ys : List ℕ} (eq : binary xs=binary ys) : xs=ys := by
  have parsed := congrArg BitParsing.parse eq
  simpa only [BitParsing.parse_binary,Option.some.injEq] using parsed

theorem coloring_answer {I J : ColoringInstances.Instance} (eq : I.words=J.words) :
    I.graph.Colorable I.colors ↔ J.graph.Colorable J.colors := by
  classical
  cases I with
  | mk n G S k hk =>
    cases J with
    | mk m H U l hl =>
      change ColoringMatrices.raw G S k=ColoringMatrices.raw H U l at eq
      obtain rfl : k=l := (ColoringMatrices.first G S k).symm.trans ((congrArg (fun a : List ℕ => a.getD 0 0) eq).trans (ColoringMatrices.first H U l))
      obtain rfl : n=m := (ColoringMatrices.second G S k).symm.trans ((congrArg (fun a : List ℕ => a.getD 1 0) eq).trans (ColoringMatrices.second H U k))
      have equal : G=H := by
        ext u v
        have h := (ColoringMatrices.edge_at G S k u v).symm.trans ((congrArg (fun a : List ℕ => a.getD (2+(u.val*n+v.val)) 0) eq).trans (ColoringMatrices.edge_at H U k u v))
        by_cases x : G.Adj u v <;> by_cases y : H.Adj u v <;> simp_all [PartitionTables.bit]
      subst H; rfl

theorem target_iff (J : ColoringInstances.Instance) : J.bits∈minimumColoring ↔ J.graph.Colorable J.colors := by
  constructor
  · rintro ⟨K,eq,yes⟩; exact (coloring_answer (binary_inj eq)).mp yes
  · exact fun yes => ⟨J,rfl,yes⟩

end Lax528502Proofs.ReductionBoundary
