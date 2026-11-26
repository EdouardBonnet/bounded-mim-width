import Lax528502Proofs.CertificateTape
import Lax528502Proofs.MatrixRead
import Lax528502Proofs.SequenceRelations

namespace Lax528502Proofs.ColoringFields

open Lax528502 Lax528502.ColoringInstances Lax528502Proofs.SequenceRelations
open Lax528502Proofs.MatrixRead Lax528502Proofs.CertificateTape

def field (xs : List ℕ) (i : ℕ) := xs.getD i 0 / 2
def palette (xs : List ℕ) := field xs 0
def order (xs : List ℕ) := field xs 1
def steps (xs : List ℕ) := field xs (2+order xs*order xs)
def span (xs : List ℕ) := 3+order xs*order xs+(steps xs+1)*(order xs*order xs)
def edge (xs : List ℕ) (a b : ℕ) := field xs (2+(a*order xs+b))
def part (xs : List ℕ) (i a b : ℕ) := field xs (3+order xs*order xs+i*(order xs*order xs)+(a*order xs+b))
def color (xs : List ℕ) (a : ℕ) := field xs (span xs+1+a)
abbrev Vertex (xs : List ℕ) := Fin (order xs)
def E (xs : List ℕ) (a b : Vertex xs) := edge xs a b = 1
def R (xs : List ℕ) (i : ℕ) (a b : Vertex xs) := part xs i a b = 1

structure Valid (xs : List ℕ) : Prop where
  orderFit : order xs ≤ xs.length
  stagesFit : steps xs+1 ≤ xs.length
  sizeEq : xs.length = span xs+1+order xs
  delimiter : xs.getD (span xs) 0 = 0
  pos : 0 < palette xs
  adjacentBits : ∀ a b : Vertex xs, edge xs a b ≤ 1
  irref : ∀ a, ¬ E xs a a
  symm : ∀ a b, E xs a b → E xs b a
  blockBits : ∀ i ≤ steps xs, ∀ a b : Vertex xs, part xs i a b ≤ 1
  start : same (R xs 0) Eq
  finish : ∀ a b, R xs (steps xs) a b
  mergeStep : ∀ i < steps xs, merges (R xs i) (R xs (i+1))
  degree : ∀ i ≤ steps xs, degreeOK (E xs) (R xs i)
  colorBound : ∀ a : Vertex xs, color xs a < palette xs
  proper : ∀ a b, E xs a b → color xs a.val ≠ color xs b.val

theorem tag_value (v : ℕ) : tag v/2 = v := by unfold tag; omega
theorem pack_length (xs ys : List ℕ) : (pack xs ys).length = xs.length+1+ys.length := by simp [pack]; omega

theorem get_tag (xs : List ℕ) (i : ℕ) (hi : i < xs.length) :
    (xs.map tag).getD i 0 = tag (xs.getD i 0) := by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]

theorem raw_entry (xs ys : List ℕ) (i : ℕ) (hi : i < xs.length) : field (pack xs ys) i = xs.getD i 0 := by
  rw [field,pack,get_left _ _ _ _ (by simpa using hi),get_tag _ _ hi,tag_value]

theorem boundary (xs ys : List ℕ) (i : ℕ) (hi : i < (pack xs ys).length) :
    (pack xs ys).getD i 0 = 0 ↔ i = xs.length := by
  by_cases left : i < xs.length
  · rw [pack,get_left _ _ _ _ (by simpa using left),get_tag xs i left]
    simp [tag,left.ne]
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (by omega : xs.length ≤ i)
    rw [hj,pack,show xs.length+j=(xs.map tag).length+j by simp,get_right]
    cases j with
    | zero => simp
    | succ j =>
      have lt : j < ys.length := by rw [pack_length] at hi; omega
      simp only [List.getD_cons_succ,get_tag _ _ lt,tag,List.length_map]; omega

theorem certificate_entry (xs ys : List ℕ) (i : ℕ) (hi : i < ys.length) :
    field (pack xs ys) (xs.length+1+i) = ys.getD i 0 := by
  rw [field,pack,show xs.length+1+i=(xs.map tag).length+(i+1) by simp; omega,get_right,List.getD_cons_succ,
    get_tag _ _ hi,tag_value]

theorem neq_empty (h : Valid []) : False := by have := h.sizeEq; simp at this; omega

end Lax528502Proofs.ColoringFields
