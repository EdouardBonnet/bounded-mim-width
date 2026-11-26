import Lax528502Proofs.RailArcs
import Lax528502Proofs.PathWords
import Lax429075.CookLevin

namespace Lax528502Proofs.RailMachine

open RailPaths RailNumbering SatMarks SatOccurrences CountingTerms CountingLogic CountingOutput
open Lax528502.DisjointPaths Lax528502.ColoringInstances Lax759944.BinaryWordEncoding Lax759944.RamPolytime
open Lax434930.PolynomialTime Lax429075.Reductions Polynomial

private def dimension {k : ℕ} : Term k := .length/2+1
private def pairs {k : ℕ} : Term k := dimension+dimension
private def railCount {k : ℕ} : Term k := (dimension*2)*(dimension+1)
private def order {k : ℕ} : Term k := pairs+(railCount+pairs)
private def outputLength : Term 0 := 2+order*order+pairs*2
private def row {k : ℕ} (u v : Term k) : Term k :=
  positive (FiniteQueries.compile RailArcs.query (fun name => if name="u" then u else v))
private def entry : Term 1 :=
  let j : Term 1 := .var 0
  let m := 1+order*order
  let e := j-(m+1)
  choose (equal j 0) order (choose (m-j) (row ((j-1)/order) (remainder (j-1) order))
    (choose (equal j m) pairs (choose (remainder e 2) (pairs+(railCount+e/2)) (e/2))))

def run (xs : List ℕ) := entries outputLength entry xs xs.length

private def countValue (n : ℕ) := 2+size n n*size n n+(n+n)*2
private theorem count_value (xs : List ℕ) : count outputLength xs xs.length = countValue (xs.length/2+1) := rfl

theorem polynomial : RamPolytime run := by
  let d : Polynomial ℕ := X+1
  let p := d+d
  let n := p+((d*2)*(d+1)+p)
  apply polytime outputLength entry (2+n*n+p*2)
  intro xs
  rw [count_value]
  have le := (Nat.div_le_self xs.length 2).trans (length_le_bits xs)
  simp only [n,p,d,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,Polynomial.eval_one,countValue,size,sites]
  gcongr

private theorem row_value (ts : List Tag) {k : ℕ} (u v : Term k) (η : Fin k → ℕ)
    (a b : Fin (size (slots ts) (slots ts))) [Decidable (Arc (relation ts) (number.symm a) (number.symm b))] (ua : u.eval (native ts) (native ts).length η=a.val)
    (vb : v.eval (native ts) (native ts).length η=b.val) :
    (row u v).eval (native ts) (native ts).length η = (if Arc (relation ts) (number.symm a) (number.symm b) then 1 else 0) := by
  classical
  let σ : FiniteQueries.Code k := fun name => if name="u" then u else v
  let ρ : FiniteQueries.Val := fun s => (σ s).eval (native ts) (native ts).length η
  have good := (FiniteQueries.compile_spec RailArcs.query (native ts) σ η ρ (fun _ => rfl)).trans
    (RailArcs.correct ts a b ρ (by simpa [ρ,σ] using ua) (by simpa [ρ,σ] using vb))
  change (positive (FiniteQueries.compile RailArcs.query σ)).eval _ _ _ = _
  rw [eval_positive]
  by_cases h : Arc (relation ts) (number.symm a) (number.symm b) <;> simp [show (0 < (FiniteQueries.compile RailArcs.query σ).eval (native ts) (native ts).length η) ↔ _ from good,h]

private theorem dim_value (ts : List Tag) {k : ℕ} (η : Fin k → ℕ) :
    (dimension : Term k).eval (native ts) (native ts).length η = slots ts := by
  change (native ts).length/2+1=_
  rw [native_length]; simp [slots]

private theorem order_value (ts : List Tag) {k : ℕ} (η : Fin k → ℕ) :
    (order : Term k).eval (native ts) (native ts).length η = size (slots ts) (slots ts) := by
  simp only [order,pairs,railCount,eval_add,eval_mul,eval_num,dim_value,size,sites]

private theorem emit_value (ts : List Tag) (j : ℕ) :
    atIndex entry (native ts) (native ts).length j =
      let n := size (slots ts) (slots ts)
      let m := 1+n*n
      let e := j-(m+1)
      if j=0 then n else if j<m then (row (((.var 0 : Term 1)-1)/order) (remainder (.var 0-1) order)).eval
        (native ts) (native ts).length (fun _ => j) else if j=m then slots ts+slots ts else
        if 0<e%2 then slots ts+slots ts+(sites (slots ts) (slots ts)+e/2) else e/2 := by
  simp only [entry,atIndex,eval_choose,equal_pos,eval_num,eval_add,eval_mul,eval_sub,eval_remainder,eval_div,
    Nat.sub_pos_iff_lt,order_value,pairs,railCount,dim_value]
  rfl

noncomputable def dag (ts : List Tag) := instanceOf (relation ts) (by unfold slots; omega)

theorem exact_words (ts : List Tag) : run (native ts) = PathWords.words (dag ts) := by
  classical
  let I := dag ts
  let d := slots ts
  let n := size d d
  have pairsEq : I.terminals.length = d+d := List.length_ofFn
  have sizeEq : (run (native ts)).length = 2+n*n+(d+d)*2 := by
    rw [show (run (native ts)).length = count outputLength (native ts) (native ts).length by simp [run,entries],
      count_value,native_length]
    simp [countValue,slots,d,n]
  have get (j : ℕ) (lt : j < (run (native ts)).length) :
      (run (native ts)).getD j 0 = atIndex entry (native ts) (native ts).length j := by
    have bound : j < count outputLength (native ts) (native ts).length := by simpa [run,entries] using lt
    simp [run,entries,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,bound]
  apply PathWords.assemble (I := I)
  · rw [PathWords.length,pairsEq]; exact sizeEq
  · rw [get 0 (by rw [sizeEq]; omega),emit_value]; simp; rfl
  · change (run (native ts)).getD (1+n*n) 0 = I.terminals.length
    rw [get _ (by rw [sizeEq]; omega),emit_value,pairsEq]
    simp [n,d]
  · intro a b
    have al : a.val < n := a.isLt
    have bl : b.val < n := b.isLt
    have nz : 0<n := by omega
    have ab : a.val*n+b.val < n*n := by
      have le := Nat.mul_le_mul_right n al; rw [Nat.succ_mul] at le; omega
    change (run (native ts)).getD (1+(a.val*n+b.val)) 0 = _
    rw [get _ (by rw [sizeEq]; omega),emit_value]
    have x : ¬1+(a.val*n+b.val)=0 := by omega
    have y : 1+(a.val*n+b.val)<1+n*n := by omega
    dsimp only
    rw [if_neg x,if_pos y]
    apply row_value ts _ _ _ a b
    · simp only [eval_div,eval_sub,eval_num,order_value,Term.eval]
      change (1+(a.val*n+b.val)-1)/n=a.val
      rw [Nat.add_sub_cancel_left,Nat.mul_comm a.val n,Nat.mul_add_div nz,Nat.div_eq_of_lt bl,Nat.add_zero]
    · simp only [eval_remainder,CountingLogic.eval_sub,eval_num,order_value,Term.eval]
      change (1+(a.val*n+b.val)-1)%n=b.val
      rw [Nat.add_sub_cancel_left,Nat.mul_comm a.val n,Nat.mul_add_mod,Nat.mod_eq_of_lt bl]
  · intro h side
    have hl : h.val < d+d := pairsEq ▸ h.isLt
    have lim := Nat.mul_le_mul_right 2 hl
    rw [Nat.succ_mul] at lim
    have digit := side.isLt
    have prefixLen : 2+n*n+(h.val*2+side.val) < (run (native ts)).length := by rw [sizeEq]; omega
    change (run (native ts)).getD (2+n*n+(h.val*2+side.val)) 0 = _
    rw [get _ prefixLen,emit_value]
    let t : Fin (d+d) := ⟨h.val,hl⟩
    have ends : I.terminals.get h = endpoints t := List.get_ofFn endpoints h
    rw [ends]
    let j := 2+n*n+(h.val*2+side.val)
    change (if j=0 then n else if j<1+n*n then _ else if j=1+n*n then _ else
      if 0<(j-(1+n*n+1))%2 then d+d+(sites d d+(j-(1+n*n+1))/2) else (j-(1+n*n+1))/2) = _
    have gt : 1+n*n<j := by dsimp [j]; omega
    rw [if_neg (by omega : j≠0),if_neg (by omega : ¬j<1+n*n),if_neg gt.ne',
      show j-(1+n*n+1)=h.val*2+side.val by dsimp [j]; omega]
    have div : (h.val*2+side.val)/2=h.val := by omega
    have rem : (h.val*2+side.val)%2=side.val := by omega
    rw [div,rem]
    fin_cases side <;> simp [PathWords.pairWords,t]

theorem manyOne : ManyOne Lax429075.Satisfiability.SAT language := by
  let f := fun w => (instanceOfWord w).bits
  refine ⟨f,?_,fun w => (routable_iff_sat w).symm.trans (PathWords.language_iff _).symm⟩
  obtain ⟨a⟩ := SatMarks.polynomial
  obtain ⟨b⟩ := (Lax759944.TuringRamPolytimeEquivalence.ramPolytime_iff_turingPolytime _).mp polynomial
  obtain ⟨c⟩ := BinaryBridge.output_poly
  obtain ⟨ab⟩ := SymbolComposition.comp a b
  apply BinaryBridge.changeIO (SymbolComposition.comp ab c) id (fun _ => rfl)
  intro w
  change binary (run (native (parse w))) = _
  rw [exact_words,PathWords.binary]
  rfl

end Lax528502Proofs.RailMachine
