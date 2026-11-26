import Lax528502Proofs.FlatTables
import Lax528502Proofs.ReductionBoundary
import Lax528502Proofs.MatrixRead

namespace Lax528502Proofs.TableMachine

open ContextNumbers CountingTerms CountingLogic CountingOutput ListTables
open Lax759944.RamPolytime Lax759944.BinaryWordEncoding

abbrev word (_ : Unit) (v : ℕ) := v
def root {X : Type} (input : X → List ℕ) : Context X 0 := ⟨input,fun _ => Fin.elim0⟩

private def power {k : ℕ} : ℕ → Term k
  | 0 => 1
  | d+1 => power d*(.length+2)

private theorem power_value {k : ℕ} (d : ℕ) (xs : List ℕ) (N : ℕ) (η : Fin k → ℕ) :
    (power d).eval xs N η=(xs.length+2)^d := by
  induction d with
  | zero => simp [power]
  | succ d ih => simp only [power,eval_mul,eval_add,eval_num,ih,pow_succ]; rfl

def padded (d : ℕ) (xs : List ℕ) := xs.length :: (xs++List.replicate ((xs.length+2)^d) 0)
@[simp] theorem padded_len (d : ℕ) (xs : List ℕ) : (padded d xs).length=1+xs.length+(xs.length+2)^d := by
  simp [padded]; omega

private theorem padded_word (d : ℕ) (xs : List ℕ) (j : ℕ) : (padded d xs).getD (j+1) 0=xs.getD j 0 := by
  change (xs++_).getD j 0=_
  by_cases small : j<xs.length
  · exact MatrixRead.get_left _ _ _ _ small
  · have eq : j=xs.length+(j-xs.length) := by omega
    conv_lhs => rw [eq,MatrixRead.get_right]
    rw [List.getD_eq_default _ _ (by omega : xs.length≤ j)]
    simp [List.getD_eq_getElem?_getD,List.getElem?_replicate]; split_ifs <;> rfl

theorem padded_poly (d : ℕ) : RamPolytime (padded d) := by
  let c : Term 0 := 1+.length+power d
  let e : Term 1 := choose (equal (.var 0) 0) .length (.input (.var 0-1))
  have cnt (xs : List ℕ) : count c xs xs.length=1+xs.length+(xs.length+2)^d := by
    simp only [c,count,eval_add,eval_num,power_value]; rfl
  have poly := polytime c e (1+Polynomial.X+(Polynomial.X+2)^d) (fun xs => by
    simp only [cnt,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_X,Polynomial.eval_pow,Polynomial.eval_ofNat]
    gcongr <;> exact length_le_bits xs)
  convert poly using 1
  funext xs
  apply List.ext_getElem (by simp [entries,padded_len,cnt])
  intro j hj ht
  rw [@List.getElem_eq_getD _ _ _ hj 0]
  simp only [entries,List.getElem_map,List.getElem_range]
  cases j with
  | zero => simp [atIndex,e,Term.eval,padded]
  | succ j => rw [padded_word]; simp [atIndex,e,Term.eval]

/-- The padded tape keeps the old length in its first word and zero-fills
all extra addresses. Its length supplies the larger summation domain. -/
def shift : {k : ℕ} → Term k → Term k
  | _,.lit n => .lit n
  | _,.var j => .var j
  | _,.length => .input 0
  | _,.domain => .domain
  | _,.input i => .input (shift i+1)
  | _,.bin op a b => .bin op (shift a) (shift b)
  | _,.sum a => .sum (shift a)

theorem shift_value {k : ℕ} (e : Term k) (d : ℕ) (xs : List ℕ) (N : ℕ) (η : Fin k → ℕ) :
    (shift e).eval (padded d xs) N η=e.eval xs N η := by
  induction e with
  | lit | var | length | domain => rfl
  | input i ih =>
    change (padded d xs).getD ((shift i).eval (padded d xs) N η+1) 0=_
    rw [ih,padded_word]; rfl
  | bin op a b ih jh => exact congrArg₂ op.machine.apply (ih η) (jh η)
  | sum a ih => simp only [shift,Term.eval,partialSum,ih]

theorem compileWords {X : Type} {input output : X → List ℕ}
    (sizeBound : Number (root input) (fun x => (output x).length))
    (wordCode : Computes ((root input).push (fun x => (output x).length)) (fun z => (output z.1).get z.2)) :
    ∃ f : List ℕ → List ℕ, RamPolytime f ∧ ∀ x, f (input x)=output x := by
  obtain ⟨c,i,hc⟩ := sizeBound.code
  obtain ⟨e,j,he⟩ := wordCode
  obtain ⟨l,hl⟩ := sizeBound.small
  let d := i+j+l
  let countTerm := minimum (shift c) .length
  let readTerm := shift e
  let emit := fun xs : List ℕ => entries countTerm readTerm xs xs.length
  have program : RamPolytime emit := by
    apply polytime countTerm readTerm Polynomial.X
    intro xs; simp only [countTerm,count,eval_minimum,Polynomial.eval_X]
    exact (Nat.min_le_right _ xs.length).trans (length_le_bits xs)
  refine ⟨emit ∘ padded d,ReductionBoundary.compose (padded_poly d) program,?_⟩
  intro x
  let xs := input x
  let ys := padded d xs
  let C := root input
  have big (a : ℕ) (h : a≤d) : C.base x^a≤ys.length := by
    have m := C.power x h
    have v : C.base x=xs.length+2 := rfl
    rw [v] at m ⊢; rw [padded_len]; omega
  have size := hc x ys.length (big i (by dsimp [d]; omega))
  have room := (hl x).trans (big l (by dsimp [d]; omega))
  have cnt : count countTerm ys ys.length=(output x).length := by
    change (minimum (shift c) .length).eval (padded d xs) ys.length Fin.elim0=_
    rw [eval_minimum,shift_value]
    exact (min_eq_left (show c.eval xs ys.length Fin.elim0 ≤ ys.length from size.trans_le room)).trans size
  change entries countTerm readTerm ys ys.length=output x
  apply List.ext_getElem (by simp [entries,cnt])
  intro a _ ha
  simp only [entries,List.getElem_map,List.getElem_range,atIndex,readTerm]
  rw [shift_value]
  let z : Context.Index (fun x => (output x).length) := ⟨x,⟨a,ha⟩⟩
  have code := he z ys.length (big j (by dsimp [d]; omega))
  change e.eval xs ys.length (Fin.cases a Fin.elim0)=_ at code
  have env : (fun _ : Fin 1 => a)=Fin.cases a Fin.elim0 := by funext q; fin_cases q; rfl
  rw [env]; exact code

theorem compile {X : Type} {input output : X → List ℕ} (h : Table (root input) word output) :
    ∃ f : List ℕ → List ℕ, RamPolytime f ∧ ∀ x, f (input x)=output x :=
  compileWords h.size (h.cell ()).code

end Lax528502Proofs.TableMachine
