import Lax528502Proofs.OptimizationTables

set_option backward.isDefEq.respectTransparency false

namespace Lax528502Proofs.OptimizationStack

open Lax528502.MimWidth WordPrograms WordEnumeration RowEncoding OptimizationTables Representatives
open Lax759944.BinaryWordEncoding CountingOutput BudgetIteration
open Lax183560.BranchDecompositions

abbrev Tree (n : ℕ) := Lax183560.BranchDecompositions.BinaryTree (Fin n)

variable {n w : ℕ}
def tokens : Tree n → List (Option (Fin n))
  | .leaf v => [some v]
  | .fork a b => none :: (tokens a++tokens b)

def number (v : Option (Fin n)) := v.elim 0 (fun v => v.val+1)

theorem tokenWords (t : Tree n) : (tokens t).map number=treeWord (Equiv.refl _) t := by
  induction t with
  | leaf v => rfl
  | fork a b ha hb => simp [tokens,treeWord,ha,hb,number]

def push : Option (Fin n) → List (Tree n) → List (Tree n)
  | some v,st => .leaf v :: st
  | none,a::b::st => .fork a b :: st
  | none,st => st

theorem parse (t : Tree n) (st : List (Tree n)) : (tokens t).foldr push st=t::st := by
  induction t generalizing st with
  | leaf => rfl
  | fork a b ha hb => simp [tokens,List.foldr_append,ha,hb,push]

noncomputable def trail (i : Instance w) (t : Tree i.n) := message t.leaves.toFinset (i.problem.rows t)

noncomputable def stack (i : Instance w) : List (Tree i.n) → Tape
  | [] => []
  | a::xs => pack (trail i a) (stack i xs)

@[simp] theorem stack_nil (i : Instance w) : stack i []=[] := rfl
@[simp] theorem stack_cons (i : Instance w) (a : Tree i.n) (xs : List (Tree i.n)) :
    stack i (a::xs)=pack (trail i a) (stack i xs) := rfl

private theorem rows_size (i : Instance w) (t : Tree i.n) : (i.problem.rows t).length ≤ i.problem.labels := by
  cases t <;> apply System.thin_size

def capacity (i : Instance w) := 4*(i.n+1)*(i.problem.labels+1)+4

private theorem boolBits (xs : Tape) (h : ∀ a∈xs, a≤1) : bitSize xs≤2*xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have bound : a.size≤1 := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (h a List.mem_cons_self)
    have tail := ih (fun b hh => h b (List.mem_cons_of_mem a hh))
    rw [bit_cons,List.length_cons]; omega

private theorem bitsRow {S : Finset (Fin n)} {v : ℕ} (h : v∈Lax528502.GraphProblems.incidence S) : v≤1 := by
  obtain ⟨i,eq⟩ := List.mem_ofFn.mp h
  change (if i∈S then 1 else 0)=v at eq
  split_ifs at eq <;> omega

private theorem fits (i : Instance w) (t : Tree i.n) : bitSize (trail i t)+(trail i t).length+1≤capacity i := by
  let S := t.leaves.toFinset
  let rows := i.problem.rows t
  have len : (table rows).length=rows.length*(i.n+1) := table_length _
  have raw := boolBits (Lax528502.GraphProblems.incidence S) (fun _ => bitsRow)
  have bits : bitSize (table rows)≤2*(table rows).length := by
    apply boolBits; intro v h
    obtain ⟨s,_,mem⟩ := List.mem_flatMap.mp h
    rcases List.mem_cons.mp mem with rfl | bit
    · omega
    · exact bitsRow bit
  have size := rows_size i t
  change rows.length ≤ i.problem.labels at size
  have lim := Nat.mul_le_mul_right (i.n+1) size
  have head : i.n.size ≤ i.n := Nat.size_le.mpr Nat.lt_two_pow_self
  have card : (Lax528502.GraphProblems.incidence S).length=i.n := List.length_ofFn
  rw [card] at raw
  change bitSize (pack (Lax528502.GraphProblems.incidence S) (table rows))+
    (pack (Lax528502.GraphProblems.incidence S) (table rows)).length+1≤_
  simp only [pack,bit_cons,bit_append,List.length_cons,List.length_append,card,capacity]
  rw [len] at bits ⊢
  nlinarith

theorem fitsStack (i : Instance w) (st : List (Tree i.n)) : bitSize (stack i st)≤st.length*capacity i := by
  induction st with
  | nil => simp [stack,bitSize,Lax759944.BinaryWordEncoding.encode]
  | cons a st ih =>
    rw [stack_cons,pack,bit_cons,bit_append,List.length_cons,Nat.succ_mul]
    have b := fits i a
    have := Nat.size_le.mpr (Nat.lt_two_pow_self (n := (trail i a).length)); omega

theorem short (xs : List (Option (Fin n))) : (xs.foldr push []).length≤xs.length := by
  induction xs with
  | nil => simp
  | cons h xs ih =>
    cases h with
    | some u => simpa [push] using ih
    | none =>
      simp only [List.foldr_cons,List.length_cons]
      cases eq : xs.foldr push [] with
      | nil => simp [push]
      | cons a as =>
        cases as with
        | nil => simp [push]
        | cons b bs => simp [eq] at ih; simp [push]; omega

variable {X Y : Type} {src : X → Tape} {I : X → Instance w} {tape : Y → Tape}
variable (E : Evaluator src I) (φ : Y → X) (orig : Realizes tape (src ∘ φ))

private def below (v : Tape) := v.drop (v.getD 0 0+1)

private theorem below_stack (i : Instance w) (st : List (Tree i.n)) :
    below (stack i st)=stack i st.tail := by cases st <;> simp [below,pack,stack]

private theorem two (i : Instance w) (st : List (Tree i.n)) :
    0<(below (stack i st)).length ↔ 2≤st.length := by
  rw [below_stack]; cases st with
  | nil => simp
  | cons a xs => cases xs <;> simp [pack]

include E orig in
theorem fork (st : (y : Y) → List (Tree (I (φ y)).n)) (s : Realizes tape (fun y => stack (I (φ y)) (st y))) :
    Realizes tape (fun y => stack (I (φ y)) (push none (st y))) := by
  let test := WordPrograms.compare (literal tape 0) (WordPrograms.length
    (WordPrograms.drop s (add (head s) (literal tape 1))))
  apply WordLogic.casesOn (WordLogic.propCongr test (fun y => two (I (φ y)) (st y)))
  · let valid := fun y : Y => 2≤(st y).length
    let firstNode (z : Subtype valid) := (st z.val)[0]'(by have := z.property; change 2≤_ at this; omega)
    let secondNode (z : Subtype valid) := (st z.val)[1]'(by have := z.property; change 2≤_ at this; omega)
    let tail (z : Subtype valid) := (st z.val).drop 2
    have split (z : Subtype valid) : st z.val=firstNode z :: secondNode z :: tail z := by
      have small : 2≤(st z.val).length := z.property
      cases h : st z.val with
      | nil => simp [h] at small
      | cons a bs => cases bs with
        | nil => simp [h] at small
        | cons b cs => simp [firstNode,secondNode,tail,h]
    have parts := (s.pull (Subtype.val : Subtype valid → Y)).congr (fun z => congrArg (stack (I (φ z.val))) (split z))
    let rest := WordEnumeration.rest parts
    let one := first parts
    let other := first rest
    let merged := OptimizationTables.join E (φ ∘ Subtype.val) (orig.pull Subtype.val) one other
    apply (packed merged (WordEnumeration.rest rest)).congr
    intro z; rw [split]; simp only [push,stack_cons,trail,BinaryTree.leaves,List.toFinset_append,System.rows,Function.comp_apply]
  · apply (s.pull Subtype.val).congr
    intro y
    have lt := y.property
    change ¬2≤(st y.val).length at lt
    change stack _ (st y.val)=stack _ (push none (st y.val))
    cases eq : st y.val with
    | nil => rfl
    | cons a xs => cases xs with
      | nil => rfl
      | cons b xs => simp [eq] at lt

include E orig in
theorem readToken (v : (y : Y) → Option (Fin (I (φ y)).n)) (tag : Scalar tape (fun y => number (v y)))
    (st : (y : Y) → List (Tree (I (φ y)).n)) (s : Realizes tape (fun y => stack (I (φ y)) (st y))) :
    Realizes tape (fun y => stack (I (φ y)) (push (v y) (st y))) := by
  have flag : Predicate tape (fun y => (v y).isSome) := by
    apply WordLogic.propCongr (WordPrograms.compare (literal tape 0) tag)
    intro y; cases v y <;> simp [number]
  apply WordLogic.casesOn flag
  · let V := {y : Y // (v y).isSome}
    let item (z : V) := (v z.val).get z.property
    have same (z : V) : v z.val=some (item z) := (Option.some_get z.property).symm
    have value : Scalar (tape ∘ (Subtype.val : V → Y)) (fun z => (item z).val) :=
      (sub (tag.pull Subtype.val) (literal _ 1)).congr (fun z => by change [number (v z.val)-1]=_; rw [same]; simp [number])
    let node := OptimizationTables.leaf E (φ ∘ Subtype.val) (orig.pull Subtype.val) item value
    apply (packed node (s.pull Subtype.val)).congr
    intro z; rw [same]; simp [push,trail,BinaryTree.leaves,System.rows]
  · apply (fork E (φ ∘ Subtype.val) (orig.pull Subtype.val) _ (s.pull Subtype.val)).congr
    intro z; have h : v z.val=none := Option.not_isSome_iff_eq_none.mp z.property
    rw [h]; rfl

end Lax528502Proofs.OptimizationStack
