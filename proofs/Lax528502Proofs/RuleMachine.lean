import Lax528502Proofs.RawTables
import Lax528502Proofs.BoundedIteration

set_option backward.isDefEq.respectTransparency false

namespace Lax528502Proofs.RuleMachine

open Lax759944.RamPolytime Lax759944.BinaryWordEncoding ContextNumbers ContextSums ListTables TableMachine TableOps
open scoped Classical

abbrev Tape := List ℕ
def header (xs : Tape) (i : ℕ) := min (xs.getD i 0) xs.length
abbrev fuel (xs : Tape) := header xs 0
abbrev order (xs : Tape) := header xs 1
abbrev target (xs : Tape) := header xs 2
def marked (xs : Tape) (i : ℕ) := 0<xs.getD (3+i) 0
def rule (xs : Tape) (h i j : ℕ) := 0<xs.getD (3+order xs+((h*order xs+i)*order xs+j)) 0

def enabled (xs : Tape) (h : ℕ) := marked xs h ∨ ∃ i j : Fin (order xs),
  marked xs i.val ∧ marked xs j.val ∧ rule xs h i.val j.val

noncomputable def truth (p : Prop) : ℕ := if p then 1 else 0

noncomputable def cell (xs : Tape) (i : ℕ) :=
  if i=0 then fuel xs-1 else if i=1 then order xs else if i=2 then target xs
  else if i<3+order xs then truth (enabled xs (i-3)) else truth (0<xs.getD i 0)

noncomputable def advance (xs : Tape) := (List.range xs.length).map (cell xs)
noncomputable def answer (xs : Tape) := [truth (marked xs (target xs))]
noncomputable abbrev tick := BoundedIteration.tagged fuel advance answer
noncomputable abbrev solve := BoundedIteration.result fuel advance answer

variable {X : Type} {k : ℕ} {C : Context X k} {i j h : X → ℕ}

theorem headerNum (C : Context X k) (a : ℕ) : Number C (fun z => header (C.tape z) a) :=
  RawTables.capped (Number.const C a) (Number.length C)
theorem markedTest (a : Number C i) : Test C (fun z => marked (C.tape z) (i z)) :=
  RawTables.positive ((Number.const C 3).add a)

theorem ruleTest (c : Number C h) (a : Number C i) (b : Number C j) :
    Test C (fun z => rule (C.tape z) (h z) (i z) (j z)) := by
  let n := headerNum C 1
  exact RawTables.positive (((Number.const C 3).add n).add ((((c.mul n).add a).mul n).add b))

theorem enabledTest (c : Number C h) : Test C (fun z => enabled (C.tape z) (h z)) := by
  let n := headerNum C 1
  let b (z : X) := order (C.tape z)
  let len (z : Context.Index b) := b z.1
  let i := (Number.index n.small).lift len
  let j := Number.index (n.lift b).small
  exact (markedTest c).or (existsIndex n (existsIndex (n.lift b)
    ((markedTest i).and ((markedTest j).and (ruleTest ((c.lift b).lift len) i j)))))

theorem truthNum {p : X → Prop} (test : Test C p) : Number C (fun x => truth (p x)) :=
  @bit X k C p (fun _ => Classical.propDecidable _) test

theorem cellNum (idx : Number C i) : Number C (fun z => cell (C.tape z) (i z)) := by
  let n := headerNum C 1
  exact iteNumber (idx.eq (Number.const _ 0)) ((headerNum C 0).sub (Number.const _ 1))
    (iteNumber (idx.eq (Number.const _ 1)) n (iteNumber (idx.eq (Number.const _ 2)) (headerNum C 2)
      (iteNumber (idx.lt ((Number.const _ 3).add n)) (truthNum (enabledTest (idx.sub (Number.const _ 3))))
        (truthNum (RawTables.positive idx)))))

theorem tickPoly : RamPolytime tick := by
  let C := root (id : Tape → Tape)
  let t := TableOps.range (Number.length C)
  let out := TableOps.map (out := word) t cell (fun _ => cellNum (t.cell ()))
  let ans := Table.singleton (field := word) _ (fun _ => truthNum (markedTest (headerNum C 2)))
  apply RawTables.exact
  exact Table.conditional ((headerNum C 0).eq (Number.const C 0))
    ((Table.singleton (field := word) (fun _ => 2) (fun _ => Number.const _ 2)).append ans)
    ((Table.singleton (field := word) (fun _ => 3) (fun _ => Number.const _ 3)).append out)

@[simp] theorem advance_len (xs : Tape) : (advance xs).length=xs.length := by simp [advance]

theorem advance_get (xs : Tape) (i : ℕ) (bound : i<xs.length) : (advance xs).getD i 0=cell xs i := by
  simp [advance,List.getD_eq_getElem?_getD,bound]

theorem decrease (xs : Tape) : fuel (advance xs)=fuel xs-1 := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    let ys := x::xs
    change min ((advance ys).getD 0 0) (advance ys).length=fuel ys-1
    rw [advance_get _ _ (by simp [ys]),advance_len]
    simp only [cell,if_true]
    exact min_eq_left ((Nat.sub_le _ _).trans (Nat.min_le_right ..))

private theorem wordBound (xs : Tape) (i : ℕ) : cell xs i≤xs.length+1 := by
  simp only [cell,truth,header,fuel,order,target]
  split_ifs <;> omega

private theorem tapeSize (xs : Tape) (m : ℕ) (bound : ∀ v∈xs, v≤m) : bitSize xs≤xs.length*(m+1) := by
  induction xs with
  | nil => simp [bitSize,encode]
  | cons a xs ih =>
    rw [CountingOutput.bit_cons,List.length_cons,Nat.succ_mul]
    have aSmall := (Nat.size_le.mpr (Nat.lt_two_pow_self (n := a))).trans (bound a List.mem_cons_self)
    have rest := ih (fun v hv => bound v (List.mem_cons_of_mem a hv))
    omega

theorem polynomial : RamPolytime solve := by
  apply BoundedIteration.polynomial fuel advance answer tickPoly (fun _ => Nat.min_le_right ..) advance_len decrease
    (Polynomial.X*(Polynomial.X+2)+5)
  intro xs
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat]
  unfold BoundedIteration.tagged
  split_ifs
  · unfold answer truth
    split_ifs
    · exact (by decide : bitSize [2,1]≤5).trans (Nat.le_add_left ..)
    · exact (by decide : bitSize [2,0]≤5).trans (Nat.le_add_left ..)
  · rw [CountingOutput.bit_cons]
    have le := tapeSize (advance xs) (xs.length+1) (fun _ h => by
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h; exact wordBound xs i)
    rw [advance_len] at le
    change bitSize (advance xs)≤xs.length*(xs.length+2) at le
    have : (3 : ℕ).size=2 := by decide
    omega

end Lax528502Proofs.RuleMachine
