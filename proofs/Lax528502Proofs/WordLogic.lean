import Lax528502Proofs.WordEnumeration

set_option backward.isDefEq.respectTransparency false

namespace Lax528502Proofs.WordLogic

open WordPrograms WordEnumeration
open RuleMachine (truth)
open Classical

variable {X : Type} {src : X → Tape} {a b : X → ℕ} {p q : X → Prop}

theorem neg (h : Predicate src p) : Predicate src (fun x => ¬p x) :=
  (select h (literal src 0) (literal src 1)).congr (fun x => by by_cases t : p x <;> simp [t,truth])

theorem and (h : Predicate src p) (g : Predicate src q) : Predicate src (fun x => p x ∧ q x) :=
  (select h g (literal src 0)).congr (fun x => by by_cases t : p x <;> simp [t,truth])

theorem or (h : Predicate src p) (g : Predicate src q) : Predicate src (fun x => p x ∨ q x) :=
  (select h (literal src 1) g).congr (fun x => by by_cases t : p x <;> simp [t,truth])

theorem iffTest (h : Predicate src p) (g : Predicate src q) : Predicate src (fun x => p x ↔ q x) :=
  (or (and h g) (and (neg h) (neg g))).congr (fun x => by
    by_cases t : p x <;> by_cases u : q x <;> simp [t,u])

theorem le (h : Scalar src a) (g : Scalar src b) : Predicate src (fun x => a x≤b x) :=
  (neg (WordPrograms.compare g h)).congr (fun _ => by simp)

theorem eq (h : Scalar src a) (g : Scalar src b) : Predicate src (fun x => a x=b x) :=
  (and (le h g) (le g h)).congr (fun _ => by simp [le_antisymm_iff])

theorem propCongr (h : Predicate src p) (iff : ∀ x, p x ↔ q x) : Predicate src q :=
  h.congr (fun x => congrArg (fun v => [truth v]) (propext (iff x)))

theorem casesOn {out : X → Tape} (test : Predicate src p)
    (yes : Realizes (fun x : Subtype p => src x.val) (fun x => out x.val))
    (no : Realizes (fun x : {a : X // ¬p a} => src x.val) (fun x => out x.val)) :
    Realizes src out := by
  obtain ⟨f,hf,h⟩ := yes; obtain ⟨g,hg,k⟩ := no
  apply (branch test (show Realizes src (fun x => f (src x)) from ⟨_,hf,fun _ => rfl⟩)
    (show Realizes src (fun x => g (src x)) from ⟨_,hg,fun _ => rfl⟩)).congr
  intro x; by_cases ok : p x
  · exact (if_pos ok).trans (h ⟨x,ok⟩)
  · exact (if_neg ok).trans (k ⟨x,ok⟩)

theorem sumWords {out : X → Tape} (h : Realizes src out) : Scalar src (fun x => (out x).sum) := by
  apply h.comp; apply one _ _ (.sum (.input (.var 0)))
  intro x; let xs := out x
  change (∑ i∈Finset.range xs.length, xs.getD i 0)=xs.sum
  rw [Finset.sum_range]
  calc
    _ = ∑ i : Fin xs.length, xs[i.val] := Finset.sum_congr rfl (fun i _ => List.getD_eq_getElem _ _ i.isLt)
    _ = (List.ofFn fun i : Fin xs.length => xs[i.val]).sum := List.sum_ofFn.symm
    _ = xs.sum := by simp

theorem arrayFin (n : X → ℕ) (v : (x : X) → Fin (n x) → ℕ) (h : Number src n)
    (body : Scalar (indexed src n) (fun t => v t.1 t.2)) : Realizes src (fun x => List.ofFn (v x)) := by
  let item (x : X) (j : ℕ) := if h : j<n x then v x ⟨j,h⟩ else 0
  have calcBody : Scalar (indexed src n) (fun t => item t.1 t.2.val) :=
    body.congr (fun t => by simp [item,t.2.isLt])
  apply (array n item h calcBody).congr
  intro x; apply List.ext_getElem (by simp)
  intro i hi hi'; have lt : i<n x := by simpa using hi
  simp [item,lt]

theorem someIndex (n : X → ℕ) (v : (x : X) → Fin (n x) → Prop) (h : Number src n)
    (test : Predicate (indexed src n) (fun t => v t.1 t.2)) : Predicate src (fun x => ∃ i, v x i) := by
  let sum := sumWords (arrayFin n (fun x i => truth (v x i)) h test)
  apply propCongr (WordPrograms.compare (literal src 0) sum)
  intro x; rw [List.sum_ofFn,Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp only [Finset.mem_univ,true_and,RuleEncoding.truth_pos]

theorem allIndex (n : X → ℕ) (v : (x : X) → Fin (n x) → Prop) (h : Number src n)
    (test : Predicate (indexed src n) (fun t => v t.1 t.2)) : Predicate src (fun x => ∀ i, v x i) :=
  propCongr (neg (someIndex n (fun x i => ¬v x i) h (neg test))) (fun _ => by simp)

end Lax528502Proofs.WordLogic
