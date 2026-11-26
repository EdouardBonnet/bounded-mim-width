import Lax528502Proofs.RawTables
import Lax528502Proofs.RuleEncoding

namespace Lax528502Proofs.TestBuilders

open ContextNumbers ContextMaps ContextSums ListTables TableMachine TableOps

variable {X Y A : Type} {k l : ℕ} {C : Context X k} {D : Context Y l} {p q : X → Prop}

theorem constant (C : Context X k) (p : Prop) : Test C (fun _ => p) := by
  classical by_cases h : p
  · exact ((Number.const C 0).lt (Number.const C 1)).congr (fun _ => by simp [h])
  · exact ((Number.const C 0).lt (Number.const C 0)).congr (fun _ => by simp [h])

theorem imp (h : Test C p) (g : Test C q) : Test C (fun x => p x → q x) :=
  (h.neg.or g).congr (fun _ => by tauto)
theorem iffTest (h : Test C p) (g : Test C q) : Test C (fun x => p x ↔ q x) :=
  ((imp h g).and (imp g h)).congr (fun _ => ⟨fun a => ⟨a.1,a.2⟩,fun a => ⟨a.mp,a.mpr⟩⟩)

theorem allIndex {b : X → ℕ} {p : Context.Index b → Prop} (bound : Number C b) (test : Test (C.push b) p) :
    Test C (fun x => ∀ i, p ⟨x,i⟩) :=
  (existsIndex bound test.neg).neg.congr (fun _ => by simp)

theorem fixedExists [Fintype A] (f : X → A → Prop) (h : ∀ a, Test C (fun x => f x a)) : Test C (fun x => ∃ a, f x a) := by
  classical
  have aux (as : List A) : Test C (fun x => ∃ a∈as, f x a) := by
    induction as with
    | nil => exact (constant C False).congr (fun x => by simp)
    | cons a as ih => exact ((h a).or ih).congr (fun x => by simp)
  exact (aux (Finset.univ.toList)).congr (fun x => by simp)

theorem fixedAll [Fintype A] (f : X → A → Prop) (h : ∀ a, Test C (fun x => f x a)) : Test C (fun x => ∀ a, f x a) :=
  (fixedExists (fun x a => ¬f x a) (fun a => (h a).neg)).neg.congr (fun x => by simp)

theorem mapTest {φ : Y → X} (map : Map D C φ) (h : Test C p) : Test D (fun y => p (φ y)) := by
  classical exact ((Number.const D 0).lt (map.number (bit h))).congr (fun x => by by_cases v : p (φ x) <;> simp [v])

theorem pow {f : X → ℕ} (h : Number C f) (e : ℕ) : Number C (fun x => f x^e) := by
  induction e with
  | zero => exact (Number.const _ 1).congr (fun x => (pow_zero _).symm)
  | succ e ih => exact (ih.mul h).congr (fun _ => (pow_succ ..).symm)

theorem array {b : X → ℕ} (n : Number C b) (f : X → ℕ → ℕ) (v : Number (C.push b) (fun z => f z.1 z.2.val)) :
    words C (fun x => (List.range (b x)).map (f x)) := by
  apply (Table.tabulate (field := word) n (fun z => f z.1 z.2.val) (fun _ => v)).congr
  intro x; apply List.ext_getElem (by simp); intro i hl hr; simp

end Lax528502Proofs.TestBuilders
