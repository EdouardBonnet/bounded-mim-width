import Lax528502Proofs.TableOps

namespace Lax528502Proofs.RawTables

open ContextNumbers ContextMaps CountingTerms CountingLogic ListTables TableOps TableMachine

variable {X : Type} {k : ℕ} {C : Context X k} {i n : X → ℕ}

/-- A count or pointer read from an arbitrary input can be capped before
using it as a loop bound, including on malformed input. -/
theorem capped (idx : Number C i) (limit : Number C n) :
    Number C (fun x => min ((C.tape x).getD (i x) 0) (n x)) := by
  obtain ⟨a,d,ha⟩ := idx.code
  obtain ⟨b,e,hb⟩ := limit.code
  refine ⟨limit.small.mono (fun _ => Nat.min_le_right ..),⟨minimum (.input a) b,max d e,fun x N fit => ?_⟩⟩
  change (minimum (.input a) b).eval _ _ _=_
  rw [eval_minimum]; change min ((C.tape x).getD (C.eval a x N) 0) (C.eval b x N)=_
  rw [ha _ _ ((C.power x (le_max_left ..)).trans fit),hb _ _ ((C.power x (le_max_right ..)).trans fit)]

theorem positive (idx : Number C i) : Test C (fun x => 0<(C.tape x).getD (i x) 0) :=
  ((Number.const _ 0).lt (capped idx (Number.const _ 1))).congr (fun x => by simp)

theorem exact {f : List ℕ → List ℕ} (t : words (root id) f) : Lax759944.RamPolytime.RamPolytime f := by
  obtain ⟨g,h,eq⟩ := TableMachine.compile t
  exact (funext eq : g=f) ▸ h

end Lax528502Proofs.RawTables
