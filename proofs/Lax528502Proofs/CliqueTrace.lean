import Lax528502Proofs.CliquePalette

namespace Lax528502Proofs.CliqueTrace

open Lax528502.CliqueConstruction CliqueSwitches CliquePalette

variable {k : ℕ}

def Trace (ops : List Step) (P Q : Palette k) := ∃ s : ℕ → Palette k,
  s 0=P ∧ s ops.length=Q ∧ ∀ j (h : j<ops.length), Cross ops[j] (s j) (s (j+1))

def Closed (k : ℕ) (ops : List Step) := ∃ s : ℕ → Palette k,
  s ops.length=s 0 ∧ ∀ j (h : j<ops.length), Cross ops[j] (s j) (s (j+1))

private theorem trace_cons (op : Step) (ops : List Step) (P Q : Palette k) :
    Trace (op::ops) P Q ↔ ∃ R, Cross op P R ∧ Trace ops R Q := by
  constructor
  · rintro ⟨s,start,last,steps⟩
    exact ⟨s 1,start ▸ steps 0 (by simp),fun j => s (j+1),rfl,last,fun j hj => steps (j+1) (Nat.succ_lt_succ hj)⟩
  · rintro ⟨R,switch,s,init,last,steps⟩
    refine ⟨fun j => Nat.casesOn j P s,rfl,last,?_⟩
    rintro (_|j) hj
    · change Cross op P (s 0); rw [init]; exact switch
    · exact steps j (Nat.lt_of_succ_lt_succ hj)

theorem trace_iff (ops : List Step) (legal : ∀ op∈ops,Legal k op) (P Q : Palette k) :
    Trace ops P Q ↔ Walk ops (embed P) (embed Q) := by
  induction ops generalizing P with
  | nil =>
    constructor
    · rintro ⟨s,first,last,_⟩; exact congrArg embed (last.symm.trans first)
    · intro h; have same : Q=P := embed_inj (show embed Q=embed P from h); subst Q
      exact ⟨fun _ => P,rfl,rfl,by simp⟩
  | cons op ops ih =>
    have rule := legal op (by simp)
    have rest : ∀ e∈ops,Legal k e := fun e he => legal e (List.mem_cons_of_mem _ he)
    rw [trace_cons]
    constructor
    · rintro ⟨R,step,tail⟩
      exact ⟨embed R,(cross_iff _ rule P R).mp step,(ih rest R).mp tail⟩
    · rintro ⟨T,step,tail⟩
      obtain ⟨R,rfl,cross⟩ := next_embed _ rule P step
      exact ⟨R,cross,(ih rest R).mpr tail⟩

theorem closed_iff (ops : List Step) (legal : ∀ op∈ops, Legal k op) :
    Closed k ops ↔ Walk ops (Equiv.refl _) (Equiv.refl _) := by
  constructor
  · rintro ⟨s,close,edges⟩
    have h := (trace_iff ops legal (s 0) (s 0)).mp ⟨s,rfl,close,edges⟩
    simpa using relabel ops _ _ (embed (s 0)).symm h
  · intro h
    obtain ⟨s,start,stop,step⟩ := (trace_iff ops legal (Equiv.refl _) (Equiv.refl _)).mpr (by simpa using h)
    exact ⟨s,stop.trans start.symm,step⟩

end Lax528502Proofs.CliqueTrace
