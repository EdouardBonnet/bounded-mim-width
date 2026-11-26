import Lax528502Proofs.ColorDerivations
import Lax528502Proofs.TestBuilders
import Lax528502Proofs.SourceTables

set_option backward.isDefEq.respectTransparency false

namespace Lax528502Proofs.DecompositionTape

open Lax528502 Lax528502.MimWidth ContextNumbers ContextMaps ContextSums TableMachine IntervalColors

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure Sample where
  n : ℕ
  G : SimpleGraph (Fin n)
  raw : List ℕ
  pref : (ContractionInput.graph (Equiv.refl _) G).IsPrefix raw
  tree : Option (Tree n)

abbrev labels (s : Sample) := encode (Equiv.refl _) s.tree
def tape (s : Sample) := padded 0 s.raw ++ labels s
abbrev input := root tape
abbrev layout (w k : ℕ) (s : Sample) : Layout s.n := ⟨labels s,w,k⟩

@[simp] theorem length (s : Sample) : (tape s).length=s.raw.length+2+(labels s).length := by
  simp [tape,padded]; omega

private theorem scan (s : Sample) : ∃ tail, tape s=s.raw.length::s.n::
    (ContractionInput.matrix s.n s.n s.G.Adj++tail) := by
  obtain ⟨tail,h⟩ := s.pref
  refine ⟨tail++[0]++labels s,?_⟩
  change (s.raw.length::(s.raw++[0]))++labels s=_
  rw [← h]; simp [ContractionInput.graph,List.append_assoc]

theorem rawLen : Number input (fun s => s.raw.length) := by
  apply SourceTables.readAs (Number.const input 0) ((Number.length input).small.mono fun s => by
    change s.raw.length≤(tape s).length; rw [length]; omega) (fun _ => rfl)

theorem dim : Number input Sample.n := by
  have valid (s : Sample) : s.n≤(tape s).length := by
    obtain ⟨tail,h⟩ := scan s
    rw [h]; simp only [List.length_cons,List.length_append,MatrixRead.matrix_length]
    have := Nat.le_mul_self s.n; omega
  apply SourceTables.readAs (Number.const input 1) ((Number.length input).small.mono valid)
  intro s; obtain ⟨tail,h⟩ := scan s; change (tape s).getD 1 0=s.n; rw [h]; rfl

theorem branchLen : Number input (fun s => (labels s).length) :=
  ((Number.length input).sub (rawLen.add (Number.const input 2))).congr (fun s => by
    change (tape s).length-(s.raw.length+2)=(labels s).length; rw [length]; omega)

private theorem graphWord (s : Sample) (u v : Fin s.n) [DecidableRel s.G.Adj] :
    (tape s).getD (2+(u.val*s.n+v.val)) 0=if s.G.Adj u v then 1 else 0 := by
  obtain ⟨tail,h⟩ := scan s
  have row := Nat.mul_le_mul_right s.n u.isLt
  rw [Nat.succ_mul] at row
  have bound : u.val*s.n+v.val<(ContractionInput.matrix s.n s.n s.G.Adj).length := by
    rw [MatrixRead.matrix_length]; have := v.isLt; omega
  rw [h,show 2+(u.val*s.n+v.val)=(u.val*s.n+v.val+1)+1 by omega,List.getD_cons_succ,List.getD_cons_succ,
    MatrixRead.get_left _ _ _ _ bound]
  exact MatrixRead.matrix_get s.G.Adj u v

private theorem boundedLabel (s : Sample) : ∀ a∈labels s, a≤s.n := by
  have all (t : Tree s.n) : ∀ a∈preorder t, a≤s.n := by
    induction t with
    | leaf v => intro a hit; simpa [preorder,treeWord] using (List.mem_singleton.mp hit ▸ v.isLt : a≤s.n)
    | fork u v hu hv =>
      intro a hit
      change a∈0::(preorder u++preorder v) at hit
      rcases List.mem_cons.mp hit with rfl|rest
      · omega
      · exact (List.mem_append.mp rest).elim (hu a) (hv a)
  intro a h; cases e : s.tree with
  | none => simp [labels,encode,e] at h
  | some t => exact all t a (by simpa [labels,encode,e,preorder] using h)

variable {X : Type} {k : ℕ} {C : Context X k} {data : X → Sample}

theorem edge {u v : (x : X) → Fin (data x).n} (m : Map C input data)
    (a : Number C (fun x => (u x).val)) (b : Number C (fun x => (v x).val)) :
    Test C (fun x => (data x).G.Adj (u x) (v x)) := by
  classical
  let idx := (Number.const C 2).add ((a.mul (m.number dim)).add b)
  apply (RawTables.positive idx).congr
  intro x; rw [m.tape x]; change 0<(tape _).getD _ 0 ↔ _
  rw [graphWord (data x) (u x) (v x)]; split_ifs <;> simp_all

theorem label {i : X → ℕ} (m : Map C input data) (idx : Number C i) :
    Number C (fun x => (labels (data x)).getD (i x) 0) := by
  have bound (x : X) : (labels (data x)).getD (i x) 0 ≤ (data x).n := by
    by_cases lt : i x<(labels (data x)).length
    · rw [List.getD_eq_getElem _ _ lt]; exact boundedLabel _ _ (List.getElem_mem _)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt lt)]; exact Nat.zero_le _
  apply SourceTables.readAs (((m.number rawLen).add (Number.const C 2)).add idx) ((m.number dim).small.mono bound)
  intro x; rw [m.tape x]
  change (padded 0 (data x).raw++labels _).getD ((data x).raw.length+2+i x) 0=_
  have len : (padded 0 (data x).raw).length=(data x).raw.length+2 := by simp; omega
  rw [← len,MatrixRead.get_right]

end Lax528502Proofs.DecompositionTape
