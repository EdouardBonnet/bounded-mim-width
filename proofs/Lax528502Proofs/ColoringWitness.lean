import Lax528502Proofs.ColoringMatrices

namespace Lax528502Proofs.ColoringWitness

open Lax528502 Lax528502.ColoringInstances Lax228581.TwinWidth
open ColoringFields CertificateTape SequenceRelations PartitionTables

private theorem cell_index {n : ℕ} (a b : Fin n) : a.val*n+b.val < n*n := by
  have h := Nat.mul_le_mul_right n a.isLt
  rw [Nat.succ_mul] at h; omega

private theorem stage_index {n m i : ℕ} (hi : i ≤ m) (a b : Fin n) :
    3+n*n+i*(n*n)+(a.val*n+b.val) < 3+n*n+(m+1)*(n*n) := by
  have bound := Nat.mul_le_mul_right (n*n) (Nat.succ_le_succ hi)
  rw [Nat.succ_mul] at bound
  change i*(n*n)+n*n ≤ (m+1)*(n*n) at bound
  have := cell_index a b; omega

private theorem eq_bit {a : ℕ} {P : Prop} (h : a ≤ 1) (p : a=1 ↔ P) : a = bit P := by
  classical
  by_cases e : P
  · simpa [bit,e] using p.mpr e
  · have ne : a ≠ 1 := fun h => e (p.mp h)
    simp only [bit,if_neg e]; omega

theorem sound (ws cs : List ℕ) (ok : Valid (pack ws cs)) :
    ∃ I : Instance, I.words = ws ∧ I.graph.Colorable I.colors := by
  let xs := pack ws cs
  let n := order xs
  let m := steps xs
  let G : SimpleGraph (Fin n) := { Adj := E xs, symm := ⟨ok.symm⟩, loopless := ⟨ok.irref⟩ }
  have checks : Checks G (R xs) m := ⟨ok.start,ok.finish,ok.mergeStep,ok.degree⟩
  obtain ⟨S,ms,rel⟩ := sequence_of checks
  let I : Instance := ⟨n,G,S,palette xs,ok.pos⟩
  have tapeLen : xs.length = span xs+1+n := ok.sizeEq
  have length : ws.length = span xs := ((boundary ws cs _ (by change span xs < xs.length; omega)).mp ok.delimiter).symm
  have read (j : ℕ) (hj : j < span xs) : ws.getD j 0 = field xs j := (raw_entry ws cs _ (length ▸ hj)).symm
  have spanEq : span xs = 3+n*n+(m+1)*(n*n) := rfl
  refine ⟨I,?_,⟨SimpleGraph.Coloring.mk (fun a => (⟨color xs a,ok.colorBound a⟩ : Fin I.colors))
    fun {a b} edge eq => ok.proper a b edge (congrArg Fin.val eq)⟩⟩
  change ColoringMatrices.raw G S _ = ws
  symm
  apply ColoringMatrices.assemble
  · rw [ColoringMatrices.size,ms,length,spanEq]
  · exact read 0 (by omega)
  · exact read 1 (by omega)
  · rw [ms]; exact read _ (by omega)
  · intro a b
    have loc : a.val*n+b.val<n*n := cell_index a b
    exact (read (2+(a.val*n+b.val)) (by omega)).trans (eq_bit (ok.adjacentBits a b) Iff.rfl)
  · intro i hi a b
    have iq : i ≤ m := ms ▸ hi
    exact (read _ (by rw [spanEq]; exact stage_index iq a b)).trans (eq_bit (ok.blockBits i iq a b) (rel i iq a b))

private theorem verified (xs : List ℕ) {n k : ℕ} (G : SimpleGraph (Fin n)) (S : PartitionSequence G 2)
    (colors : Fin n → ℕ) (dim : order xs = n) (pal : palette xs = k) (num : steps xs = S.stepCount)
    (nfit : n ≤ xs.length) (mfit : S.stepCount+1 ≤ xs.length) (len : xs.length = span xs+1+n)
    (del : xs.getD (span xs) 0 = 0) (hk : 0 < k)
    (edges : ∀ a b : Fin n, edge xs a b = bit (G.Adj a b))
    (parts : ∀ i ≤ S.stepCount, ∀ a b : Fin n, part xs i a b = bit (within (S.partition i) a b))
    (read : ∀ a : Fin n, color xs a = colors a)
    (fits : ∀ a, colors a < k) (proper : ∀ a b, G.Adj a b → colors a ≠ colors b) : Valid xs := by
  classical
  subst n k
  have aeq : E xs = G.Adj := funext fun a => funext fun b => propext (by simp [E,edges,bit])
  have req (i : ℕ) (hi : i ≤ S.stepCount) : R xs i = within (S.partition i) := by
    funext a b; apply propext; simp [R,parts i hi,bit]
  have checks := checks_of G S
  refine ⟨nfit,num ▸ mfit,len,del,hk,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro a b; rw [edges]; unfold bit; split_ifs <;> decide
  · rw [aeq]; exact fun a => G.loopless.irrefl a
  · rw [aeq]; exact fun _ _ h => h.symm
  · intro i hi a b; rw [parts i (num ▸ hi)]; unfold bit; split_ifs <;> decide
  · rw [req 0 (Nat.zero_le _)]; exact checks.starts
  · rw [num,req _ le_rfl]; exact checks.ends
  · intro i hi
    have lt : i < S.stepCount := num ▸ hi
    rw [req _ lt.le,req _ lt]; exact checks.steps i lt
  · intro i hi
    have le : i ≤ S.stepCount := num ▸ hi
    rw [req _ le,aeq]; exact checks.degrees i le
  · intro a; rw [read]; exact fits a
  · intro a b; rw [aeq,read,read]; exact proper a b

theorem complete (I : Instance) (colors : Fin I.n → ℕ) (fits : ∀ a, colors a < I.colors)
    (proper : ∀ a b, I.graph.Adj a b → colors a ≠ colors b) : Valid (pack I.words (List.ofFn colors)) := by
  let n := I.n
  let m := I.sequence.stepCount
  let ws := I.words
  let cs := List.ofFn colors
  let xs := pack ws cs
  have rawLen : ws.length = 3+n*n+(m+1)*(n*n) := ColoringMatrices.size I.graph I.sequence I.colors
  have dataLen : xs.length = ws.length+1+n := (pack_length ws cs).trans (by simp [cs,n])
  have read (i : ℕ) (hi : i < ws.length) : field xs i = ws.getD i 0 := raw_entry ws cs i hi
  have dim : order xs = n := (read 1 (by omega)).trans (ColoringMatrices.second I.graph I.sequence I.colors)
  have pal : palette xs = I.colors := (read 0 (by omega)).trans (ColoringMatrices.first I.graph I.sequence I.colors)
  have num : steps xs = m := by
    rw [steps,dim,read _ (by omega)]
    exact ColoringMatrices.count_at I.graph I.sequence I.colors
  have spanEq : span xs=ws.length := by rw [span,dim,num,rawLen]
  have bound := MatrixRead.dimensions (Equiv.refl _) I.graph I.sequence
  have nfit : n ≤ ws.length := bound.1.trans (Nat.le_succ _)
  have mfit : m+1 ≤ ws.length := bound.2.trans (Nat.le_succ _)
  apply verified xs I.graph I.sequence colors dim pal num (by omega) (by omega) (by omega)
    (by rw [spanEq]; exact (boundary ws cs _ (by change ws.length < xs.length; omega)).mpr rfl) I.positive
  · intro a b
    have loc : a.val*n+b.val<n*n := cell_index a b
    rw [edge,dim,read _ (by change 2+(a.val*n+b.val)<ws.length; omega)]
    exact ColoringMatrices.edge_at I.graph I.sequence I.colors a b
  · intro i hi a b
    rw [part,dim,read _ (rawLen ▸ stage_index hi a b)]
    exact ColoringMatrices.part_at I.graph I.sequence I.colors i hi a b
  · intro a
    rw [color,spanEq,certificate_entry _ _ _ (by simpa [cs] using a.isLt)]
    simp [cs,List.getD_eq_getElem?_getD,a.isLt]
  · exact fits
  · exact proper

end Lax528502Proofs.ColoringWitness
