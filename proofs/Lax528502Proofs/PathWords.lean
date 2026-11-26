import Lax528502.DisjointPaths
import Lax528502Proofs.BitParsing
import Lax528502Proofs.MatrixRead

namespace Lax528502Proofs.PathWords

open Lax528502 Lax528502.DisjointPaths Lax528502.ContractionInput MatrixRead

def pairWords {n : ℕ} (p : Fin n × Fin n) : List ℕ := [p.1.val,p.2.val]

noncomputable def words (I : Instance) :=
  I.n :: (matrix I.n I.n I.arc ++ I.terminals.length :: I.terminals.flatMap pairWords)

theorem binary (I : Instance) : ColoringInstances.binary (words I) = I.bits := by
  simp only [words,Instance.bits,List.append_assoc,List.singleton_append]; rfl

theorem length (I : Instance) : (words I).length = 2+I.n*I.n+I.terminals.length*2 := by
  have pairs := flat_length (@pairWords I.n) I.terminals 2 (fun _ _ => rfl)
  simp only [words,List.length_cons,List.length_append,matrix_length,pairs]
  omega

theorem first (I : Instance) : (words I).getD 0 0 = I.n := rfl

theorem cell (I : Instance) (u v : Fin I.n) [DecidableRel I.arc] :
    (words I).getD (1+(u.val*I.n+v.val)) 0 = if I.arc u v then 1 else 0 := by
  have le := Nat.mul_le_mul_right I.n u.isLt
  rw [Nat.succ_mul] at le
  rw [words,Nat.add_comm 1,List.getD_cons_succ,get_left _ _ _ _ (by rw [matrix_length]; have := v.isLt; omega)]
  exact matrix_get I.arc u v

theorem count (I : Instance) : (words I).getD (1+I.n*I.n) 0 = I.terminals.length := by
  rw [words,Nat.add_comm 1,List.getD_cons_succ,← matrix_length I.n I.n I.arc]
  exact get_right _ _ 0 0

theorem endpoint (I : Instance) (h : Fin I.terminals.length) (d : Fin 2) :
    (words I).getD (2+I.n*I.n+(h.val*2+d.val)) 0 = (pairWords (I.terminals.get h)).getD d.val 0 := by
  rw [words,show 2+I.n*I.n+(h.val*2+d.val) = ((matrix I.n I.n I.arc).length+((h.val*2+d.val)+1))+1 by
    rw [matrix_length]; omega,List.getD_cons_succ,get_right,List.getD_cons_succ]
  exact flat_get _ _ 2 (by simp [pairWords]) _ _ h.isLt d.isLt 0

private theorem pairs_inj {n : ℕ} {xs ys : List (Fin n × Fin n)} (eq : xs.flatMap pairWords = ys.flatMap pairWords) :
    xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons a ys => cases eq
  | cons a xs ih =>
    cases ys with
    | nil => cases eq
    | cons b ys =>
      obtain ⟨first,tail⟩ := List.cons.inj eq
      obtain ⟨second,rest⟩ := List.cons.inj tail
      exact congrArg₂ List.cons (Prod.ext (Fin.ext first) (Fin.ext second)) (ih rest)

theorem words_inj {I J : Instance} (eq : words I = words J) : I = J := by
  classical
  cases I with
  | mk n A f ps hn nd =>
    cases J with
    | mk m B g qs hp nq =>
      obtain rfl : n=m := (List.cons.inj eq).1
      have same : A=B := by
        funext u v; apply propext
        let I : Instance := ⟨n,A,f,ps,hn,nd⟩
        let J : Instance := ⟨n,B,g,qs,hp,nq⟩
        have h := congrArg (fun ws : List ℕ => ws.getD (1+(u.val*n+v.val)) 0) eq
        have bits : (if A u v then 1 else 0 : ℕ) = (if B u v then 1 else 0) := (cell I u v).symm.trans (h.trans (cell J u v))
        by_cases a : A u v <;> by_cases b : B u v <;> simp_all
      subst B
      have rest := List.append_cancel_left (List.cons.inj eq).2
      obtain rfl : ps=qs := pairs_inj (List.cons.inj rest).2
      rfl

theorem bits_inj {I J : Instance} (h : I.bits = J.bits) : I=J := by
  rw [← binary,← binary] at h
  have e := congrArg BitParsing.parse h
  rw [BitParsing.parse_binary,BitParsing.parse_binary] at e
  exact words_inj (Option.some.inj e)

@[simp] theorem language_iff (I : Instance) : I.bits ∈ language ↔ I.Routable := by
  constructor
  · rintro ⟨J,e,h⟩; exact bits_inj e ▸ h
  · exact fun h => ⟨I,rfl,h⟩

theorem assemble (ws : List ℕ) (I : Instance) [DecidableRel I.arc] (len : ws.length=(words I).length)
    (dim : ws.getD 0 0=I.n) (m : ws.getD (1+I.n*I.n) 0=I.terminals.length)
    (edges : ∀ u v : Fin I.n, ws.getD (1+(u.val*I.n+v.val)) 0 = if I.arc u v then 1 else 0)
    (ends : ∀ h : Fin I.terminals.length, ∀ d : Fin 2, ws.getD (2+I.n*I.n+(h.val*2+d.val)) 0 =
      (pairWords (I.terminals.get h)).getD d.val 0) : ws=words I := by
  apply List.ext_getElem len
  intro j hj hk
  rw [@List.getElem_eq_getD _ _ _ hj 0,@List.getElem_eq_getD _ _ _ hk 0]
  cases j with
  | zero => exact dim
  | succ j =>
    rcases lt_trichotomy j (I.n*I.n) with lt|rfl|gt
    · have nz : 0<I.n := by by_contra! z; simp [Nat.eq_zero_of_le_zero z] at lt
      let u : Fin I.n := ⟨j/I.n,(Nat.div_lt_iff_lt_mul nz).mpr lt⟩
      let v : Fin I.n := ⟨j%I.n,Nat.mod_lt _ nz⟩
      have idx : j+1 = 1+(u.val*I.n+v.val) := by dsimp [u,v]; rw [Nat.div_add_mod']; omega
      rw [idx,edges,cell]
    · simpa only [Nat.add_comm 1] using m.trans (count I).symm
    · let q := j-(1+I.n*I.n)
      have bound : q < I.terminals.length*2 := by rw [length] at hk; dsimp [q]; omega
      let h : Fin I.terminals.length := ⟨q/2,(Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr bound⟩
      let d : Fin 2 := ⟨q%2,Nat.mod_lt _ (by decide)⟩
      have idx : j+1 = 2+I.n*I.n+(h.val*2+d.val) := by dsimp [h,d]; rw [Nat.div_add_mod']; dsimp [q]; omega
      rw [idx,ends,endpoint]

end Lax528502Proofs.PathWords
