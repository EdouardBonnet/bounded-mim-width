import Lax528502Proofs.PathSchema
import Lax528502Proofs.PathOwners
import Lax528502Proofs.ColoringFields

namespace Lax528502Proofs.PathCertificate

open Lax528502.DisjointPaths PathSchema CertificateTape

def split (xs : List ℕ) := ∑ j ∈ Finset.range xs.length, (1-xs.getD j 0)*j
def front (xs : List ℕ) : Fields := fun j => if j < split xs then ColoringFields.field xs j else 0
def label (xs : List ℕ) (u : ℕ) := ColoringFields.field xs (split xs+1+u)

def Ownership (f : Fields) (owner : ℕ → ℕ) :=
  ∀ h : Fin (count f), owner (terminal f h 0)=h.val+1 ∧
    ∀ u : Fin (order f), owner u=h.val+1 → u.val=terminal f h 1 ∨
      ∃ v : Fin (order f), edge f u v=1 ∧ owner v=h.val+1

structure Valid (xs : List ℕ) : Prop where
  twoFit : 2 ≤ xs.length
  orderFit : order (front xs) ≤ xs.length
  countFit : count (front xs) ≤ xs.length
  boundary : split xs=span (front xs)
  sizeEq : xs.length=split xs+1+order (front xs)
  schema : Schema (front xs)
  ownership : Ownership (front xs) (label xs)

theorem split_pack (ws cs : List ℕ) : split (pack ws cs)=ws.length := by
  classical
  let xs := pack ws cs
  have pos : ws.length < xs.length := by rw [ColoringFields.pack_length]; omega
  have atCut : xs.getD ws.length 0=0 := (ColoringFields.boundary ws cs _ pos).2 rfl
  unfold split
  rw [Finset.sum_eq_single ws.length]
  · change (1-xs.getD ws.length 0)*ws.length=ws.length
    rw [atCut,Nat.sub_zero,one_mul]
  · intro j hj ne
    have nz : xs.getD j 0≠0 := fun h => ne ((ColoringFields.boundary _ _ _ (Finset.mem_range.mp hj)).mp h)
    change (1-xs.getD j 0)*j=0
    rw [Nat.sub_eq_zero_of_le (Nat.one_le_iff_ne_zero.mpr nz),zero_mul]
  · intro absent; exact (absent (Finset.mem_range.mpr pos)).elim

theorem front_pack (ws cs : List ℕ) : front (pack ws cs) = fun j => ws.getD j 0 := by
  funext j
  simp only [front,split_pack]
  by_cases h : j<ws.length
  · exact (if_pos h).trans (ColoringFields.raw_entry ws cs j h)
  · rw [if_neg h]; exact (List.getD_eq_default _ _ (by omega)).symm

theorem label_pack (ws cs : List ℕ) (u : ℕ) (hu : u < cs.length) : label (pack ws cs) u=cs.getD u 0 := by
  rw [label,split_pack,ColoringFields.certificate_entry _ _ _ hu]

theorem sound (ws cs : List ℕ) (ok : Valid (pack ws cs)) :
    ∃ I : Instance, PathWords.words I=ws ∧ I.Routable := by
  let xs := pack ws cs
  let f := front xs
  let S : Schema f := ok.schema
  let I := PathSchema.instanceOf S
  have len : ws.length=span f := (split_pack ws cs).symm.trans ok.boundary
  have countEq : I.terminals.length=count f := List.length_ofFn
  refine ⟨I,(of_schema S ws len fun j _ => by change ws.getD j 0 = front (pack ws cs) j; rw [front_pack]).symm,?_⟩
  apply PathOwners.sound I (fun u => label xs u)
  intro i
  let h : Fin (count f) := ⟨i.val,countEq ▸ i.isLt⟩
  have endp : I.terminals.get i=ends S h := List.get_ofFn _ _
  obtain ⟨start,paths⟩ := ok.ownership h
  rw [endp]
  refine ⟨start,fun u own => ?_⟩
  rcases paths u own with stop|⟨v,e,owner⟩
  · exact Or.inl (Fin.ext stop)
  · exact Or.inr ⟨v,e,owner⟩

private theorem owner_fields (I : Instance) (owner : Fin I.n → ℕ) (ok : PathOwners.Valid I owner)
    (L : ℕ → ℕ) (same : ∀ u : Fin I.n, L u=owner u) : Ownership (fields I) L := by
  classical
  intro h
  let i : Fin I.terminals.length := ⟨h.val,count_fields I ▸ h.isLt⟩
  obtain ⟨start,step⟩ := ok i
  have src : terminal (fields I) h 0=(I.terminals.get i).1.val := terminal_fields I i 0
  have snk : terminal (fields I) h 1=(I.terminals.get i).2.val := terminal_fields I i 1
  rw [src,same]
  refine ⟨start,?_⟩
  intro u own
  rcases step u ((same u).symm.trans own) with eq|⟨v,e,labelV⟩
  · exact Or.inl ((congrArg Fin.val eq).trans snk.symm)
  · exact Or.inr ⟨v,by simp only [edge_fields I u v,if_pos e],(same v).trans labelV⟩

theorem complete (I : Instance) (owner : Fin I.n → ℕ) (ok : PathOwners.Valid I owner) :
    Valid (pack (PathWords.words I) (List.ofFn owner)) := by
  let ws := PathWords.words I
  let cs := List.ofFn owner
  let xs := pack ws cs
  have frontEq : front xs=fields I := front_pack ws cs
  have cut : split xs=ws.length := split_pack ws cs
  have sizeEq : xs.length=ws.length+1+I.n := (ColoringFields.pack_length ws cs).trans (by simp [cs])
  have len := PathWords.length I
  change ws.length = _ at len
  have dim := Nat.le_mul_self I.n
  have fits : 2≤xs.length ∧ I.n ≤ xs.length ∧ I.terminals.length ≤ xs.length := by omega
  have labelEq (u : Fin I.n) : label xs u=owner u := by
    rw [label_pack ws cs _ (by simpa [cs] using u.isLt)]
    simp [cs,List.getD_eq_getElem?_getD,u.isLt]
  refine ⟨fits.1,frontEq ▸ fits.2.1,?_,?_,?_,frontEq ▸ of_instance I,?_⟩
  · change count (front xs) ≤ xs.length; simpa [frontEq] using fits.2.2
  · change split xs=span (front xs); rw [cut,frontEq,span_fields]
  · change xs.length=split xs+1+order (front xs); rw [cut,frontEq,order_fields,sizeEq]
  · rw [frontEq]; exact owner_fields I owner ok (label xs) labelEq

end Lax528502Proofs.PathCertificate
