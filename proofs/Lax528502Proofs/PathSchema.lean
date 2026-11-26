import Lax528502Proofs.PathWords
import Mathlib.Logic.Equiv.Fin.Basic

namespace Lax528502Proofs.PathSchema

open Lax528502.DisjointPaths MatrixRead

abbrev Fields := ℕ → ℕ
def order (f : Fields) := f 0
def count (f : Fields) := f (1+order f*order f)
def span (f : Fields) := 2+order f*order f+count f*2
def edge (f : Fields) (u v : ℕ) := f (1+(u*order f+v))
def terminal (f : Fields) (h d : ℕ) := f (2+order f*order f+(h*2+d))
def atSide {A : Type} (p : A × A) (d : Fin 2) := if d.val=0 then p.1 else p.2
def flat {A : Type} (ps : List (A × A)) := ps.flatMap fun p => [p.1,p.2]

private theorem flat_len {A : Type} (ps : List (A × A)) : (flat ps).length=ps.length*2 :=
  flat_length _ _ _ (fun _ _ => rfl)

private def slot {A : Type} (ps : List (A × A)) : (Fin ps.length × Fin 2) ≃ Fin (flat ps).length :=
  finProdFinEquiv.trans (finCongr (flat_len ps).symm)

private theorem value_at {A : Type} (ps : List (A × A)) (x : Fin ps.length × Fin 2) :
    (flat ps).get (slot ps x)=atSide (ps.get x.1) x.2 := by
  let p := ps.get x.1
  have q := flat_get (fun t : A × A => [t.1,t.2]) ps 2 (fun _ _ => rfl)
    x.1.val x.2.val x.1.isLt x.2.isLt p.1
  rw [← List.getD_eq_get _ p.1]
  change (flat ps).getD (x.2.val+2*x.1.val) p.1=_
  rw [flat,show x.2.val+2*x.1.val=x.1.val*2+x.2.val by omega,q]
  rcases x with ⟨i,d⟩
  fin_cases d <;> rfl

theorem distinct_iff {A : Type} (ps : List (A × A)) :
    (flat ps).Nodup ↔ ∀ (i j : Fin ps.length) (d e : Fin 2),
      atSide (ps.get i) d=atSide (ps.get j) e → i=j ∧ d=e := by
  rw [List.nodup_iff_injective_get]
  constructor
  · intro inj i j d e eq
    have h : slot ps (i,d)=slot ps (j,e) := inj (by simpa only [value_at] using eq)
    exact Prod.mk.inj ((slot ps).injective h)
  · intro inj a b eq
    obtain ⟨⟨i,d⟩,rfl⟩ := (slot ps).surjective a
    obtain ⟨⟨j,e⟩,rfl⟩ := (slot ps).surjective b
    obtain ⟨rfl,rfl⟩ := inj i j d e (by simpa only [value_at] using eq)
    rfl

structure Schema (f : Fields) : Prop where
  positive : 0<count f
  bits : ∀ u v : Fin (order f), edge f u v ≤ 1
  forward : ∀ u v : Fin (order f), edge f u v = 1 → u<v
  terminalFit : ∀ h : Fin (count f), ∀ d : Fin 2, terminal f h d < order f
  distinct : ∀ h j : Fin (count f), ∀ d e : Fin 2, terminal f h d=terminal f j e → h=j ∧ d=e

def ends {f : Fields} (S : Schema f) (i : Fin (count f)) : Fin (order f) × Fin (order f) :=
  (⟨_,S.terminalFit i 0⟩,⟨_,S.terminalFit i 1⟩)

private theorem side_val {f : Fields} (S : Schema f) (i : Fin (count f)) (d : Fin 2) :
    (atSide (ends S i) d).val=terminal f i d := by fin_cases d <;> rfl

def instanceOf {f : Fields} (S : Schema f) : Instance where
  n := order f
  arc u v := edge f u v=1
  forward := S.forward
  terminals := List.ofFn (ends S)
  nonempty := fun eq => S.positive.ne' (List.ofFn_eq_nil_iff.mp eq)
  distinct := by
    apply (distinct_iff _).mpr
    intro i j d e eq
    rw [List.get_ofFn,List.get_ofFn] at eq
    have h := congrArg Fin.val eq
    rw [side_val,side_val] at h
    obtain ⟨idx,rfl⟩ := S.distinct _ _ d e h
    exact ⟨Fin.ext (congrArg (Fin.val (n := count f)) idx),rfl⟩

noncomputable def fields (I : Instance) : Fields := fun j => (PathWords.words I).getD j 0

@[simp] theorem order_fields (I : Instance) : order (fields I)=I.n := rfl
@[simp] theorem count_fields (I : Instance) : count (fields I)=I.terminals.length := PathWords.count I
@[simp] theorem span_fields (I : Instance) : span (fields I)=(PathWords.words I).length := by
  simp [span,PathWords.length]
theorem edge_fields (I : Instance) (a b : Fin I.n) [DecidableRel I.arc] :
    edge (fields I) a b = if I.arc a b then 1 else 0 := PathWords.cell I a b

theorem terminal_fields (I : Instance) (i : Fin I.terminals.length) (d : Fin 2) :
    terminal (fields I) i d=(atSide (I.terminals.get i) d).val := by
  have eq := PathWords.endpoint I i d
  change (PathWords.words I).getD (2+I.n*I.n+(i.val*2+d.val)) 0 = _
  rw [eq]
  fin_cases d <;> rfl

theorem of_instance (I : Instance) : Schema (fields I) := by
  classical
  refine ⟨by rw [count_fields]; exact List.length_pos_iff.mpr I.nonempty,?_,?_,?_,?_⟩
  · intro a b; rw [edge_fields I a b]; split_ifs <;> decide
  · intro a b h
    have eq := edge_fields I a b
    by_cases adj : I.arc a b
    · exact I.forward _ _ adj
    · simp [adj,h] at eq
  · intro i d
    let h : Fin I.terminals.length := ⟨i.val,count_fields I ▸ i.isLt⟩
    exact (terminal_fields I h d).symm ▸ (atSide (I.terminals.get h) d).isLt
  · intro i j d e eq
    let h : Fin I.terminals.length := ⟨i.val,count_fields I ▸ i.isLt⟩
    let k : Fin I.terminals.length := ⟨j.val,count_fields I ▸ j.isLt⟩
    have inj := (distinct_iff I.terminals).mp I.distinct
    have same := inj h k d e (Fin.ext ((terminal_fields I h d).symm.trans (eq.trans (terminal_fields I k e))))
    exact ⟨Fin.ext (congrArg (Fin.val (n := I.terminals.length)) same.1),same.2⟩

theorem of_schema {f : Fields} (S : Schema f) (ws : List ℕ) (len : ws.length=span f)
    (read : ∀ j<span f, ws.getD j 0=f j) : ws=PathWords.words (instanceOf S) := by
  classical
  let I := instanceOf S
  have pairCount : I.terminals.length=count f := List.length_ofFn
  have dim : order f ≤ order f*order f := Nat.le_mul_self _
  have lengthEq : (PathWords.words I).length=span f := by rw [PathWords.length,pairCount]; rfl
  apply PathWords.assemble ws I (len.trans lengthEq.symm)
  · exact read 0 (by simp [span])
  · exact (read _ (by change 1+order f*order f<span f; unfold span; omega)).trans pairCount.symm
  · intro u v
    have ul : u.val < order f := u.isLt
    have up := Nat.mul_le_mul_right (order f) ul
    rw [Nat.succ_mul] at up
    have vp : v.val<order f := v.isLt
    have e := read (1+(u.val*order f+v.val)) (by unfold span; omega)
    change ws.getD (1+(u.val*order f+v.val)) 0 = _
    rw [e]
    have bit := S.bits u v
    by_cases adj : I.arc u v
    · rw [if_pos adj]; exact adj
    · rw [if_neg adj]; change edge f u v=0
      have ne : edge f u v≠1 := adj
      omega
  · intro i d
    let h : Fin (count f) := ⟨i.val,pairCount ▸ i.isLt⟩
    have di := d.isLt
    have pair := Nat.mul_le_mul_right 2 h.isLt
    rw [Nat.succ_mul] at pair
    change ws.getD (2+order f*order f+(i.val*2+d.val)) 0 = _
    rw [read _ (by dsimp [h] at pair; unfold span; omega)]
    change terminal f h d=_
    have e : I.terminals.get i=ends S h := List.get_ofFn _ _
    rw [e]
    fin_cases d <;> rfl

end Lax528502Proofs.PathSchema
