import Lax528502Proofs.ColorCodes
import Lax528502Proofs.RuleEncoding
import Lax528502Proofs.PrefixLayout

namespace Lax528502Proofs.IntervalColors

open Lax528502.MimWidth Lax183560.BranchDecompositions ColorProfiles ColorCodes NeighborProfiles
open RuleEncoding

variable {n : ℕ}
abbrev Tree (n : ℕ) := Lax183560.BranchDecompositions.BinaryTree (Fin n)
abbrev preorder (t : Tree n) := treeWord (Equiv.refl _) t
def inside (xs : List ℕ) (p e v : ℕ) := ∃ j : Fin xs.length, p≤j.val ∧ j.val<e ∧ xs.get j=v+1
instance (xs : List ℕ) (p e v : ℕ) : Decidable (inside xs p e v) := by unfold inside; infer_instance
def ground (n : ℕ) (xs : List ℕ) (p e : ℕ) := Finset.univ.filter fun v : Fin n => inside xs p e v.val
@[simp] theorem mem_ground (n : ℕ) (xs : List ℕ) (p e : ℕ) (v : Fin n) :
    v∈ground n xs p e ↔ inside xs p e v.val := by simp [ground]

theorem positiveWord (t : Tree n) (v : Fin n) : v.val+1∈preorder t ↔ v∈t.leaves := by
  induction t with
  | leaf a => simp [preorder,treeWord,BinaryTree.leaves,Fin.ext_iff]
  | fork a b ha hb =>
    change v.val+1∈0::(preorder a++preorder b) ↔ v∈a.leaves++b.leaves
    simp [ha,hb]

theorem ground_interval (a b : List ℕ) (t : Tree n) :
    ground n (a++preorder t++b) a.length (a.length+(preorder t).length)=t.leaves.toFinset := by
  ext v; rw [mem_ground,List.mem_toFinset,← positiveWord]
  constructor
  · rintro ⟨⟨j,jh⟩,lo,hi,eq⟩
    let i := j-a.length
    change a.length≤j at lo
    change j<a.length+(preorder t).length at hi
    have bound : i<(preorder t).length := by dsimp [i]; omega
    have index : j=a.length+i := by dsimp [i]; omega
    have hit : (a++preorder t++b).getD j 0=v.val+1 := (List.getD_eq_get _ 0 ⟨j,jh⟩).trans eq
    rw [List.append_assoc,index,MatrixRead.get_right,MatrixRead.get_left _ _ _ _ bound,List.getD_eq_getElem _ _ bound] at hit
    exact hit ▸ List.getElem_mem (n := i) _
  · intro hit
    obtain ⟨i,lim,eq⟩ := List.mem_iff_getElem.mp hit
    have ok : a.length+i<(a++preorder t++b).length := by simp; omega
    refine ⟨⟨_,ok⟩,Nat.le_add_right ..,Nat.add_lt_add_left lim _,?_⟩
    rw [← List.getD_eq_get _ 0]
    change (a++preorder t++b).getD (a.length+i) 0=v.val+1
    rw [List.append_assoc,MatrixRead.get_right,MatrixRead.get_left _ _ _ _ lim,List.getD_eq_getElem _ _ lim,eq]

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure Layout (n : ℕ) where
  word : List ℕ
  width : ℕ
  colors : ℕ

namespace Layout

variable (D : Layout n)
abbrev side := D.word.length+1
abbrev profiles := count n D.width D.colors
abbrev size := D.side*D.side*D.profiles
abbrev start (a : ℕ) := a/D.profiles/D.side
abbrev stop (a : ℕ) := a/D.profiles%D.side
abbrev profile (a : ℕ) := family n D.width D.colors (a%D.profiles)
abbrev group (a : ℕ) := ground n D.word (D.start a) (D.stop a)
def index (p e a : ℕ) := (p*D.side+e)*D.profiles+a

theorem pos : 0<D.profiles := by dsimp [profiles,count]; positivity
theorem bound {p e a : ℕ} (hp : p<D.side) (he : e<D.side) (ha : a<D.profiles) : D.index p e a<D.size := by
  have small : p*D.side+e<D.side*D.side := calc
    _ < (p+1)*D.side := by rw [Nat.succ_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ hp
  calc _ < (p*D.side+e+1)*D.profiles := by unfold index; rw [Nat.succ_mul]; omega
       _ ≤ _ := Nat.mul_le_mul_right _ small

theorem quotient {p a e : ℕ} (ha : a<D.profiles) : (D.index p e a)/D.profiles=p*D.side+e := by
  rw [index,Nat.add_comm,Nat.add_mul_div_right _ _ D.pos,Nat.div_eq_of_lt ha,Nat.zero_add]

theorem at_group {p e a : ℕ} (he : e<D.side) (ha : a<D.profiles) : D.group (D.index p e a)=ground n D.word p e := by
  unfold group start stop; rw [D.quotient ha]
  rw [Nat.add_comm (p*D.side) e,Nat.add_mul_div_right _ _ (Nat.succ_pos _),Nat.div_eq_of_lt he,
    Nat.zero_add,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt he]

theorem at_profile {p e a : ℕ} (ha : a<D.profiles) : D.profile (D.index p e a)=family n D.width D.colors a := by
  unfold profile index; rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt ha]

variable (G : SimpleGraph (Fin n))

def base (a : ℕ) := Fits D.width (D.group a) (D.profile a) ∧
  (D.group a=∅ ∨ ∃ v, D.group a={v} ∧ SingletonState G v (D.profile a))

def clause (a b c : ℕ) := Fits D.width (D.group a) (D.profile a) ∧ Disjoint (D.group b) (D.group c) ∧
  D.group a=D.group b∪D.group c ∧ Joins G (D.group a) (D.profile b) (D.profile c) (D.profile a)

abbrev reaches (j a : ℕ) := ((update D.size (D.clause G))^[j] (D.base G)) a

theorem later {u j a : ℕ} (limit : u≤j) (h : D.reaches G u a) : D.reaches G j a := by
  induction j,limit using Nat.le_induction with
  | base => exact h
  | succ m le ih => rw [reaches,Function.iterate_succ_apply']; exact Or.inl ih

theorem sound (j a : ℕ) (hit : D.reaches G j a) :
    Fits D.width (D.group a) (D.profile a) ∧ Feasible G (D.group a) (D.profile a) := by
  induction j generalizing a with
  | zero =>
    obtain ⟨fit,empty|⟨v,single,leaf⟩⟩ := hit
    · refine ⟨fit,?_⟩
      rw [empty] at fit ⊢
      have eq : D.profile a=fun _ => ∅ := funext fun c => Finset.subset_empty.mp (fit c).1
      rw [eq]; exact ⟨fun _ => ∅,by simp [Cover,compatible],fun c => same_refl G _ _⟩
    · exact ⟨fit,single ▸ (ColorProfiles.leaf G v _).mpr leaf⟩
  | succ j ih =>
    rw [reaches,Function.iterate_succ_apply'] at hit
    rcases hit with old|⟨b,c,bl,cl,fit,apart,eq,join⟩
    · exact ih a old
    obtain ⟨_,fb⟩ := ih b bl
    obtain ⟨fc,qc⟩ := ih c cl
    exact ⟨fit,eq ▸ combine G apart fc fb qc (eq ▸ join)⟩

end Layout
end Lax528502Proofs.IntervalColors
