import Lax528502Proofs.BagEntries
import Lax528502Proofs.PartitionTables

namespace Lax528502Proofs.BagOutput

open Lax528502 Lax528502.TreeBags Lax228581.TwinWidth
open Lax528502Proofs.CountingTerms Lax528502Proofs.CountingLogic Lax528502Proofs.CountingOutput
open Lax528502Proofs.BagTape Lax528502Proofs.BagCells Lax528502Proofs.BagEntries
open Lax528502Proofs.HierarchyTree Lax528502Proofs.HierarchyGeometry Lax528502Proofs.MatrixRead

variable {V : Type} {k : ℕ}

def size : Term 0 := 1+nodesCount*nodesCount+nodesCount*orderSize
def square : Term k := nodesCount*nodesCount
def cells (p : Term k) := choose (square-p)
  (positive (edgeEntry (p/nodesCount) (remainder p nodesCount)))
  (positive (bagEntry ((p-square)/orderSize) (remainder (p-square) orderSize)))
def output : Term 1 := choose (equal here 0) nodesCount (choose orderSize (cells (here-1)) 0)

variable [Fintype V] [DecidableEq V] {n : ℕ} (o : Fin n ≃ V) {G : SimpleGraph V} (S : PartitionSequence G 2) (t : ℕ)

theorem size_value : count size (data o S t) (domain n t) =
    let m := (nodes (tree S (vertices o))).length; 1+m*m+m*n := by
  have len := node_count o S t Fin.elim0
  simp only [ev] at len
  simp only [count,size,eval_add,eval_mul,eval_num,len]
  rfl

theorem word_length (h : Option (AuxiliaryTree.Tree V)) : (word o G t h).length =
    1+(nodes h).length*(nodes h).length+(nodes h).length*n := by
  simp only [word,List.length_append,List.length_cons,matrix_length]; omega

theorem edge_at (h : Option (AuxiliaryTree.Tree V)) (i j : Position h) :
    (word o G t h).getD (1+(i.val*(nodes h).length+j.val)) 0 =
      PartitionTables.bit (TreeBags.adjacent ((nodes h).get i) ((nodes h).get j)) := by
  classical
  let m := (nodes h).length
  have bound := Nat.mul_le_mul_right m i.isLt
  rw [Nat.succ_mul] at bound
  have hj : j.val < m := j.isLt
  simp only [word,Nat.add_comm 1,List.cons_append,List.getD_cons_succ]
  rw [get_left _ _ _ _ (by rw [matrix_length]; dsimp only [m] at bound hj; omega),matrix_get]
  rfl

theorem bag_at (h : Option (AuxiliaryTree.Tree V)) (i : Position h) (j : Fin n) :
    (word o G t h).getD (1+((nodes h).length*(nodes h).length+(i.val*n+j.val))) 0 =
      PartitionTables.bit (o j ∈ bag G t ((nodes h).get i)) := by
  classical
  simp only [word,Nat.add_comm 1,List.cons_append,List.getD_cons_succ]
  rw [← matrix_length _ _ (fun a b => TreeBags.adjacent ((nodes h).get a) ((nodes h).get b)),get_right,matrix_get]
  by_cases hit : o j ∈ bag G t ((nodes h).get i) <;> simp [PartitionTables.bit,hit]

private theorem truth_bit (a : Term k) (ρ : Fin k → ℕ) (P : Prop)
    (h : HeavyQuery.Yes o S t a ρ ↔ P) : ev o S t (positive a) ρ = PartitionTables.bit P := by
  classical
  change (positive a).eval _ _ _ = _
  rw [eval_positive]
  change (if 0 < a.eval _ _ _ then 1 else 0) = (if P then 1 else 0)
  simp only [show (0 < a.eval _ _ ρ) ↔ P from h]

private theorem cells_correct (hn : 0 < n) {r : AuxiliaryTree.Tree V} (hr : tree S (vertices o) = some r)
    (p : Term k) (ρ : Fin k → ℕ) (j : ℕ) (hp : ev o S t p ρ = j)
    (bound : j < (nodes (some r)).length*(nodes (some r)).length+(nodes (some r)).length*n) :
    ev o S t (cells p) ρ = (word o G (4*(t-1)) (some r)).getD (1+j) 0 := by
  let m := (nodes (some r)).length
  have num : ev o S t nodesCount ρ = m := (node_count o S t ρ).trans (by rw [hr])
  have sq : ev o S t square ρ = m*m := congrArg₂ Nat.mul num num
  have dim : ev o S t orderSize ρ = n := rfl
  change j < m*m+m*n at bound
  change (choose (square-p) _ _).eval _ _ _ = _
  rw [eval_choose,eval_sub]
  change (if 0 < ev o S t square ρ-ev o S t p ρ then _ else _) = _
  rw [sq,hp]
  by_cases left : j < m*m
  · rw [if_pos (Nat.sub_pos_of_lt left)]
    have mpos : 0 < m := by by_contra! e; simp [show m=0 by omega] at left
    let a : Position (some r) := ⟨j/m,(Nat.div_lt_iff_lt_mul mpos).mpr left⟩
    let b : Position (some r) := ⟨j%m,Nat.mod_lt _ mpos⟩
    have aq : ev o S t (p/nodesCount) ρ = a := congrArg₂ Nat.div hp num
    have bq : ev o S t (remainder p nodesCount) ρ = b := (eval_remainder ..).trans (congrArg₂ Nat.mod hp num)
    have val := truth_bit o S t _ ρ _ (edge_spec o S t hn hr _ _ ρ a b aq bq)
    rw [show j = a.val*m+b.val from (Nat.div_add_mod' j m).symm]
    exact val.trans (edge_at (G := G) o (4*(t-1)) (some r) a b).symm
  · rw [if_neg (by omega)]
    let l := j-m*m
    have lt : l < m*n := by dsimp [l]; omega
    let a : Position (some r) := ⟨l/n,(Nat.div_lt_iff_lt_mul hn).mpr lt⟩
    let b : Fin n := ⟨l%n,Nat.mod_lt _ hn⟩
    have sub : ev o S t (p-square) ρ = l := congrArg₂ Nat.sub hp sq
    have aq : ev o S t ((p-square)/orderSize) ρ = a := congrArg₂ Nat.div sub dim
    have bq : ev o S t (remainder (p-square) orderSize) ρ = b := (eval_remainder ..).trans (congrArg₂ Nat.mod sub dim)
    have val := truth_bit o S t _ ρ _ (incidence_spec o S t hn hr _ _ ρ a b aq bq)
    have idx : j = m*m+(a.val*n+b.val) := by change j = m*m+(l/n*n+l%n); rw [Nat.div_add_mod']; dsimp [l]; omega
    rw [idx]
    exact val.trans (bag_at (G := G) o (4*(t-1)) (some r) a b).symm

theorem writes : entries size output (data o S t) (domain n t) =
    word o G (4*(t-1)) (tree S (vertices o)) := by
  let h := tree S (vertices o)
  let xs := data o S t
  let N := domain n t
  have len : (entries size output xs N).length = (word o G (4*(t-1)) h).length := by
    simp only [entries,List.length_map,List.length_range,xs,N,size_value,word_length,h]
  apply List.ext_getElem len
  intro j hj hw
  rw [show (entries size output xs N)[j] = atIndex output xs N j by simp [entries],
    @List.getElem_eq_getD _ (word o G (4*(t-1)) h) j hw 0]
  let ρ : Fin 1 → ℕ := fun _ => j
  change output.eval xs N ρ = _
  simp only [output,eval_choose,equal_pos]
  change (if j = 0 then _ else _) = _
  cases j with
  | zero => exact (node_count o S t ρ).trans (by rfl)
  | succ j =>
    rw [if_neg (Nat.succ_ne_zero _)]
    change (if 0 < n then _ else _) = _
    by_cases hn : 0 < n
    · rw [if_pos hn]
      obtain ⟨r,hr⟩ := has_tree o S hn
      have eq : h = some r := hr
      rw [eq] at hw ⊢
      have val := cells_correct o S t hn hr (here-1) ρ j (by simp [ev,ρ,here,Term.eval])
        (by rw [word_length] at hw; omega)
      exact val.trans (by rw [Nat.add_comm 1])
    · rw [if_neg hn]
      have hz := Nat.eq_zero_of_not_pos hn
      have eq : h = none := no_tree o S hz
      rw [eq] at hw ⊢
      have idx : j=0 := by rw [word_length] at hw; simp [nodes,hz] at hw; omega
      subst j
      simpa [PartitionTables.bit,TreeBags.adjacent,nodes] using
        (edge_at (G := G) o (4*(t-1)) none ⟨0,by simp [nodes]⟩ ⟨0,by simp [nodes]⟩).symm

end Lax528502Proofs.BagOutput
