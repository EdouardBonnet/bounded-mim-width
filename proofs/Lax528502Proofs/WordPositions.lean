import Lax528502Proofs.StageWords

namespace Lax528502Proofs.WordPositions

open Lax528502 Lax528502.Fringes Lax528502.AuxiliaryTree Lax228581.TwinWidth
open Lax528502Proofs.HierarchyTree Lax528502Proofs.HierarchyGeometry Lax528502Proofs.PrefixLayout
open Lax528502Proofs.StageWords Lax528502Proofs.AuxiliaryParts

private theorem split_map {α β : Type} (f : α → β) (xs : List α) {a b : List β} {y : β}
    (e : xs.map f = a++y::b) :
    ∃ p x q, xs = p++x::q ∧ p.map f = a ∧ f x = y ∧ q.map f = b := by
  induction a generalizing xs with
  | nil =>
    cases xs with
    | nil => simp at e
    | cons x q => exact ⟨[],x,q,rfl,rfl,(List.cons.inj e).1,(List.cons.inj e).2⟩
  | cons h a ih =>
    cases xs with
    | nil => simp at e
    | cons z xs =>
      obtain ⟨hz,rest⟩ := List.cons.inj e
      obtain ⟨p,x,q,rfl,hp,rfl,rfl⟩ := ih xs rest
      exact ⟨z::p,x,q,rfl,by simp [hz,hp],rfl,rfl⟩

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (o : Fin n ≃ V) {G : SimpleGraph V}
variable (S : PartitionSequence G 2)

def AtLeaf (p z : ℕ) := ∃ v : V, origin o S 0 v = p ∧ (o.symm v).val+2 = z

def AtFork (p : ℕ) := ∃ i < S.stepCount, ∃ v : V, 2 ≤ (family S i v).card ∧ origin o S (i+1) v = p

theorem classify_symbol {i : ℕ} (hi : i ≤ S.stepCount) (v : V) {p z : ℕ}
    (hit : (wordAt o S i (part S i v))[p]? = some z) :
    z = 1 ∨ (z = 0 ∧ AtFork o S (origin o S i v+p)) ∨ AtLeaf o S (origin o S i v+p) z := by
  induction i generalizing v p with
  | zero =>
    rw [leaf_word] at hit
    cases p with
    | zero => exact .inr (.inr ⟨v,rfl,Option.some.inj hit⟩)
    | succ p => simp at hit
  | succ i ih =>
    let bs := blocks o S i v
    let ws := bs.map (wordAt o S i)
    have len : ws.length = bs.length := List.length_map _
    have framed : (frame ws.length 0 ws)[p]? = some z := by
      simpa only [len,ws,bs,joined o S hi v] using hit
    rcases locate ws framed with one | ⟨rfl,rfl,k⟩ | ⟨a,w,b,j,split,atJ,pos⟩
    · exact .inl one
    · exact .inr (.inl ⟨rfl,i,hi,v,by simpa only [len,bs,blocks_length o S hi v] using k,rfl⟩)
    · obtain ⟨A,U,B,eq,ea,eu,_⟩ := split_map _ bs split
      have hu := (mem_blocks o S hi v).mp (show U ∈ bs from eq ▸ List.mem_append_right A (by simp))
      obtain ⟨old,sub⟩ := PartitionHierarchy.mem_constituents.mp hu
      obtain ⟨x,hx⟩ := (auxiliary_parts S (Nat.le_of_succ_le hi)).nonempty _ old
      have ux := part_eq S (Nat.le_of_succ_le hi) old hx
      have par := part_eq S hi (part_spec S hi v).1 (sub hx)
      have same : blocks o S i x = bs := by simp only [bs,blocks,family,par]
      have eqx : blocks o S i x = A++part S i x::B := by rw [same,ux,eq]
      have lower := ih (Nat.le_of_succ_le hi) x (p := j) (by simpa only [ux,eu] using atJ)
      have off := gap o S hi x eqx
      rw [ea,same,← len] at off
      have position : origin o S (i+1) v+p = origin o S i x+j := by
        rw [origin_step o S hi x,origin_same o S par,← off,pos,Nat.add_assoc]
      rwa [position]

theorem classify_root (hn : 0 < n) {p z : ℕ} (hit : (root o S)[p]? = some z) :
    z = 1 ∨ (z = 0 ∧ AtFork o S p) ∨ AtLeaf o S p z := by
  let v := o ⟨0,hn⟩
  have h := classify_symbol o S (i := S.stepCount) le_rfl v (p := p) (z := z)
  simpa only [last_part,origin_last,zero_add] using h (by simpa only [last_part,root] using hit)

theorem root_length (hn : 0 < n) : (root o S).length = 2*n-1 := by
  let _ : Nonempty V := ⟨o ⟨0,hn⟩⟩
  have h := length_at o S le_rfl (ends S)
  simpa only [root,Finset.card_univ,← Fintype.card_congr o,Fintype.card_fin] using h

theorem leaf_test {p z : ℕ} (hit : (root o S)[p]? = some z) (v : V) (hv : origin o S 0 v = p) :
    z = (o.symm v).val+2 :=
  Option.some.inj (hit.symm.trans (hv ▸ leaf_position o S v))

theorem fork_test {p z : ℕ} (hit : (root o S)[p]? = some z) (hf : AtFork o S p) : z = 0 := by
  obtain ⟨i,hi,v,k,e⟩ := hf
  exact Option.some.inj (hit.symm.trans (e ▸ fork_position o S hi v k))

theorem encode_tree (hn : 0 < n) : encode o (tree S (vertices o)) = root o S := by
  have non : vertices o ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [vertices] at this
    omega
  rw [tree,if_neg non]
  rfl

theorem encode_empty (hn : n = 0) : encode o (tree S (vertices o)) = [] := by
  have empty : vertices o = [] := List.length_eq_zero_iff.mp (by simp [vertices,hn])
  rw [tree,if_pos empty]
  rfl

end Lax528502Proofs.WordPositions
