import Lax528502Proofs.VertexScans

namespace Lax528502Proofs.ShiftProgram

open Lax528502 Lax528502.Fringes Lax228581.TwinWidth
open Lax528502Proofs.CountingTerms Lax528502Proofs.CountingLogic Lax528502Proofs.GraphQueries
open Lax528502Proofs.VertexScans Lax528502Proofs.HierarchyGeometry Lax528502Proofs.AuxiliaryParts
open Lax528502Proofs.PrefixLayout

variable {V : Type} {k : ℕ}

def accumulate (condition weight : Term (k+1)) := scan vertexCount (choose condition weight 0)
def arity (i v : Term k) := accumulate (member (lift i) (lift v) here) 1
def preceding (i v : Term k) := accumulate (prior (lift i) (lift v) here) 1
def precedingWords (i v : Term k) := accumulate (prior (lift i) (lift v) here) (2*blockSize (lift i) here - 1)

def initialTags (a j : Term k) :=
  lookup a (fun ar => lookup j (fun pos => .lit (tagCount ar (pos+1))) 5) 6

def distance (i v : Term k) := precedingWords i v + initialTags (arity i v) (preceding i v)

def position (i v : Term k) :=
  scan (stagesCount-1) (choose (leq (lift i) here) (distance here (lift v)) 0)

variable [Fintype V] [DecidableEq V] {n : ℕ} (o : Fin n ≃ V) {G : SimpleGraph V} (S : PartitionSequence G 2)

def Named (i : ℕ) (u : V) (F : Finset (Finset V)) := (o.symm u).val = first o (part S i u) ∧ part S i u ∈ F

theorem family_iff {i : ℕ} (hi : i < S.stepCount) (u v : V) :
    part S i u ∈ family S i v ↔ part S (i+1) u = part S (i+1) v := by
  rw [family,PartitionHierarchy.mem_constituents]
  exact ⟨fun ⟨_,sub⟩ => part_eq S hi (part_spec S hi v).1 (sub (part_spec S hi.le u).2),
    fun e => ⟨(part_spec S hi.le u).1,by rw [← e]; exact part_refines S (Nat.le_succ i) hi u⟩⟩

theorem sum_names {i : ℕ} (hi : i ≤ S.stepCount) (F : Finset (Finset V)) (sub : F ⊆ auxiliary G S i)
    (f : Finset V → ℕ) [DecidablePred (fun u => Named o S i u F)] :
    (∑ u : V, if Named o S i u F then f (part S i u) else 0) = F.sum f := by
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun u _ => part S i u)
  · intro u h; exact (Finset.mem_filter.mp h).2.2
  · intro u hu v hv eq
    have a := (Finset.mem_filter.mp hu).2.1
    have b := (Finset.mem_filter.mp hv).2.1
    exact o.symm.injective (Fin.ext (a.trans ((congrArg (first o) eq).trans b.symm)))
  · intro U hu
    obtain ⟨a,ha,mem,_⟩ := first_spec o ((auxiliary_parts S hi).nonempty _ (sub hu))
    have eq := part_eq S hi (sub hu) mem
    refine ⟨o a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,eq⟩
    simpa only [Named,eq,Equiv.symm_apply_apply] using And.intro ha hu
  · intro _ _; rfl

variable (ρ : Fin k → ℕ)

theorem member_spec (s v x : Term k) {i : ℕ} (hi : i < S.stepCount) (a b : V)
    (hs : GraphQueries.read o G S s ρ = i) (ha : GraphQueries.read o G S v ρ = o.symm a)
    (hb : GraphQueries.read o G S x ρ = o.symm b) :
    Holds (member s v x) (words o G S) (words o G S).length ρ ↔ Named o S i b (family S i a) := by
  let j : Stage S := ⟨i,by omega⟩
  let l : Stage S := ⟨i+1,by omega⟩
  have t := pair_spec o S (childName false true false true) s (s+1) v x ρ j l a b hs
    (by simpa only [GraphQueries.read,eval_add,eval_num,l] using congrArg (·+1) hs) ha hb
  refine t.trans ?_
  simp only [childName,meaning,least_spec,aux_equals,Bool.false_eq_true,if_false,if_true,Named,family_iff S hi,j,l]

theorem prior_spec (s v x : Term k) {i : ℕ} (hi : i < S.stepCount) (a b : V)
    (hs : GraphQueries.read o G S s ρ = i) (ha : GraphQueries.read o G S v ρ = o.symm a)
    (hb : GraphQueries.read o G S x ρ = o.symm b) :
    Holds (prior s v x) (words o G S) (words o G S).length ρ ↔ Named o S i b (earlier o S i a) := by
  let j : Stage S := ⟨i,by omega⟩
  let l : Stage S := ⟨i+1,by omega⟩
  have t := pair_spec o S (earlierName false true false true) s (s+1) v x ρ j l a b hs
    (by simpa only [GraphQueries.read,eval_add,eval_num,l] using congrArg (·+1) hs) ha hb
  refine t.trans ?_
  simp only [earlierName,meaning,childName,least_spec,aux_equals,before_spec,Bool.false_eq_true,
    if_false,if_true,Named,earlier,Finset.mem_filter,family_iff S hi,j,l]
  grind

theorem accumulate_spec (test weight : Term (k+1)) {i : ℕ} (hi : i ≤ S.stepCount)
    (F : Finset (Finset V)) (sub : F ⊆ auxiliary G S i) (f : Finset V → ℕ)
    (ok : ∀ u, Holds test (words o G S) (words o G S).length (Fin.cases (o.symm u).val ρ) ↔ Named o S i u F)
    (wt : ∀ u, GraphQueries.read o G S weight (Fin.cases (o.symm u).val ρ) = f (part S i u)) :
    GraphQueries.read o G S (accumulate test weight) ρ = F.sum f := by
  classical
  rw [← sum_names o S hi F sub f]
  apply vertex_sum
  intro u
  have cond := ok u
  simp only [Holds] at cond
  simp only [GraphQueries.read] at wt ⊢
  simp only [eval_choose,cond,wt,eval_num]

theorem counts (s v : Term k) {i : ℕ} (hi : i < S.stepCount) (u : V)
    (hs : GraphQueries.read o G S s ρ = i) (hv : GraphQueries.read o G S v ρ = o.symm u) :
    GraphQueries.read o G S (arity s v) ρ = (family S i u).card ∧
    GraphQueries.read o G S (preceding s v) ρ = (earlier o S i u).card ∧
    GraphQueries.read o G S (precedingWords s v) ρ = (earlier o S i u).sum (fun U => 2*U.card-1) := by
  let η (x : V) : Fin (k+1) → ℕ := Fin.cases (o.symm x).val ρ
  have below : family S i u ⊆ auxiliary G S i := fun _ h => (PartitionHierarchy.mem_constituents.mp h).1
  have before : earlier o S i u ⊆ auxiliary G S i := (Finset.filter_subset ..).trans below
  have ltS (x : V) : GraphQueries.read o G S (lift s) (η x) = i := by simpa [η,GraphQueries.read] using hs
  have ltV (x : V) : GraphQueries.read o G S (lift v) (η x) = o.symm u := by simpa [η,GraphQueries.read] using hv
  have mem (x : V) := member_spec o S (η x) (lift s) (lift v) here hi u x (ltS x) (ltV x) rfl
  have prev (x : V) := prior_spec o S (η x) (lift s) (lift v) here hi u x (ltS x) (ltV x) rfl
  refine ⟨?_,?_,?_⟩
  · simpa only [arity,Finset.sum_const,smul_eq_mul,mul_one] using
      accumulate_spec o S ρ _ 1 hi.le _ below (fun _ => 1) mem (fun _ => rfl)
  · simpa only [preceding,Finset.sum_const,smul_eq_mul,mul_one] using
      accumulate_spec o S ρ _ 1 hi.le _ before (fun _ => 1) prev (fun _ => rfl)
  · apply accumulate_spec o S ρ _ _ hi.le _ before _ prev
    intro x
    have sz := size_spec o S (lift s) here (η x) (⟨i,by omega⟩ : Stage S) x (ltS x) rfl
    simpa only [GraphQueries.read,eval_mul,eval_num,eval_sub,η] using congrArg (fun m => 2*m-1) sz

theorem distance_spec (s v : Term k) {i : ℕ} (hi : i < S.stepCount) (u : V)
    (hs : GraphQueries.read o G S s ρ = i) (hv : GraphQueries.read o G S v ρ = o.symm u) :
    GraphQueries.read o G S (distance s v) ρ = shift o S i u := by
  obtain ⟨ar,pre,total⟩ := counts o S ρ s v hi u hs hv
  have bound := (PartitionHierarchy.child_bound G S i hi _ (part_spec S hi u).1).1
  change (family S i u).card ≤ 5 at bound
  have sub : earlier o S i u ⊂ family S i u := Finset.ssubset_iff_of_subset (Finset.filter_subset ..) |>.mpr
    ⟨part S i u,family_self S hi u,by simp⟩
  have priorBound := Finset.card_lt_card sub
  simp only [GraphQueries.read] at ar pre total ⊢
  have sizeA : (arity s v).eval (words o G S) (words o G S).length ρ < 6 := by omega
  have sizeP : (preceding s v).eval (words o G S) (words o G S).length ρ < 5 := by omega
  simp only [distance,eval_add,total,initialTags,lookup_value _ _ _ _ _ 6 sizeA,
    ar,lookup_value _ _ _ _ _ 5 sizeP,pre,Term.eval,shift]

theorem position_spec (s v : Term k) (i : ℕ) (u : V) (hs : GraphQueries.read o G S s ρ = i)
    (hv : GraphQueries.read o G S v ρ = o.symm u) :
    GraphQueries.read o G S (position s v) ρ = origin o S i u := by
  apply stage_sum
  intro j hj
  have dist := distance_spec o S (Fin.cases j ρ) here (lift v) hj u rfl (by simpa [GraphQueries.read] using hv)
  have le : Holds (leq (lift s) here) (words o G S) (words o G S).length (Fin.cases j ρ) ↔ i ≤ j := by
    simp only [holds_le,eval_lift,eval_here]; exact hs ▸ Iff.rfl
  simp only [Holds] at le
  simp only [GraphQueries.read] at dist ⊢
  simp only [eval_choose,le,dist,eval_num]

end Lax528502Proofs.ShiftProgram
