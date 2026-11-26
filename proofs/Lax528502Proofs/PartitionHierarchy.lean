import Lax528502.PartitionHierarchy
import Lax528502Proofs.ReceiverTransport

namespace Lax528502Proofs.PartitionHierarchy

open Lax528502.Fringes Lax528502.PartitionHierarchy Lax228581.TwinWidth
open Lax528502Proofs.PartitionStages Lax528502Proofs.RedMerges Lax528502Proofs.RedComponents
open Lax528502Proofs.Receivers Lax528502Proofs.AuxiliaryParts Lax528502Proofs.ReceiverTransport

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [Fintype V] in
theorem group_card {P : Finset (Finset V)} {R : Finset V} (r : R ∈ P) (deg : ∀ U ∈ P, redDegree G P U ≤ 2) :
    (group G P R).card ≤ 4 := by
  classical
  rcases classify r deg with ⟨small,_⟩ | ⟨B,A,C,link,ba,bc,ac,a,c⟩
  · exact small
  · have sub : group G P R ⊆ {B,A,C} := by
      intro U h
      have l := (linked_symm link).trans (mem_group.mp h).2
      rcases (fan_linked deg ba bc ac a c).mp l with rfl | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp
    have size := Finset.card_le_card sub
    have h₁ := Finset.card_insert_le B ({A,C} : Finset (Finset V))
    have h₂ := Finset.card_insert_le A ({C} : Finset (Finset V))
    simp only [Finset.card_singleton] at h₂
    omega

omit [Fintype V] in
theorem preimage_card {P Q : Finset (Finset V)} (m : Step G P Q) (D : Finset (Finset V)) :
    (P.filter fun U => m.image U ∈ D).card ≤ D.card + 1 := by
  classical
  let pre := P.filter fun U => m.image U ∈ D
  have small : (pre.erase m.r).card ≤ D.card := by
    apply Finset.card_le_card_of_injOn m.image
    · intro U h
      exact (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2
    · intro U hu W hw e
      by_contra ne
      obtain ⟨ur,u⟩ := Finset.mem_erase.mp hu
      obtain ⟨wr,w⟩ := Finset.mem_erase.mp hw
      rcases m.collision (Finset.mem_filter.mp u).1 (Finset.mem_filter.mp w).1 ne e with ⟨_,a⟩ | ⟨a,_⟩
      · exact wr a
      · exact ur a
  change pre.card ≤ _
  by_cases h : m.r ∈ pre
  · have n := Finset.card_erase_add_one h
    omega
  · rw [Finset.erase_eq_of_notMem h] at small
    omega

theorem mem_constituents {S : PartitionSequence G 2} {i : ℕ} {U Y : Finset V} :
    U ∈ constituents G S i Y ↔ U ∈ auxiliary G S i ∧ U ⊆ Y := by
  classical
  exact Finset.mem_filter

/--
---
conclusion: Lax528502.PartitionHierarchy.refines
---
Represent an old component by a part in it, taking the neighbor when the
part is a red leaf. Every old receiver moves to the new component of the
representative's parent. All representatives of one component agree there.
-/
theorem refines (G : SimpleGraph V) (S : PartitionSequence G 2) (i : ℕ) (hi : i < S.stepCount)
    (X : Finset V) (hx : X ∈ auxiliary G S i) : ∃ Y ∈ auxiliary G S (i+1), X ⊆ Y := by
  obtain ⟨ne,R,hr,rfl⟩ := mem_aux.mp hx
  have sub := region_refines S hi R
  have a := linked_mem hr (anchor_linked (fun _ h => S.redDegree_le i hi.le h))
  exact ⟨_,mem_aux.mpr ⟨((Finset.nonempty_iff_ne_empty.mpr ne).mono sub).ne_empty,_,
    (atStage S i hi).image_mem a,rfl⟩,sub⟩

/--
---
conclusion: Lax528502.PartitionHierarchy.child_bound
---
Every old child has a representative whose parent lies in the new residual
component. Such a component has at most 4 parts, and only the merged part
has two preimages. Partition refinement gives the union equality.
-/
theorem child_bound (G : SimpleGraph V) (S : PartitionSequence G 2) (i : ℕ) (hi : i < S.stepCount)
    (Y : Finset V) (hy : Y ∈ auxiliary G S (i+1)) :
    (constituents G S i Y).card ≤ 5 ∧ (constituents G S i Y).biUnion id = Y := by
  classical
  constructor
  · obtain ⟨_,T,ht,rfl⟩ := mem_aux.mp hy
    let m := atStage S i hi
    let D := group G (S.partition (i+1)) T
    let pre := (S.partition i).filter fun U => m.image U ∈ D
    have count : (constituents G S i (region S (i+1) T)).card ≤ pre.card := by
      apply Finset.card_le_card_of_surjOn (region S i)
      intro X hx
      obtain ⟨inOld,sub⟩ := mem_constituents.mp hx
      obtain ⟨ne,R,hr,rfl⟩ := mem_aux.mp inOld
      let A := anchor G (S.partition i) R
      have oldLink : Linked G (S.partition i) R A := anchor_linked m.old_degree
      have ha := linked_mem hr oldLink
      obtain ⟨v,hv⟩ := Finset.nonempty_iff_ne_empty.mpr ne
      obtain ⟨Q,r⟩ := receiver_exists S hi v
      have inA := region_refines S hi R hv
      have linked : Linked G (S.partition (i+1)) T (m.image A) :=
        ((receiver_region hi r).mp (sub hv)).trans (linked_symm ((receiver_region hi r).mp inA))
      exact ⟨A,Finset.mem_filter.mpr ⟨ha,mem_group.mpr ⟨m.image_mem ha,linked⟩⟩,(region_eq oldLink).symm⟩
    have preSize : pre.card ≤ D.card + 1 := preimage_card m D
    have groupSize : D.card ≤ 4 := group_card ht m.new_degree
    omega
  · ext v
    constructor
    · intro hv
      obtain ⟨U,hu,vu⟩ := Finset.mem_biUnion.mp hv
      exact (mem_constituents.mp hu).2 vu
    · intro vy
      obtain ⟨U,hu,vu⟩ := (auxiliary_parts S hi.le).cover v
      obtain ⟨D,hd,sub⟩ := refines G S i hi U hu
      have e := (auxiliary_parts S hi).unique hd hy (sub vu) vy
      exact Finset.mem_biUnion.mpr ⟨U,mem_constituents.mpr ⟨hu,e ▸ sub⟩,vu⟩

end Lax528502Proofs.PartitionHierarchy
