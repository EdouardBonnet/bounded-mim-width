import Lax528502.PartitionHierarchy

namespace Lax528502Proofs.AuxiliaryTree

open Lax528502 Lax528502.AuxiliaryTree Lax759944.RamPolytime Lax228581.TwinWidth

private theorem all_mono {V : Type} {P Q : AuxiliaryTree.Tree V → Prop}
    (imp : ∀ s, P s → Q s) (h : AuxiliaryTree.Tree V) (hp : h.All P) : h.All Q := by
  induction h <;> simp_all [Tree.All]

theorem certified_of {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S : PartitionSequence G 2}
    {h : Option (AuxiliaryTree.Tree V)} (valid : PartitionHierarchy.FromPartitions G S h) : Certified G h := by
  cases h with
  | none => exact valid
  | some h =>
    refine ⟨valid.1, all_mono (P := fun s => ∃ i ≤ S.stepCount, s.support ∈ Fringes.auxiliary G S i)
      (fun s hs => ?_) h valid.2⟩
    obtain ⟨i, hi, mem⟩ := hs
    exact Fringes.four_chains G S i hi s.support mem

/--
---
conclusion: Lax528502.AuxiliaryTree.construct
---
The hierarchy builder creates a node for each new auxiliary part. Apply
the chain-cover lemma at the partition stage where that part occurs.
-/
theorem construct :
    ∃ build : List ℕ → List ℕ, RamPolytime build ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (order : Fin n ≃ V)
        (G : SimpleGraph V) (S : PartitionSequence G 2),
        ∃ h, Certified G h ∧ build (ContractionInput.encode order G S) = AuxiliaryTree.encode order h := by
  obtain ⟨build, hp, hc⟩ := PartitionHierarchy.construct
  refine ⟨build, hp, ?_⟩
  intro V _ _ n order G S
  obtain ⟨h, valid, he⟩ := hc order G S
  exact ⟨h,certified_of valid,he⟩

end Lax528502Proofs.AuxiliaryTree
