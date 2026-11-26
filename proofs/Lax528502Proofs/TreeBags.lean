import Lax528502.TreeBags
import Lax528502.TreeIndependenceBound

namespace Lax528502Proofs.TreeBags

open Lax528502 Lax528502.AuxiliaryTree Lax528502.TreeBags Lax528502.TreeIndependence
open Lax228581.TwinWidth Lax228581.Treewidth Lax808846.Ram

variable {V : Type}

private theorem children_all {P : AuxiliaryTree.Tree V → Prop} {s : AuxiliaryTree.Tree V}
    (hs : s.All P) : ∀ u ∈ children s, u.All P := by
  cases s <;> simp_all [children, Tree.All]

private theorem subtrees_all {P : AuxiliaryTree.Tree V → Prop} (h : AuxiliaryTree.Tree V)
    (hc : h.All P) : ∀ s ∈ subtrees h, s.All P := by
  induction h <;> simp_all [subtrees, Tree.All] <;> grind

private theorem root_all {P : AuxiliaryTree.Tree V → Prop} {s : AuxiliaryTree.Tree V}
    (hs : s.All P) : P s := by cases s <;> first | exact hs | exact hs.1

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V}

private theorem child_bound (t : ℕ) (ht : 2 ≤ t) (hfree : InducedBicliqueFree G t)
    (A : Finset V) (indA : G.IsIndepSet (A : Set V)) (cs : List (AuxiliaryTree.Tree V))
    (covered : ∀ s ∈ cs, Nonempty (ChainCuts.Cover G s.support 4)) :
    (A ∩ childLabels G (4 * (t-1)) cs).card ≤ cs.length * (4 * (4 * (t-1))) := by
  classical
  induction cs with
  | nil => simp [childLabels]
  | cons c cs ih =>
    have hc := (ChainCuts.independence_bounds (covered c (by simp)).some ht hfree).2
      (A ∩ ChainCuts.inside G c.support (4 * (t-1))) Finset.inter_subset_right
      (indA.mono (show (↑(A ∩ _) : Set V) ⊆ A from Finset.inter_subset_left))
    have hcs := ih (fun s hs => covered s (List.mem_cons_of_mem _ hs))
    change (A ∩ (ChainCuts.inside G c.support _ ∪ childLabels G _ cs)).card ≤ _
    rw [Finset.inter_union_distrib_left]
    apply (Finset.card_union_le ..).trans
    calc
      _ ≤ 4 * (4*(t-1)) + cs.length * (4 * (4*(t-1))) := Nat.add_le_add hc hcs
      _ = _ := by rw [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem one_bag (t : ℕ) (ht : 2 ≤ t) (hfree : InducedBicliqueFree G t)
    (s : AuxiliaryTree.Tree V) (hc : s.All fun u => Nonempty (ChainCuts.Cover G u.support 4))
    (A : Finset V) (hA : A ⊆ bag G (4*(t-1)) (some s)) (indA : G.IsIndepSet (A : Set V)) :
    A.card ≤ 84 * (t - 1) := by
  classical
  by_cases leaf : children s = []
  · cases s <;> simp [children] at leaf
    rename_i v
    have h := Finset.card_le_card hA
    simp [bag] at h
    omega
  · let k := 4 * (t-1)
    have shape : bag G k (some s) = ChainCuts.heavy G s.support k ∪ childLabels G k (children s) := by
      cases s <;> simp_all [bag, children]
    have root := (ChainCuts.independence_bounds (root_all hc).some ht hfree).1
      (A ∩ ChainCuts.heavy G s.support k) Finset.inter_subset_right
      (indA.mono (show (↑(A ∩ _) : Set V) ⊆ A from Finset.inter_subset_left))
    have child := child_bound t ht hfree A indA (children s) fun u hu =>
      root_all (children_all hc u hu)
    have count : (children s).length ≤ 5 := by cases s <;> simp [children]
    have width := Nat.mul_le_mul_right (4*k) count
    calc
      A.card = (A ∩ bag G k (some s)).card := by rw [Finset.inter_eq_left.mpr hA]
      _ ≤ (A ∩ ChainCuts.heavy G s.support k).card + (A ∩ childLabels G k (children s)).card := by
        rw [shape, Finset.inter_union_distrib_left]; exact Finset.card_union_le ..
      _ ≤ k + 5 * (4*k) := Nat.add_le_add root (child.trans width)
      _ = 84 * (t-1) := by dsimp [k]; omega

/--
---
conclusion: Lax528502.TreeBags.bag_bound
---
At most 5 child labels contribute $4K$ each and the parent contributes $K$,
where $K=4(t-1)$. A leaf bag is a singleton.
-/
theorem bag_bound (G : SimpleGraph V) (t : ℕ) (ht : 2 ≤ t) (hfree : InducedBicliqueFree G t)
    (h : Option (AuxiliaryTree.Tree V)) (hc : Certified G h) (i : Position h) :
    ∀ A ⊆ bag G (4*(t-1)) ((nodes h).get i), G.IsIndepSet (A : Set V) → A.card ≤ 84*(t-1) := by
  intro A hA indA
  have hi := (nodes h).get_mem i
  cases h with
  | none =>
    have hi' : ((nodes (none : Option (AuxiliaryTree.Tree V))).get i) = none := by simpa [nodes] using hi
    simp [Finset.subset_empty.mp (by simpa only [hi', bag] using hA)]
  | some h =>
    obtain ⟨s, hs, eq⟩ := List.mem_map.mp hi
    rw [← eq] at hA
    exact one_bag t ht hfree s (subtrees_all h hc.2 s hs) A hA indA

/--
---
conclusion: Lax528502.TreeIndependenceBound.construct
---
Build the auxiliary tree, compute its bags, and use preorder for the node
numbering. The two incidence matrices on the output tape describe exactly the
tree and bags of the decomposition.
-/
theorem construct :
    ∃ (program : Program) (c : ℕ), 0 < c ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (order : Fin n ≃ V)
        (G : SimpleGraph V) (S : PartitionSequence G 2) (t : ℕ),
        2 ≤ t → InducedBicliqueFree G t →
        ∀ w : ℕ, (n+2) ^ (c*t) < 2^w →
          ∃ (D : TreeDecomposition G) (m : ℕ) (ns : Fin m ≃ D.Node) (steps : ℕ),
            BagBound D (84*(t-1)) ∧ steps ≤ (n+2) ^ (c*t) ∧
              RunsTo w program (ContractionInput.tape (t :: ContractionInput.encode order G S))
                (TreeIndependence.encode order D ns) steps := by
  obtain ⟨build, hbuild, hcorrect⟩ := AuxiliaryTree.construct
  obtain ⟨p, c, hc, label⟩ := TreeBags.compute build hbuild
  refine ⟨p, c, hc, ?_⟩
  intro V _ _ n order G S t ht hfree w hw
  obtain ⟨h, valid, encoded⟩ := hcorrect order G S
  obtain ⟨D, ns, edges, bags⟩ := TreeBags.decomposition G t ht hfree h valid
  obtain ⟨steps, bound, run⟩ := label order G S t ht h valid encoded w hw
  refine ⟨D, _, ns, steps, ?_, bound, ?_⟩
  · intro v
    obtain ⟨i, rfl⟩ := ns.surjective v
    rw [bags i]
    exact TreeBags.bag_bound G t ht hfree h valid i
  · simpa only [TreeIndependence.encode, word, edges, bags] using run

end Lax528502Proofs.TreeBags
