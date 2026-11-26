import Lax528502Proofs.ConnectionPorts

namespace Lax528502Proofs.CountingPorts

open Lax528502.MimWidth NeighborProfiles BoundaryConnectivity ConnectionPorts Relation
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- Each crossing edge has a walk of length 3 through named vertices. The
names work for every replacement with the same outside neighborhood. -/
theorem names {w : ℕ} {A S T : Finset V} (width : cutMim G A≤w) (inside : S⊆A) (outside : T⊆Aᶜ) :
    ∃ X⊆S, ∃ Y⊆T, X.card≤w ∧ Y.card≤w*w ∧ Same G A X S ∧
      ∀ R⊆A, Same G A X R → ∀ r∈R, ∀ t∈T, G.Adj r t →
        ∃ x∈X, ∃ b∈Y, G.Adj r b ∧ G.Adj b x ∧ G.Adj x t := by
  classical
  obtain ⟨X,xS,cx,same⟩ := small G A S inside
  let N (x : V) := T.filter (G.Adj x)
  have pick (x : V) := small G Aᶜ (N x) ((Finset.filter_subset ..).trans outside)
  choose B sub size neigh using pick
  let Y := X.biUnion B
  have yT : Y⊆T := by
    intro y hy; obtain ⟨x,_,h⟩ := Finset.mem_biUnion.mp hy; exact (Finset.mem_filter.mp (sub x h)).1
  have smallB (x : V) : (B x).card≤w := (size x).trans ((CutMatching.complement A).le.trans width)
  have cy : Y.card≤w*w := calc
    _ ≤ ∑ x∈X, (B x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x∈X, w := Finset.sum_le_sum fun x _ => smallB x
    _ ≤ w*w := by simpa using Nat.mul_le_mul_right w (cx.trans width)
  refine ⟨X,xS,Y,yT,cx.trans width,cy,same,?_⟩
  intro R rA s r hr t ht rt
  obtain ⟨x,hx,xt⟩ := (s t (Finset.mem_compl.mp (outside ht))).mpr ⟨r,hr,rt⟩
  obtain ⟨b,hb,br⟩ := (neigh x r (by simpa using rA hr)).mpr ⟨t,Finset.mem_filter.mpr ⟨ht,xt⟩,rt.symm⟩
  exact ⟨x,hx,b,Finset.mem_biUnion.mpr ⟨x,hx,hb⟩,br.symm,(Finset.mem_filter.mp (sub x hb)).2.symm,xt⟩

omit [Fintype V] in
/-- Removing unnamed crossing edges preserves every component. -/
theorem reach {R T X Y : Finset V} (xR : X⊆R) (yT : Y⊆T)
    (ports : ∀ r∈R, ∀ t∈T, G.Adj r t → ∃ x∈X, ∃ b∈Y, G.Adj r b ∧ G.Adj b x ∧ G.Adj x t) (a b : V) :
    EqvGen (within G (R∪T)) a b ↔ EqvGen (either (side G R Y) (side G T X)) a b := by
  let E := either (side G R Y) (side G T X)
  have cross {r t : V} (hr : r∈R) (ht : t∈T) (rt : G.Adj r t) : EqvGen E r t := by
    obtain ⟨x,hx,b,hb,rb,bx,xt⟩ := ports r hr t ht rt
    exact .trans _ _ _ (.rel _ _ (Or.inl (intoPort G hr hb rb)))
      (.trans _ _ _ (.rel _ _ (Or.inl (fromPort G hb (xR hx) bx))) (.rel _ _ (Or.inr (fromPort G hx ht xt))))
  constructor
  · apply BoundaryConnectivity.map id
    rintro u v ⟨hu,hv,adj⟩
    rcases Finset.mem_union.mp hu with ur|ut <;> rcases Finset.mem_union.mp hv with vr|vt
    · exact .rel _ _ (Or.inl (coversBoth G ur vr adj))
    · exact cross ur vt adj
    · exact .symm _ _ (cross vr ut adj.symm)
    · exact .rel _ _ (Or.inr (coversBoth G ut vt adj))
  · apply BoundaryConnectivity.map id
    intro u v h
    rcases h with l|k
    · have sub := Finset.union_subset_union (Finset.Subset.rfl (s := R)) yT
      have hh := support G R Y u v l
      exact .rel _ _ ⟨sub hh.1,sub hh.2,l.1⟩
    · have sub : T∪X⊆R∪T := by rw [Finset.union_comm R T]; exact Finset.union_subset_union Finset.Subset.rfl xR
      have hh := support G T X u v k
      exact .rel _ _ ⟨sub hh.1,sub hh.2,k.1⟩

end Lax528502Proofs.CountingPorts
