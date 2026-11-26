import Lax528502Proofs.BoundaryConnectivity

namespace Lax528502Proofs.ConnectionPorts

open Lax528502.MimWidth NeighborProfiles BoundaryConnectivity Relation
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- The inside graph includes its original edges and its edges to named
vertices on the other side. -/
def side (S Y : Finset V) : Edges V := fun u v =>
  G.Adj u v ∧ ((u∈S ∧ v∈S∪Y) ∨ (v∈S ∧ u∈S∪Y))

omit [Fintype V] in
theorem support (S Y : Finset V) : supported (side G S Y) (S∪Y) := by
  rintro u v ⟨_,⟨s,h⟩|⟨s,h⟩⟩
  · exact ⟨Finset.mem_union_left _ s,h⟩
  · exact ⟨h,Finset.mem_union_left _ s⟩

omit [Fintype V] in
theorem coversBoth {S Y : Finset V} {u v : V} (a : u∈S) (b : v∈S) (h : G.Adj u v) : side G S Y u v :=
  ⟨h,Or.inl ⟨a,Finset.mem_union_left _ b⟩⟩
omit [Fintype V] in
theorem intoPort {S Y : Finset V} {u v : V} (a : u∈S) (b : v∈Y) (h : G.Adj u v) : side G S Y u v :=
  ⟨h,Or.inl ⟨a,Finset.mem_union_right _ b⟩⟩
omit [Fintype V] in
theorem fromPort {S Y : Finset V} {u v : V} (a : u∈Y) (b : v∈S) (h : G.Adj u v) : side G S Y u v :=
  ⟨h,Or.inr ⟨b,Finset.mem_union_right _ a⟩⟩

def capacity (w : ℕ) := 2*w+w*w+2

/-- At most one additional inside vertex per pair of sparse
representatives suffices. Every crossing edge then has a walk using
only crossing edges incident to named vertices. -/
theorem find {w : ℕ} {A S T : Finset V} (width : cutMim G A≤w) (inside : S⊆A) (outside : T⊆Aᶜ)
    (full : spans (within G (S∪T)) (S∪T)) :
    ∃ X⊆S, ∃ Y⊆T, X.card+Y.card≤capacity w ∧ (X∪Y).Nonempty ∧
      spans (either (side G S Y) (side G T X)) (S∪T) := by
  classical
  obtain ⟨root,hroot⟩ := full.1
  obtain ⟨U,uS,cu,hU⟩ := small G A S inside
  obtain ⟨B,bT,cb,hB⟩ := small G Aᶜ T outside
  let path (p : V×V) := ∃ a∈S, ∃ b∈T, G.Adj p.2 a ∧ G.Adj a b ∧ G.Adj p.1 b
  let pairs := (U×ˢB).filter path
  let rep (p : V×V) := if h : path p then h.choose else root
  let extra := pairs.image rep
  have choice {p : V×V} (h : path p) : rep p∈S ∧ ∃ b∈T, G.Adj p.2 (rep p) ∧ G.Adj (rep p) b ∧ G.Adj p.1 b := by
    unfold rep; rw [dif_pos h]; exact h.choose_spec
  have extraS : extra⊆S := by
    intro z hz; obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    exact (choice (Finset.mem_filter.mp hp).2).1
  let X := (U∪extra)∪({root}∩S)
  let Y := B∪({root}∩T)
  have xS : X⊆S := Finset.union_subset (Finset.union_subset uS extraS) Finset.inter_subset_right
  have yT : Y⊆T := Finset.union_subset bT Finset.inter_subset_right
  have ux : U⊆X := Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
  have by' : B⊆Y := Finset.subset_union_left
  have more : extra.card≤U.card*B.card := calc
    _ ≤ pairs.card := Finset.card_image_le
    _ ≤ (U×ˢB).card := Finset.card_le_card (Finset.filter_subset ..)
    _ = _ := Finset.card_product ..
  have bsmall : B.card≤w := cb.trans ((CutMatching.complement A).le.trans width)
  have bound : X.card+Y.card≤capacity w := by
    have one (Z : Finset V) : (({root}: Finset V)∩Z).card≤1 := (Finset.card_le_card Finset.inter_subset_left).trans_eq (Finset.card_singleton root)
    have x := Finset.card_union_le (U∪extra) ({root}∩S)
    have u := Finset.card_union_le U extra
    have y := Finset.card_union_le B ({root}∩T)
    have := one S; have := one T
    have := cu.trans width
    have := more.trans (Nat.mul_le_mul (cu.trans width) bsmall)
    change ((U∪extra)∪({root}∩S)).card+(B∪({root}∩T)).card≤2*w+w*w+2
    omega
  have rootIn : root∈X∪Y := by
    rcases Finset.mem_union.mp hroot with h|h
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _,h⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _,h⟩))
  let E := either (side G S Y) (side G T X)
  have across {u v : V} (s : u∈S) (t : v∈T) (adj : G.Adj u v) : EqvGen E u v := by
    obtain ⟨x,hx,xb⟩ := (hU v (Finset.mem_compl.mp (outside t))).mpr ⟨u,s,adj⟩
    obtain ⟨y,hy,ya⟩ := (hB u (by simpa using inside s)).mpr ⟨v,t,adj.symm⟩
    let p := (x,y)
    have pathP : path p := ⟨u,s,v,t,ya,adj,xb⟩
    obtain ⟨aS,b,bIn,yr,rb,xb'⟩ := choice pathP
    have marked : rep p∈X := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,pathP⟩,rfl⟩))
    have e1 : E u y := Or.inl (intoPort G s (by' hy) ya.symm)
    have e2 : E y (rep p) := Or.inl (fromPort G (by' hy) aS yr)
    have e3 : E (rep p) b := Or.inr (fromPort G marked bIn rb)
    have e4 : E b x := Or.inr (intoPort G bIn (ux hx) xb'.symm)
    have e5 : E x v := Or.inr (fromPort G (ux hx) t xb)
    exact .trans _ _ _ (.rel _ _ e1) (.trans _ _ _ (.rel _ _ e2)
      (.trans _ _ _ (.rel _ _ e3) (.trans _ _ _ (.rel _ _ e4) (.rel _ _ e5))))
  refine ⟨X,xS,Y,yT,bound,⟨root,rootIn⟩,full.1,?_⟩
  intro u hu v hv
  apply BoundaryConnectivity.map id (E := within G (S∪T)) (F := E) _ (full.2 u hu v hv)
  rintro a b ⟨ha,hb,adj⟩
  rcases Finset.mem_union.mp ha with aS|aT <;> rcases Finset.mem_union.mp hb with bS|bT
  · exact .rel _ _ (Or.inl (coversBoth G aS bS adj))
  · exact across aS bT adj
  · exact .symm _ _ (across bS aT adj.symm)
  · exact .rel _ _ (Or.inr (coversBoth G aT bT adj))

end Lax528502Proofs.ConnectionPorts
