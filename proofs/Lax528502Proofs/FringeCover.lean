import Lax528502Proofs.AuxiliaryParts
import Lax528502Proofs.ChainPieces

namespace Lax528502Proofs.FringeCover

open Lax528502 Lax528502.Fringes Lax528502.ChainCuts Lax228581.TwinWidth
open Lax528502Proofs.PartitionStages Lax528502Proofs.RedMerges Lax528502Proofs.RedComponents
open Lax528502Proofs.Receivers Lax528502Proofs.FringeLocal Lax528502Proofs.AuxiliaryParts Lax528502Proofs.ChainPieces

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [Fintype V] [DecidableEq V] in
theorem complete_column {U D : Finset V} (h : Homogeneous G U D) {u v : V}
    (hu : u ∈ U) (hv : v ∈ D) (adj : G.Adj u v) : ∀ x ∈ U, G.Adj x v :=
  h.elim (fun a x hx => a x hx v hv) (fun n => (n u hu v hv adj).elim)

/-- With no incident selected edge the region consists of whole original
parts. Every crossing column at each such part is empty or complete. -/
theorem closed_region (S : PartitionSequence G 2) {i : ℕ} (hi : i ≤ S.stepCount) {R : Finset V}
    (closed : ∀ {U D}, Linked G (S.partition i) R U → ¬ Selected G (S.partition i) U D)
    {U : Finset V} (hu : U ∈ S.partition i) {v : V} (vu : v ∈ U) :
    v ∈ region S i R ↔ Linked G (S.partition i) R U := by
  constructor
  · intro h
    obtain ⟨Q,r,l⟩ := mem_region.mp h
    rcases (receives_iff hi hu vu).mp r with s | ⟨rfl,_⟩
    · exact (closed l (selected_symm s.1)).elim
    · exact l
  · intro l
    have stay : Receives G S i v U := ⟨U,hu,vu,.inr ⟨rfl,fun ⟨_,s,_⟩ => closed l s⟩⟩
    exact (receiver_region hi stay).mpr l

theorem closed_cover (S : PartitionSequence G 2) {i : ℕ} (hi : i ≤ S.stepCount) {R : Finset V}
    (small : (group G (S.partition i) R).card ≤ 4)
    (closed : ∀ {U D}, Linked G (S.partition i) R U → ¬ Selected G (S.partition i) U D) :
    Nonempty (Cover G (region S i R) 4) := by
  classical
  let X := region S i R
  let piece (U : Finset V) := biclique G X (U ∩ X) Finset.inter_subset_right
  apply assemble (l := (group G (S.partition i) R).toList.map piece) (by simpa using small)
  intro u ux v vx uv
  obtain ⟨U,hu,uu⟩ := (stages S hi).cover u
  obtain ⟨D,hd,vd⟩ := (stages S hi).cover v
  have lu := (closed_region S hi closed hu uu).mp ux
  have ld : ¬ Linked G (S.partition i) R D := fun l => vx ((closed_region S hi closed hd vd).mpr l)
  have hom : Homogeneous G U D := by
    by_contra fail
    have e : Red G (S.partition i) U D := ⟨hu,hd,fun eq => ld (eq ▸ lu),fail⟩
    exact ld (lu.tail ⟨e,closed lu⟩)
  refine ⟨piece U,List.mem_map.mpr ⟨U,by simpa using mem_group.mpr ⟨hu,lu⟩,rfl⟩,?_⟩
  exact in_biclique (Finset.mem_inter.mpr ⟨uu,ux⟩) vx (fun x hx =>
    complete_column hom uu vd uv x (Finset.mem_inter.mp hx).1)

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure SideCover (S : PartitionSequence G 2) (i : ℕ) (B A : Finset V) where
  chain : ChainOn G (region S i B ∩ B) (A \ region S i B)
  extra : Piece G (region S i B)
  incoming : ∀ {u v}, u ∈ region S i B → u ∈ A → v ∉ region S i B → v ∉ B → G.Adj u v → u ∈ extra.neighbors v
  outgoing : ∀ {u v}, u ∈ region S i B → v ∉ region S i B → Sends S i v B A → G.Adj u v → u ∈ extra.neighbors v

theorem side_cover (S : PartitionSequence G 2) {i : ℕ} (hi : i ≤ S.stepCount) {B A C : Finset V}
    (f : Fan G (S.partition i) B A C) : Nonempty (SideCover S i B A) := by
  classical
  let X := region S i B
  rcases f.left with s | one
  · let F := fringe G S i B A
    have member {v} (va : v ∈ A) : v ∈ X ↔ v ∈ F := f.selected_region hi s va
    rcases fringe_cases S hi s with ⟨empty,chain⟩ | ⟨w,chain⟩ | ⟨w,chain⟩
    · have none {v : V} (hv : v ∈ F) : False := by change v ∈ fringe G S i B A at hv; simp [empty] at hv
      exact ⟨⟨chain_mono chain Finset.inter_subset_right Finset.sdiff_subset,blank G X,
        fun ux ua _ _ _ => (none ((member ua).mp ux)).elim,fun _ _ send _ => (none send.2).elim⟩⟩
    · have disF {u : V} (ux : u ∈ X) (uf : u ∈ F) := f.sent_out hi (w.1 uf) ⟨s,uf⟩ ux
      have disA {u : V} (ux : u ∈ X) (ua : u ∈ A) := disF ux ((member ua).mp ux)
      have coreSub : X ∩ B ⊆ B \ F := fun _ h => Finset.mem_sdiff.mpr
        ⟨(Finset.mem_inter.mp h).2,disF (Finset.mem_inter.mp h).1⟩
      refine ⟨⟨chain_mono chain coreSub Finset.sdiff_subset,outsideBiclique G X F,
        fun ux ua _ _ _ => (disA ux ua).elim,?_⟩⟩
      intro u v ux vx send uv
      rcases w.uniform hi (disF ux) (disA ux) with all | none
      · exact in_outside ux vx send.2 (fun z hz => (all z hz).symm)
      · exact (none v send.2 uv.symm).elim
    · have sub : F ⊆ X := fun _ h => (member (w.1 h)).mpr h
      have outSub : A \ X ⊆ A \ F := fun _ h => Finset.mem_sdiff.mpr
        ⟨(Finset.mem_sdiff.mp h).1,fun hf => (Finset.mem_sdiff.mp h).2 (sub hf)⟩
      refine ⟨⟨chain_mono chain Finset.inter_subset_right outSub,biclique G X F sub,?_,
        fun _ vx send _ => (vx (sub send.2)).elim⟩⟩
      intro u v ux ua vx vb uv
      have uf := (member ua).mp ux
      rcases w.uniform hi (fun hv => vx (sub hv)) vb with all | none
      · exact in_biclique uf vx all
      · exact (none u uf uv).elim
  · have sub : A ⊆ X := f.leaf_region hi one
    have empty : A \ X = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr sub
    refine ⟨⟨by change ChainOn G (X ∩ B) (A \ X); simp [empty,ChainOn],biclique G X A sub,?_,?_⟩⟩
    · intro u v _ ua vx vb uv
      obtain ⟨D,hd,vd⟩ := (stages S hi).cover v
      have hom : Homogeneous G A D := by
        by_contra fail
        have r : Red G (S.partition i) A D := ⟨f.ba.2.1,hd,fun e => vx (sub (e ▸ vd)),fail⟩
        exact vb (only_neighbor r (red_symm f.ba) one ▸ vd)
      exact in_biclique ua vx (complete_column hom ua vd uv)
    · intro u v _ _ send _
      have two := (selected_degrees send.1 (fun _ h => S.redDegree_le i hi h)).2
      omega

theorem fan_cover (S : PartitionSequence G 2) {i : ℕ} (hi : i ≤ S.stepCount) {B A C : Finset V}
    (f : Fan G (S.partition i) B A C) : Nonempty (Cover G (region S i B) 4) := by
  classical
  obtain ⟨left⟩ := side_cover S hi f
  obtain ⟨right⟩ := side_cover S hi f.swap
  let X := region S i B
  let K := X ∩ B
  let l := core G X K A Finset.inter_subset_left left.chain
  let r := core G X K C Finset.inter_subset_left right.chain
  apply assemble (l := [l,r,left.extra,right.extra]) (by simp)
  intro u ux v vx uv
  by_cases vb : v ∈ B
  · rcases f.omitted_center hi vb vx with sl | sr
    · exact ⟨left.extra,by simp,left.outgoing ux vx sl uv⟩
    · exact ⟨right.extra,by simp,right.outgoing ux vx sr uv⟩
  rcases f.vertices hi ux with ub | ua | uc
  · have uk : u ∈ K := Finset.mem_inter.mpr ⟨ux,ub⟩
    by_cases va : v ∈ A
    · exact ⟨l,by simp,in_core uk vx uv (.inl va)⟩
    by_cases vc : v ∈ C
    · exact ⟨r,by simp,in_core uk vx uv (.inl vc)⟩
    obtain ⟨D,hd,vd⟩ := (stages S hi).cover v
    have hom : Homogeneous G B D := by
      by_contra fail
      have bd : Red G (S.partition i) B D := ⟨f.ba.1,hd,fun e => vb (e ▸ vd),fail⟩
      rcases neighbor_cases (S.redDegree_le i hi f.ba.1) f.ba f.bc f.distinct bd with rfl | rfl
      · exact va vd
      · exact vc vd
    exact ⟨l,by simp,in_core uk vx uv (.inr (fun x hx => complete_column hom ub vd uv x (Finset.mem_inter.mp hx).2))⟩
  · exact ⟨left.extra,by simp,left.incoming ux ua vx vb uv⟩
  · exact ⟨right.extra,by simp,right.incoming ux uc vx vb uv⟩

/--
---
conclusion: Lax528502.Fringes.four_chains
---
Each closed red component contributes one complete bipartite graph per part.
At a component incident with a selected edge, each of the central part's
two neighbors contributes one chain of core edges and one biclique for the
fringe or the endpoint. Together they cover every crossing graph edge.
-/
theorem four_chains (G : SimpleGraph V) (S : PartitionSequence G 2) (i : ℕ) (hi : i ≤ S.stepCount)
    (X : Finset V) (hX : X ∈ auxiliary G S i) : Nonempty (Cover G X 4) := by
  obtain ⟨_,R,hr,rfl⟩ := mem_aux.mp hX
  rcases classify hr (fun _ h => S.redDegree_le i hi h) with ⟨small,closed⟩ | ⟨B,A,C,link,ba,bc,ac,a,c⟩
  · exact closed_cover S hi small closed
  · rw [region_eq link]
    exact fan_cover S hi ⟨ba,bc,ac,a,c⟩

end Lax528502Proofs.FringeCover
