import Lax528502Proofs.FringeTrace

namespace Lax528502Proofs.FringeLocal

open Lax528502 Lax528502.Fringes Lax228581.TwinWidth
open Lax528502Proofs.PartitionStages Lax528502Proofs.RedMerges Lax528502Proofs.ChainHistory
open Lax528502Proofs.FringeTrace

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- A nonempty fringe is an earlier block whose sole red neighbor lies
in the opposite final block. -/
def Witness (S : PartitionSequence G 2) (i : ℕ) (F B C : Finset V) : Prop :=
  F ⊆ B ∧ ∃ k < i, ∃ E, Red G (S.partition k) F E ∧ E ⊆ C ∧ redDegree G (S.partition k) F = 1

omit [Fintype V] [DecidableEq V] in
theorem only_neighbor {P : Finset (Finset V)} {F D E : Finset V}
    (d : Red G P F D) (e : Red G P F E) (one : redDegree G P F = 1) : D = E := by
  have card : (redNeighbors G P F).card ≤ 1 := by rw [red_count d.1,one]
  exact Finset.card_le_one.mp card _ (mem_redNeighbors.mpr d) _ (mem_redNeighbors.mpr e)

theorem Witness.nonempty {S : PartitionSequence G 2} {i : ℕ} {F B C : Finset V}
    (h : Witness S i F B C) (hi : i ≤ S.stepCount) : F.Nonempty := by
  obtain ⟨_,k,hk,E,r,_,_⟩ := h
  exact (stages S (hk.le.trans hi)).nonempty _ r.1

/-- Away from the fringe and its opposite block, every vertex is complete
or anticomplete to the entire fringe, including inside its own final block. -/
theorem Witness.uniform {S : PartitionSequence G 2} {i : ℕ} {F B C : Finset V}
    (h : Witness S i F B C) (hi : i ≤ S.stepCount) {v : V} (vf : v ∉ F) (vc : v ∉ C) :
    (∀ u ∈ F, G.Adj u v) ∨ (∀ u ∈ F, ¬ G.Adj u v) := by
  obtain ⟨_,k,hk,E,r,ec,one⟩ := h
  obtain ⟨D,hd,vd⟩ := (stages S (hk.le.trans hi)).cover v
  have ne : F ≠ D := fun e => vf (e ▸ vd)
  have hom : Homogeneous G F D := by
    by_contra fail
    exact vc (ec (only_neighbor (show Red G (S.partition k) F D from ⟨r.1,hd,ne,fail⟩) r one ▸ vd))
  exact hom.imp (fun all u hu => all u hu v vd) (fun none u hu => none u hu v vd)

/-- Once every red lift misses one side of the restriction, all earlier
mixed pairs miss it as well. Later there is at most one red lift at a time. -/
theorem restricted_chain (S : PartitionSequence G 2) {i k : ℕ} (ki : k ≤ i) (hi : i ≤ S.stepCount)
    {B C X Y : Finset V} (s : Selected G (S.partition i) B C) (xb : X ⊆ B) (yc : Y ⊆ C)
    (miss : ∀ p ∈ lifts G (S.partition k) B C, Disjoint p.1 X ∨ Disjoint p.2 Y)
    (good : ∀ j, k < j → j ≤ i → Continues G (S.partition j) B C) : ChainCuts.ChainOn G X Y := by
  apply chain_of_thin S hi s.1.1 s.1.2.1 s.1.2.2.1 xb yc
  intro j hj
  have lift {A D : Finset V} (a : A ∈ S.partition j) (d : D ∈ S.partition j) (mix : Mixed G X Y A D) :
      (A,D) ∈ lifts G (S.partition j) B C :=
    mem_lifts.mpr (red_of_mixed S hj hi s.1.1 s.1.2.1 s.1.2.2.1 xb yc a d mix)
  apply thin_of_one
  intro A D A' D' a d a' d' m m'
  by_cases jk : j ≤ k
  · obtain ⟨p,hp,l,r⟩ := ancestor_lift S jk ki hi s.1.1 s.1.2.1 s.1.2.2.1 (lift a d m)
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := mixed_intersects m
    obtain ⟨ua,ux⟩ := Finset.mem_inter.mp hu
    obtain ⟨vd,vy⟩ := Finset.mem_inter.mp hv
    rcases miss p hp with dl | dr
    · exact (Finset.disjoint_left.mp dl (l ua) ux).elim
    · exact (Finset.disjoint_left.mp dr (r vd) vy).elim
  · obtain ⟨p,eq,_,_⟩ := good _ (by omega) hj
    have first := lift a d m
    have second := lift a' d' m'
    simp only [eq, Finset.mem_singleton] at first second
    exact first.trans second.symm

theorem fringe_cases (S : PartitionSequence G 2) {i : ℕ} (hi : i ≤ S.stepCount)
    {B C : Finset V} (s : Selected G (S.partition i) B C) :
    let F := fringe G S i B C
    (F = ∅ ∧ ChainCuts.ChainOn G B C) ∨
    (Witness S i F B C ∧ ChainCuts.ChainOn G (B \ F) C) ∨
    (Witness S i F C B ∧ ChainCuts.ChainOn G B (C \ F)) := by
  classical
  dsimp only
  obtain ⟨k,ki,stop,good⟩ := trace_stage S hi s
  have val := fringe_at S ki stop good
  rcases stop with empty | ⟨p,one,degs⟩
  · exact .inl ⟨by simpa [empty] using val,
      restricted_chain S ki.le hi s (by rfl) (by rfl) (by simp [empty]) good⟩
  · obtain ⟨red,pb,pc⟩ := mem_lifts.mp (show p ∈ lifts G (S.partition k) B C by simp [one])
    rcases degs with ⟨a,b⟩ | ⟨a,b⟩
    · have eq : fringe G S i B C = p.1 := by simpa [one,a,b] using val
      rw [eq]
      refine .inr (.inl ⟨⟨pb,k,ki,p.2,red,pc,a⟩,
        restricted_chain S ki.le hi s Finset.sdiff_subset (by rfl) ?_ good⟩)
      intro q hq
      obtain rfl : q = p := by simpa [one] using hq
      exact .inl (Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx)
    · have eq : fringe G S i B C = p.2 := by simpa [one,a,b] using val
      rw [eq]
      refine .inr (.inr ⟨⟨pc,k,ki,p.1,red_symm red,pb,b⟩,
        restricted_chain S ki.le hi s (by rfl) Finset.sdiff_subset ?_ good⟩)
      intro q hq
      obtain rfl : q = p := by simpa [one] using hq
      exact .inr (Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx)

theorem witness_disjoint (S : PartitionSequence G 2) {i : ℕ} (hi : i ≤ S.stepCount)
    {F H B A C : Finset V} (a : A ∈ S.partition i) (b : B ∈ S.partition i) (c : C ∈ S.partition i)
    (ba : B ≠ A) (bc : B ≠ C) (ac : A ≠ C) (f : Witness S i F B A) (h : Witness S i H B C) :
    Disjoint F H := by
  obtain ⟨fb,j,ji,D,fd,da,fdeg⟩ := f
  obtain ⟨hb,k,ki,E,he,ec,hdeg⟩ := h
  have contradictionAt {A C F H D E : Finset V} {j k : ℕ}
      (a : A ∈ S.partition i) (c : C ∈ S.partition i) (ba : B ≠ A) (ac : A ≠ C)
      (jk : j ≤ k) (ki : k ≤ i)
      (fd : Red G (S.partition j) F D) (fb : F ⊆ B) (da : D ⊆ A)
      (he : Red G (S.partition k) H E) (ec : E ⊆ C) (hdeg : redDegree G (S.partition k) H = 1)
      {v : V} (vf : v ∈ F) (vh : v ∈ H) : False := by
    obtain ⟨p,hp,l,_⟩ := ancestor_lift S jk ki hi b a ba
      (p := (F,D)) (mem_lifts.mpr ⟨fd,fb,da⟩)
    obtain ⟨rr,_,pa⟩ := mem_lifts.mp hp
    have eq := (stages S (ki.trans hi)).unique rr.1 he.1 (l vf) vh
    have edge : Red G (S.partition k) H p.2 := eq ▸ rr
    have de := only_neighbor edge he hdeg
    obtain ⟨w,hw⟩ := (stages S (ki.trans hi)).nonempty _ rr.2.1
    exact ac ((stages S hi).unique a c (pa hw) (ec (de ▸ hw)))
  apply Finset.disjoint_left.mpr
  intro v vf vh
  rcases le_total j k with jk | kj
  · exact contradictionAt a c ba ac jk ki.le fd fb da he ec hdeg vf vh
  · exact contradictionAt c a bc ac.symm kj ji.le he hb ec fd da fdeg vh vf

end Lax528502Proofs.FringeLocal
