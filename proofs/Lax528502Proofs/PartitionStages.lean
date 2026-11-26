import Lax528502.Fringes

namespace Lax528502Proofs.PartitionStages

open Lax228581.TwinWidth Lax528502.Fringes

variable {V : Type} [DecidableEq V]

/-- Every vertex belongs to a unique nonempty block. -/
structure Parts (P : Finset (Finset V)) : Prop where
  nonempty : ∀ A ∈ P, A.Nonempty
  cover : ∀ v, ∃ A ∈ P, v ∈ A
  unique : ∀ {A B}, A ∈ P → B ∈ P → ∀ {v}, v ∈ A → v ∈ B → A = B

omit [DecidableEq V] in
theorem Parts.disjoint {P : Finset (Finset V)} (h : Parts P) {A B : Finset V}
    (a : A ∈ P) (b : B ∈ P) (ne : A ≠ B) : Disjoint A B :=
  Finset.disjoint_left.mpr fun _ ha hb => ne (h.unique a b ha hb)

def merge (P : Finset (Finset V)) (A B : Finset V) := insert (A ∪ B) ((P.erase A).erase B)

theorem mem_merge {P : Finset (Finset V)} {A B X : Finset V} :
    X ∈ merge P A B ↔ X = A ∪ B ∨ X ∈ P ∧ X ≠ A ∧ X ≠ B := by
  simp [merge, and_comm, and_left_comm, and_assoc]

theorem Parts.merge {P : Finset (Finset V)} (h : Parts P) {A B : Finset V}
    (a : A ∈ P) (b : B ∈ P) : Parts (merge P A B) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X hx
    rcases mem_merge.mp hx with rfl | ⟨hx,_,_⟩
    · exact (h.nonempty _ a).mono Finset.subset_union_left
    · exact h.nonempty _ hx
  · intro v
    obtain ⟨X, hx, hv⟩ := h.cover v
    by_cases e : X = A ∨ X = B
    · refine ⟨A ∪ B, mem_merge.mpr (.inl rfl), ?_⟩
      rcases e with rfl | rfl
      · exact Finset.mem_union_left _ hv
      · exact Finset.mem_union_right _ hv
    · exact ⟨X, mem_merge.mpr (.inr ⟨hx,fun h => e (.inl h),fun h => e (.inr h)⟩), hv⟩
  · intro X Y hx hy v hv hw
    rcases mem_merge.mp hx with rfl | ⟨hx,xa,xb⟩ <;>
      rcases mem_merge.mp hy with rfl | ⟨hy,ya,yb⟩
    · rfl
    · rcases Finset.mem_union.mp hv with hv | hv
      · exact (ya (h.unique hy a hw hv)).elim
      · exact (yb (h.unique hy b hw hv)).elim
    · rcases Finset.mem_union.mp hw with hw | hw
      · exact (xa (h.unique hx a hv hw)).elim
      · exact (xb (h.unique hx b hv hw)).elim
    · exact h.unique hx hy hv hw

def parent (A B X : Finset V) := if X = A ∨ X = B then A ∪ B else X

theorem subset_parent (A B X : Finset V) : X ⊆ parent A B X := by
  unfold parent
  split_ifs with e
  · rcases e with rfl | rfl
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
  · rfl

theorem parent_mem {P : Finset (Finset V)} {X : Finset V} (hx : X ∈ P) (A B : Finset V) :
    parent A B X ∈ merge P A B := by
  unfold parent
  split_ifs with e
  · exact mem_merge.mpr (.inl rfl)
  · exact mem_merge.mpr (.inr ⟨hx,fun h => e (.inl h),fun h => e (.inr h)⟩)

omit [DecidableEq V] in
theorem ancestor_eq {P : Finset (Finset V)} (p : Parts P) {A B X : Finset V}
    (ha : A ∈ P) (hb : B ∈ P) (hx : X.Nonempty) (a : X ⊆ A) (b : X ⊆ B) : A = B := by
  obtain ⟨v,hv⟩ := hx
  exact p.unique ha hb (a hv) (b hv)

variable [Fintype V] {G : SimpleGraph V} {d : ℕ}

theorem initial : Parts (singletonPartition V) := by
  classical
  refine ⟨?_, fun v => ⟨{v}, by simp [singletonPartition], by simp⟩, ?_⟩
  · intro X hx
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.singleton_nonempty _
  · intro A B ha hb v hA hB
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hb
    simp_all

theorem stages (S : PartitionSequence G d) {i : ℕ} (hi : i ≤ S.stepCount) : Parts (S.partition i) := by
  induction i with
  | zero => rw [S.starts]; exact initial
  | succ i ih =>
    obtain ⟨A, ha, B, hb, _, hm⟩ := S.step_merges i hi
    rw [hm]
    exact (ih (by omega)).merge ha hb

theorem refines (S : PartitionSequence G d) {i j : ℕ} (ij : i ≤ j) (hj : j ≤ S.stepCount)
    {A : Finset V} (ha : A ∈ S.partition i) : ∃ B ∈ S.partition j, A ⊆ B := by
  induction j, ij using Nat.le_induction with
  | base => exact ⟨A,ha,by rfl⟩
  | succ j _ ih =>
    obtain ⟨X,hx,sub⟩ := ih (by omega)
    obtain ⟨U,_,W,_,_,hm⟩ := S.step_merges j hj
    exact ⟨parent U W X, hm ▸ parent_mem hx U W, sub.trans (subset_parent _ _ _)⟩

theorem refines_to (S : PartitionSequence G d) {i j : ℕ} (ij : i ≤ j) (hj : j ≤ S.stepCount)
    {A B : Finset V} (a : A ∈ S.partition i) (b : B ∈ S.partition j) {v : V} (va : v ∈ A) (vb : v ∈ B) :
    A ⊆ B := by
  obtain ⟨X,hx,sub⟩ := refines S ij hj a
  exact (stages S hj).unique hx b (sub va) vb ▸ sub

omit [Fintype V] in
theorem merge_count {P : Finset (Finset V)} (p : Parts P) {A B : Finset V}
    (ha : A ∈ P) (hb : B ∈ P) (hne : A ≠ B) : (merge P A B).card + 1 = P.card := by
  have hu : A ∪ B ∉ (P.erase A).erase B := by
    intro hu
    obtain ⟨hn',hin⟩ := Finset.mem_erase.mp (Finset.mem_erase.mp hu).2
    obtain ⟨v,hv⟩ := p.nonempty _ ha
    exact hn' (p.unique hin ha (Finset.mem_union_left _ hv) hv)
  have heb := Finset.card_erase_add_one (s := P.erase A) (a := B) (Finset.mem_erase.mpr ⟨hne.symm,hb⟩)
  have hea := Finset.card_erase_add_one ha
  simp only [merge,Finset.card_insert_of_notMem hu]
  omega

theorem stage_count (S : PartitionSequence G d) {i : ℕ} (hi : i ≤ S.stepCount) :
    (S.partition i).card + i = Fintype.card V := by
  induction i with
  | zero =>
    rw [S.starts, Nat.add_zero]
    simp [singletonPartition,Finset.card_image_of_injective _ Finset.singleton_injective]
  | succ i ih =>
    obtain ⟨A,ha,B,hb,ne,hm⟩ := S.step_merges i hi
    have old := ih (by omega)
    have next := merge_count (stages S (by omega)) ha hb ne
    change S.partition (i+1) = merge (S.partition i) A B at hm
    rw [hm]
    omega

omit [DecidableEq V] [Fintype V] in
theorem homogeneous_sub {A B X Y : Finset V} (h : Homogeneous G A B) (hx : X ⊆ A) (hy : Y ⊆ B) :
    Homogeneous G X Y := h.imp (fun h a ha b hb => h a (hx ha) b (hy hb))
      (fun h a ha b hb => h a (hx ha) b (hy hb))

omit [DecidableEq V] [Fintype V] in
theorem homogeneous_comm {A B : Finset V} (h : Homogeneous G A B) : Homogeneous G B A :=
  h.imp (fun h b hb a ha => (h a ha b hb).symm) (fun h b hb a ha e => h a ha b hb e.symm)

omit [DecidableEq V] [Fintype V] in
theorem red_symm {P : Finset (Finset V)} {A B : Finset V} (h : Red G P A B) : Red G P B A :=
  ⟨h.2.1,h.1,h.2.2.1.symm,fun hab => h.2.2.2 (homogeneous_comm hab)⟩

noncomputable def redNeighbors (G : SimpleGraph V) (P : Finset (Finset V)) (A : Finset V) :
    Finset (Finset V) := by classical exact P.filter (Red G P A)

omit [DecidableEq V] [Fintype V] in
theorem mem_redNeighbors {P : Finset (Finset V)} {A B : Finset V} :
    B ∈ redNeighbors G P A ↔ Red G P A B := by
  classical
  exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨h.2.1,h⟩⟩

omit [DecidableEq V] [Fintype V] in
theorem red_count {P : Finset (Finset V)} {A : Finset V} (ha : A ∈ P) :
    (redNeighbors G P A).card = redDegree G P A := by
  classical
  rw [redDegree, ← Set.ncard_coe_finset]
  congr 1
  ext B
  simp [redNeighbors, Red, ha, ne_comm]

omit [Fintype V] in
theorem two_neighbors {P : Finset (Finset V)} {A B C : Finset V} (hdeg : redDegree G P A ≤ 2)
    (b : Red G P A B) (c : Red G P A C) (ne : B ≠ C) :
    redNeighbors G P A = {B,C} := by
  classical
  symm
  apply Finset.eq_of_subset_of_card_le
  · simp [Finset.insert_subset_iff,mem_redNeighbors,b,c]
  · simpa [red_count b.1,ne] using hdeg

end Lax528502Proofs.PartitionStages
