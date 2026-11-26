import Lax528502Proofs.PartitionStages

namespace Lax528502Proofs.SequenceRelations

open Lax528502.Fringes Lax228581.TwinWidth Lax528502Proofs.PartitionStages

variable {V : Type} [Fintype V] [DecidableEq V]
abbrev Rel (V : Type) := V → V → Prop
abbrev Family (V : Type) := Finset (Finset V)

def within (P : Family V) (x y : V) := ∃ A ∈ P, x ∈ A ∧ y ∈ A
def same (R U : Rel V) := ∀ x y, R x y ↔ U x y
def joined (R : Rel V) (a b x y : V) :=
  R x y ∨ ((R x a ∨ R x b) ∧ (R y a ∨ R y b))
def merges (R U : Rel V) := ∃ a b, ¬R a b ∧ same U (joined R a b)
def mixed (E : Rel V) (R : Rel V) (x y : V) := ¬R x y ∧
  (∃ a b, R a x ∧ R b y ∧ ¬ E a b) ∧ ∃ a b, R a x ∧ R b y ∧ E a b
def degreeOK (E : Rel V) (R : Rel V) := ∀ a x y z,
  mixed E R a x → mixed E R a y → mixed E R a z → R x y ∨ R x z ∨ R y z

noncomputable def row (R : Rel V) (u : V) : Finset V := by classical exact Finset.univ.filter fun v => R v u
noncomputable def classes (R : Rel V) : Family V := Finset.univ.image (row R)

omit [Fintype V] [DecidableEq V] in
theorem within_mem {P : Family V} (hp : Parts P) {A : Finset V} (ha : A ∈ P) {x : V} (hx : x ∈ A) (u : V) :
    within P u x ↔ u ∈ A := by
  refine ⟨fun ⟨B,hb,bu,bx⟩ => hp.unique hb ha bx hx ▸ bu,fun hu => ⟨A,ha,hu,hx⟩⟩

omit [Fintype V] [DecidableEq V] in
theorem within_eq {P : Family V} (hp : Parts P) {A B : Finset V} (ha : A ∈ P) (hb : B ∈ P)
    {x y : V} (hx : x ∈ A) (hy : y ∈ B) : within P x y ↔ A = B :=
  (within_mem hp hb hy x).trans ⟨fun h => hp.unique ha hb hx h,fun h => h ▸ hx⟩

theorem classes_eq {P : Family V} (hp : Parts P) {R : Rel V} (h : same R (within P)) : classes R = P := by
  classical
  have lab (u : V) {A : Finset V} (ha : A ∈ P) (hu : u ∈ A) : row R u = A := by
    ext v; simpa [row,h v u] using within_mem hp ha hu v
  ext A
  constructor
  · intro ha
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨B,hb,hu⟩ := hp.cover u
    exact lab u hb hu ▸ hb
  · intro ha
    obtain ⟨u,hu⟩ := hp.nonempty _ ha
    exact Finset.mem_image.mpr ⟨u,Finset.mem_univ _,lab u ha hu⟩

omit [Fintype V] in
theorem merge_relation {P : Family V} (hp : Parts P) {A B : Finset V} (ha : A ∈ P) (hb : B ∈ P)
    {a b : V} (ax : a ∈ A) (by' : b ∈ B) : same (within (merge P A B)) (joined (within P) a b) := by
  intro x y
  unfold joined
  simp only [within_mem hp ha ax,within_mem hp hb by']
  constructor
  · rintro ⟨C,hc,hx,hy⟩
    rcases mem_merge.mp hc with rfl | ⟨old,_,_⟩
    · exact .inr ⟨Finset.mem_union.mp hx,Finset.mem_union.mp hy⟩
    · exact .inl ⟨C,old,hx,hy⟩
  · rintro (⟨C,hc,hx,hy⟩ | ⟨hx,hy⟩)
    · exact ⟨parent A B C,parent_mem hc A B,subset_parent A B C hx,subset_parent A B C hy⟩
    · exact ⟨_,mem_merge.mpr (.inl rfl),Finset.mem_union.mpr hx,Finset.mem_union.mpr hy⟩

theorem initial_iff (x y : V) : within (singletonPartition V) x y ↔ x=y := by
  have H := @initial V _ _
  simpa only [Finset.mem_singleton] using within_mem H (A := {y})
    (by simp [singletonPartition]) (x := y) (by simp) x

omit [Fintype V] [DecidableEq V] in
theorem end_iff {P : Family V} (hp : Parts P) : P.card ≤ 1 ↔ ∀ x y, within P x y := by
  constructor
  · intro one x y
    obtain ⟨A,ha,hx⟩ := hp.cover x
    obtain ⟨B,hb,hy⟩ := hp.cover y
    exact (within_eq hp ha hb hx hy).mpr (Finset.card_le_one.mp one A ha B hb)
  · intro all
    refine Finset.card_le_one.mpr fun A ha B hb => ?_
    obtain ⟨x,hx⟩ := hp.nonempty _ ha
    obtain ⟨y,hy⟩ := hp.nonempty _ hb
    exact (within_eq hp ha hb hx hy).mp (all x y)

omit [Fintype V] [DecidableEq V] in
theorem mixed_iff {G : SimpleGraph V} {P : Family V} (hp : Parts P) {A B : Finset V}
    (ha : A ∈ P) (hb : B ∈ P) {x y : V} (hx : x ∈ A) (hy : y ∈ B) :
    mixed G.Adj (within P) x y ↔ Red G P A B := by
  classical
  simp only [mixed,within_eq hp ha hb hx hy,within_mem hp ha hx,within_mem hp hb hy,
    Red,ha,hb,true_and,Homogeneous,not_or,not_forall,not_not]
  grind

omit [Fintype V] in
theorem degree_iff {G : SimpleGraph V} {P : Family V} (hp : Parts P) :
    degreeOK G.Adj (within P) ↔ ∀ A ∈ P, redDegree G P A ≤ 2 := by
  classical
  constructor
  · intro deg A ha
    rw [← red_count ha]
    by_contra! lt
    obtain ⟨B,hb,C,hc,D,hd,bc,bd,cd⟩ := Finset.two_lt_card.mp lt
    have b := mem_redNeighbors.mp hb
    have c := mem_redNeighbors.mp hc
    have d := mem_redNeighbors.mp hd
    obtain ⟨a,ax⟩ := hp.nonempty _ ha
    obtain ⟨x,bx⟩ := hp.nonempty _ b.2.1
    obtain ⟨y,cy⟩ := hp.nonempty _ c.2.1
    obtain ⟨z,dz⟩ := hp.nonempty _ d.2.1
    have three := deg a x y z ((mixed_iff hp ha b.2.1 ax bx).mpr b) ((mixed_iff hp ha c.2.1 ax cy).mpr c)
      ((mixed_iff hp ha d.2.1 ax dz).mpr d)
    simp only [within_eq hp b.2.1 c.2.1 bx cy,within_eq hp b.2.1 d.2.1 bx dz,within_eq hp c.2.1 d.2.1 cy dz,
      bc,bd,cd,or_self] at three
  · intro deg a x y z ax ay az
    obtain ⟨A,ha,va⟩ := hp.cover a
    obtain ⟨B,hb,vb⟩ := hp.cover x
    obtain ⟨C,hc,vc⟩ := hp.cover y
    obtain ⟨D,hd,vd⟩ := hp.cover z
    rw [within_eq hp hb hc vb vc,within_eq hp hb hd vb vd,within_eq hp hc hd vc vd]
    by_contra! h
    have three := Finset.two_lt_card.mpr ⟨B,mem_redNeighbors.mpr ((mixed_iff hp ha hb va vb).mp ax),
      C,mem_redNeighbors.mpr ((mixed_iff hp ha hc va vc).mp ay),D,mem_redNeighbors.mpr ((mixed_iff hp ha hd va vd).mp az),h⟩
    exact (Nat.not_lt_of_le (deg A ha)) (red_count ha ▸ three)

structure Checks (G : SimpleGraph V) (R : ℕ → Rel V) (m : ℕ) : Prop where
  starts : same (R 0) Eq
  ends : ∀ x y, R m x y
  steps : ∀ i < m, merges (R i) (R (i+1))
  degrees : ∀ i ≤ m, degreeOK G.Adj (R i)

omit [Fintype V] [DecidableEq V] in
private theorem rel_eq {R U : Rel V} (h : same R U) : R = U := funext fun x => funext fun y => propext (h x y)

theorem checks_of (G : SimpleGraph V) (S : PartitionSequence G 2) :
    Checks G (fun i => within (S.partition i)) S.stepCount := by
  refine ⟨by rw [S.starts]; exact initial_iff,(end_iff (stages S le_rfl)).mp S.ends,?_,
    fun i hi => (degree_iff (stages S hi)).mpr fun _ h => S.redDegree_le i hi h⟩
  intro i hi
  have p := stages S hi.le
  obtain ⟨A,ha,B,hb,ne,step⟩ := S.step_merges i hi
  obtain ⟨a,ax⟩ := p.nonempty A ha
  obtain ⟨b,by'⟩ := p.nonempty B hb
  exact ⟨a,b,fun h => ne ((within_eq p ha hb ax by').mp h),step ▸ merge_relation p ha hb ax by'⟩

theorem sequence_of {G : SimpleGraph V} {R : ℕ → Rel V} {m : ℕ} (h : Checks G R m) :
    ∃ S : PartitionSequence G 2, S.stepCount = m ∧ ∀ i ≤ m, same (R i) (within (S.partition i)) := by
  classical
  have first : R 0 = within (singletonPartition V) :=
    rel_eq fun x y => (h.starts x y).trans (initial_iff x y).symm
  have startP : classes (R 0) = singletonPartition V := classes_eq initial fun x y => first ▸ Iff.rfl
  have advance {i : ℕ} (hi : i < m) (parts : Parts (classes (R i))) (eq : R i = within (classes (R i))) :
      ∃ A ∈ classes (R i), ∃ B ∈ classes (R i), A ≠ B ∧
        classes (R (i+1)) = merge (classes (R i)) A B ∧ R (i+1) = within (classes (R (i+1))) := by
    obtain ⟨a,b,ne,step⟩ := h.steps i hi
    obtain ⟨A,ha,ax⟩ := parts.cover a
    obtain ⟨B,hb,by'⟩ := parts.cover b
    have changed : R (i+1) = within (merge (classes (R i)) A B) := rel_eq fun x y =>
      (step x y).trans ((congrArg (fun U => joined U a b x y) eq).to_iff.trans
        (merge_relation parts ha hb ax by' x y).symm)
    have merged := classes_eq (parts.merge ha hb) (R := R (i+1)) (fun x y => by rw [changed])
    refine ⟨A,ha,B,hb,fun ab => ne ?_,merged,merged.symm ▸ changed⟩
    exact eq ▸ (within_eq parts ha hb ax by').mpr ab
  have valid (i) (hi : i ≤ m) : Parts (classes (R i)) ∧ R i = within (classes (R i)) := by
    induction i with
    | zero => rw [startP]; exact ⟨initial,first⟩
    | succ i ih =>
      obtain ⟨parts,eq⟩ := ih (by omega)
      obtain ⟨A,ha,B,hb,_,next,ok⟩ := advance hi parts eq
      exact ⟨next.symm ▸ parts.merge ha hb,ok⟩
  refine ⟨{ stepCount := m
            partition := fun i => classes (R i)
            starts := startP
            ends := (end_iff (valid m le_rfl).1).mpr (by simpa only [← (valid m le_rfl).2] using h.ends)
            step_merges := ?_
            redDegree_le := ?_ },rfl,fun i hi x y => by rw [← (valid i hi).2]⟩
  · intro i hi
    obtain ⟨A,ha,B,hb,ne,merged,_⟩ := advance hi (valid i hi.le).1 (valid i hi.le).2
    exact ⟨A,ha,B,hb,ne,merged⟩
  · intro i hi A ha
    exact (degree_iff (valid i hi).1).mp (by simpa only [← (valid i hi).2] using h.degrees i hi) _ ha

end Lax528502Proofs.SequenceRelations
