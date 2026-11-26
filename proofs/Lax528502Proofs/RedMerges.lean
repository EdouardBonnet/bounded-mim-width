import Lax528502Proofs.PartitionStages

namespace Lax528502Proofs.RedMerges

open Lax528502.Fringes Lax228581.TwinWidth Lax528502Proofs.PartitionStages

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {P Q : Finset (Finset V)}

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure Step (G : SimpleGraph V) (P Q : Finset (Finset V)) where
  l : Finset V
  r : Finset V
  lmem : l ∈ P
  rmem : r ∈ P
  distinct : l ≠ r
  old : Parts P
  next : Q = merge P l r
  old_degree : ∀ A ∈ P, redDegree G P A ≤ 2
  new_degree : ∀ A ∈ Q, redDegree G Q A ≤ 2

noncomputable def atStage [Fintype V] (S : PartitionSequence G 2) (i : ℕ) (hi : i < S.stepCount) :
    Step G (S.partition i) (S.partition (i+1)) := by
  have ex : Nonempty (Step G (S.partition i) (S.partition (i+1))) := by
    obtain ⟨a,ha,b,hb,ne,merge⟩ := S.step_merges i hi
    exact ⟨⟨a,b,ha,hb,ne,stages S hi.le,merge,fun _ h => S.redDegree_le i hi.le h,
      fun _ h => S.redDegree_le (i+1) hi h⟩⟩
  exact ex.some

theorem neighbor_cases {P : Finset (Finset V)} {A B C D : Finset V}
    (hdeg : redDegree G P A ≤ 2) (ab : Red G P A B) (ac : Red G P A C) (bc : B ≠ C)
    (ad : Red G P A D) : D = B ∨ D = C := by
  have hd := mem_redNeighbors.mpr ad
  rw [two_neighbors hdeg ab ac bc] at hd
  simpa using hd

theorem degree_two {A B C : Finset V} (bound : redDegree G P A ≤ 2)
    (ab : Red G P A B) (ac : Red G P A C) (ne : B ≠ C) : redDegree G P A = 2 := by
  rw [← red_count ab.1, two_neighbors bound ab ac ne]
  simp [ne]

omit [DecidableEq V] in
theorem other_neighbor {A B : Finset V} (ab : Red G P A B) (degree : redDegree G P A = 2) :
    ∃ C, Red G P A C ∧ C ≠ B := by
  classical
  by_contra! none
  have sub : redNeighbors G P A ⊆ {B} := by
    intro C hc
    exact Finset.mem_singleton.mpr (none _ (mem_redNeighbors.mp hc))
  have card := Finset.card_le_card sub
  rw [red_count ab.1, degree, Finset.card_singleton] at card
  omega

omit [DecidableEq V] in
theorem degree_one_or_two {A B : Finset V} (ab : Red G P A B) (bound : redDegree G P A ≤ 2) :
    redDegree G P A = 1 ∨ redDegree G P A = 2 := by
  have nonempty := Finset.card_pos.mpr (show (redNeighbors G P A).Nonempty from ⟨B, mem_redNeighbors.mpr ab⟩)
  rw [red_count ab.1] at nonempty
  omega

omit [DecidableEq V] in
theorem selected_symm {A B : Finset V} (s : Selected G P A B) : Selected G P B A := by
  obtain ⟨ab, L,R,la,br,lb,ar,lr,none⟩ := s
  exact ⟨red_symm ab,R,L,red_symm br,red_symm la,ar.symm,lb.symm,lr.symm,fun e => none (red_symm e)⟩

theorem selected_degrees {A B : Finset V} (s : Selected G P A B) (deg : ∀ U ∈ P, redDegree G P U ≤ 2) :
    redDegree G P A = 2 ∧ redDegree G P B = 2 := by
  obtain ⟨ab,L,R,la,br,lb,ar,_⟩ := s
  exact ⟨degree_two (deg _ ab.1) (red_symm la) ab lb,
    degree_two (deg _ ab.2.1) (red_symm ab) br ar⟩

/-- The other neighbors of a selected edge are distinct and nonadjacent.
The degree bound makes the two neighbors in its definition unique. -/
theorem outer_pair {A B L R : Finset V} (s : Selected G P A B)
    (deg : ∀ U ∈ P, redDegree G P U ≤ 2)
    (al : Red G P A L) (br : Red G P B R) (lb : L ≠ B) (ra : R ≠ A) :
    L ≠ R ∧ ¬ Red G P L R := by
  obtain ⟨ab,U,W,ua,bw,ub,aw,uw,missing⟩ := s
  have e := (neighbor_cases (deg _ ab.1) ab (red_symm ua) ub.symm al).resolve_left lb
  have f := (neighbor_cases (deg _ ab.2.1) (red_symm ab) bw aw br).resolve_left ra
  exact e ▸ f ▸ ⟨uw,missing⟩

theorem no_triangle {A B Z : Finset V} (s : Selected G P A B)
    (deg : ∀ U ∈ P, redDegree G P U ≤ 2) (az : Red G P A Z) (bz : Red G P B Z) : False :=
  (outer_pair s deg az bz bz.2.2.1.symm az.2.2.1.symm).1 rfl

namespace Step

variable (m : Step G P Q)

abbrev joined := m.l ∪ m.r
abbrev image (X : Finset V) := parent m.l m.r X

include m in
theorem newParts : Parts Q := m.next.symm ▸ m.old.merge m.lmem m.rmem

theorem image_mem {X : Finset V} (hx : X ∈ P) : m.image X ∈ Q := by
  exact (congrArg (fun q => m.image X ∈ q) m.next).mpr (parent_mem hx _ _)

theorem join_fresh : m.joined ∉ P := by
  intro hu
  obtain ⟨v,hv⟩ := m.old.nonempty _ m.lmem
  obtain ⟨w,hw⟩ := m.old.nonempty _ m.rmem
  have left := m.old.unique hu m.lmem (Finset.mem_union_left _ hv) hv
  have right := m.old.unique hu m.rmem (Finset.mem_union_right _ hw) hw
  exact m.distinct (left.symm.trans right)

theorem unchanged {X : Finset V} (hx : m.image X ≠ m.joined) : m.image X = X := by
  unfold image parent at *
  split_ifs at hx ⊢ with h <;> simp_all [joined]

theorem old_of_new {X : Finset V} (hx : X ∈ Q) (ne : X ≠ m.joined) : X ∈ P ∧ m.image X = X := by
  have h := (mem_merge.mp (m.next ▸ hx)).resolve_left ne
  exact ⟨h.1, by simp [image, parent, h.2.1, h.2.2]⟩

theorem image_eq_join {X : Finset V} (hx : X ∈ P) :
    m.image X = m.joined ↔ X = m.l ∨ X = m.r := by
  have fresh : X ≠ m.joined := fun e => m.join_fresh (e ▸ hx)
  unfold image parent
  split_ifs <;> simp_all

theorem collision {X Y : Finset V} (hx : X ∈ P) (hy : Y ∈ P) (ne : X ≠ Y)
    (eq : m.image X = m.image Y) : (X = m.l ∧ Y = m.r) ∨ (X = m.r ∧ Y = m.l) := by
  by_cases ex : m.image X = m.joined
  · have a := (m.image_eq_join hx).mp ex
    have b := (m.image_eq_join hy).mp (eq.symm.trans ex)
    grind
  · have ey : m.image Y ≠ m.joined := eq ▸ ex
    exact (ne ((m.unchanged ex).symm.trans (eq.trans (m.unchanged ey)))).elim

theorem red_image {X Y : Finset V} (red : Red G P X Y) (ne : m.image X ≠ m.image Y) :
    Red G Q (m.image X) (m.image Y) :=
  ⟨m.image_mem red.1, m.image_mem red.2.1, ne,
   fun h => red.2.2.2 (homogeneous_sub h (subset_parent _ _ _) (subset_parent _ _ _))⟩

theorem red_old {X Y : Finset V} (red : Red G Q X Y) (hx : X ≠ m.joined) (hy : Y ≠ m.joined) :
    Red G P X Y := ⟨(m.old_of_new red.1 hx).1,(m.old_of_new red.2.1 hy).1,red.2.2⟩

/-- If two old neighbors merge into one, an unchanged center acquires no
other red neighbor. In particular this cannot occur at a new degree-2 center. -/
theorem collapsed_neighbors {A X Y : Finset V} (ax : Red G P A X) (ay : Red G P A Y)
    (ne : X ≠ Y) (eq : m.image X = m.image Y) :
    ∀ {D}, Red G Q (m.image A) D → D = m.joined := by
  have col := m.collision ax.2.1 ay.2.1 ne eq
  have aout : m.image A ≠ m.joined := by
    intro e
    have ha := (m.image_eq_join ax.1).mp e
    have n1 := ax.2.2.1
    have n2 := ay.2.2.1
    grind
  have axj : m.image X = m.joined := (m.image_eq_join ax.2.1).mpr (by grind)
  have ayj : m.image Y = m.joined := eq ▸ axj
  intro D hD
  by_contra d
  have old := m.red_old hD aout d
  rw [m.unchanged aout] at old
  have which := neighbor_cases (m.old_degree _ ax.1) ax ay ne old
  have idD := (m.old_of_new hD.2.1 d).2
  grind

theorem no_collapsed_neighbors {A X Y : Finset V} (ax : Red G P A X) (ay : Red G P A Y)
    (ne : X ≠ Y) (degree : redDegree G Q (m.image A) = 2) : m.image X ≠ m.image Y := by
  intro eq
  have sub : redNeighbors G Q (m.image A) ⊆ {m.joined} := fun _ hd =>
    Finset.mem_singleton.mpr (m.collapsed_neighbors ax ay ne eq (mem_redNeighbors.mp hd))
  have card := Finset.card_le_card sub
  rw [red_count (m.image_mem ax.1),degree,Finset.card_singleton] at card
  omega

theorem colliding_image {X Y : Finset V} (hx : X ∈ P) (hy : Y ∈ P) (ne : X ≠ Y)
    (eq : m.image X = m.image Y) : m.image X = m.joined := by
  have h := m.collision hx hy ne eq
  exact (m.image_eq_join hx).mpr (by grind)

/-- A degree-2 lift cannot lie in a red triangle or quadrilateral. Collapsing
opposite neighbors would destroy degree 2. Collapsing an adjacent pair of
a quadrilateral would leave a triangle at the selected edge. -/
theorem selected_lift {B C : Finset V} (bc : Red G P B C) (s : Selected G Q (m.image B) (m.image C))
    (db : redDegree G P B = 2) (dc : redDegree G P C = 2) : Selected G P B C := by
  obtain ⟨A,ba,ac⟩ := other_neighbor bc db
  obtain ⟨D,cd,db'⟩ := other_neighbor (red_symm bc) dc
  obtain ⟨dbn,dcn⟩ := selected_degrees s m.new_degree
  have mac := m.no_collapsed_neighbors ba bc ac dbn
  have mdb := m.no_collapsed_neighbors cd (red_symm bc) db' dcn
  have ad : A ≠ D := by
    rintro rfl
    exact no_triangle s m.new_degree (m.red_image ba mdb.symm) (m.red_image cd mac.symm)
  refine ⟨bc,A,D,red_symm ba,cd,ac,db'.symm,ad,?_⟩
  intro adRed
  by_cases a : m.image A = m.image B
  · have d : m.image D ≠ m.image C := by
      intro e
      have left := m.colliding_image ba.2.1 ba.1 ba.2.2.1.symm a
      have right := m.colliding_image cd.2.1 cd.1 cd.2.2.1.symm e
      exact s.1.2.2.1 (a.symm.trans (left.trans (right.symm.trans e)))
    have newAD := m.red_image adRed (a ▸ mdb.symm)
    rw [a] at newAD
    exact no_triangle s m.new_degree newAD (m.red_image cd d.symm)
  · by_cases d : m.image D = m.image C
    · have newDA := m.red_image (red_symm adRed) (d ▸ mac.symm)
      rw [d] at newDA
      exact no_triangle s m.new_degree (m.red_image ba (Ne.symm a)) newDA
    · have pair := outer_pair s m.new_degree (m.red_image ba (Ne.symm a)) (m.red_image cd (Ne.symm d)) mac mdb
      exact pair.2 (m.red_image adRed pair.1)

/-- If an old endpoint had only its mate as a red neighbor, every second
neighbor after the merge must involve the newly formed block. -/
theorem second_uses_join {B C D : Finset V} (bc : Red G P B C) (degree : redDegree G P B = 1)
    (bd : Red G Q (m.image B) D) (ne : D ≠ m.image C) : m.image B = m.joined ∨ D = m.joined := by
  by_contra! h
  obtain ⟨outB,outD⟩ := h
  have old := m.red_old bd outB outD
  rw [m.unchanged outB] at old
  have cnt : (redNeighbors G P B).card ≤ 1 := by rw [red_count bc.1,degree]
  have de := Finset.card_le_one.mp cnt _ (mem_redNeighbors.mpr old) _ (mem_redNeighbors.mpr bc)
  exact ne ((m.old_of_new bd.2.1 outD).2.symm.trans (congrArg m.image de))

theorem not_both_one {B C : Finset V} (bc : Red G P B C) (s : Selected G Q (m.image B) (m.image C))
    (b : redDegree G P B = 1) (c : redDegree G P C = 1) : False := by
  obtain ⟨e,A,D,ab,cd,ac,bd,ad,_⟩ := s
  have first := m.second_uses_join bc b (red_symm ab) ac
  have last := m.second_uses_join (red_symm bc) c cd bd.symm
  have endpoints := e.2.2.1
  grind

theorem unique_images {A B C D : Finset V} (ab : Red G P A B) (cd : Red G P C D)
    (s : Selected G Q (m.image A) (m.image B)) (ac : m.image A = m.image C)
    (bd : m.image B = m.image D) : (A,B) = (C,D) := by
  obtain ⟨da,db⟩ := selected_degrees s m.new_degree
  by_cases ne : A ≠ C
  · have cutoff := m.colliding_image ab.1 cd.1 ne ac
    have beq : B = D := by
      by_contra ne'
      exact s.1.2.2.1 (cutoff.trans (m.colliding_image ab.2.1 cd.2.1 ne' bd).symm)
    subst D
    exact (m.no_collapsed_neighbors (red_symm ab) (red_symm cd) ne db ac).elim
  · obtain rfl : A = C := by simpa using ne
    by_contra! diff
    exact m.no_collapsed_neighbors ab cd (by simpa using diff) da bd

end Step

theorem mem_lifts {P : Finset (Finset V)} {X Y : Finset V} {p : Finset V × Finset V} :
    p ∈ lifts G P X Y ↔ Red G P p.1 p.2 ∧ p.1 ⊆ X ∧ p.2 ⊆ Y := by
  classical
  change p ∈ (P ×ˢ P).filter _ ↔ _
  simp only [Finset.mem_filter,Finset.mem_product]
  exact ⟨fun ⟨_,h1,h2,r⟩ => ⟨r,h1,h2⟩, fun ⟨r,h1,h2⟩ => ⟨⟨r.1,r.2.1⟩,h1,h2,r⟩⟩

namespace Step

variable (m : Step G P Q)

theorem image_lift {X Y : Finset V} (x : X ∈ Q) (y : Y ∈ Q)
    {p : Finset V × Finset V} (hp : p ∈ lifts G P X Y) : m.image p.1 = X ∧ m.image p.2 = Y := by
  obtain ⟨red,hx,hy⟩ := mem_lifts.mp hp
  exact ⟨ancestor_eq m.newParts (m.image_mem red.1) x (m.old.nonempty _ red.1) (subset_parent ..) hx,
    ancestor_eq m.newParts (m.image_mem red.2.1) y (m.old.nonempty _ red.2.1) (subset_parent ..) hy⟩

include m in
theorem selected_lifts {X Y : Finset V} (s : Selected G Q X Y)
    {p : Finset V × Finset V} (hp : p ∈ lifts G P X Y) : lifts G P X Y = {p} := by
  classical
  obtain ⟨a,b⟩ := m.image_lift s.1.1 s.1.2.1 hp
  have sel : Selected G Q (m.image p.1) (m.image p.2) := a ▸ b ▸ s
  ext q
  simp only [Finset.mem_singleton]
  constructor
  · intro hq
    obtain ⟨c,d⟩ := m.image_lift s.1.1 s.1.2.1 hq
    exact (m.unique_images (mem_lifts.mp hp).1 (mem_lifts.mp hq).1 sel
      (a.trans c.symm) (b.trans d.symm)).symm
  · rintro rfl
    exact hp

end Step
end Lax528502Proofs.RedMerges
