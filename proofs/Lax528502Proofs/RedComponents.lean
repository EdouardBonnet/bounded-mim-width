import Lax528502Proofs.FringeLocal

namespace Lax528502Proofs.RedComponents

open Lax528502.Fringes Lax228581.TwinWidth
open Lax528502Proofs.PartitionStages Lax528502Proofs.RedMerges Lax528502Proofs.FringeLocal

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {P : Finset (Finset V)}

abbrev Remaining (G : SimpleGraph V) (P : Finset (Finset V)) (A B : Finset V) :=
  Red G P A B ∧ ¬ Selected G P A B

abbrev Linked (G : SimpleGraph V) (P : Finset (Finset V)) (A B : Finset V) :=
  Relation.ReflTransGen (Remaining G P) A B

noncomputable def group (G : SimpleGraph V) (P : Finset (Finset V)) (R : Finset V) : Finset (Finset V) := by
  classical
  exact P.filter (Linked G P R)

omit [DecidableEq V] in
theorem linked_symm {A B : Finset V} (h : Linked G P A B) : Linked G P B A := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact ih.head ⟨red_symm step.1, fun s => step.2 (selected_symm s)⟩

omit [DecidableEq V] in
theorem linked_mem {A B : Finset V} (a : A ∈ P) (h : Linked G P A B) : B ∈ P := by
  rcases h.cases_tail with rfl | ⟨_,_,s⟩
  · exact a
  · exact s.1.2.1

omit [DecidableEq V] in
theorem invariant {R D : Finset V} {p : Finset V → Prop} (base : p R)
    (step : ∀ {X Y}, p X → Remaining G P X Y → p Y) (h : Linked G P R D) : p D := by
  induction h with
  | refl => exact base
  | tail _ e ih => exact step ih e

omit [DecidableEq V] in
theorem mem_group {R A : Finset V} : A ∈ group G P R ↔ A ∈ P ∧ Linked G P R A := by
  classical
  simp [group]

theorem neighbors_of_two {B : Finset V} (hb : B ∈ P) (deg : redDegree G P B = 2) :
    ∃ A C, Red G P B A ∧ Red G P B C ∧ A ≠ C := by
  have card := (red_count (G := G) hb).trans deg
  obtain ⟨A,C,ne,hs⟩ := Finset.card_eq_two.mp card
  exact ⟨A,C,mem_redNeighbors.mp (by simp [hs]),mem_redNeighbors.mp (by simp [hs]),ne⟩

/-- The other edge incident with an endpoint of a selected edge is either
selected as well or runs to a leaf of the red graph. -/
theorem other_side {B C A : Finset V} (s : Selected G P B C) (ba : Red G P B A) (ac : A ≠ C)
    (deg : ∀ U ∈ P, redDegree G P U ≤ 2) : Selected G P B A ∨ redDegree G P A = 1 := by
  rcases degree_one_or_two (red_symm ba) (deg _ ba.2.1) with one | two
  · exact .inr one
  obtain ⟨Z,az,zb⟩ := other_neighbor (red_symm ba) two
  have cz : C ≠ Z := fun eq => no_triangle s deg ba (eq ▸ red_symm az)
  refine .inl ⟨ba,C,Z,red_symm s.1,az,ac.symm,zb.symm,cz,?_⟩
  intro edge
  exact (outer_pair s deg ba edge ac zb).2 az

def Side (G : SimpleGraph V) (P : Finset (Finset V)) (B A : Finset V) :=
  Selected G P B A ∨ redDegree G P A = 1

/-- A component incident with a selected edge consists of its central part
and the degree-1 neighbors reached by an undeleted edge. -/
theorem fan_linked {B A C D : Finset V} (deg : ∀ U ∈ P, redDegree G P U ≤ 2)
    (ba : Red G P B A) (bc : Red G P B C) (ac : A ≠ C)
    (a : Side G P B A) (c : Side G P B C) :
    Linked G P B D ↔ D = B ∨ D = A ∧ redDegree G P A = 1 ∨ D = C ∧ redDegree G P C = 1 := by
  constructor
  · intro h
    refine invariant (p := fun D => D = B ∨ D = A ∧ redDegree G P A = 1 ∨ D = C ∧ redDegree G P C = 1)
      (Or.inl rfl) ?_ h
    intro X Y whereX xy
    rcases whereX with rfl | ⟨rfl,one⟩ | ⟨rfl,one⟩
    · rcases neighbor_cases (deg _ ba.1) ba bc ac xy.1 with rfl | rfl
      · exact .inr (.inl ⟨rfl,a.resolve_left xy.2⟩)
      · exact .inr (.inr ⟨rfl,c.resolve_left xy.2⟩)
    · exact .inl (only_neighbor xy.1 (red_symm ba) one)
    · exact .inl (only_neighbor xy.1 (red_symm bc) one)
  · rintro (rfl | ⟨rfl,h⟩ | ⟨rfl,h⟩)
    · exact .refl
    · exact .single ⟨ba,fun s => by have eq := (selected_degrees s deg).2; omega⟩
    · exact .single ⟨bc,fun s => by have eq := (selected_degrees s deg).2; omega⟩

private theorem four_card (L B A D : Finset V) : ({L,B,A,D} : Finset (Finset V)).card ≤ 4 := by
  have h₁ := Finset.card_insert_le L ({B,A,D} : Finset (Finset V))
  have h₂ := Finset.card_insert_le B ({A,D} : Finset (Finset V))
  have h₃ := Finset.card_insert_le A ({D} : Finset (Finset V))
  simp only [Finset.card_singleton] at h₃
  omega

private theorem bounded_by_four {R B L A D : Finset V} (link : Linked G P R B)
    (stable : ∀ {X Y}, X ∈ ({L,B,A,D} : Finset (Finset V)) → Red G P X Y → Y ∈ ({L,B,A,D} : Finset (Finset V))) :
    (group G P R).card ≤ 4 := by
  apply le_trans (Finset.card_le_card _) (four_card L B A D)
  intro U h
  exact invariant (p := (· ∈ ({L,B,A,D} : Finset (Finset V)))) (by simp)
    (fun hu e => stable hu e.1) ((linked_symm link).trans (mem_group.mp h).2)

/-- Two consecutive degree-2 vertices on an unselected edge belong to a red
triangle or quadrilateral. All red neighbors of the cycle stay on it. -/
private theorem small_cycle {R B A : Finset V} (deg : ∀ U ∈ P, redDegree G P U ≤ 2)
    (link : Linked G P R B) (ba : Red G P B A) (db : redDegree G P B = 2) (da : redDegree G P A = 2)
    (unselected : ¬ Selected G P B A) : (group G P R).card ≤ 4 := by
  obtain ⟨L,bl,la⟩ := other_neighbor ba db
  obtain ⟨D,ad,db'⟩ := other_neighbor (red_symm ba) da
  have cycle : L = D ∨ Red G P L D := by
    by_contra! h
    exact unselected ⟨ba,L,D,red_symm bl,ad,la,db'.symm,h.1,h.2⟩
  apply bounded_by_four (L := L) (A := A) (D := D) link
  intro X Y hx xy
  have in_four {M N Z : Finset V} (m : M ∈ ({L,B,A,D} : Finset (Finset V)))
      (n : N ∈ ({L,B,A,D} : Finset (Finset V))) (zm : Red G P Z M) (zn : Red G P Z N) (mn : M ≠ N)
      (zy : Red G P Z Y) : Y ∈ ({L,B,A,D} : Finset (Finset V)) := by
    rcases neighbor_cases (deg _ zm.1) zm zn mn zy with rfl | rfl <;> assumption
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · rcases cycle with rfl | ld
    · exact in_four (by simp) (by simp) (red_symm bl) (red_symm ad) ba.2.2.1 xy
    · exact in_four (by simp) (by simp) (red_symm bl) ld db'.symm xy
  · exact in_four (by simp) (by simp) bl ba la xy
  · exact in_four (by simp) (by simp) (red_symm ba) ad db'.symm xy
  · rcases cycle with rfl | ld
    · exact in_four (by simp) (by simp) (red_symm bl) (red_symm ad) ba.2.2.1 xy
    · exact in_four (by simp) (by simp) (red_symm ad) (red_symm ld) la.symm xy

theorem closed_small {R : Finset V} (r : R ∈ P) (deg : ∀ U ∈ P, redDegree G P U ≤ 2)
    (closed : ∀ {U D}, Linked G P R U → ¬ Selected G P U D) : (group G P R).card ≤ 4 := by
  classical
  by_cases center : ∃ B, Linked G P R B ∧ redDegree G P B = 2
  · obtain ⟨B,link,two⟩ := center
    obtain ⟨A,C,ba,bc,ac⟩ := neighbors_of_two (linked_mem r link) two
    rcases degree_one_or_two (red_symm ba) (deg _ ba.2.1) with a | a
    · rcases degree_one_or_two (red_symm bc) (deg _ bc.2.1) with c | c
      · apply bounded_by_four (L := A) (A := C) (D := B) link
        intro X Y hx xy
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl
        · exact .inr (.inl (only_neighbor xy (red_symm ba) a))
        · exact (neighbor_cases (deg _ ba.1) ba bc ac xy).imp id (fun h => .inr (.inl h))
        · exact .inr (.inl (only_neighbor xy (red_symm bc) c))
        · exact (neighbor_cases (deg _ ba.1) ba bc ac xy).imp id (fun h => .inr (.inl h))
      · exact small_cycle deg link bc two c (closed link)
    · exact small_cycle deg link ba two a (closed link)
  · by_cases neighbor : ∃ A, Red G P R A
    · obtain ⟨A,ra⟩ := neighbor
      have oneR := (degree_one_or_two ra (deg R r)).resolve_right (fun h => center ⟨R,.refl,h⟩)
      have lk : Linked G P R A := .single ⟨ra,closed .refl⟩
      have oneA := (degree_one_or_two (red_symm ra) (deg A ra.2.1)).resolve_right (fun h => center ⟨A,lk,h⟩)
      apply bounded_by_four (R := R) (L := A) (B := R) (A := A) (D := R) .refl
      intro X Y hx xy
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl
      · exact .inr (.inl (only_neighbor xy (red_symm ra) oneA))
      · exact .inl (only_neighbor xy ra oneR)
      · exact .inr (.inl (only_neighbor xy (red_symm ra) oneA))
      · exact .inl (only_neighbor xy ra oneR)
    · apply bounded_by_four (R := R) (L := R) (B := R) (A := R) (D := R) .refl
      intro X Y hx xy
      obtain rfl : X = R := by simpa using hx
      exact (neighbor ⟨Y,xy⟩).elim

theorem classify {R : Finset V} (r : R ∈ P) (deg : ∀ U ∈ P, redDegree G P U ≤ 2) :
    ((group G P R).card ≤ 4 ∧ ∀ {U D}, Linked G P R U → ¬ Selected G P U D) ∨
    ∃ B A C, Linked G P R B ∧ Red G P B A ∧ Red G P B C ∧ A ≠ C ∧
      Side G P B A ∧ Side G P B C := by
  by_cases boundary : ∃ B C, Linked G P R B ∧ Selected G P B C
  · obtain ⟨B,C,link,s⟩ := boundary
    obtain ⟨A,ba,ac⟩ := other_neighbor s.1 (selected_degrees s deg).1
    exact .inr ⟨B,A,C,link,ba,s.1,ac,other_side s ba ac deg,.inl s⟩
  · have closed {U D} (h : Linked G P R U) (s : Selected G P U D) := boundary ⟨U,D,h,s⟩
    exact .inl ⟨closed_small r deg closed,closed⟩

end Lax528502Proofs.RedComponents
