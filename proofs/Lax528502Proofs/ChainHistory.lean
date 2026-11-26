import Lax528502Proofs.PartitionStages

namespace Lax528502Proofs.ChainHistory

open Lax528502 Lax528502.Fringes Lax228581.TwinWidth Lax528502Proofs.PartitionStages

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

def Together (P : Finset (Finset V)) (a b : V) : Prop := ∃ A ∈ P, a ∈ A ∧ b ∈ A

def Mixed (G : SimpleGraph V) (X Y A B : Finset V) : Prop :=
  ¬ Homogeneous G (A ∩ X) (B ∩ Y)

/-- The mixed pairs in the restriction to X by Y form a matching. -/
structure Thin (G : SimpleGraph V) (P : Finset (Finset V)) (X Y : Finset V) : Prop where
  right : ∀ {A B C}, A ∈ P → B ∈ P → C ∈ P → Mixed G X Y A B → Mixed G X Y A C → B = C
  left : ∀ {A B C}, A ∈ P → B ∈ P → C ∈ P → Mixed G X Y A C → Mixed G X Y B C → A = B

structure Rectangle (G : SimpleGraph V) (X Y : Finset V) (a b c d : V) : Prop where
  ax : a ∈ X
  bx : b ∈ X
  cy : c ∈ Y
  dy : d ∈ Y
  ac : G.Adj a c
  bd : G.Adj b d
  ad : ¬ G.Adj a d
  bc : ¬ G.Adj b c

omit [DecidableEq V] in
theorem chain_iff {X Y : Finset V} :
    ChainCuts.ChainOn G X Y ↔ ∀ a b c d, ¬ Rectangle G X Y a b c d := by
  classical
  constructor
  · intro chain a b c d h
    rcases chain c h.cy d h.dy with sub | sub
    · exact h.ad (sub a h.ax h.ac)
    · exact h.bc (sub b h.bx h.bd)
  · intro free c hc d hd
    by_contra! fail
    obtain ⟨⟨a,ha,hac,had⟩, b,hb,hbd,hbc⟩ := fail
    exact free a b c d ⟨ha,hb,hc,hd,hac,hbd,had,hbc⟩

private theorem mixed_of {X Y A B : Finset V} {a b c d : V}
    (aX : a ∈ X) (bX : b ∈ X) (cY : c ∈ Y) (dY : d ∈ Y)
    (aA : a ∈ A) (bA : b ∈ A) (cB : c ∈ B) (dB : d ∈ B)
    (ac : G.Adj a c) (bd : ¬ G.Adj b d) : Mixed G X Y A B := by
  rintro (all | none)
  · exact bd (all b (Finset.mem_inter.mpr ⟨bA,bX⟩) d (Finset.mem_inter.mpr ⟨dB,dY⟩))
  · exact none a (Finset.mem_inter.mpr ⟨aA,aX⟩) c (Finset.mem_inter.mpr ⟨cB,cY⟩) ac

/-- On a thin partition, the two rows of an induced 2-matching are together
exactly when its two columns are together. -/
private theorem together_iff {X Y P} (hP : Parts P) (thin : Thin G P X Y)
    {a b c d : V} (h : Rectangle G X Y a b c d) :
    Together P a b ↔ Together P c d := by
  constructor
  · rintro ⟨A,ha,aa,ba⟩
    obtain ⟨C,hc,cc⟩ := hP.cover c
    obtain ⟨D,hd,dd⟩ := hP.cover d
    have e := thin.right ha hc hd
      (mixed_of h.ax h.bx h.cy h.cy aa ba cc cc h.ac h.bc)
      (mixed_of h.bx h.ax h.dy h.dy ba aa dd dd h.bd h.ad)
    exact ⟨C,hc,cc,e ▸ dd⟩
  · rintro ⟨C,hc,cc,dc⟩
    obtain ⟨A,ha,aa⟩ := hP.cover a
    obtain ⟨B,hb,bb⟩ := hP.cover b
    have e := thin.left ha hb hc
      (mixed_of h.ax h.ax h.cy h.dy aa aa cc dc h.ac h.ad)
      (mixed_of h.bx h.bx h.dy h.cy bb bb dc cc h.bd h.bc)
    exact ⟨A,ha,aa,e ▸ bb⟩

variable [Fintype V]

/-- At the first stage where both rows are together, the columns must also be
together. Only one new part was created, so one side was together already. -/
theorem chain_of_thin {w i : ℕ} (S : PartitionSequence G w) (hi : i ≤ S.stepCount)
    {U W X Y : Finset V} (hu : U ∈ S.partition i) (hw : W ∈ S.partition i) (ne : U ≠ W)
    (xu : X ⊆ U) (yw : Y ⊆ W) (thin : ∀ j ≤ i, Thin G (S.partition j) X Y) :
    ChainCuts.ChainOn G X Y := by
  apply chain_iff.mpr
  intro a b c d h
  have ab : a ≠ b := fun e => h.bc (e ▸ h.ac)
  have impossible (j : ℕ) (hj : j ≤ i) : ¬ Together (S.partition j) a b := by
    induction j with
    | zero =>
      rintro ⟨A,ha,aa,ba⟩
      rw [S.starts] at ha
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp ha
      exact ab ((Finset.mem_singleton.mp aa).trans (Finset.mem_singleton.mp ba).symm)
    | succ j ih =>
      intro rows
      have part := stages S (hj.trans hi)
      obtain ⟨B,hb,bc,bd⟩ := (together_iff part (thin _ hj) h).mp rows
      obtain ⟨A,ha,aa,ba⟩ := rows
      obtain ⟨L,_,R,_,_,hm⟩ := S.step_merges j (by omega)
      change S.partition (j+1) = merge (S.partition j) L R at hm
      by_cases ea : A = L ∪ R
      · have eb : B ≠ L ∪ R := by
          intro eb
          have eq : A = B := ea.trans eb.symm
          have subA := refines_to S hj hi ha hu aa (xu h.ax)
          have subB := refines_to S hj hi hb hw bc (yw h.cy)
          exact ne ((stages S hi).unique hu hw (subA aa) (subB (eq ▸ aa)))
        have b' := (mem_merge.mp (hm ▸ hb)).resolve_left eb
        have cols : Together (S.partition j) c d := ⟨B,b'.1,bc,bd⟩
        exact ih (by omega) ((together_iff (stages S (by omega)) (thin j (by omega)) h).mpr cols)
      · have a' := (mem_merge.mp (hm ▸ ha)).resolve_left ea
        exact ih (by omega) ⟨A,a'.1,aa,ba⟩
  exact impossible i le_rfl ⟨U,hu,xu h.ax,xu h.bx⟩

omit [Fintype V] in
theorem mixed_intersects {X Y A B : Finset V} (h : Mixed G X Y A B) :
    (A ∩ X).Nonempty ∧ (B ∩ Y).Nonempty := by
  classical
  constructor <;> by_contra! he <;>
    exact h (Or.inr (by rw [he]; simp))

theorem red_of_mixed {d i j : ℕ} (S : PartitionSequence G d) (hj : j ≤ i) (hi : i ≤ S.stepCount)
    {U W X Y A B : Finset V} (hu : U ∈ S.partition i) (hw : W ∈ S.partition i) (ne : U ≠ W)
    (xu : X ⊆ U) (yw : Y ⊆ W) (ha : A ∈ S.partition j) (hb : B ∈ S.partition j)
    (mix : Mixed G X Y A B) : Red G (S.partition j) A B ∧ A ⊆ U ∧ B ⊆ W := by
  obtain ⟨⟨a,aa⟩,⟨b,bb⟩⟩ := mixed_intersects mix
  obtain ⟨h1,h2⟩ := Finset.mem_inter.mp aa
  obtain ⟨h3,h4⟩ := Finset.mem_inter.mp bb
  have asub := refines_to S hj hi ha hu h1 (xu h2)
  have bsub := refines_to S hj hi hb hw h3 (yw h4)
  refine ⟨⟨ha,hb,?_,fun h => mix (homogeneous_sub h Finset.inter_subset_left Finset.inter_subset_left)⟩,asub,bsub⟩
  rintro rfl
  exact ne ((stages S hi).unique hu hw (asub h1) (bsub h1))

omit [Fintype V] in
theorem thin_of_one {P : Finset (Finset V)} {X Y : Finset V}
    (one : ∀ {A B C D}, A ∈ P → B ∈ P → C ∈ P → D ∈ P →
      Mixed G X Y A B → Mixed G X Y C D → (A,B) = (C,D)) : Thin G P X Y :=
  ⟨fun a b c x y => congrArg Prod.snd (one a b a c x y),
   fun a b c x y => congrArg Prod.fst (one a c b c x y)⟩

/--
---
conclusion: Lax528502.Fringes.one_sequence
---
A crossing induced matching of size 2 cannot be contracted from singletons
to one part on each side. At the first merger uniting its two rows or its
two columns the resulting part would have two different red neighbors.
-/
theorem one_sequence {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : PartitionSequence G 1) (i : ℕ) (hi : i ≤ S.stepCount)
    (X Y : Finset V) (hx : X ∈ S.partition i) (hy : Y ∈ S.partition i) (ne : X ≠ Y) :
    ChainCuts.ChainOn G X Y := by
  apply chain_of_thin S hi hx hy ne (by rfl) (by rfl)
  intro j hj
  have unique {A B C} (ab : Red G (S.partition j) A B) (ac : Red G (S.partition j) A C) : B = C := by
    have degree := S.redDegree_le j (hj.trans hi) ab.1
    rw [← red_count ab.1] at degree
    exact Finset.card_le_one.mp degree _ (mem_redNeighbors.mpr ab) _ (mem_redNeighbors.mpr ac)
  have ofMix := fun {A B} (a : A ∈ S.partition j) (b : B ∈ S.partition j) (hh : Mixed G X Y A B) =>
    (red_of_mixed S hj hi hx hy ne (by rfl) (by rfl) a b hh).1
  exact ⟨fun a b c x y => unique (ofMix a b x) (ofMix a c y),
    fun a b c x y => unique (red_symm (ofMix a c x)) (red_symm (ofMix b c y))⟩

end Lax528502Proofs.ChainHistory
