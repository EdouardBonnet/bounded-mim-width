import Lax528502Proofs.CutMatching

namespace Lax528502Proofs.NeighborProfiles

open Lax528502.MimWidth

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

def hits (S : Finset V) (y : V) := ∃ x∈S, G.Adj x y
def Same (A R S : Finset V) := ∀ y∉A, hits G R y ↔ hits G S y

omit [Fintype V] [DecidableEq V] in
theorem hits_mono {S T : Finset V} (sub : S⊆T) {y : V} : hits G S y → hits G T y :=
  fun ⟨x,mem,adj⟩ => ⟨x,sub mem,adj⟩

/-- An inclusion-minimal union of outside neighborhoods gives each retained
vertex a private neighbor. These pairs form an induced matching across A. -/
theorem small (A S : Finset V) (side : S⊆A) :
    ∃ R⊆S, R.card≤cutMim G A ∧ Same G A R S := by
  classical
  let P (k : ℕ) := ∃ R⊆S, R.card=k ∧ Same G A R S
  have ex : ∃ k, P k := ⟨S.card,S,Finset.Subset.rfl,rfl,fun _ _ => Iff.rfl⟩
  obtain ⟨R,sub,size,same⟩ := Nat.find_spec ex
  have priv (x : R) : ∃ y, y∉A ∧ G.Adj x.val y ∧ ∀ v∈R, G.Adj v y → v=x.val := by
    by_contra! no
    have smaller : Same G A (R.erase x.val) S := by
      intro y outside
      refine ⟨hits_mono G (Finset.Subset.trans (Finset.erase_subset ..) sub),?_⟩
      intro hit
      obtain ⟨v,mem,adj⟩ := (same y outside).mpr hit
      by_cases eq : v=x.val
      · subst v
        obtain ⟨v,hv,edge,other⟩ := no y outside adj
        exact ⟨v,Finset.mem_erase.mpr ⟨other,hv⟩,edge⟩
      · exact ⟨v,Finset.mem_erase.mpr ⟨eq,mem⟩,adj⟩
    have bound := Nat.find_min' ex (show P (R.erase x.val).card from
      ⟨_,Finset.Subset.trans (Finset.erase_subset ..) sub,rfl,smaller⟩)
    have drop := Finset.card_erase_lt_of_mem x.property
    omega
  choose y outside edge unique using priv
  let f : R ↪ V × V := ⟨fun x => (x.val,y x),fun _ _ eq => Subtype.ext (congrArg Prod.fst eq)⟩
  let M := Finset.univ.map f
  have h : InducedMatching G A M := by
    constructor
    · intro e mem
      obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp mem
      exact ⟨side (sub x.property),outside x⟩
    · intro e he e' he'
      obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp he
      obtain ⟨x',_,rfl⟩ := Finset.mem_map.mp he'
      refine ⟨fun hit => congrArg f (Subtype.ext (unique x' _ x.property hit)),?_⟩
      intro eq; obtain rfl := f.injective eq; exact edge x
  refine ⟨R,sub,?_,same⟩
  simpa [M] using CutMatching.matching_le h

omit [Fintype V] in
theorem union_hits (S T : Finset V) (v : V) : hits G (S∪T) v ↔ hits G S v ∨ hits G T v := by
  unfold hits; simp only [Finset.mem_union]; aesop

omit [Fintype V] [DecidableEq V] in
theorem same_refl (A S : Finset V) : Same G A S S := fun _ _ => Iff.rfl
omit [Fintype V] [DecidableEq V] in
theorem same_symm {A S T : Finset V} (h : Same G A S T) : Same G A T S := fun y outside => (h y outside).symm
omit [Fintype V] [DecidableEq V] in
theorem same_trans {A S T U : Finset V} (h : Same G A S T) (g : Same G A T U) : Same G A S U :=
  fun y outside => (h y outside).trans (g y outside)

omit [Fintype V] in
theorem join {A B P Q R S : Finset V} (a : Same G A P Q) (b : Same G B R S) :
    Same G (A∪B) (P∪R) (Q∪S) := by
  intro y outside
  rw [union_hits,union_hits]
  exact or_congr (a _ (fun h => outside (Finset.mem_union_left _ h))) (b _ (fun h => outside (Finset.mem_union_right _ h)))

def compatible (S T : Finset V) := ∀ u∈S, ¬hits G T u

omit [Fintype V] [DecidableEq V] in
theorem compatible_symm {S T : Finset V} (h : compatible G S T) : compatible G T S := by
  rintro v hv ⟨u,hu,edge⟩
  exact h u hu ⟨v,hv,edge.symm⟩

omit [Fintype V] [DecidableEq V] in
theorem compatible_replace {A B P Q R S : Finset V} (apart : Disjoint A B)
    (qA : Q⊆A) (rB : R⊆B) (a : Same G A P Q) (b : Same G B R S) :
    compatible G P R ↔ compatible G Q S := by
  have right (h : compatible G P R) : compatible G Q R := by
    apply compatible_symm
    intro v hv hit
    have out : v∉A := fun t => Finset.disjoint_left.mp apart t (rB hv)
    exact compatible_symm G h v hv ((a v out).mpr hit)
  have left (h : compatible G Q S) : compatible G Q R := by
    intro v hv hit
    have out : v∉B := fun t => Finset.disjoint_left.mp apart (qA hv) t
    exact h v hv ((b v out).mp hit)
  constructor
  · rintro h v hv hit
    have out : v∉B := fun t => Finset.disjoint_left.mp apart (qA hv) t
    exact right h v hv ((b v out).mpr hit)
  · intro h; apply compatible_symm
    rintro v hv hit
    have out : v∉A := fun t => Finset.disjoint_left.mp apart t (rB hv)
    exact compatible_symm G (left h) v hv ((a v out).mp hit)

end Lax528502Proofs.NeighborProfiles
