import Lax528502Proofs.BoundaryConnectivity

namespace Lax528502Proofs.ComponentCounts

open BoundaryConnectivity Relation
open scoped Classical

variable {V : Type} [Fintype V] [LinearOrder V]

noncomputable def block (E : Edges V) (u : V) := Finset.univ.filter fun v => EqvGen E u v
noncomputable def classes (E : Edges V) (S : Finset V) := S.image (block E)
noncomputable def count (E : Edges V) (S : Finset V) := (classes E S).card
noncomputable def minima (E : Edges V) (S : Finset V) := S.filter fun v => ∀ u∈S, u<v → ¬EqvGen E u v

omit [LinearOrder V] in
theorem block_eq (E : Edges V) (u v : V) : block E u=block E v ↔ EqvGen E u v := by
  classical
  constructor
  · intro eq
    have h : v∈block E v := by simp [block,EqvGen.refl]
    rw [← eq] at h
    simpa [block] using h
  · intro link; ext x; simp only [block,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun h => .trans _ _ _ (.symm _ _ link) h,fun h => .trans _ _ _ link h⟩

theorem images {E : Edges V} {S T : Finset V} (sub : T⊆S)
    (rep : ∀ u∈S, ∃ v∈T, EqvGen E u v) : classes E S=classes E T := by
  classical
  apply Finset.Subset.antisymm _ (Finset.image_mono (block E) sub)
  intro C h; obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨v,hv,uv⟩ := rep u hu
  exact Finset.mem_image.mpr ⟨v,hv,((block_eq E u v).mpr uv).symm⟩

theorem byMinima (E : Edges V) (S : Finset V) : count E S=(minima E S).card := by
  classical
  have least {u v : V} (hu : u∈minima E S) (hv : v∈minima E S) (e : EqvGen E u v) : u=v := by
    obtain ⟨us,a⟩ := Finset.mem_filter.mp hu
    obtain ⟨vs,b⟩ := Finset.mem_filter.mp hv
    exact le_antisymm (le_of_not_gt (fun h => a v vs h (.symm _ _ e))) (le_of_not_gt (fun h => b u us h e))
  have cover (u : V) (hu : u∈S) : ∃ v∈minima E S, EqvGen E u v := by
    let C := S.filter (EqvGen E u)
    have ne : C.Nonempty := ⟨u,Finset.mem_filter.mpr ⟨hu,.refl _⟩⟩
    let v := C.min' ne
    have m : v∈C := Finset.min'_mem ..
    obtain ⟨vs,uv⟩ := Finset.mem_filter.mp m
    refine ⟨v,Finset.mem_filter.mpr ⟨vs,?_⟩,uv⟩
    intro a ha lt av
    exact lt.not_ge (Finset.min'_le C a (Finset.mem_filter.mpr ⟨ha,.trans _ _ _ uv (.symm _ _ av)⟩))
  rw [count,images (T := minima E S) (Finset.filter_subset ..) cover]
  exact Finset.card_image_of_injOn (fun a ha b hb eq => least ha hb ((block_eq E a b).mp eq))

theorem congr {K L : Edges V} {S : Finset V} (h : ∀ u∈S, ∀ v∈S, EqvGen K u v ↔ EqvGen L u v) :
    count K S=count L S := by
  rw [byMinima,byMinima]
  apply congrArg Finset.card
  ext v; simp only [minima,Finset.mem_filter]; apply and_congr_right; intro hv
  exact forall_congr' fun u => forall_congr' fun hu => forall_congr' fun _ => not_congr (h u hu v hv)

theorem bound (E : Edges V) (S : Finset V) : count E S≤Fintype.card V :=
  Finset.card_image_le.trans (Finset.card_le_univ S)

theorem splitCount {E : Edges V} {D F : Finset V}
    (rep : ∀ u, ∃ v∈D∪F, EqvGen E u v)
    (apart : ∀ u∈D, ∀ v∈F, ¬EqvGen E u v) :
    count E Finset.univ=count E D+count E F := by
  classical
  have disj : Disjoint (classes E D) (classes E F) := by
    apply Finset.disjoint_left.mpr
    intro C left right
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp left
    obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp right
    exact apart u hu v hv ((block_eq E u v).mp eq.symm)
  unfold count
  rw [images (Finset.subset_univ (D∪F)) (fun u _ => rep u)]
  simp only [classes,Finset.image_union]
  exact Finset.card_union_of_disjoint disj

noncomputable def far (K : Edges V) (D : Finset V) := Finset.univ.filter fun v => ¬∃ d∈D, EqvGen K v d

/-- Components meeting D are counted after projection to D. All other
components depend only on K, so their contribution is fixed at a cut. -/
theorem projectCount {L K : Edges V} {D N B : Finset V} (left : supported L D) (right : supported K N)
    (border : D∩N⊆B) :
    count (either L K) Finset.univ=count (either L (virtual K B)) D + count K (far K D) := by
  classical
  let E := either L K
  have liftK {u v : V} := BoundaryConnectivity.map (E := K) (F := E) id (fun a b h => EqvGen.rel _ _ (Or.inr h)) (u := u) (v := v)
  have fixed {v : V} (hv : v∈far K D) {u : V} (path : EqvGen E v u) : EqvGen K v u := by
    have no := (Finset.mem_filter.mp hv).2
    apply (invariant (EqvGen K v) (E := E) _ path).mp (.refl _)
    intro a b h
    rcases h with l|k
    · have p := left a b l
      exact ⟨fun va => False.elim (no ⟨a,p.1,va⟩),fun vb => False.elim (no ⟨b,p.2,vb⟩)⟩
    · exact ⟨fun va => .trans _ _ _ va (.rel _ _ k),fun vb => .trans _ _ _ vb (.symm _ _ (.rel _ _ k))⟩
  have split : count E Finset.univ=count E D+count E (far K D) := by
    apply splitCount
    · intro u
      by_cases hit : ∃ d∈D, EqvGen K u d
      · obtain ⟨d,hd,h⟩ := hit; exact ⟨d,Finset.mem_union_left _ hd,liftK h⟩
      · exact ⟨u,Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩),.refl _⟩
    · intro d hd v hv path; exact (Finset.mem_filter.mp hv).2 ⟨d,hd,fixed hv (.symm _ _ path)⟩
  rw [split]; apply congrArg₂ Nat.add
  · apply congr; intro u hu v hv
    refine ⟨project left right border hu hv,BoundaryConnectivity.map id ?_⟩
    rintro a b (l|k)
    · exact .rel _ _ (Or.inl l)
    · exact liftK k.2.2
  · apply congr; intro u hu v _; exact ⟨fixed hu,liftK⟩

end Lax528502Proofs.ComponentCounts
