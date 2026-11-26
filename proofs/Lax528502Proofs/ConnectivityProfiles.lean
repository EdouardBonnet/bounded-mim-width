import Lax528502Proofs.ConnectionPorts
import Lax528502Proofs.DominationProfiles

namespace Lax528502Proofs.ConnectivityProfiles

open Lax528502.MimWidth BoundaryConnectivity ConnectionPorts Relation ColorCodes Representatives
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
def together (blocks : Fin k → Finset V) : Edges V := fun u v => ∃ j, u∈blocks j ∧ v∈blocks j

omit [Fintype V] [DecidableEq V] in
theorem describe (B : Finset V) (lim : B.card≤k) (K : Edges V) :
    ∃ blocks : Fin k → Finset V, (∀ j, (blocks j).card≤k) ∧ ∀ u v, together blocks u v ↔ virtual K B u v := by
  classical
  let bs := B.toList
  let blocks (j : Fin k) := if h : j.val<bs.length then B.filter (fun u => EqvGen K bs[j.val] u) else ∅
  refine ⟨blocks,fun j => ?_,?_⟩
  · dsimp [blocks]; split_ifs
    · exact (Finset.card_le_card (Finset.filter_subset ..)).trans lim
    · simp
  · intro u v; constructor
    · rintro ⟨j,a,b⟩
      by_cases h : j.val<bs.length
      · simp only [blocks,dif_pos h,Finset.mem_filter] at a b
        exact ⟨a.1,b.1,.trans _ _ _ (.symm _ _ a.2) b.2⟩
      · simp [blocks,h] at a
    · rintro ⟨uB,vB,link⟩
      obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp (show u∈bs from Finset.mem_toList.mpr uB)
      have size : bs.length≤k := by simpa [bs] using lim
      exact ⟨⟨j,hj.trans_le size⟩,by simp [blocks,hj,eq,uB,EqvGen.refl],by simp [blocks,hj,eq,vB,link]⟩

def test (G : SimpleGraph V) (X Y : Finset V) (blocks : Fin k → Finset V) (S : Finset V) :=
  X⊆S ∧ (X∪Y).Nonempty ∧ ∀ u∈S∪Y, ∀ v∈S∪Y, EqvGen (either (side G S Y) (together blocks)) u v

theorem replace (G : SimpleGraph V) {A S T : Finset V} {w : ℕ}
    (width : cutMim G A≤w) (inside : S⊆A) (outside : T⊆Aᶜ)
    (solution : spans (within G (S∪T)) (S∪T)) :
    ∃ (X Y : Finset V) (blocks : Fin (capacity w) → Finset V),
      X.card≤capacity w ∧ Y.card≤capacity w ∧ (∀ j, (blocks j).card≤capacity w) ∧
      test G X Y blocks S ∧ ∀ R⊆A, test G X Y blocks R → spans (within G (R∪T)) (R∪T) := by
  classical
  obtain ⟨X,xS,Y,yT,lim,nonempty,old⟩ := find G width inside outside solution
  let B := X∪Y
  let D := S∪Y
  let N := T∪X
  let L := side G S Y
  let K := side G T X
  obtain ⟨blocks,cap,eq⟩ := describe B ((Finset.card_union_le ..).trans lim) K
  have ds : D⊆S∪T := Finset.union_subset_union Finset.Subset.rfl yT
  have border : D∩N⊆B := by
    intro a mem; obtain ⟨d,n⟩ := Finset.mem_inter.mp mem
    rcases Finset.mem_union.mp d with s|y
    · rcases Finset.mem_union.mp n with t|x
      · exact False.elim (Finset.mem_compl.mp (outside t) (inside s))
      · exact Finset.mem_union_left _ x
    · exact Finset.mem_union_right _ y
  have pair : together blocks=virtual K B := by funext a b; exact propext (eq a b)
  refine ⟨X,Y,blocks,by omega,by omega,cap,⟨xS,nonempty,?_⟩,?_⟩
  · intro u hu v hv
    rw [pair]
    exact project (support G S Y) (support G T X) border hu hv (old.2 u (ds hu) v (ds hv))
  · rintro R _ ⟨xR,_,connected⟩
    let actual := within G (R∪T)
    have right (u v : V) (h : K u v) : EqvGen actual u v := by
      have hh := support G T X u v h
      have sub : N⊆R∪T := by simpa only [Finset.union_comm R T] using Finset.union_subset_union (Finset.Subset.rfl (s := T)) xR
      exact .rel _ _ ⟨sub hh.1,sub hh.2,h.1⟩
    have direct (u v : V) (h : either (side G R Y) (together blocks) u v) : EqvGen actual u v := by
      rcases h with l|k
      · have sub : R∪Y⊆R∪T := Finset.union_subset_union Finset.Subset.rfl yT
        have hh := support G R Y u v l
        exact .rel _ _ ⟨sub hh.1,sub hh.2,l.1⟩
      · exact BoundaryConnectivity.map id right ((eq u v).mp k).2.2
    have bNew : B⊆R∪Y := Finset.union_subset_union xR Finset.Subset.rfl
    have bOld : B⊆S∪T := Finset.union_subset_union xS yT
    obtain ⟨m,mB⟩ := nonempty
    have all (v : V) (hv : v∈R∪T) : EqvGen actual m v := by
      rcases Finset.mem_union.mp hv with r|t
      · exact BoundaryConnectivity.map id direct (connected m (bNew mB) v (Finset.mem_union_left _ r))
      · obtain ⟨a,ba,link⟩ := attached (support G S Y) (support G T X) border mB (Finset.mem_union_left _ t)
          (old.2 m (bOld mB) v (Finset.mem_union_right _ t))
        exact .trans _ _ _ (BoundaryConnectivity.map id direct (connected m (bNew mB) a (bNew ba)))
          (.symm _ _ (BoundaryConnectivity.map id right link))
    exact ⟨⟨m,Finset.union_subset_union xR yT mB⟩,fun u hu v hv => .trans _ _ _ (.symm _ _ (all u hu)) (all v hv)⟩

def familyOf {n k : ℕ} (X Y : Finset (Fin n)) (blocks : Fin k → Finset (Fin n)) : Fin (k+2) → Finset (Fin n) :=
  Fin.cases X (Fin.cases Y blocks)

noncomputable def system {n : ℕ} (G : SimpleGraph (Fin n)) (w : ℕ) : System G w where
  feasible S := spans (within G S) S
  score S := n-S.card
  extend := DominationProfiles.extendMin
  labels := count n (capacity w) (capacity w+2)
  eligible _ q S := let f := family n (capacity w) (capacity w+2) q
                    test G (f 0) (f 1) (fun j => f j.succ.succ) S
  classify := by
    intro A S T width inside outside yes
    obtain ⟨X,Y,blocks,cx,cy,cb,ok,keep⟩ := replace G width inside outside yes
    have bound : ∀ i, ((familyOf X Y blocks) i).card≤capacity w := Fin.cases cx (Fin.cases cy cb)
    obtain ⟨q,lt,eq⟩ := encodeFamily _ bound
    refine ⟨q,lt,?_⟩; simp only [eq]
    exact ⟨ok,keep⟩

end Lax528502Proofs.ConnectivityProfiles
