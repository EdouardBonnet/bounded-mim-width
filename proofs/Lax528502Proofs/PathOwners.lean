import Lax528502.DisjointPaths

namespace Lax528502Proofs.PathOwners

open Lax528502.DisjointPaths

/-- Label a vertex by its path number plus 1, with 0 for unused vertices.
An owned vertex can reach the prescribed sink if it is the sink or it has
a successor with the same label. Topological order makes this test sufficient. -/
def Valid (I : Instance) (owner : Fin I.n → ℕ) :=
  ∀ h : Fin I.terminals.length, owner (I.terminals.get h).1=h.val+1 ∧
    ∀ u, owner u=h.val+1 → u=(I.terminals.get h).2 ∨ ∃ v, I.arc u v ∧ owner v=h.val+1

theorem next_edge {A : Type} {R : A → A → Prop} (xs : List A) {t u : A}
    (stop : xs.getLast?=some t) (uIn : u∈xs) (chain : xs.IsChain R) :
    u=t ∨ ∃ v∈xs, R u v := by
  induction xs with
  | nil => cases uIn
  | cons a rest ih =>
    cases rest with
    | nil =>
      obtain rfl : u=a := List.mem_singleton.mp uIn
      exact Or.inl (Option.some.inj stop)
    | cons b rest =>
      rcases List.mem_cons.mp uIn with rfl|member
      · exact Or.inr ⟨b,by simp,(List.isChain_cons_cons.mp chain).1⟩
      · rcases ih stop member (List.isChain_cons_cons.mp chain).2 with eq|⟨v,hv,e⟩
        · exact Or.inl eq
        · exact Or.inr ⟨v,List.mem_cons_of_mem a hv,e⟩

theorem complete (I : Instance) (h : I.Routable) :
    ∃ owner : Fin I.n → ℕ, (∀ u, owner u ≤ I.terminals.length) ∧ Valid I owner := by
  classical
  obtain ⟨p,ok,disj⟩ := h
  let owner (u : Fin I.n) := if hit : ∃ i, u ∈ p i then hit.choose.val+1 else 0
  have mem (u : Fin I.n) (i : Fin I.terminals.length) : owner u=i.val+1 ↔ u∈p i := by
    by_cases hit : ∃ j, u∈p j
    · simp only [owner,dif_pos hit,Nat.add_right_cancel_iff,Fin.val_inj]
      refine ⟨fun eq => eq ▸ hit.choose_spec,fun hu => ?_⟩
      by_contra neq
      exact Finset.disjoint_left.mp (disj _ _ neq) (List.mem_toFinset.mpr hit.choose_spec) (List.mem_toFinset.mpr hu)
    · have absent : u ∉ p i := fun hu => hit ⟨i,hu⟩
      simp [owner,hit,absent]
  refine ⟨owner,?_,?_⟩
  · intro u; unfold owner
    split_ifs with hit
    · exact hit.choose.isLt
    · omega
  · intro i
    obtain ⟨start,stop,chain⟩ := ok i
    refine ⟨(mem _ _).mpr (List.mem_of_mem_head? start),?_⟩
    intro u own
    rcases next_edge (p i) stop ((mem _ _).mp own) chain with eq|⟨v,hv,e⟩
    · exact Or.inl eq
    · exact Or.inr ⟨v,e,(mem _ _).mpr hv⟩

theorem finish_path {n : ℕ} (arc : Fin n → Fin n → Prop) (forward : ∀ u v, arc u v → u<v)
    (t : Fin n) (P : Fin n → Prop) (extend : ∀ u, P u → u=t ∨ ∃ v, arc u v ∧ P v) (u : Fin n) (hu : P u) :
    ∃ p : List (Fin n), p.head?=some u ∧ p.getLast?=some t ∧ p.IsChain arc ∧ ∀ v∈p, P v := by
  rcases extend u hu with rfl|⟨v,e,hv⟩
  · exact ⟨[u],rfl,rfl,by simp,by simpa using hu⟩
  · obtain ⟨p,first,last,chain,owned⟩ := finish_path arc forward t P extend v hv
    have non : p≠[] := by rintro rfl; cases first
    refine ⟨u::p,rfl,(List.getLast?_cons_of_ne_nil non).trans last,List.isChain_cons.mpr ⟨?_,chain⟩,?_⟩
    · intro w hw
      have eq : v=w := by simpa [first] using hw
      exact eq ▸ e
    · intro w hw; exact (List.mem_cons.mp hw).elim (fun eq => eq ▸ hu) (owned w)
termination_by n-u.val
decreasing_by have lt := forward u v e; change u.val < v.val at lt; have := v.isLt; omega

theorem sound (I : Instance) (owner : Fin I.n → ℕ) (h : Valid I owner) : I.Routable := by
  classical
  have paths (i : Fin I.terminals.length) := finish_path I.arc I.forward (I.terminals.get i).2 (fun v => owner v=i.val+1)
    (h i).2 _ (h i).1
  choose p first last chain owned using paths
  refine ⟨p,fun i => ⟨first i,last i,chain i⟩,?_⟩
  intro i j ne
  apply Finset.disjoint_left.mpr
  intro u hi hj
  exact ne (Fin.ext (Nat.add_right_cancel ((owned i u (List.mem_toFinset.mp hi)).symm.trans (owned j u (List.mem_toFinset.mp hj)))))

end Lax528502Proofs.PathOwners
