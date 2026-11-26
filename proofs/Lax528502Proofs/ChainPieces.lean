import Lax528502.ChainCuts

namespace Lax528502Proofs.ChainPieces

open Lax528502.ChainCuts

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {X : Finset V}

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure Piece (G : SimpleGraph V) (X : Finset V) where
  neighbors : V → Finset V
  sound : ∀ {u v}, u ∈ neighbors v → u ∈ X ∧ v ∉ X ∧ G.Adj u v
  nested : ∀ v w, neighbors v ⊆ neighbors w ∨ neighbors w ⊆ neighbors v

def blank (G : SimpleGraph V) (X : Finset V) : Piece G X where
  neighbors _ := ∅
  sound := by simp
  nested := by simp

omit [DecidableEq V] in
theorem assemble [Fintype V] {l : List (Piece G X)} (bound : l.length ≤ 4)
    (covers : ∀ u ∈ X, ∀ v ∉ X, G.Adj u v → ∃ p ∈ l, u ∈ p.neighbors v) :
    Nonempty (Cover G X 4) := by
  let piece (j : Fin 4) : Piece G X := if h : j.val < l.length then l[j.val] else blank G X
  refine ⟨⟨fun j => (piece j).neighbors,fun j _ _ => (piece j).sound,fun j => (piece j).nested,?_⟩⟩
  intro u ux v vx adj
  obtain ⟨p,hp,h⟩ := covers u ux v vx adj
  obtain ⟨j,hj,eq⟩ := List.getElem_of_mem hp
  refine ⟨⟨j,by omega⟩,?_⟩
  simpa [piece,hj,eq] using h

omit [DecidableEq V] in
theorem chain_mono {A B C D : Finset V} (chain : ChainOn G A B) (ca : C ⊆ A) (db : D ⊆ B) :
    ChainOn G C D := by
  intro u hu v hv
  exact (chain u (db hu) v (db hv)).imp (fun h a ha => h a (ca ha)) (fun h a ha => h a (ca ha))

noncomputable def column (G : SimpleGraph V) (X K T : Finset V) (v : V) : Finset V := by
  classical
  exact if v ∈ X then ∅ else if v ∈ T then K.filter (G.Adj · v)
    else if ∀ u ∈ K, G.Adj u v then K else ∅

/-- For the core of a component, the partial columns come from one adjacent
part. Every complete column can be added while preserving inclusion order. -/
noncomputable def core (G : SimpleGraph V) (X K T : Finset V) (sub : K ⊆ X) (chain : ChainOn G K (T \ X)) :
    Piece G X where
  neighbors := column G X K T
  sound := by
    classical
    intro u v h
    unfold column at h
    split_ifs at h with vx vt all
    · simp at h
    · obtain ⟨uk,adj⟩ := Finset.mem_filter.mp h
      exact ⟨sub uk,vx,adj⟩
    · exact ⟨sub h,vx,all u h⟩
    · simp at h
  nested := by
    classical
    have subset (u : V) : column G X K T u ⊆ K := by
      unfold column
      split_ifs <;> simp
    have cases (u : V) : column G X K T u = ∅ ∨ column G X K T u = K ∨
        u ∈ T \ X ∧ column G X K T u = K.filter (G.Adj · u) := by
      unfold column
      split_ifs <;> simp_all
    intro u v
    rcases cases u with e | e | ⟨ut,ue⟩
    · exact .inl (e ▸ Finset.empty_subset _)
    · exact .inr (by rw [e]; exact subset v)
    rcases cases v with e | e | ⟨vt,ve⟩
    · exact .inr (e ▸ Finset.empty_subset _)
    · exact .inl (by rw [e]; exact subset u)
    rw [ue,ve]
    exact (chain u ut v vt).imp (fun h _ mem => by
      obtain ⟨a,b⟩ := Finset.mem_filter.mp mem
      exact Finset.mem_filter.mpr ⟨a,h _ a b⟩) (fun h _ mem => by
      obtain ⟨a,b⟩ := Finset.mem_filter.mp mem
      exact Finset.mem_filter.mpr ⟨a,h _ a b⟩)

theorem in_core {K T : Finset V} {sub chain} {u v : V} (uk : u ∈ K) (vx : v ∉ X) (uv : G.Adj u v)
    (h : v ∈ T ∨ ∀ x ∈ K, G.Adj x v) : u ∈ (core G X K T sub chain).neighbors v := by
  classical
  change u ∈ column G X K T v
  unfold column
  split_ifs <;> simp_all

/-- The complete bipartite graph between K and all its common neighbors outside X. -/
noncomputable def biclique (G : SimpleGraph V) (X K : Finset V) (sub : K ⊆ X) : Piece G X :=
  core G X K ∅ sub (by simp [ChainOn])

theorem in_biclique {K : Finset V} {sub} {u v : V} (uk : u ∈ K) (vx : v ∉ X)
    (all : ∀ a ∈ K, G.Adj a v) : u ∈ (biclique G X K sub).neighbors v :=
  in_core uk vx (all _ uk) (.inr all)

noncomputable def uniformRows (G : SimpleGraph V) (X F : Finset V) : Finset V := by
  classical
  exact X.filter fun u => ∀ v ∈ F, G.Adj u v

omit [DecidableEq V] in
theorem mem_rows {F : Finset V} {u : V} : u ∈ uniformRows G X F ↔ u ∈ X ∧ ∀ v ∈ F, G.Adj u v := by
  classical
  exact Finset.mem_filter

noncomputable def outsideBiclique (G : SimpleGraph V) (X F : Finset V) : Piece G X :=
  biclique G X (uniformRows G X F) (fun _ h => (mem_rows.mp h).1)

theorem in_outside {F : Finset V} {u v : V} (ux : u ∈ X) (vx : v ∉ X) (vf : v ∈ F) (all : ∀ z ∈ F, G.Adj u z) :
    u ∈ (outsideBiclique G X F).neighbors v :=
  in_biclique (mem_rows.mpr ⟨ux,all⟩) vx (fun _ h => (mem_rows.mp h).2 _ vf)

end Lax528502Proofs.ChainPieces
