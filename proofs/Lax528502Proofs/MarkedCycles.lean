import Lax528502Proofs.EdgeRank
import Lax528502Proofs.EdgeCounts
import Lax528502.GraphProblems

namespace Lax528502Proofs.MarkedCycles

open SimpleGraph BoundaryConnectivity EdgeCounts EdgeRank Lax528502.GraphProblems
open scoped Classical

variable {V : Type} [Fintype V] [LinearOrder V]

def mask (G : SimpleGraph V) (U : Finset V) : SimpleGraph V where
  Adj := within G U
  symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.2.2⟩

def safe (G : SimpleGraph V) (M U : Finset V) :=
  ∀ a∈U, ∀ b∈U, G.Adj a b → (a∈M ∨ b∈M) → (mask G U).IsBridge s(a,b)

theorem rank (G : SimpleGraph V) (M U : Finset V) :
    rankSum (mask G U)=rankSum (mask G (U\M)) ↔ safe G M U := by
  have sub : mask G (U\M)≤mask G U := fun _ _ h => ⟨(Finset.mem_sdiff.mp h.1).1,(Finset.mem_sdiff.mp h.2.1).1,h.2.2⟩
  rw [criterion sub]
  constructor
  · intro cert a ha b hb adj marked
    apply cert _ ((mask G U).mem_edgeSet.mpr ⟨ha,hb,adj⟩)
    intro e; obtain ⟨l,r,_⟩ := (mask G (U\M)).mem_edgeSet.mp e
    exact marked.elim (Finset.mem_sdiff.mp l).2 (Finset.mem_sdiff.mp r).2
  · intro cert e he hn
    induction e with | h a b =>
      obtain ⟨aU,bU,edge⟩ := (mask G U).mem_edgeSet.mp he
      apply cert a aU b bU edge
      by_contra! both
      exact hn ((mask G (U\M)).mem_edgeSet.mpr ⟨Finset.mem_sdiff.mpr ⟨aU,both.1⟩,Finset.mem_sdiff.mpr ⟨bU,both.2⟩,edge⟩)

theorem twiceEdges (G : SimpleGraph V) (U : Finset V) :
    2*(edges (mask G U)).card=rectangle G.Adj U U := by
  classical
  rw [edges,SimpleGraph.two_mul_card_edgeFinset,Finset.card_filter,Fintype.sum_prod_type,expansion]
  apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro v _
  by_cases h : within G U u v
  · simp [show (mask G U).Adj u v from h,show u∈U ∧ v∈U ∧ G.Adj u v from h]
  · simp [show ¬(mask G U).Adj u v from h,show ¬(u∈U ∧ v∈U ∧ G.Adj u v) from h]

theorem numerical (G : SimpleGraph V) (M U : Finset V) :
    safe G M U ↔ rectangle (marked G M) U U+2*components (mask G U)=2*components (mask G (U\M)) := by
  rw [← rank,rankSum,rankSum]
  have a := twiceEdges G U
  have b := twiceEdges G (U\M)
  have c := markPartition G M U
  omega

/-- No cycle wholly inside the retained set visits a marked vertex. -/
def avoids (G : SimpleGraph V) (M U : Finset V) := ∀ v (p : G.Walk v v), p.IsCycle →
  (∀ x∈p.support, x∈U) → ∀ x∈p.support, x∉M

omit [Fintype V] [LinearOrder V] in
theorem bridges (G : SimpleGraph V) (M U : Finset V) : safe G M U ↔ avoids G M U := by
  classical
  let H := mask G U
  have sub : H≤G := fun _ _ h => h.2.2
  constructor
  · intro good v p cycle inside x hx marked
    obtain ⟨e,ep,xe⟩ := Walk.mem_support_iff_exists_mem_edges_of_not_nil cycle.not_nil |>.mp hx
    induction e with | h a b =>
      have lift (f : Sym2 V) (hf : f∈p.edges) : f∈H.edgeSet := by
        induction f with | h i j =>
          exact H.mem_edgeSet.mpr ⟨inside _ (p.fst_mem_support_of_mem_edges hf),inside _ (p.snd_mem_support_of_mem_edges hf),G.mem_edgeSet.mp (p.edges_subset_edgeSet hf)⟩
      have hit : a∈M ∨ b∈M := by rcases Sym2.mem_iff.mp xe with rfl|rfl <;> simp [marked]
      have aU := inside a (p.fst_mem_support_of_mem_edges ep)
      have bU := inside b (p.snd_mem_support_of_mem_edges ep)
      have bridge := good a aU b bU (G.mem_edgeSet.mp (p.edges_subset_edgeSet ep)) hit
      apply bridge.notMem_edges_of_isCycle (cycle.transfer (H := H) lift)
      rw [Walk.edges_transfer]; exact ep
  · intro clean a ha b hb edge marked
    apply (isBridge_iff_forall_cycle_notMem (H.mem_edgeSet.mpr ⟨ha,hb,edge⟩)).mpr
    intro v p cycle ep
    let q := p.mapLe sub
    have qc : q.IsCycle := cycle.mapLe sub
    have inside (x : V) (hx : x∈q.support) : x∈U := by
      have xp : x∈p.support := by simpa [q] using hx
      obtain ⟨f,fp,hit⟩ := Walk.mem_support_iff_exists_mem_edges_of_not_nil cycle.not_nil |>.mp xp
      induction f with | h i j =>
        obtain ⟨iu,ju,_⟩ := H.mem_edgeSet.mp (p.edges_subset_edgeSet fp)
        rcases Sym2.mem_iff.mp hit with rfl|rfl <;> assumption
    have ac : a∈q.support := by simpa [q] using p.fst_mem_support_of_mem_edges ep
    have bc : b∈q.support := by simpa [q] using p.snd_mem_support_of_mem_edges ep
    exact marked.elim (clean v q qc inside a ac) (clean v q qc inside b bc)

theorem subset {n : ℕ} (G : SimpleGraph (Fin n)) (M U : Finset (Fin n)) :
    safe G M U ↔ (Problem.subsetFeedback M).Feasible G Uᶜ := by
  classical
  rw [bridges]; unfold avoids Problem.Feasible
  simp only [Finset.mem_compl]
  constructor
  · rintro h v p cycle ⟨x,hx,hit⟩
    by_contra! stay
    exact h v p cycle stay x hx hit
  · intro h v p cycle stay x hx hit
    obtain ⟨y,hy,no⟩ := h v p cycle ⟨x,hx,hit⟩
    exact no (stay y hy)

theorem weighted {n : ℕ} (G : SimpleGraph (Fin n)) (w : Fin n → ℕ) (U : Finset (Fin n)) :
    safe G Finset.univ U ↔ (Problem.weightedFeedback w).Feasible G Uᶜ := by
  classical
  rw [bridges]
  change _ ↔ (G.induce {v | v∉Uᶜ}).IsAcyclic
  have sets : {v | v∉Uᶜ}=(U : Set (Fin n)) := by ext; simp
  rw [sets]
  let e := SimpleGraph.Embedding.induce (G := G) (U : Set (Fin n))
  constructor
  · intro h v p cycle
    let q := p.map e.toHom
    have stay (x : Fin n) (hx : x∈q.support) : x∈U := by
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp (show x∈p.support.map e.toHom from by simpa [q] using hx)
      exact z.property
    exact h _ q (cycle.map e.injective) stay _ q.start_mem_support (Finset.mem_univ _)
  · intro h v p cycle stay
    have ac := h (p.induce U stay)
    have back : ((p.induce U stay).map e.toHom).IsCycle := by
      have eq := Walk.map_induce p (s := (U : Set (Fin n))) stay
      exact eq.symm ▸ cycle
    exact (ac back.of_map).elim

def fourFree (G : SimpleGraph V) (S T : Finset V) :=
  ∀ r∈S, ∀ x∈S, ∀ t∈T, ∀ b∈T, G.Adj r b → G.Adj b x → G.Adj x t → G.Adj r t → r=x ∨ b=t

omit [Fintype V] in
theorem free {G : SimpleGraph V} {M U S T : Finset V} (good : safe G M U) (ins : S⊆U) (out : T⊆U)
    (apart : Disjoint S T) (marked : S⊆M ∨ T⊆M) : fourFree G S T := by
  intro r hr x hx t ht b hb rb bx xt rt
  by_contra! bad
  let H := mask G U
  have bridge := good r (ins hr) t (out ht) rt (marked.elim (fun h => Or.inl (h hr)) (fun h => Or.inr (h ht)))
  apply isBridge_iff.mp bridge
  let K := H.deleteEdges {s(r,t)}
  have diff {u v : V} (hu : u∈S) (hv : v∈T) : u≠v := fun eq => Finset.disjoint_left.mp apart hu (eq ▸ hv)
  have keep {a b : V} (ha : a∈U) (hb : b∈U) (adj : G.Adj a b) (ne : s(a,b)≠s(r,t)) : K.Adj a b :=
    deleteEdges_adj.mpr ⟨⟨ha,hb,adj⟩,ne⟩
  have l : K.Adj r b := keep (ins hr) (out hb) rb (fun eq =>
    (Sym2.eq_iff.mp eq).elim (fun h => bad.2 h.2) (fun h => diff hr ht h.1))
  have m : K.Adj b x := keep (out hb) (ins hx) bx (fun eq =>
    (Sym2.eq_iff.mp eq).elim (fun h => diff hr hb h.1.symm) (fun h => bad.2 h.1))
  have h : K.Adj x t := keep (ins hx) (out ht) xt (fun eq =>
    (Sym2.eq_iff.mp eq).elim (fun h => bad.1 h.1.symm) (fun h => diff hx ht h.1))
  exact l.reachable.trans (m.reachable.trans h.reachable)

end Lax528502Proofs.MarkedCycles
