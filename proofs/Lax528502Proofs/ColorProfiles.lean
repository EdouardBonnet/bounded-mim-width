import Lax528502Proofs.NeighborProfiles
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

namespace Lax528502Proofs.ColorProfiles

open NeighborProfiles Lax528502.MimWidth Lax183560.BranchDecompositions

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {k : ℕ}

abbrev Family (V : Type) (k : ℕ) := Fin k → Finset V

def Cover (A : Finset V) (S : Family V k) :=
  (∀ c, S c⊆A ∧ compatible G (S c) (S c)) ∧ ∀ v∈A, ∃ c, v∈S c

def Fits (w : ℕ) (A : Finset V) (R : Family V k) := ∀ c, R c⊆A ∧ (R c).card≤w

def Describes (A : Finset V) (R S : Family V k) := ∀ c, Same G A (R c) (S c)

def Feasible (A : Finset V) (R : Family V k) := ∃ S, Cover G A S ∧ Describes G A R S

def Joins (A : Finset V) (P Q R : Family V k) :=
  ∀ c, compatible G (P c) (Q c) ∧ Same G A (R c) (P c∪Q c)

def SingletonState (a : V) (R : Family V k) :=
  ∃ colors : Finset (Fin k), colors.Nonempty ∧
    ∀ c, Same G {a} (R c) (if c∈colors then {a} else ∅)

omit [Fintype V] in
theorem leaf (a : V) (R : Family V k) : Feasible G {a} R ↔ SingletonState G a R := by
  classical
  constructor
  · rintro ⟨S,cover,desc⟩
    let colors := Finset.univ.filter (fun c => a∈S c)
    obtain ⟨c,mem⟩ := cover.2 a (by simp)
    refine ⟨colors,⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,mem⟩⟩,fun j => ?_⟩
    have eq : S j=if j∈colors then {a} else ∅ := by
      ext x; have sub := (cover.1 j).1
      by_cases hit : a∈S j
      · simp only [colors,Finset.mem_filter,Finset.mem_univ,true_and,if_pos hit]
        exact ⟨fun hx => sub hx,fun hx => (Finset.mem_singleton.mp hx) ▸ hit⟩
      · simp only [colors,Finset.mem_filter,Finset.mem_univ,true_and,if_neg hit,Finset.notMem_empty,iff_false]
        intro hx; exact hit ((Finset.mem_singleton.mp (sub hx)) ▸ hx)
    rw [← eq]; exact desc j
  · rintro ⟨colors,⟨j,hj⟩,desc⟩
    refine ⟨_,⟨?_,?_⟩,desc⟩
    · intro c; by_cases hit : c∈colors <;> simp [hit,compatible,hits]
    · intro v hv; obtain rfl := Finset.mem_singleton.mp hv; exact ⟨j,by simp [hj]⟩

omit [Fintype V] in
private theorem splitCover {A B : Finset V} (S : Family V k) (sub : B⊆A) (h : Cover G A S) :
    Cover G B (fun c => S c ∩ B) := by
  constructor
  · intro c; refine ⟨Finset.inter_subset_right,?_⟩
    rintro u hu ⟨v,hv,adj⟩
    exact (h.1 c).2 u (Finset.mem_inter.mp hu).1 ⟨v,(Finset.mem_inter.mp hv).1,adj⟩
  · intro u hu; obtain ⟨c,mem⟩ := h.2 u (sub hu); exact ⟨c,Finset.mem_inter.mpr ⟨mem,hu⟩⟩

omit [Fintype V] in
private theorem joinCover {A B : Finset V} {P Q : Family V k} (p : Cover G A P) (q : Cover G B Q)
    (cross : ∀ c, compatible G (P c) (Q c)) : Cover G (A∪B) (fun c => P c ∪ Q c) := by
  constructor
  · intro c; refine ⟨Finset.union_subset_union (p.1 c).1 (q.1 c).1,?_⟩
    intro u hu hit
    rcases Finset.mem_union.mp hu with hp|hq <;> rcases (union_hits G _ _ _).mp hit with a|b
    · exact (p.1 c).2 u hp a
    · exact cross c u hp b
    · exact compatible_symm G (cross c) u hq a
    · exact (q.1 c).2 u hq b
  · intro u hu; rcases Finset.mem_union.mp hu with a|b
    · obtain ⟨c,hc⟩ := p.2 _ a; exact ⟨c,Finset.mem_union_left _ hc⟩
    · obtain ⟨c,hc⟩ := q.2 _ b; exact ⟨c,Finset.mem_union_right _ hc⟩

omit [Fintype V] in
theorem combine {A B : Finset V} {w : ℕ} {P Q R : Family V k} (apart : Disjoint A B)
    (fq : Fits w B Q) (pf : Feasible G A P) (qf : Feasible G B Q) (j : Joins G (A∪B) P Q R) :
    Feasible G (A∪B) R := by
  obtain ⟨S,a,ps⟩ := pf
  obtain ⟨T,b,qt⟩ := qf
  refine ⟨_,joinCover G a b (fun c => ?_),fun c => same_trans G (j c).2 (join G (ps c) (qt c))⟩
  exact (compatible_replace G apart (a.1 c).1 (fq c).1 (ps c) (qt c)).mp (j c).1

theorem merge {A B : Finset V} {w : ℕ} (apart : Disjoint A B) (wa : cutMim G A≤w) (wb : cutMim G B≤w)
    (R : Family V k) :
    Feasible G (A∪B) R ↔ ∃ P Q, Fits w A P ∧ Fits w B Q ∧
      Feasible G A P ∧ Feasible G B Q ∧ Joins G (A∪B) P Q R := by
  classical
  constructor
  · rintro ⟨S,h,desc⟩
    let U (c : Fin k) := S c ∩ A
    let W (c : Fin k) := S c ∩ B
    have u : Cover G A U := splitCover G S Finset.subset_union_left h
    have v : Cover G B W := splitCover G S Finset.subset_union_right h
    choose P psub pcard pdesc using fun c => small G A (U c) (u.1 c).1
    choose Q qsub qcard qdesc using fun c => small G B (W c) (v.1 c).1
    refine ⟨P,Q,fun c => ⟨(psub c).trans (u.1 c).1,(pcard c).trans wa⟩,
      fun c => ⟨(qsub c).trans (v.1 c).1,(qcard c).trans wb⟩,⟨U,u,pdesc⟩,⟨W,v,qdesc⟩,fun c => ⟨?_,?_⟩⟩
    · rintro a ha ⟨b,hb,edge⟩
      exact (h.1 c).2 _ (Finset.mem_inter.mp (psub c ha)).1 ⟨b,(Finset.mem_inter.mp (qsub c hb)).1,edge⟩
    · have eq : U c∪W c=S c := by
        ext z; have s := (h.1 c).1; simp only [U,W,Finset.mem_union,Finset.mem_inter]
        constructor
        · exact fun h => h.elim And.left And.left
        · intro hz; exact (Finset.mem_union.mp (s hz)).elim (fun ha => Or.inl ⟨hz,ha⟩) (fun hb => Or.inr ⟨hz,hb⟩)
      exact same_trans G (desc c) (eq ▸ same_symm G (join G (pdesc c) (qdesc c)))
  · rintro ⟨P,Q,_,fq,a,b,j⟩; exact combine G apart fq a b j

omit [DecidableEq V] in
theorem root : (∃ R : Family V k, Feasible G Finset.univ R) ↔ G.Colorable k := by
  classical
  constructor
  · rintro ⟨R,S,h,_⟩
    choose f mem using fun v => h.2 v (Finset.mem_univ _)
    refine ⟨SimpleGraph.Coloring.mk f (fun {u v} adj same => ?_)⟩
    exact (h.1 (f u)).2 u (mem u) ⟨v,same ▸ mem v,adj.symm⟩
  · rintro ⟨f⟩
    let S (c : Fin k) := Finset.univ.filter fun v => f v=c
    refine ⟨S,S,⟨fun c => ⟨Finset.subset_univ _,?_⟩,fun v _ => ⟨f v,by simp [S]⟩⟩,
      fun c => same_refl G _ _⟩
    rintro u hu ⟨v,hv,edge⟩
    exact f.valid edge ((Finset.mem_filter.mp hv).2.trans (Finset.mem_filter.mp hu).2.symm)

end Lax528502Proofs.ColorProfiles
