import Lax528502Proofs.CrossingProfiles
import Lax528502Proofs.OptimizationProgram

namespace Lax528502Proofs.FeedbackProfiles

open Lax528502.MimWidth Representatives CutCodes EdgeCounts MarkedCycles ComponentProfiles
open WordPrograms WordEnumeration WordGraph RowEncoding WordLogic RelationPrograms OptimizationTables
open scoped Classical

variable {n : ℕ}

noncomputable def code (G : SimpleGraph (Fin n)) (M : Finset (Fin n)) (w : ℕ) : Code (Fin n) :=
  let c := ComponentProfiles.code G w
  let e := CrossingProfiles.code G w
  both c (both (restrict c (·\M)) (both (CrossingProfiles.internal G M)
    (both (restrict e (·∩M)) (restrict e (·\M)))))

theorem classify (G : SimpleGraph (Fin n)) (M : Finset (Fin n)) {w : ℕ} {A S T : Finset (Fin n)}
    (width : cutMim G A≤w) (ins : S⊆A) (out : T⊆Aᶜ) (good : safe G M (S∪T)) :
    Carries (code G M w) A S (fun R => safe G M (R∪T)) := by
  classical
  have cut : Disjoint A Aᶜ := disjoint_compl_right
  have apart := cut.mono ins out
  have sU : S⊆S∪T := Finset.subset_union_left
  have tU : T⊆S∪T := Finset.subset_union_right
  have p₀ := ComponentProfiles.preserves G width ins out
  have p₁ := (ComponentProfiles.preserves G width ((Finset.sdiff_subset (s := S) (t := M)).trans ins)
    ((Finset.sdiff_subset (s := T) (t := M)).trans out)).restrict (F := (·\M)) (fun _ => Finset.sdiff_subset)
  have p₂ := CrossingProfiles.localEdges G M A S
  have sm : S∩M⊆S := Finset.inter_subset_left
  have tm : T∩M⊆T := Finset.inter_subset_left
  have sn : S\M⊆S := Finset.sdiff_subset
  have p₃ := (CrossingProfiles.preserves G width (sm.trans ins) out
    (MarkedCycles.free good (sm.trans sU) tU (apart.mono_left sm) (Or.inl Finset.inter_subset_right))).restrict
    (F := (·∩M)) (fun _ => Finset.inter_subset_left)
  have p₄ := (CrossingProfiles.preserves G width (sn.trans ins) (tm.trans out)
    (MarkedCycles.free good (sn.trans sU) (tm.trans tU) (apart.mono sn tm) (Or.inr Finset.inter_subset_right))).restrict
    (F := (·\M)) (fun _ => Finset.sdiff_subset)
  obtain ⟨q,lim,yes,all⟩ := p₀.both (p₁.both (p₂.both (p₃.both p₄)))
  refine ⟨q,lim,yes,?_⟩
  intro R sub ok
  obtain ⟨c,d,e,f,h⟩ := all R sub ok
  have dist (U : Finset (Fin n)) : (U∪T)\M=(U\M)∪(T\M) := by ext; simp; tauto
  change EdgeRank.components (mask G (R∪T))=EdgeRank.components (mask G (S∪T)) at c
  change EdgeRank.components (mask G ((R\M)∪(T\M)))=EdgeRank.components (mask G ((S\M)∪(T\M))) at d
  rw [← dist R,← dist S] at d
  apply (numerical G M _).mpr
  have old := (numerical G M _).mp good
  rw [EdgeCounts.union G M apart] at old
  rw [EdgeCounts.union G M (cut.mono sub out),c,d,e,f,h]
  exact old

noncomputable def system (G : SimpleGraph (Fin n)) (M : Finset (Fin n)) (weights : Fin n → ℕ) (w : ℕ) : System G w where
  feasible := safe G M
  score S := S.sum weights
  extend := by
    intro S R T st rt ge
    rw [Finset.sum_union st,Finset.sum_union rt]; exact Nat.add_le_add_right ge _
  labels := (code G M w).size
  eligible := (code G M w).accepts
  classify := classify G M

variable {X : Type} {src : X → Tape} {dim : X → ℕ} {graphs : (x : X) → SimpleGraph (Fin (dim x))}
variable {M : Family dim} {weights : (x : X) → Fin (dim x) → ℕ}

theorem readable (g : Graph src dim graphs) (m : Mask src M) (w : ℕ) : Readable src dim (fun x => code (graphs x) (M x) w) := by
  let c := ComponentProfiles.readable g w
  let e := CrossingProfiles.readable g w
  let N := g.vertices
  let D (x : X) (S : Finset (Fin (dim x))) := S\M x
  let J (x : X) (S : Finset (Fin (dim x))) := S∩M x
  have d {S : Family dim} (s : Mask src S) : Mask src (fun x => D x (S x)) := EdgeCountProgram.diff N s m
  have j {S : Family dim} (s : Mask src S) : Mask src (fun x => J x (S x)) := EdgeCountProgram.inter N s m
  exact c.both ((c.restrict (F := D) @d).both ((CrossingProfiles.internalReadable g m).both
    ((e.restrict (F := J) @j).both (e.restrict (F := D) @d))))

theorem feasible (g : Graph src dim graphs) (m : Mask src M) {S : Family dim} (s : Mask src S) :
    Predicate src (fun x => safe (graphs x) (M x) (S x)) := by
  let N := g.vertices
  let all := EdgeCountProgram.whole N
  let two := literal src 2
  let cc {T : Family dim} (t : Mask src T) := ComponentProfiles.computeCount N (Query.within g t) all
  let edges := EdgeCountProgram.rectangle N (EdgeCountProgram.marked g m) s s
  apply propCongr (WordLogic.eq (add edges (mul two (cc s))) (mul two (cc (EdgeCountProgram.diff N s m))))
  intro x; exact (numerical (graphs x) (M x) (S x)).symm

theorem score (N : Number src dim) (cost : Realizes src (fun x => List.ofFn (weights x))) {S : Family dim} (s : Mask src S) :
    Scalar src (fun x => (S x).sum (weights x)) := by
  let v := fun z : Index dim => z.2
  have get : Scalar (indexed src dim) (fun z => weights z.1 z.2) := by
    apply (read (lift dim cost) (index dim)).congr
    intro z; apply congrArg List.singleton
    change (List.ofFn (weights z.1)).getD z.2.val 0=_
    rw [List.getD_eq_getElem _ _ (by simpa using z.2.isLt),List.getElem_ofFn]
  let term := select (member (lift dim s) v (index dim)) get (literal _ 0)
  let f (x : X) (u : Fin (dim x)) := if u∈S x then weights x u else 0
  have body : Scalar (indexed src dim) (fun z => f z.1 z.2) := term.congr (fun z => by
    by_cases h : z.2∈S z.1 <;> simp [f,v,h])
  apply (EdgeCountProgram.sumFin N f body).congr
  intro x; apply congrArg List.singleton
  simpa [f] using (Finset.sum_filter (s := Finset.univ) (p := (·∈S x)) (f := weights x)).symm

theorem evaluator (g : Graph src dim graphs) (m : Mask src M) (cost : Realizes src (fun x => List.ofFn (weights x))) (w : ℕ) :
    Evaluator src (fun x => ⟨dim x,graphs x,system (graphs x) (M x) (weights x) w⟩) where
  vertices := g.vertices
  profiles := (readable g m w).size
  quality φ p _ s := score (g.vertices.recode φ p) (p.comp (cost.pull φ)) s
  eligible φ p _ a _ q _ s := (readable (g.recode φ p) (p.comp (m.pull φ)) w).test a q s
  feasible φ p _ s := feasible (g.recode φ p) (p.comp (m.pull φ)) s

end Lax528502Proofs.FeedbackProfiles
