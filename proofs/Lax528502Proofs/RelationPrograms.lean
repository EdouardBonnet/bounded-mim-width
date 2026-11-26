import Lax528502Proofs.ComponentProgram
import Lax528502Proofs.ConnectivityProfiles

set_option backward.isDefEq.respectTransparency false

namespace Lax528502Proofs.RelationPrograms

open WordPrograms WordEnumeration WordLogic WordGraph RowEncoding BoundaryConnectivity Relation
open scoped Classical

abbrev Relations {X : Type} (n : X → ℕ) := (x : X) → Edges (Fin (n x))

structure Query {X : Type} (src : X → Tape) (n : X → ℕ) (R : Relations n) : Prop where
  atPair : ∀ {Y : Type} {t : Y → Tape} (φ : Y → X), Realizes t (src ∘ φ) →
    ∀ a b : Vertex (n ∘ φ), Scalar t (fun y => (a y).val) → Scalar t (fun y => (b y).val) →
      Predicate t (fun y => R (φ y) (a y) (b y))

variable {X Y : Type} {src : X → Tape} {n : X → ℕ} {r s : Relations n}

namespace Query

theorem recode {t : Y → Tape} (Q : Query src n r) (φ : Y → X) (input : Realizes t (src ∘ φ)) :
    Query t (n ∘ φ) (fun y => r (φ y)) :=
  ⟨fun ψ data a b i j => Q.atPair (φ ∘ ψ) (data.comp (input.pull ψ)) a b i j⟩

theorem either (a : Query src n r) (b : Query src n s) : Query src n (fun x => BoundaryConnectivity.either (r x) (s x)) :=
  ⟨fun φ inp u v i j => WordLogic.or (a.atPair φ inp u v i j) (b.atPair φ inp u v i j)⟩

theorem graph {G : (x : X) → SimpleGraph (Fin (n x))} (g : Graph src n G) : Query src n (fun x => (G x).Adj) :=
  ⟨fun φ input u v a b => (g.recode φ input).edge u v a b⟩

theorem within {G : (x : X) → SimpleGraph (Fin (n x))} (g : Graph src n G) {S : Family n} (m : Mask src S) :
    Query src n (fun x => BoundaryConnectivity.within (G x) (S x)) := by
  constructor; intro Y t φ input u v a b
  let mask := input.comp (m.pull φ)
  exact WordLogic.and (member mask u a) (WordLogic.and (member mask v b) ((g.recode φ input).edge u v a b))

theorem side {G : (x : X) → SimpleGraph (Fin (n x))} (g : Graph src n G)
    {S T : Family n} (s : Mask src S) (t : Mask src T) : Query src n (fun x => ConnectionPorts.side (G x) (S x) (T x)) := by
  constructor; intro Y z φ input u v a b
  let sm := input.comp (s.pull φ)
  let U := input.comp ((RowEncoding.union g.vertices s t).pull φ)
  exact WordLogic.and ((g.recode φ input).edge u v a b)
    (WordLogic.or (WordLogic.and (member sm u a) (member U v b)) (WordLogic.and (member sm v b) (member U u a)))

theorem blocks {k : ℕ} (B : Fin k → Family n) (h : ∀ j, Mask src (B j)) :
    Query src n (fun x => ConnectivityProfiles.together (fun i => B i x)) := by
  constructor; intro Y z φ input u v a b
  exact fixedSome (fun y j => u y∈B j (φ y) ∧ v y∈B j (φ y)) (fun j =>
    let m := input.comp ((h j).pull φ)
    WordLogic.and (member m u a) (member m v b))

theorem symGraph (N : Number src n) (Q : Query src n r) : Graph src n (fun x => SimpleGraph.fromRel (r x)) := by
  refine ⟨N,ComponentProgram.matrixProgram N _ ?_⟩
  let k := fun z : Index n => n z.1
  let φ (z : Index k) := z.1.1
  let input := lift k (prior (src := src) n)
  let u := fun z : Index k => z.1.2
  let v := fun z : Index k => z.2
  let i := lift k (index (src := src) n)
  let j := index (src := indexed src n) k
  apply propCongr (WordLogic.and (WordLogic.neg (WordLogic.eq i j))
    (WordLogic.or (Q.atPair φ input u v i j) (Q.atPair φ input v u j i)))
  intro z; exact and_congr (not_congr Fin.ext_iff.symm) Iff.rfl

theorem eqvGraph {V : Type} (r : Edges V) (u v : V) : (SimpleGraph.fromRel r).Reachable u v ↔ EqvGen r u v := by
  rw [← equivReach]
  constructor
  · apply BoundaryConnectivity.map id
    rintro u v ⟨_,edge|edge⟩
    · exact .rel _ _ edge
    · exact .symm _ _ (.rel _ _ edge)
  · apply BoundaryConnectivity.map id
    intro x y h; by_cases eq : x=y
    · subst y; exact .refl _
    · exact .rel _ _ ⟨eq,Or.inl h⟩

theorem closure (N : Number src n) (Q : Query src n r) : Query src n (fun x => Relation.EqvGen (r x)) := by
  constructor; intro Y t φ input u v i j
  exact propCongr (ComponentProgram.reachable ((symGraph N Q).recode φ input) u v i j) (fun y => eqvGraph ..)

end Query

theorem nonempty (N : Number src n) {S : Family n} (m : Mask src S) : Predicate src (fun x => (S x).Nonempty) :=
  someIndex n (fun x v => v∈S x) N (member (lift n m) (fun z => z.2) (index n))

theorem subset (N : Number src n) {S T : Family n} (a : Mask src S) (b : Mask src T) : Predicate src (fun x => S x⊆T x) := by
  let left := member (lift n a) (fun z => z.2) (index n)
  let right := member (lift n b) (fun z => z.2) (index n)
  apply propCongr (allIndex n (fun x u => u∉S x ∨ u∈T x) N (WordLogic.or (WordLogic.neg left) right))
  intro x; exact ⟨fun f v h => (f v).resolve_left (not_not_intro h),fun f v => Classical.or_iff_not_imp_left.mpr (fun h => f (not_not.mp h))⟩

theorem allPairs (N : Number src n) {S : Family n} (m : Mask src S) (Q : Query src n r) :
    Predicate src (fun x => ∀ u∈S x, ∀ v∈S x, r x u v) := by
  let k := fun z : Index n => n z.1
  let φ := fun z : Index k => z.1.1
  let i := index (src := src) n
  let j := index (src := indexed src n) k
  let left := member (lift n m) (fun z => z.2) i
  let right := member (lift k (lift n m)) (fun z => z.2) j
  let test := Q.atPair φ (lift k (prior n)) (fun z => z.1.2) (fun z => z.2) (lift k i) j
  let all := allIndex k (fun (z : Index n) v => v∉S z.1 ∨ r z.1 z.2 v)
    (liftNumber n N) (WordLogic.or (WordLogic.neg right) test)
  apply propCongr (allIndex n (fun x u => u∉S x ∨ ∀ v, v∉S x ∨ r x u v) N (WordLogic.or (WordLogic.neg left) all))
  intro x; simp only [Classical.or_iff_not_imp_left,not_not]

theorem spans (N : Number src n) {S : Family n} (s : Mask src S) (R : Query src n r) :
    Predicate src (fun x => BoundaryConnectivity.spans (r x) (S x)) :=
  WordLogic.and (nonempty N s) (allPairs N s (R.closure N))

end Lax528502Proofs.RelationPrograms
