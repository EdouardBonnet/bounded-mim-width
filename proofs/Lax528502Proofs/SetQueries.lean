import Lax528502Proofs.DecompositionTape

set_option backward.isDefEq.respectTransparency false

namespace Lax528502Proofs.SetQueries

open ContextNumbers ContextMaps ContextSums TestBuilders DecompositionTape IntervalColors ColorCodes

variable {X Y : Type} {k l : ℕ} {C : Context X k} {D : Context Y l} {data : X → Sample} {φ : Y → X}
abbrev V (data : X → Sample) := (x : X) → Fin (data x).n
abbrev Sets (data : X → Sample) := (x : X) → Finset (Fin (data x).n)

/-- Membership in a set remains testable when a surrounding quantifier
assigns additional vertex variables. -/
structure Query (C : Context X k) (data : X → Sample) (s : Sets data) : Prop where
  mem : ∀ {Y : Type} {l : ℕ} {D : Context Y l} {φ : Y → X}, Map D C φ →
    (v : V (data ∘ φ)) → Number D (fun y => (v y).val) → Test D (fun y => v y∈s (φ y))

namespace Query
variable {s t : Sets data}

theorem reindex (h : Query C data s) (m : Map D C φ) : Query D (data ∘ φ) (fun y => s (φ y)) :=
  ⟨fun r v a => h.mem (m.comp r) v a⟩
theorem empty (C : Context X k) (data : X → Sample) : Query C data (fun _ => ∅) :=
  ⟨fun {_ _ D _} _ v _ => (constant D False).congr (fun _ => by simp)⟩
theorem single {u : V data} (z : Number C (fun x => (u x).val)) : Query C data (fun x => {u x}) :=
  ⟨fun r v a => (a.eq (r.number z)).congr (fun _ => by simp [Fin.ext_iff])⟩
theorem union (h : Query C data s) (g : Query C data t) : Query C data (fun x => s x∪t x) :=
  ⟨fun r v a => ((h.mem r v a).or (g.mem r v a)).congr (fun _ => Finset.mem_union.symm)⟩

theorem subset (m : Map C input data) (h : Query C data s) (g : Query C data t) : Test C (fun x => s x⊆t x) := by
  let n := m.number dim
  let r := Map.parent C (fun x => (data x).n)
  let v := fun z : Context.Index (fun x => (data x).n) => z.2
  let a := Number.index n.small
  apply (allIndex n (imp (h.mem r v a) (g.mem r v a))).congr
  intro x; exact ⟨fun f _ hi => f _ hi,fun f _ hi => f hi⟩

theorem equal (m : Map C input data) (h : Query C data s) (g : Query C data t) : Test C (fun x => s x=t x) :=
  ((subset m h g).and (subset m g h)).congr (fun x => ⟨fun v => Finset.Subset.antisymm v.1 v.2,fun eq => eq ▸ ⟨Finset.Subset.rfl,Finset.Subset.rfl⟩⟩)

theorem apart (m : Map C input data) (h : Query C data s) (g : Query C data t) : Test C (fun x => Disjoint (s x) (t x)) := by
  let n := m.number dim
  let r := Map.parent C (fun x => (data x).n)
  let v := fun z : Context.Index (fun x => (data x).n) => z.2
  let a := Number.index n.small
  exact (allIndex n (imp (h.mem r v a) (g.mem r v a).neg)).congr (fun _ =>
    ⟨fun f => Finset.disjoint_left.mpr (fun {_} => f _),fun d _ h => Finset.disjoint_left.mp d h⟩)

theorem hits (m : Map C input data) (h : Query C data s) {v : V data} (val : Number C (fun x => (v x).val)) :
    Test C (fun x => NeighborProfiles.hits (data x).G (s x) (v x)) := by
  let n := m.number dim
  let r := Map.parent C (fun x => (data x).n)
  let u := fun z : Context.Index (fun x => (data x).n) => z.2
  let a := Number.index n.small
  exact existsIndex n ((h.mem r u a).and (DecompositionTape.edge (u := u) (v := fun z => v z.1) (m.comp r) a (val.lift _)))

theorem compatible (m : Map C input data) (h : Query C data s) (g : Query C data t) :
    Test C (fun x => NeighborProfiles.compatible (data x).G (s x) (t x)) := by
  let n := m.number dim
  let r := Map.parent C (fun x => (data x).n)
  let v := fun z : Context.Index (fun x => (data x).n) => z.2
  let a := Number.index n.small
  exact allIndex n (imp (h.mem r v a) (hits (m.comp r) (g.reindex r) (v := v) a).neg)

theorem same {u : Sets data} (m : Map C input data) (side : Query C data u) (h : Query C data s) (g : Query C data t) :
    Test C (fun x => NeighborProfiles.Same (data x).G (u x) (s x) (t x)) := by
  let n := m.number dim
  let r := Map.parent C (fun x => (data x).n)
  let v := fun z : Context.Index (fun x => (data x).n) => z.2
  let a := Number.index n.small
  exact allIndex n (imp (side.mem r v a).neg (iffTest (hits (m.comp r) (h.reindex r) (v := v) a)
    (hits (m.comp r) (g.reindex r) (v := v) a)))

end Query

theorem interval {p e : X → ℕ} (m : Map C input data) (beg : Number C p) (stop : Number C e) :
    Query C data (fun x => ground (data x).n (labels (data x)) (p x) (e x)) := by
  constructor; intro Y l D ψ r v val
  let len := (m.comp r).number branchLen
  let z := Number.index len.small
  let parent := Map.parent D (fun y => (labels (data (ψ y))).length)
  let tag := label ((m.comp r).comp parent) z
  let fields := (((r.number beg).lift _).le z).and ((z.lt ((r.number stop).lift _)).and (tag.eq ((val.lift _).add (Number.const _ 1))))
  apply (existsIndex len fields).congr
  intro y
  rw [mem_ground]; unfold inside
  exact exists_congr (fun j => and_congr_right fun _ => and_congr_right fun _ => by
    change (labels (data (ψ y))).getD j.val 0=_ ↔ _
    have eq := List.getD_eq_get (labels (data (ψ y))) 0 j
    exact ⟨fun h => eq.symm.trans h,fun h => eq.trans h⟩)

theorem digitNum {b a : X → ℕ} (base : Number C b) (val : Number C a) (i : ℕ) :
    Number C (fun x => digit (b x) (a x) i) := (val.div (pow base i)).mod base

theorem profile {a : X → ℕ} (m : Map C input data) (w k : ℕ) (code : Number C a) (c : Fin k) :
    Query C data (fun x => family (data x).n w k (a x) c) := by
  constructor; intro Y l D ψ r v val
  let b := ((m.comp r).number dim).add (Number.const D 1)
  let row := digitNum (pow b w) (r.number code) c.val
  apply (fixedExists (A := Fin w) _ (fun j => (digitNum b row j.val).eq (val.add (Number.const D 1)))).congr
  intro y; exact (mem_vertices (v y)).symm

end Lax528502Proofs.SetQueries
