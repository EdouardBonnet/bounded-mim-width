import Lax528502Proofs.SetQueries

set_option backward.isDefEq.respectTransparency false

namespace Lax528502Proofs.ColorRules

open ContextNumbers ContextMaps ContextSums TestBuilders DecompositionTape IntervalColors SetQueries ColorCodes ColorProfiles

variable {X : Type} {l : ℕ} {C : Context X l} {data : X → Sample} (m : Map C input data) (w k : ℕ)
include m

theorem profiles : Number C (fun x => (layout w k (data x)).profiles) :=
  pow (pow ((m.number dim).add (Number.const _ 1)) w) k
theorem side : Number C (fun x => (layout w k (data x)).side) := (m.number branchLen).add (Number.const _ 1)
theorem facts : Number C (fun x => (layout w k (data x)).size) :=
  (((side m w k).mul (side m w k)).mul (profiles m w k))
theorem goal : Number C (fun x => ColorDerivations.goal (layout w k (data x))) :=
  ((((Number.const _ 0).mul (side m w k)).add (m.number branchLen)).mul (profiles m w k)).add (Number.const _ 0)

variable {a b c : X → ℕ}

theorem group (key : Number C a) : Query C data (fun x => (layout w k (data x)).group (a x)) := by
  let block := key.div (profiles m w k)
  exact interval m (block.div (side m w k)) (block.mod (side m w k))

theorem colors (key : Number C a) (c : Fin k) : Query C data (fun x => (layout w k (data x)).profile (a x) c) :=
  profile m w k (key.mod (profiles m w k)) c

theorem fit (key : Number C a) : Test C (fun x => Fits w ((layout w k (data x)).group (a x)) ((layout w k (data x)).profile (a x))) := by
  apply (fixedAll _ (fun c => Query.subset m (colors m w k key c) (group m w k key))).congr
  intro x
  exact ⟨fun h c => ⟨h c,atMost ..⟩,fun h c => (h c).1⟩

theorem single {v : V data} (key : Number C a) (idx : Number C (fun x => (v x).val)) :
    Test C (fun x => SingletonState (data x).G (v x) ((layout w k (data x)).profile (a x))) := by
  let s := Query.single idx
  apply fixedExists (A := Finset (Fin k))
  intro mask
  apply (constant C mask.Nonempty).and
  apply fixedAll (A := Fin k) (fun x c => NeighborProfiles.Same (data x).G {v x}
    ((layout w k (data x)).profile (a x) c) (if c∈mask then {v x} else ∅))
  intro color
  by_cases present : color∈mask
  · simpa only [if_pos present] using Query.same m s (colors m w k key color) s
  · simpa only [if_neg present] using Query.same m s (colors m w k key color) (Query.empty C data)

theorem base (key : Number C a) : Test C (fun x => (layout w k (data x)).base (data x).G (a x)) := by
  let n := m.number dim
  let r := Map.parent C (fun x => (data x).n)
  let next := m.comp r
  let v := fun z : Context.Index (fun x => (data x).n) => z.2
  let val := Number.index n.small
  let u := group m w k key
  let idx := key.lift (fun x => (data x).n)
  let one := Query.equal next (u.reindex r) (Query.single (u := v) val)
  exact (fit m w k key).and ((Query.equal m u (Query.empty C data)).or (existsIndex n (one.and (single next w k (v := v) idx val))))

theorem clause (head : Number C a) (left : Number C b) (right : Number C c) :
    Test C (fun x => (layout w k (data x)).clause (data x).G (a x) (b x) (c x)) := by
  let p := group m w k head
  let q := group m w k left
  let s := group m w k right
  let joins := fixedAll _ (fun col => (Query.compatible m (colors m w k left col) (colors m w k right col)).and
    (Query.same m p (colors m w k head col) ((colors m w k left col).union (colors m w k right col))))
  exact (fit m w k head).and ((Query.apart m q s).and ((Query.equal m p (q.union s)).and joins))

end Lax528502Proofs.ColorRules
