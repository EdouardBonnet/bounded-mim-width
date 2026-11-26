import Lax528502Proofs.RowEncoding

set_option backward.isDefEq.respectTransparency false

namespace Lax528502Proofs.OptimizationTables

open Lax528502.GraphProblems Lax528502.MimWidth WordPrograms WordEnumeration RowEncoding Representatives

variable {X : Type} {w : ℕ}

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- The graph and objective attached to a single input. Programs for
testing a cut profile see the original instance, the cut, and the candidate. -/
structure Instance (w : ℕ) where
  n : ℕ
  graph : SimpleGraph (Fin n)
  problem : System graph w

abbrev dim (I : X → Instance w) (x : X) := (I x).n
abbrev labels (I : X → Instance w) (x : X) := (I x).problem.labels

structure Evaluator (src : X → Tape) (I : X → Instance w) : Prop where
  vertices : Number src (dim I)
  profiles : Number src (labels I)
  quality : ∀ {Y : Type} {t : Y → Tape} (φ : Y → X), Realizes t (src ∘ φ) →
    ∀ (S : Family (dim I ∘ φ)), Mask t S → Scalar t (fun y => (I (φ y)).problem.score (S y))
  eligible : ∀ {Y : Type} {t : Y → Tape} (φ : Y → X), Realizes t (src ∘ φ) →
    ∀ (A : Family (dim I ∘ φ)), Mask t A → ∀ (q : Y → ℕ), Scalar t q →
      ∀ (S : Family (dim I ∘ φ)), Mask t S → Predicate t (fun y => (I (φ y)).problem.eligible (A y) (q y) (S y))
  feasible : ∀ {Y : Type} {t : Y → Tape} (φ : Y → X), Realizes t (src ∘ φ) →
    ∀ (S : Family (dim I ∘ φ)), Mask t S → Predicate t (fun y => (I (φ y)).problem.feasible (S y))

variable {src : X → Tape} {I : X → Instance w}

private theorem winners {α β : Type} (f : ℕ → Option α) (g : α → List β) (xs : List ℕ) :
    xs.flatMap (fun i => (f i).elim [] g)=(xs.filterMap f).flatMap g := by
  induction xs with
  | nil => rfl
  | cons i xs ih => cases eq : f i <;> simp [eq,ih]

/-- One witness per cut profile, including its complete incidence vector. -/
theorem compress (E : Evaluator src I) {Y : Type} {t : Y → Tape} (φ : Y → X)
    (input : Realizes t (src ∘ φ)) {A : Family (dim I ∘ φ)} (cut : Mask t A)
    {pool : (y : Y) → List (Finset (Fin (dim I (φ y))))} (data : Table t pool) :
    Table t (fun y => (I (φ y)).problem.thin (A y) (pool y)) := by
  let q := labels I ∘ φ
  let cnt := E.profiles.recode φ input
  let N := E.vertices.recode φ input
  let target (y : Y) (i : ℕ) := (I (φ y)).problem.best ((I (φ y)).problem.eligible (A y) i) (pool y)
  let ls (z : Index q) := pool z.1
  let m (z : Index q) := (ls z).length
  let n := liftNumber q N
  let rows := lift q data
  let M := RowEncoding.count n rows
  let select (z : Index m) := (ls z.1).get z.2
  let row : Mask (indexed (indexed t q) m) select :=
    RowEncoding.atIndex (liftNumber m n) (lift m rows) (fun z => z.2) (index m)
  let project (z : Index m) := φ z.1.1
  let original := lift m (lift q input)
  let valid := E.eligible project original _ (lift m (lift q cut)) _ (lift m (index (src := t) q)) select row
  let cost := E.quality project original select row
  have chosen := WordChoice.choose ls (fun z S => (I (φ z.1)).problem.eligible (A z.1) z.2.val S)
    (fun z S => (I (φ z.1)).problem.score S) (fun _ => mark) M valid cost (marked row)
  apply (flatMap q (fun y i => (target y i).elim [] mark) cnt chosen).congr
  intro y; exact winners (target y) mark (List.range (q y))

theorem pairs {n : X → ℕ} (N : Number src n)
    {xs ys : (x : X) → List (Finset (Fin (n x)))} (left : Table src xs) (right : Table src ys) :
    Table src (fun x => System.pairs (xs x) (ys x)) := by
  let m (x : X) := (xs x).length
  let indexL := RowEncoding.atIndex (liftNumber m N) (lift m left) (fun z : Index m => z.2) (index m)
  let rightRows := lift m right
  let k (z : Index m) := (ys z.1).length
  let n' := liftNumber k (liftNumber m N)
  let indexR := RowEncoding.atIndex n' (lift k rightRows) (fun z : Index k => z.2) (index k)
  let merged := marked (RowEncoding.union n' (lift k indexL) indexR)
  let row := tabulate (fun z : Index m => ys z.1) (fun z T => mark ((xs z.1).get z.2∪T))
    (RowEncoding.count (liftNumber m N) rightRows) merged
  have all := tabulate xs (fun x S => (ys x).flatMap fun T => mark (S∪T)) (RowEncoding.count N left) row
  apply all.congr
  intro x
  simp [table,System.pairs,List.flatMap_assoc,List.flatMap_map]

/-- A node message begins with the incidence vector of its whole side,
followed by its explicit list of retained witnesses. -/
def message {n : ℕ} (A : Finset (Fin n)) (xs : List (Finset (Fin n))) := pack (incidence A) (table xs)

variable {Y : Type} {t : Y → Tape} (E : Evaluator src I) (φ : Y → X) (input : Realizes t (src ∘ φ))

include E input

theorem leaf (v : Vertex (dim I ∘ φ)) (index : Scalar t (fun y => (v y).val)) :
    Realizes t (fun y => message {v y} ((I (φ y)).problem.thin {v y} [∅,{v y}])) := by
  let N := E.vertices.recode φ input
  let single := singleton N v index
  let pool : Table t (fun y => [∅,{v y}]) := ((marked (RowEncoding.empty N)).append (marked single)).congr (fun _ => by simp [table])
  exact packed single (compress E φ input single pool)

theorem join {A B : Family (dim I ∘ φ)} {xs ys : (y : Y) → List (Finset (Fin (dim I (φ y))))}
    (l : Realizes t (fun y => message (A y) (xs y))) (r : Realizes t (fun y => message (B y) (ys y))) :
    Realizes t (fun y => message (A y∪B y) ((I (φ y)).problem.thin (A y∪B y) (System.pairs (xs y) (ys y)))) := by
  let N := E.vertices.recode φ input
  let cut := RowEncoding.union N (first l) (first r)
  exact packed cut (compress E φ input cut (pairs N (rest l) (rest r)))

theorem optimum {rows : (y : Y) → List (Finset (Fin (dim I (φ y))))} (r : Table t rows) :
    Realizes t (fun y => ((I (φ y)).problem.best (I (φ y)).problem.feasible (rows y)).elim [0] mark) := by
  let m (y : Y) := (rows y).length
  let N := E.vertices.recode φ input
  let row := RowEncoding.atIndex (liftNumber m N) (lift m r) (fun z : Index m => z.2) (index m)
  let read := lift m input
  have chosen := WordChoice.choose rows (fun y => (I (φ y)).problem.feasible) (fun y => (I (φ y)).problem.score)
    (fun _ => mark) (RowEncoding.count N r) (E.feasible _ read _ row) (E.quality _ read _ row) (marked row)
  let isSome := WordPrograms.compare (literal t 0) (WordPrograms.length chosen)
  apply (branch isSome chosen (literal t 0)).congr
  intro y
  let b := (I (φ y)).problem.best (I (φ y)).problem.feasible (rows y)
  change (@ite Tape (0<(b.elim [] mark).length) (Classical.propDecidable _) (b.elim [] mark) [0])=b.elim [0] mark
  cases b <;> simp [mark]

end Lax528502Proofs.OptimizationTables
