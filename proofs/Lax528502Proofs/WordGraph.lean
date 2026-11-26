import Lax528502Proofs.RowEncoding
import Lax528502Proofs.DominationProfiles

set_option backward.isDefEq.respectTransparency false

namespace Lax528502Proofs.WordGraph

open Lax528502.ContractionInput WordPrograms WordEnumeration RowEncoding WordLogic NeighborProfiles ColorCodes
open scoped Classical

variable {X Y : Type} {src : X → Tape} {n : X → ℕ} {G : (x : X) → SimpleGraph (Fin (n x))}

structure Graph (src : X → Tape) (n : X → ℕ) (G : (x : X) → SimpleGraph (Fin (n x))) : Prop where
  vertices : Number src n
  matrix : Realizes src (fun x => Lax528502.ContractionInput.matrix (n x) (n x) (G x).Adj)

namespace Graph

theorem recode {t : Y → Tape} (g : Graph src n G) (φ : Y → X) (r : Realizes t (src ∘ φ)) :
    Graph t (n ∘ φ) (fun y => G (φ y)) :=
  ⟨g.vertices.recode φ r,r.comp (g.matrix.pull φ)⟩

theorem lift (g : Graph src n G) (v : X → ℕ) : Graph (indexed src v) (fun z => n z.1) (fun z => G z.1) :=
  g.recode Sigma.fst (prior v)

theorem edge (g : Graph src n G) (a b : Vertex n) (u : Scalar src (fun x => (a x).val)) (v : Scalar src (fun x => (b x).val)) :
    Predicate src (fun x => (G x).Adj (a x) (b x)) := by
  apply (read g.matrix (add (mul u g.vertices.scalar) v)).congr
  intro x; apply congrArg List.singleton
  exact MatrixRead.matrix_get (G x).Adj (a x) (b x)

theorem neighbor (g : Graph src n G) {S : Family n} (s : Mask src S) (v : Vertex n) (i : Scalar src (fun x => (v x).val)) :
    Predicate src (fun x => hits (G x) (S x) (v x)) := by
  let pass := g.lift n
  let u := fun z : Index n => z.2
  let f := member (WordEnumeration.lift n s) u (index n)
  let e := pass.edge u (fun z => v z.1) (index n) (WordEnumeration.lift n i)
  exact someIndex n _ g.vertices (WordLogic.and f e)

theorem noEdge (g : Graph src n G) {S T : Family n} (s : Mask src S) (t : Mask src T) :
    Predicate src (fun x => compatible (G x) (S x) (T x)) := by
  let pass := g.lift n
  let u := fun z : Index n => z.2
  let a := member (WordEnumeration.lift n s) u (index n)
  let b := pass.neighbor (WordEnumeration.lift n t) u (index n)
  apply propCongr (allIndex n (fun x v => ¬(v∈S x ∧ hits (G x) (T x) v)) g.vertices (WordLogic.neg (WordLogic.and a b)))
  intro x; simp [compatible]

theorem same (g : Graph src n G) {A S T : Family n} (side : Mask src A) (s : Mask src S) (t : Mask src T) :
    Predicate src (fun x => Same (G x) (A x) (S x) (T x)) := by
  let pass := g.lift n
  let u := fun z : Index n => z.2
  let a := member (WordEnumeration.lift n side) u (index n)
  let b := pass.neighbor (WordEnumeration.lift n s) u (index n)
  let c := pass.neighbor (WordEnumeration.lift n t) u (index n)
  apply propCongr (allIndex n (fun x v => v∈A x ∨ (hits (G x) (S x) v ↔ hits (G x) (T x) v))
    g.vertices (WordLogic.or a (iffTest b c)))
  intro x; apply forall_congr'; intro v; change _ ↔ v∉A x → _; tauto

end Graph

theorem fixedSome {F : Type} [Fintype F] (p : X → F → Prop) (h : ∀ a, Predicate src (fun x => p x a)) :
    Predicate src (fun x => ∃ a, p x a) := by
  classical
  have pick (xs : List F) : Predicate src (fun x => ∃ a∈xs, p x a) := by
    induction xs with
    | nil => exact (literal src 0).congr (fun _ => by simp [RuleMachine.truth])
    | cons a tail ih => exact propCongr (WordLogic.or (h a) ih) (fun x => by simp)
  exact propCongr (pick Finset.univ.toList) (fun _ => by simp)

theorem rem {a b : X → ℕ} (x : Scalar src a) (y : Scalar src b) : Scalar src (fun z => a z%b z) :=
  (sub x (mul (div x y) y)).congr (fun z => congrArg List.singleton (by
    change a z-a z/b z*b z=a z%b z
    have := Nat.mod_add_div (a z) (b z); rw [Nat.mul_comm] at this; omega))

theorem digitAt {b q : X → ℕ} (base : Number src b) (a : Scalar src q) (i : ℕ) :
    Scalar src (fun z => digit (b z) (q z) i) := rem (div a (base.pow i).scalar) base.scalar

theorem sparse (N : Number src n) (w k : ℕ) (i : Fin k) {q : X → ℕ} (code : Scalar src q) :
    Mask src (fun x => family (n x) w k (q x) i) := by
  let radix := N.add (Number.const src 1)
  let chunk := digitAt (radix.pow w) code i.val
  apply form N
  let target := add (index (src := src) n) (literal _ 1)
  apply propCongr (fixedSome (fun (t : Index n) (j : Fin w) =>
    digit (n t.1+1) (digit ((n t.1+1)^w) (q t.1) i.val) j.val=t.2.val+1)
    (fun j => WordLogic.eq (WordEnumeration.lift n (digitAt radix chunk j.val)) target))
  exact fun z => (mem_vertices z.2).symm

end Lax528502Proofs.WordGraph
