import Lax528502Proofs.WordChoice
import Lax528502.GraphProblems
import Lax528502Proofs.MatrixRead

set_option backward.isDefEq.respectTransparency false

namespace Lax528502Proofs.RowEncoding

open Lax528502.GraphProblems WordPrograms WordEnumeration
open scoped Classical

variable {X : Type} {src : X → Tape} {n : X → ℕ}
abbrev Vertex (n : X → ℕ) := (x : X) → Fin (n x)
abbrev Family (n : X → ℕ) := (x : X) → Finset (Fin (n x))
abbrev Mask (src : X → Tape) {n : X → ℕ} (S : Family n) := Realizes src (fun x => incidence (S x))

theorem member {S : Family n} (m : Mask src S) (v : Vertex n) (i : Scalar src (fun x => (v x).val)) :
    Predicate src (fun x => v x∈S x) := by
  apply (read m i).congr; intro x
  have h : (v x).val<(incidence (S x)).length := by simp [incidence]
  apply congrArg List.singleton
  change (incidence (S x)).getD (v x).val 0=RuleMachine.truth (v x∈S x)
  rw [List.getD_eq_getElem _ _ h]; by_cases mem : v x∈S x <;> simp [incidence,RuleMachine.truth,mem]

theorem form (N : Number src n) (S : Family n) (m : Predicate (indexed src n) (fun t => t.2∈S t.1)) :
    Mask src S := by
  apply (WordLogic.arrayFin _ (fun x (i : Fin (n x)) => RuleMachine.truth (i∈S x)) N m).congr
  intro x; apply congrArg List.ofFn; funext i; by_cases mem : i∈S x <;> simp [RuleMachine.truth,mem]

theorem empty (N : Number src n) : Mask src (fun x => (∅ : Finset (Fin (n x)))) := by
  apply form N
  exact (literal _ 0).congr (fun _ => by simp [RuleMachine.truth])

theorem singleton (N : Number src n) (v : Vertex n) (i : Scalar src (fun x => (v x).val)) :
    Mask src (fun x => {v x}) := by
  apply form N
  apply WordLogic.propCongr (WordLogic.eq (index _) (lift _ i))
  intro t; simp [Fin.ext_iff]

theorem union (N : Number src n) {S T : Family n} (s : Mask src S) (t : Mask src T) :
    Mask src (fun x => S x∪T x) := by
  apply form N
  let a := member (lift n s) (n := fun z : Index n => n z.1) (fun z => z.2) (index _)
  let b := member (lift n t) (n := fun z : Index n => n z.1) (fun z => z.2) (index _)
  exact WordLogic.propCongr (WordLogic.or a b) (fun _ => Finset.mem_union.symm)

theorem compl (N : Number src n) {S : Family n} (s : Mask src S) : Mask src (fun x => (S x)ᶜ) := by
  apply form N
  let a := member (lift n s) (n := fun z : Index n => n z.1) (fun z => z.2) (index _)
  exact WordLogic.propCongr (WordLogic.neg a) (fun _ => Finset.mem_compl.symm)

theorem card {S : Family n} (s : Mask src S) : Scalar src (fun x => (S x).card) := by
  apply (WordLogic.sumWords s).congr
  intro x; simp [incidence,List.sum_ofFn]

def mark {k : ℕ} (S : Finset (Fin k)) := 1::incidence S

def table {k : ℕ} (sets : List (Finset (Fin k))) := sets.flatMap mark

@[simp] theorem mark_length {k : ℕ} (S : Finset (Fin k)) : (mark S).length=k+1 := by simp [mark,incidence]

@[simp] theorem table_length {k : ℕ} (s : List (Finset (Fin k))) : (table s).length=s.length*(k+1) :=
  MatrixRead.flat_length _ _ _ (fun _ _ => mark_length _)

theorem marked {S : Family n} (s : Mask src S) : Realizes src (fun x => mark (S x)) :=
  (literal src 1).append s

variable {sets : (x : X) → List (Finset (Fin (n x)))}
abbrev Table (src : X → Tape) {n : X → ℕ} (sets : (x : X) → List (Finset (Fin (n x)))) :=
  Realizes src (fun x => table (sets x))

theorem count (N : Number src n) (t : Table src sets) : Number src (fun x => (sets x).length) := by
  let ln := Number.length t
  let width := N.add (Number.const src 1)
  apply ln.bound
  · exact (WordPrograms.div ln.scalar width.scalar).congr (fun x => by simp)
  · intro x; simp only [table_length]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem atIndex (N : Number src n) (t : Table src sets) (v : (x : X) → Fin (sets x).length)
    (h : Scalar src (fun x => (v x).val)) : Mask src (fun x => (sets x).get (v x)) := by
  apply (sliced t (add (mul h (add N.scalar (literal src 1))) (literal src 1)) N.scalar).congr
  intro x
  let k := n x
  let rows := sets x
  let j := (v x).val
  have hi : j<rows.length := (v x).isLt
  have len : j*(k+1)+(k+1)≤(table rows).length := by
    rw [table_length,← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
  apply List.ext_getElem (by change ((List.drop (j*(k+1)+1) (table rows)).take k).length=_
                             simp only [List.length_take,List.length_drop,incidence,List.length_ofFn]
                             change min k (_-_) = k; omega)
  intro z hz hr
  have hk : z<k := by simpa [incidence,k] using hr
  let y := j*(k+1)+(z+1)
  have hy : y<(table rows).length := by dsimp [y]; omega
  have get := MatrixRead.flat_get mark rows (k+1) (fun _ _ => mark_length _) j (z+1) hi (by omega) 0
  change (table rows).getD y 0=(incidence rows[j]).getD z 0 at get
  rw [List.getD_eq_getElem _ _ hy,List.getD_eq_getElem _ _ (by simp [incidence]; exact hk)] at get
  simp only [List.getElem_take,List.getElem_drop]
  convert get using 2 <;> dsimp [y,j,k,rows] <;> omega

theorem tabulate {A : X → Type} (xs : (x : X) → List (A x)) (f : (x : X) → A x → Tape)
    (N : Number src (fun x => (xs x).length))
    (code : Realizes (indexed src (fun x => (xs x).length)) (fun t => f t.1 ((xs t.1).get t.2))) :
    Realizes src (fun x => (xs x).flatMap (f x)) := by
  let item (x : X) (j : ℕ) := if h : j<(xs x).length then f x (xs x)[j] else []
  have body := code.congr (zs := fun t => item t.1 t.2.val) (fun t => by simp [item,t.2.isLt])
  apply (flatMap _ item N body).congr; intro x
  simp only [List.flatMap_def]
  apply congrArg List.flatten; apply List.ext_getElem (by simp)
  intro i hi hj; have h : i<(xs x).length := by simpa using hj
  simp [item,h]

end Lax528502Proofs.RowEncoding
