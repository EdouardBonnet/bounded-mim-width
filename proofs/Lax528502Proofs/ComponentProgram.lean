import Lax528502Proofs.ComponentRows

set_option backward.isDefEq.respectTransparency false

namespace Lax528502Proofs.ComponentProgram

open Lax528502.ContractionInput Lax271696.ConnectedComponents
open WordPrograms WordEnumeration WordGraph RowEncoding ComponentRows ArchiveComponents

variable {X Y : Type} {src : X → Tape} {n : X → ℕ} {G : (x : X) → SimpleGraph (Fin (n x))}

theorem flatFin (N : Number src n) (row : (x : X) → Fin (n x) → Tape)
    (each : Realizes (indexed src n) (fun z => row z.1 z.2)) :
    Realizes src (fun x => (List.ofFn (row x)).flatten) := by
  let item (x : X) (i : ℕ) := if h : i<n x then row x ⟨i,h⟩ else []
  apply (flatMap n item N (each.congr (fun z => by simp [item,z.2.isLt]))).congr
  intro x; rw [List.flatMap_def]; apply congrArg List.flatten
  apply List.ext_getElem (by simp)
  intro i hi hj; have h : i<n x := by simpa using hj
  simp [item,h]

theorem matrixProgram (N : Number src n) (r : (x : X) → Fin (n x) → Fin (n x) → Prop)
    (cell : Predicate (indexed (indexed src n) (fun z => n z.1)) (fun z => r z.1.1 z.1.2 z.2)) :
    Realizes src (fun x => matrix (n x) (n x) (r x)) := by
  let row := WordLogic.arrayFin _ (fun (z : Index n) v => RuleMachine.truth (r z.1 z.2 v)) (liftNumber n N) cell
  exact (flatFin N (fun x u => List.ofFn fun v => RuleMachine.truth (r x u v)) row).congr (fun _ => rfl)

private theorem neighborList (g : Graph src n G) (u : Vertex n) (idx : Scalar src (fun x => (u x).val)) :
    Realizes src (fun x => neighbors (G x) (u x)) := by
  let adj := (g.lift n).edge (fun t => u t.1) (fun t => t.2) (lift n idx) (index n)
  classical
  let item (x : X) (v : Fin (n x)) := if (G x).Adj (u x) v then [v.val] else []
  apply (flatFin g.vertices item (branch adj (index n) (BudgetIteration.empty _))).congr
  intro x
  have as (a : List (Fin (n x))) : (a.map (item x)).flatten =
      (a.filter fun v => decide ((G x).Adj (u x) v)).map Fin.val := by
    induction a with
    | nil => simp
    | cons z zs ih => by_cases h : (G x).Adj (u x) z <;> simp [h,item,ih]
  unfold neighbors
  rw [← as (List.finRange (n x))]
  apply congrArg List.flatten
  apply List.ext_getElem (by simp); intro i hi hj; simp

theorem present (g : Graph src n G) : Realizes src (fun x => (ofGraph (G x)).words) := by
  let N := g.vertices
  let lists := neighborList (g.lift n) (fun z => z.2) (index n)
  let blocks := lists.append lists
  let targets := flatFin N (fun x => block (neighbors (G x))) blocks
  let sizes := WordLogic.arrayFin n (fun x u => (block (neighbors (G x)) u).length) N (WordPrograms.length blocks)
  let k := fun x => n x+1
  let K := N.add (Number.const src 1)
  let offset := WordLogic.sumWords (sliced (lift k sizes) (literal _ 0) (index k))
  have vals : Realizes src (fun x => offsets (neighbors (G x))) := by
    apply WordLogic.arrayFin k (fun x i => start (neighbors (G x)) i.val) K
    apply offset.congr
    intro z
    have eq (r : Fin (n z.1) → Tape) : (rows r).map List.length=List.ofFn fun u => (block r u).length := by
      apply List.ext_getElem (by simp); intro i h k; simp [rows]
    simp only [start,List.length_flatten,List.map_take,List.drop_zero,eq]
  let total := WordPrograms.div (WordPrograms.length targets) (literal src 2)
  have m : Scalar src (fun x => count (neighbors (G x))) := total.congr (fun x => by
    change [((rows (neighbors (G x))).flatten.length)/2]=_; rw [spans,Nat.mul_div_cancel_left _ (by decide : 0<2)])
  exact N.scalar.append (m.append (vals.append targets))

private def dimension (xs : Tape) := min (xs.getD 0 0) xs.length
private def half (n : ℕ) (xs : Tape) (u v : Fin n) := 0<xs.getD (1+(u.val*n+v.val)) 0

private def fromMatrix (n : ℕ) (xs : Tape) : SimpleGraph (Fin n) where
  Adj u v := u≠v ∧ (half n xs u v ∨ half n xs v u)
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private abbrev normalized (xs : Tape) := fromMatrix (dimension xs) xs

private theorem fromInput : Graph id dimension normalized := by
  let S : Tape → Tape := id
  let N := (Number.length (identity S)).bound (WordPrograms.min (head (identity S)) (rawLength S))
    (fun _ => Nat.min_le_right ..)
  refine ⟨N, matrixProgram N (fun x => (normalized x).Adj) ?_⟩
  let k := fun z : Index dimension => dimension z.1
  let X := indexed (indexed S dimension) k
  let a := lift k (index (src := S) dimension)
  let b := index (src := indexed S dimension) k
  let size := lift k (lift dimension N.scalar)
  let raw := lift k (prior (src := S) dimension)
  let access {i j : Index k → ℕ} (u : Scalar X i) (v : Scalar X j) :=
    WordPrograms.compare (literal X 0) (read raw (add (literal X 1) (add (mul u size) v)))
  apply WordLogic.propCongr (WordLogic.and (WordLogic.neg (WordLogic.eq a b)) (WordLogic.or (access a b) (access b a)))
  intro z; exact and_congr (not_congr Fin.ext_iff.symm) Iff.rfl

private theorem recover {k : ℕ} (H : SimpleGraph (Fin k)) :
    ccLabels (normalized (k::matrix k k H.Adj))=ccLabels H := by
  have dim : dimension (k::matrix k k H.Adj)=k := by
    unfold dimension; simp only [List.getD_cons_zero,List.length_cons,MatrixRead.matrix_length]
    exact Nat.min_eq_left ((Nat.le_mul_self _).trans (Nat.le_succ _))
  change ccLabels (fromMatrix (dimension _) _)=_; rw [dim]
  apply congrArg ccLabels
  ext u v
  have data (u v : Fin k) : half k (k::matrix k k H.Adj) u v ↔ H.Adj u v := by
    classical
    unfold half; rw [Nat.add_comm 1,List.getD_cons_succ,MatrixRead.matrix_get]
    by_cases h : H.Adj u v <;> simp [h]
  change (u≠v ∧ (_ ∨ _)) ↔ _
  rw [data,data,H.adj_comm v u]
  exact ⟨fun h => h.2.elim id id,fun h => ⟨H.ne_of_adj h,Or.inl h⟩⟩

/-- Compute the least-vertex labels by calling the archive's verified
component search on a valid sparse row representation of every input. -/
theorem components (g : Graph src n G) : Realizes src (fun x => ccLabels (G x)) := by
  let out (xs : Tape) := ccLabels (normalized xs)
  obtain ⟨f,hf,eq⟩ := present fromInput
  have cert : Lax218471.PolynomialTime.Polytime Lax759944.BinaryWordEncoding.encode
      (fun v : CSR => Lax759944.BinaryWordEncoding.encode v.words) (fun xs => ofGraph (normalized xs)) := by
    apply BinaryBridge.changeIO ((Lax759944.TuringRamPolytimeEquivalence.ramPolytime_iff_turingPolytime _).mp hf)
      id (fun _ => rfl)
    intro x; exact congrArg Lax759944.BinaryWordEncoding.encode (eq x)
  have program := (Lax759944.TuringRamPolytimeEquivalence.ramPolytime_iff_turingPolytime out).mpr
    (Lax218471.Combinators.comp cert ArchiveComponents.polytime)
  apply (g.vertices.scalar.append g.matrix).comp
  exact ⟨out,program,fun x => recover (G x)⟩

theorem reachable (g : Graph src n G) (a b : Vertex n)
    (i : Scalar src (fun x => (a x).val)) (j : Scalar src (fun x => (b x).val)) :
    Predicate src (fun x => (G x).Reachable (a x) (b x)) := by
  let ls := components g
  apply WordLogic.propCongr (WordLogic.eq (read ls i) (read ls j))
  intro x
  have get (v : Fin (n x)) : (ccLabels (G x)).getD v.val 0=label (G x) v := by
    rw [List.getD_eq_getElem _ _ (by simp [ccLabels])]; simp [ccLabels]
  exact (get (a x)) ▸ (get (b x)) ▸ (ArchiveComponents.label_eq (G x) (a x) (b x))

end Lax528502Proofs.ComponentProgram
