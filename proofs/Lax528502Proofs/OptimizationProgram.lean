import Lax528502Proofs.OptimizationStack

set_option backward.isDefEq.respectTransparency false

namespace Lax528502Proofs.OptimizationProgram

open Lax528502.MimWidth Lax528502.GraphProblems Lax183560.BranchDecompositions
open Lax759944.BinaryWordEncoding CountingOutput BudgetIteration WordPrograms WordEnumeration
open RowEncoding OptimizationTables OptimizationStack Representatives

variable {X : Type} {src : X → Tape} {w : ℕ} {I : X → Instance w}
variable (E : Evaluator src I) (host : (x : X) → List (Option (Fin (I x).n)))
variable (word : Realizes src (fun x => (host x).map number))

include E word in
theorem evaluate : Realizes src (fun x => stack (I x) ((host x).foldr push [])) := by
  let n (x : X) := (host x).length
  let st (x : X) (j : ℕ) := ((host x).drop (n x-j)).foldr push []
  let stage (x : X) (j : ℕ) := pack (src x) (stack (I x) (st x j))
  let inp (z : Index n) := z.2.val::stage z.1 z.2.val
  have N : Number src n := by simpa only [List.length_map,n] using Number.length word
  let data : Realizes inp (fun z => stage z.1 z.2.val) := WordPrograms.drop (identity inp) (literal inp 1)
  let raw : Realizes inp (fun z => src z.1) := first data
  let vals : Realizes inp (fun z => stack (I z.1) (st z.1 z.2.val)) := rest data
  let pos (z : Index n) : Fin (n z.1) := ⟨n z.1-(z.2.val+1),by have := z.2.isLt; omega⟩
  let sym (z : Index n) := (host z.1).get (pos z)
  let j : Scalar inp (fun z => z.2.val) := head (identity inp)
  let idx := sub (raw.comp (N.scalar.pull Sigma.fst)) (add j (literal inp 1))
  let read := raw.comp (word.pull Sigma.fst)
  have tag : Scalar inp (fun z => number (sym z)) := by
    apply (WordPrograms.read read idx).congr
    intro z
    have lt : (pos z).val<((host z.1).map number).length := by rw [List.length_map]; exact (pos z).isLt
    change [((host z.1).map number).getD (pos z).val 0]=_
    rw [List.getD_eq_getElem _ _ lt,List.getElem_map]; rfl
  have step : Realizes inp (fun z => stage z.1 (z.2.val+1)) := by
    apply (packed raw (readToken E Sigma.fst raw sym tag (fun z => st z.1 z.2.val) vals)).congr
    intro z
    have eq : (pos z).val+1=n z.1-z.2.val := by dsimp [pos]; have := z.2.isLt; omega
    change pack (src z.1) (stack _ (push (sym z) (st z.1 z.2.val)))=pack _ (stack _ ((List.drop (pos z).val (host z.1)).foldr push []))
    rw [List.drop_eq_getElem_cons (pos z).isLt,eq]; rfl
  have init : Realizes src (fun x => stage x 0) :=
    (packed (identity src) (BudgetIteration.empty src)).congr (fun x => by simp [stage,st,n])
  let C : Number src (fun x => capacity (I x)) :=
    (((Number.const src 4).mul (E.vertices.add (Number.const src 1))).mul
      (E.profiles.add (Number.const src 1))).add (Number.const src 4)
  obtain ⟨p,hp⟩ := N.small
  obtain ⟨q,hq⟩ := C.small
  have fits (x : X) (j : ℕ) (_ : j≤n x) :
      bitSize (stage x j)≤(2*Polynomial.X+p*q+2).eval (bitSize (src x)) := by
    have sl : (st x j).length≤n x := (short _).trans (by simp [n])
    have lim := (fitsStack (I x) (st x j)).trans (Nat.mul_le_mul (sl.trans (hp x)) (hq x))
    have b := length_le_bits (src x)
    have c := Nat.size_le.mpr (Nat.lt_two_pow_self (n := (src x).length))
    simp only [stage,pack,bit_cons,bit_append,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat]
    omega
  have all := BudgetIteration.fold n stage N.scalar init step p _ hp fits
  apply (rest all).congr
  intro x; simp [st,n]

variable (tree : (x : X) → Option (Tree (I x).n))

def stream {n : ℕ} (t : Option (Tree n)) := t.elim [] tokens

theorem labelEq {n : ℕ} (t : Option (Tree n)) :
    (stream t).map number=Lax528502.MimWidth.encode (Equiv.refl _) t := by
  cases t with | none => rfl | some t => exact tokenWords t

theorem hasToken {n : ℕ} (t : Tree n) : 0<(tokens t).length := by cases t <;> simp [tokens]

noncomputable def rootRows (i : Instance w) (t : Option (Tree i.n)) :
    List (Finset (Fin i.n)) := t.elim [∅] (fun a => i.problem.rows a)

noncomputable def solution (i : Instance w) (t : Option (Tree i.n)) :=
  (i.problem.best i.problem.feasible (rootRows i t)).elim [0] mark

include E in
theorem program (labels : Realizes src (fun x => Lax528502.MimWidth.encode (Equiv.refl _) (tree x))) :
    Realizes src (fun x => solution (I x) (tree x)) := by
  have word := labels.congr (fun x => (labelEq (tree x)).symm)
  have run := evaluate E (fun x => stream (tree x)) word
  apply OptimizationTables.optimum E id (identity src)
  have existsTree : Predicate src (fun x => (tree x).isSome) := by
    apply WordLogic.propCongr (WordPrograms.compare (literal src 0) (WordPrograms.length word))
    intro x; cases tree x with
    | none => simp [stream]
    | some t => simp [stream,hasToken t]
  apply WordLogic.casesOn existsTree
  · let Y := {x : X // (tree x).isSome}
    let T (z : Y) := (tree z.val).get z.property
    have e (z : Y) : tree z.val=some (T z) := (Option.some_get z.property).symm
    have parsed := (run.pull (Subtype.val : Y → X)).congr (zs := fun z => pack (trail (I z.val) (T z)) [])
      (fun z => by simp [Function.comp_apply,e,stream,parse])
    apply (rest (first parsed)).congr
    intro z; simp [rootRows,e]
  · let Y := {x : X // ¬(tree x).isSome}
    let N := E.vertices.recode (Subtype.val : Y → X) (identity (src ∘ Subtype.val))
    apply (marked (RowEncoding.empty N)).congr
    intro z
    have e := Option.not_isSome_iff_eq_none.mp z.property
    simp [e,rootRows,table]

theorem full (i : Instance w) (t : Option (Tree i.n)) (valid : Decomposes i.graph w t) :
    i.problem.covers Finset.univ (rootRows i t) := by
  cases t with
  | none =>
    letI : IsEmpty (Fin i.n) := valid
    intro S _ T _ can
    have h : S=∅ := Finset.eq_empty_of_forall_notMem (fun v => isEmptyElim v)
    exact ⟨S,by simp [rootRows,h],can,le_rfl⟩
  | some t =>
    obtain ⟨⟨nd,h⟩,width⟩ := valid
    simpa only [rootRows,Option.elim_some,h] using (i.problem.correct t nd width).2

theorem answer (i : Instance w) (t : Option (Tree i.n)) (valid : Decomposes i.graph w t) :
    (solution i t=[0] ∧ ¬∃ S, i.problem.feasible S) ∨
      ∃ S, solution i t=mark S ∧ i.problem.feasible S ∧ ∀ T, i.problem.feasible T → i.problem.score T ≤ i.problem.score S := by
  have rows (S) (h : i.problem.feasible S) :
      ∃ R∈rootRows i t, i.problem.feasible R ∧ i.problem.score S ≤ i.problem.score R := by
    simpa using full i t valid S (Finset.subset_univ _) ∅ (Finset.empty_subset _) (by simpa using h)
  cases eq : i.problem.best i.problem.feasible (rootRows i t) with
  | none =>
    refine Or.inl ⟨by simp [solution,eq],?_⟩
    rintro ⟨S,feas⟩
    obtain ⟨R,hr,fR,_⟩ := rows S feas
    obtain ⟨W,hW,_⟩ := i.problem.best_ge hr fR
    simpa [eq] using hW
  | some S =>
    refine Or.inr ⟨S,by simp [solution,eq],(i.problem.best_mem eq).2,?_⟩
    intro T h
    obtain ⟨R,mem,can,le⟩ := rows T h
    exact le.trans (List.le_of_mem_argmax (List.mem_filter.mpr ⟨mem,by simpa using can⟩) eq)

end Lax528502Proofs.OptimizationProgram
