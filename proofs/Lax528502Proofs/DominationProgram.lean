import Lax528502Proofs.OptimizationProgram
import Lax528502Proofs.WordGraph
import Lax528502Proofs.DecompositionTape
import Lax528502Proofs.ForkProgram

set_option backward.isDefEq.respectTransparency false

namespace Lax528502Proofs.DominationProgram

open Lax528502 Lax528502.GraphProblems Lax528502.MimWidth Lax759944.RamPolytime
open WordPrograms WordEnumeration RowEncoding WordGraph DominationProfiles OptimizationTables OptimizationProgram
open scoped Classical

variable {X : Type} {src : X → Tape} {n : X → ℕ} {G : (x : X) → SimpleGraph (Fin (n x))}

theorem bit (src : X → Tape) (flag : Bool) : Predicate src (fun _ => flag=true) := by
  exact (literal src flag.toNat).congr (fun _ => by cases flag <;> simp [RuleMachine.truth])

theorem guard {p : X → Prop} (flag : Bool) (h : Predicate src p) : Predicate src (fun x => flag=true → p x) :=
  WordLogic.propCongr (WordLogic.or (WordLogic.neg (bit src flag)) h) (fun _ => by tauto)

theorem localTest (g : Graph src n G) (self : Bool) {S : Family n} (s : Mask src S)
    (v : Vertex n) (i : Scalar src (fun x => (v x).val)) : Predicate src (fun x => locally (G x) self (S x) (v x)) :=
  WordLogic.or (WordLogic.and (bit src self) (member s v i)) (g.neighbor s v i)

theorem feasible (g : Graph src n G) (self ind : Bool) {S : Family n} (s : Mask src S) :
    Predicate src (fun x => good (G x) self ind (S x)) :=
  WordLogic.and (WordLogic.allIndex n _ g.vertices (localTest (g.lift n) self (lift n s)
    (fun t => t.2) (index n))) (guard ind (g.noEdge s s))

theorem eligible (g : Graph src n G) (w : ℕ) (self ind : Bool) {A S : Family n} {q : X → ℕ}
    (a : Mask src A) (code : Scalar src q) (s : Mask src S) :
    Predicate src (fun x => (system (G x) w self ind).eligible (A x) (q x) (S x)) := by
  let P := sparse g.vertices w 2 0 code
  let Q := sparse g.vertices w 2 1 code
  let b := g.lift n
  let v := fun z : Index n => z.2
  let test := WordLogic.or (WordLogic.neg (member (lift n a) v (index n))) (WordLogic.or
    (localTest b self (lift n s) v (index n)) (b.neighbor (lift n Q) v (index n)))
  let R (x : X) := ColorCodes.family (n x) w 2 (q x) 1
  have inside := WordLogic.allIndex n (fun x v =>
    v∉A x ∨ locally (G x) self (S x) v ∨ NeighborProfiles.hits (G x) (R x) v) g.vertices test
  apply WordLogic.propCongr (WordLogic.and (g.same a P s) (WordLogic.and inside (guard ind (WordLogic.and (g.noEdge s s) (g.noEdge s Q)))))
  intro x; apply and_congr_right; intro _
  apply and_congr_left'; apply forall_congr'; intro v
  change _ ↔ v∈A x → _; tauto

noncomputable def instanceFor {k : ℕ} (w : ℕ) (self ind : Bool) (G : SimpleGraph (Fin k)) : Instance w :=
  ⟨k,G,system G w self ind⟩

theorem evaluator (g : Graph src n G) (w : ℕ) (self ind : Bool) :
    Evaluator src (fun x => instanceFor w self ind (G x)) where
  vertices := g.vertices
  profiles := ((g.vertices.add (Number.const src 1)).pow w).pow 2
  quality φ r _ m := sub (g.vertices.recode φ r).scalar (card m)
  eligible φ r _ ha _ hq _ hs := eligible (g.recode φ r) w self ind ha hq hs
  feasible φ r _ m := feasible (g.recode φ r) self ind m

abbrev Sample := DecompositionTape.Sample
abbrev data := DecompositionTape.tape

private theorem graphPrefix (s : Sample) : ∃ tail, data s=s.raw.length::s.n::(ContractionInput.matrix s.n s.n s.G.Adj++tail) := by
  obtain ⟨tail,h⟩ := s.pref
  refine ⟨tail++[0]++DecompositionTape.labels s,?_⟩
  change (s.raw.length::(s.raw++[0]))++DecompositionTape.labels s=_
  rw [← h]; simp [ContractionInput.graph,List.append_assoc]

theorem inputGraph : Graph data DecompositionTape.Sample.n DecompositionTape.Sample.G := by
  have header : Scalar data DecompositionTape.Sample.n := by
    apply (read (identity data) (literal data 1)).congr
    intro s; obtain ⟨tail,h⟩ := graphPrefix s
    change [(data s).getD 1 0]=_; rw [h]; rfl
  have N : Number data DecompositionTape.Sample.n := (Number.length (identity data)).bound header fun s => by
    obtain ⟨tail,h⟩ := graphPrefix s
    rw [h]; simp only [List.length_cons,List.length_append,MatrixRead.matrix_length]
    have := Nat.le_mul_self s.n; omega
  refine ⟨N,?_⟩
  apply (sliced (identity data) (literal data 2) (mul header header)).congr
  intro s; obtain ⟨tail,h⟩ := graphPrefix s
  change ((data s).drop 2).take (s.n*s.n)=_
  rw [h,← MatrixRead.matrix_length s.n s.n s.G.Adj]; simp

theorem readTree : Realizes data DecompositionTape.labels := by
  apply (WordPrograms.drop (identity data) (add (head (identity data)) (literal data 2))).congr
  intro s
  change (TableMachine.padded 0 s.raw++DecompositionTape.labels s).drop (s.raw.length+2)=_
  have len : (TableMachine.padded 0 s.raw).length=s.raw.length+2 := by simp; omega
  rw [← len,List.drop_left]

set_option genSizeOfSpec false in
inductive Variant | ordinary | total | independent

def Variant.self : Variant → Bool | .total => false | _ => true
def Variant.ind : Variant → Bool | .independent => true | _ => false
def Variant.problem (k : ℕ) : Variant → Problem k
  | .ordinary => .dominating | .total => .totalDominating | .independent => .independentDominating

theorem Variant.spec (v : Variant) {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    good G v.self v.ind S ↔ (v.problem n).Feasible G S := by
  cases v with | ordinary => exact dom G S | total => exact DominationProfiles.total G S | independent => exact indep G S

/-- Given a branch oracle, each of these three programs returns the
incidence vector of a minimum feasible dominating set. -/
theorem solve (v : Variant) (w : ℕ) (branch : Tape → Tape) (hb : RamPolytime branch) :
    ∃ f : Tape → Tape, RamPolytime f ∧ ∀ x n (G : SimpleGraph (Fin n)) (T : Option (OptimizationStack.Tree n)),
      (ContractionInput.graph (Equiv.refl _) G).IsPrefix x → branch x=Lax528502.MimWidth.encode (Equiv.refl _) T →
      Decomposes G w T → (v.problem n).Answer G (f x) := by
  let I (s : Sample) := instanceFor w v.self v.ind s.G
  obtain ⟨run,poly,out⟩ := OptimizationProgram.program (I := I) (evaluator inputGraph w v.self v.ind)
    DecompositionTape.Sample.tree readTree
  let prepare (xs : Tape) := TableMachine.padded 0 xs++branch xs
  have pp : RamPolytime prepare := ForkProgram.append (TableMachine.padded_poly 0) hb
  refine ⟨run ∘ prepare,ReductionBoundary.compose pp poly,?_⟩
  intro x n G T graphPrefix branchWord valid
  let s : Sample := ⟨n,G,x,graphPrefix,T⟩
  have raw : prepare x=data s := by simp [prepare,branchWord,data,DecompositionTape.tape,DecompositionTape.labels,s]
  change (v.problem n).Answer G (run (prepare x))
  rw [raw,out]
  rcases OptimizationProgram.answer (I s) T valid with h|⟨S,output,can,best⟩
  · exact Or.inl ⟨h.1,fun ⟨R,hR⟩ => h.2 ⟨R,(v.spec G R).mpr hR⟩⟩
  · refine Or.inr ⟨S,output,(v.spec G S).mp can,?_⟩
    intro T hT; have le := best T ((v.spec G T).mpr hT)
    change n-T.card≤n-S.card at le
    have ht : T.card≤n := by simpa using Finset.card_le_univ T
    have hs : S.card≤n := by simpa [I,s,instanceFor] using Finset.card_le_univ S
    cases v <;> change S.card≤T.card <;> omega

end Lax528502Proofs.DominationProgram
