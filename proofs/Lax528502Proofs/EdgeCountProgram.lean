import Lax528502Proofs.EdgeCounts
import Lax528502Proofs.RelationPrograms

namespace Lax528502Proofs.EdgeCountProgram

open BoundaryConnectivity WordPrograms WordEnumeration WordGraph WordLogic RowEncoding RelationPrograms
open scoped Classical

variable {X : Type} {src : X → Tape} {n : X → ℕ}

theorem inter (N : Number src n) {S T : Family n} (s : Mask src S) (t : Mask src T) :
    Mask src (fun x => S x∩T x) := by
  apply form N
  let bit {R : Family n} (r : Mask src R) := member (lift n r) (fun z : Index n => z.2) (index n)
  exact propCongr (WordLogic.and (bit s) (bit t)) (fun _ => Finset.mem_inter.symm)

theorem diff (N : Number src n) {S T : Family n} (s : Mask src S) (t : Mask src T) :
    Mask src (fun x => S x\T x) := by
  apply form N
  let bit {R : Family n} (r : Mask src R) := member (lift n r) (fun z : Index n => z.2) (index n)
  exact propCongr (WordLogic.and (bit s) (WordLogic.neg (bit t))) (fun _ => Finset.mem_sdiff.symm)

theorem whole (N : Number src n) : Mask src (fun x => (Finset.univ : Finset (Fin (n x)))) := by
  apply form N
  exact (literal _ 1).congr fun z => by simp [RuleMachine.truth]

theorem sumFin (N : Number src n) (f : (x : X) → Fin (n x) → ℕ) (F : Scalar (indexed src n) (fun z => f z.1 z.2)) :
    Scalar src (fun x => ∑ i, f x i) := by
  apply (sumWords (arrayFin n f N F)).congr
  intro x; simp [List.sum_ofFn]

theorem rectangle (N : Number src n) {E : Relations n} (e : Query src n E) {S T : Family n} (s : Mask src S) (t : Mask src T) :
    Scalar src (fun x => EdgeCounts.rectangle (E x) (S x) (T x)) := by
  let k := fun z : Index n => n z.1
  let u := fun z : Index k => z.1.2
  let v := fun z : Index k => z.2
  let i := lift k (index (src := src) n)
  let j := index (src := indexed src n) k
  let test := WordLogic.and (member (lift k (lift n s)) u i) (WordLogic.and (member (lift k (lift n t)) v j)
    (e.atPair (fun z : Index k => z.1.1) (lift k (prior n)) u v i j))
  let b (x : X) (u v : Fin (n x)) := RuleMachine.truth (u∈S x ∧ v∈T x ∧ E x u v)
  let f := sumFin (liftNumber n N) (fun (z : Index n) v => b z.1 z.2 v) test
  apply (sumFin N (fun x u => ∑ v, b x u v) f).congr
  intro x; apply congrArg List.singleton
  refine Eq.trans ?_ (EdgeCounts.expansion (E x) (S x) (T x)).symm
  apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro v _
  by_cases h : u∈S x ∧ v∈T x ∧ E x u v <;> simp [b,RuleMachine.truth,h]

theorem marked {G : (x : X) → SimpleGraph (Fin (n x))} (g : Graph src n G) {M : Family n} (m : Mask src M) :
    Query src n (fun x => EdgeCounts.marked (G x) (M x)) := by
  constructor; intro Y t φ input a b i j
  let mask := input.comp (m.pull φ)
  exact WordLogic.and ((g.recode φ input).edge a b i j) (WordLogic.or (member mask a i) (member mask b j))

end Lax528502Proofs.EdgeCountProgram
