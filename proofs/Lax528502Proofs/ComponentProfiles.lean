import Lax528502Proofs.CutCodes
import Lax528502Proofs.ComponentCounts
import Lax528502Proofs.CountingPorts
import Lax528502Proofs.RelationPrograms

namespace Lax528502Proofs.ComponentProfiles

open Lax528502.MimWidth CutCodes NeighborProfiles BoundaryConnectivity ConnectionPorts
open ConnectivityProfiles ComponentCounts WordPrograms WordEnumeration WordLogic WordGraph RowEncoding RelationPrograms
open scoped Classical

variable {n : ℕ}

def capacity (w : ℕ) := w+w*w

noncomputable def value (G : SimpleGraph (Fin n)) {k : ℕ} (A Y : Finset (Fin n)) (B : Fin k → Finset (Fin n)) (R : Finset (Fin n)) :=
  ComponentCounts.count (either (side G R Y) (together B)) (A∪Y)

noncomputable def code (G : SimpleGraph (Fin n)) (w : ℕ) : Code (Fin n) :=
  let k := capacity w
  ⟨ColorCodes.count n k (k+2)*(n+1),fun A q R =>
    let f := ColorCodes.family n k (k+2) (q/(n+1))
    f 0⊆R ∧ Same G A (f 0) R ∧ value G A (f 1) (fun j => f j.succ.succ) R=q%(n+1)⟩

noncomputable def total (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) := ComponentCounts.count (within G U) Finset.univ

theorem preserves (G : SimpleGraph (Fin n)) {w : ℕ} {A S T : Finset (Fin n)}
    (width : cutMim G A≤w) (ins : S⊆A) (out : T⊆Aᶜ) :
    Carries (code G w) A S (fun R => total G (R∪T)=total G (S∪T)) := by
  classical
  obtain ⟨X,xS,Y,yT,cx,cy,same,ports⟩ := CountingPorts.names G width ins out
  let D := A∪Y
  let N := T∪X
  let K := side G T X
  let B := X∪Y
  have bound : B.card≤capacity w := (Finset.card_union_le ..).trans (Nat.add_le_add cx cy)
  obtain ⟨blocks,cb,eq⟩ := describe B bound K
  have hblocks : together blocks=virtual K B := by funext a b; exact propext (eq a b)
  have border : D∩N⊆B := by
    intro a h; obtain ⟨d,m⟩ := Finset.mem_inter.mp h
    rcases Finset.mem_union.mp d with ha|hy
    · rcases Finset.mem_union.mp m with ht|hx
      · exact (Finset.mem_compl.mp (out ht) ha).elim
      · exact Finset.mem_union_left _ hx
    · exact Finset.mem_union_right _ hy
  have calcCount (R : Finset (Fin n)) (rA : R⊆A) (xR : X⊆R) (h : Same G A X R) :
      total G (R∪T)=value G A Y blocks R + ComponentCounts.count K (far K D) := by
    have sub : R∪Y⊆D := Finset.union_subset_union rA Finset.Subset.rfl
    have left : supported (side G R Y) D := fun u v e => ⟨sub (support G R Y u v e).1,sub (support G R Y u v e).2⟩
    have comp := projectCount left (support G T X) border
    rw [total,ComponentCounts.congr (fun u _ v _ => CountingPorts.reach G xR yT (ports R rA h) u v),comp]
    simp only [value,hblocks,D,K]
  let f := familyOf X Y blocks
  have xf : X.card≤capacity w := cx.trans (Nat.le_add_right ..)
  have yf : Y.card≤capacity w := cy.trans (Nat.le_add_left ..)
  have bounded : ∀ j, (f j).card≤capacity w := Fin.cases xf (Fin.cases yf cb)
  obtain ⟨i,hi,dec⟩ := ColorCodes.encodeFamily _ bounded
  have vbound : value G A Y blocks S<n+1 := by
    have hh := ComponentCounts.bound (either (side G S Y) (together blocks)) (A∪Y)
    simpa [value] using Nat.lt_succ_of_le hh
  obtain ⟨q,hq,d,m⟩ := pairIndex hi vbound
  refine ⟨q,hq,?_,?_⟩
  · simp only [code,d,dec,m]; exact ⟨xS,same,rfl⟩
  · intro R rA pass
    simp only [code,d,dec,m] at pass
    rw [calcCount R rA pass.1 pass.2.1,calcCount S ins xS same,show value G A Y blocks R=value G A Y blocks S from pass.2.2]

variable {F : Type} {src : F → Tape} {dim : F → ℕ} {graphs : (x : F) → SimpleGraph (Fin (dim x))}

theorem computeCount (N : Number src dim) {r : Relations dim} (rel : Query src dim r)
    {S : Family dim} (s : Mask src S) : Scalar src (fun x => ComponentCounts.count (r x) (S x)) := by
  let k := fun z : Index dim => dim z.1
  let v := fun z : Index dim => z.2
  let u := fun z : Index k => z.2
  let j := index (src := indexed src dim) k
  let i := lift k (index (src := src) dim)
  let reached := (rel.closure N).atPair (fun z : Index k => z.1.1) (lift k (prior dim)) u (fun z => z.1.2) j i
  let uIn := member (lift k (lift dim s)) u j
  let lt := WordLogic.neg (WordLogic.le i j)
  let test := WordLogic.neg (WordLogic.and uIn (WordLogic.and lt reached))
  let least := allIndex k (fun (z : Index dim) u => ¬(u∈S z.1 ∧ ¬z.2.val≤u.val ∧ Relation.EqvGen (r z.1) u z.2)) (liftNumber dim N) test
  have mask : Mask src (fun x => minima (r x) (S x)) := by
    apply form N
    apply propCongr (WordLogic.and (member (lift dim s) v (index dim)) least)
    intro z; simp only [minima,Finset.mem_filter,not_le,not_and,Fin.lt_def,v,k]
  apply (card mask).congr; intro x; exact congrArg List.singleton (byMinima _ _).symm

theorem readable (g : Graph src dim graphs) (w : ℕ) : Readable src dim (fun x => code (graphs x) w) where
  size := let radix := g.vertices.add (Number.const src 1)
          ((radix.pow (capacity w)).pow (capacity w+2)).mul radix
  test := by
    intro A R q a Q s
    let k := capacity w
    let radix := (g.vertices.add (Number.const src 1)).scalar
    let mask (i : Fin (k+2)) := sparse g.vertices k (k+2) i (div Q radix)
    let blk := fun (j : Fin k) (x : F) => ColorCodes.family (dim x) k (k+2) (q x/(dim x+1)) j.succ.succ
    let c := computeCount g.vertices ((Query.side g s (mask 1)).either (Query.blocks blk (fun j => mask j.succ.succ)))
      (RowEncoding.union g.vertices a (mask 1))
    exact WordLogic.and (subset g.vertices (mask 0) s) (WordLogic.and (g.same a (mask 0) s) (WordLogic.eq c (rem Q radix)))

end Lax528502Proofs.ComponentProfiles
