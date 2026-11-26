import Lax528502Proofs.MarkedCycles
import Lax528502Proofs.ComponentProfiles
import Lax528502Proofs.EdgeCountProgram

namespace Lax528502Proofs.CrossingProfiles

open Lax528502.MimWidth CutCodes NeighborProfiles EdgeCounts MarkedCycles WordPrograms WordEnumeration WordLogic WordGraph RowEncoding RelationPrograms
open scoped Classical

variable {n : ℕ}

noncomputable def code (G : SimpleGraph (Fin n)) (w : ℕ) : Code (Fin n) :=
  let k := ComponentProfiles.capacity w
  ⟨ColorCodes.count n k 3*(n*n+1),fun _ q R =>
    let f := ColorCodes.family n k 3 (q/(n*n+1))
    f 0⊆R ∧ compatible G (R\f 0) (f 2) ∧ rectangle G.Adj (R\f 0) (f 1)=q%(n*n+1)⟩

/-- In a C4-free cut every crossing edge meets a named vertex. Its
three-edge replacement would otherwise close a 4-cycle. -/
theorem preserves (G : SimpleGraph (Fin n)) {w : ℕ} {A S T : Finset (Fin n)}
    (width : cutMim G A≤w) (ins : S⊆A) (out : T⊆Aᶜ) (free : fourFree G S T) :
    Carries (code G w) A S (fun R => rectangle G.Adj R T=rectangle G.Adj S T) := by
  classical
  obtain ⟨X,xS,Y,yT,cx,cy,same,ports⟩ := CountingPorts.names G width ins out
  obtain ⟨Z,zT,cz,zSame⟩ := small G Aᶜ (T\Y) (Finset.sdiff_subset.trans out)
  have cover : compatible G (S\X) Z := by
    rintro r hr ⟨t,ht,adj⟩
    obtain ⟨rs,rx⟩ := Finset.mem_sdiff.mp hr
    obtain ⟨tt,ty⟩ := Finset.mem_sdiff.mp (zT ht)
    obtain ⟨x,hx,b,hb,rb,bx,xt⟩ := ports S ins same r rs t tt adj.symm
    exact (free r rs x (xS hx) t tt b (yT hb) rb bx xt adj.symm).elim (fun eq => rx (eq ▸ hx)) (fun eq => ty (eq ▸ hb))
  have value {R : Finset (Fin n)} (rA : R⊆A) (xR : X⊆R) (h : compatible G (R\X) Z) :
      rectangle G.Adj R T=rectangle G.Adj X T+rectangle G.Adj (R\X) Y := by
    have none : rectangle G.Adj (R\X) (T\Y)=0 := by
      apply EdgeCounts.zero; intro r hr t ht edge
      have away : r∉Aᶜ := by simpa using rA (Finset.mem_sdiff.mp hr).1
      exact h r hr ((zSame r away).mpr ⟨t,ht,edge.symm⟩)
    have left := leftUnion G.Adj (Finset.disjoint_sdiff (s := X) (t := R)) T
    have right := rightUnion G.Adj (R\X) (Finset.disjoint_sdiff (s := Y) (t := T))
    rw [Finset.union_sdiff_of_subset xR] at left
    rw [Finset.union_sdiff_of_subset yT,none,Nat.add_zero] at right
    rw [left,right]
  let k := ComponentProfiles.capacity w
  let f : Fin 3 → Finset (Fin n) := ![X,Y,Z]
  have cw : Z.card≤w := cz.trans ((CutMatching.complement A).le.trans width)
  have cX : X.card≤k := cx.trans (Nat.le_add_right ..)
  have cY : Y.card≤k := cy.trans (Nat.le_add_left ..)
  have cZ : Z.card≤k := cw.trans (Nat.le_add_right ..)
  have bounded (j : Fin 3) : (f j).card≤k := by fin_cases j <;> assumption
  obtain ⟨i,hi,decode⟩ := ColorCodes.encodeFamily f bounded
  change ColorCodes.family n (ComponentProfiles.capacity w) 3 i=f at decode
  have cap : rectangle G.Adj (S\X) Y<n*n+1 := by simpa using Nat.lt_succ_of_le (EdgeCounts.bound G.Adj (S\X) Y)
  obtain ⟨q,hq,d,m⟩ := pairIndex hi cap
  refine ⟨q,hq,?_,?_⟩
  · simp only [code,d,decode,m]; exact ⟨xS,cover,rfl⟩
  · intro R rA accept
    simp only [code,d,decode,m] at accept
    rw [value rA accept.1 accept.2.1,value ins xS cover,show rectangle G.Adj (R\X) Y=rectangle G.Adj (S\X) Y from accept.2.2]

noncomputable def internal (G : SimpleGraph (Fin n)) (M : Finset (Fin n)) : Code (Fin n) :=
  ⟨n*n+1,fun _ q R => rectangle (marked G M) R R=q⟩

theorem localEdges (G : SimpleGraph (Fin n)) (M A S : Finset (Fin n)) :
    Carries (internal G M) A S (fun R => rectangle (marked G M) R R=rectangle (marked G M) S S) := by
  refine ⟨_,?_,rfl,fun _ _ h => h⟩
  simpa [internal] using Nat.lt_succ_of_le (EdgeCounts.bound (marked G M) S S)

variable {F : Type} {src : F → Tape} {dim : F → ℕ} {graphs : (x : F) → SimpleGraph (Fin (dim x))}

theorem readable (g : Graph src dim graphs) (w : ℕ) : Readable src dim (fun x => code (graphs x) w) where
  size := let N := g.vertices
          (((N.add (Number.const src 1)).pow (ComponentProfiles.capacity w)).pow 3).mul ((N.mul N).add (Number.const src 1))
  test := by
    intro A R q _ Q s
    let k := ComponentProfiles.capacity w
    let N := g.vertices
    let radix := ((N.mul N).add (Number.const src 1)).scalar
    let mask (i : Fin 3) := sparse N k 3 i (div Q radix)
    let rest := EdgeCountProgram.diff N s (mask 0)
    exact WordLogic.and (RelationPrograms.subset N (mask 0) s) (WordLogic.and (g.noEdge rest (mask 2))
      (WordLogic.eq (EdgeCountProgram.rectangle N (Query.graph g) rest (mask 1)) (rem Q radix)))

theorem internalReadable (g : Graph src dim graphs) {M : Family dim} (m : Mask src M) :
    Readable src dim (fun x => internal (graphs x) (M x)) where
  size := (g.vertices.mul g.vertices).add (Number.const src 1)
  test _ q s := WordLogic.eq (EdgeCountProgram.rectangle g.vertices (EdgeCountProgram.marked g m) s s) q

end Lax528502Proofs.CrossingProfiles
