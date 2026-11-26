import Lax528502Proofs.ColoringFields
import Lax528502Proofs.FiniteQueries

namespace Lax528502Proofs.ColoringTests

open FiniteQueries ColoringFields SequenceRelations

private abbrev v := Expr.var
private abbrev eqn := Formula.eq
private abbrev lt := Formula.lt
private def le (a b : Expr) := (lt b a).neg
private def f (i : Expr) := Expr.read i / 2
private def k := f 0
private def n := f 1
private def m := f (2+n*n)
private def w := 3+n*n+(m+1)*(n*n)
private def edgeVal (a b : Expr) := f (2+(a*n+b))
private def partVal (i a b : Expr) := f (3+n*n+i*(n*n)+(a*n+b))
private def shade (a : Expr) := f (w+1+a)
private def adj (a b : Expr) := eqn (edgeVal a b) 1
private def rel (i a b : Expr) := eqn (partVal i a b) 1

local infixr:38 " ⋏ " => Formula.and
local infixr:32 " ⋎ " => disj

private def verts (p : Formula) := all "x" n (all "y" n p)
private def frames (p : Formula) := all "i" (m+1) p
private def direction (g : Formula) := Formula.existsBelow "u" n (Formula.existsBelow "v" n g)
private def crossing (present : Bool) (b : Expr) :=
  direction (rel (v "i") (v "u") (v "a") ⋏ rel (v "i") (v "v") b ⋏
    (if present then adj (v "u") (v "v") else (adj (v "u") (v "v")).neg))
private def red (b : Expr) := (rel (v "i") (v "a") b).neg ⋏ crossing false b ⋏ crossing true b
private def distinctTest := frames (all "a" n (verts (all "z" n
  (imp (red (v "x") ⋏ red (v "y") ⋏ red (v "z")) (rel (v "i") (v "x") (v "y") ⋎
    rel (v "i") (v "x") (v "z") ⋎ rel (v "i") (v "y") (v "z"))))))
private def mergesTest := all "i" m (Formula.existsBelow "a" n (Formula.existsBelow "b" n
  ((rel (v "i") (v "a") (v "b")).neg ⋏ verts (iffQ (rel (v "i"+1) (v "x") (v "y"))
    (rel (v "i") (v "x") (v "y") ⋎
      ((rel (v "i") (v "x") (v "a") ⋎ rel (v "i") (v "x") (v "b")) ⋏
       (rel (v "i") (v "y") (v "a") ⋎ rel (v "i") (v "y") (v "b"))))))))

def test :=
  le n .len ⋏ le (m+1) .len ⋏ eqn .len (w+1+n) ⋏ eqn (.read w) 0 ⋏ lt 0 k ⋏
  verts (le (edgeVal (v "x") (v "y")) 1) ⋏ all "x" n (adj (v "x") (v "x")).neg ⋏
  verts (imp (adj (v "x") (v "y")) (adj (v "y") (v "x"))) ⋏
  frames (verts (le (partVal (v "i") (v "x") (v "y")) 1)) ⋏
  verts (iffQ (rel 0 (v "x") (v "y")) (eqn (v "x") (v "y"))) ⋏
  verts (rel m (v "x") (v "y")) ⋏ mergesTest ⋏ distinctTest ⋏
  all "x" n (lt (shade (v "x")) k) ⋏
  verts (imp (adj (v "x") (v "y")) (eqn (shade (v "x")) (shade (v "y"))).neg)

variable (xs : List ℕ)

@[local simp] private theorem eq_val (a b : Expr) (ρ : Val) : holds xs ρ (eqn a b) ↔ val xs ρ a=val xs ρ b := Iff.rfl
@[local simp] private theorem lt_val (a b : Expr) (ρ : Val) : holds xs ρ (lt a b) ↔ val xs ρ a<val xs ρ b := Iff.rfl
@[local simp] private theorem le_val (a b : Expr) (ρ : Val) : holds xs ρ (le a b) ↔ val xs ρ a≤val xs ρ b := by simp [le,holds]
@[local simp] private theorem num_val (a : ℕ) (ρ : Val) : val xs ρ (no_index (OfNat.ofNat a) : Expr) = a := rfl
@[local simp] private theorem len_val (ρ : Val) : val xs ρ .len = xs.length := rfl
@[local simp] private theorem read_val (a : Expr) (ρ : Val) : val xs ρ (Expr.read a) = xs.getD (val xs ρ a) 0 := rfl
@[local simp] private theorem plus_val (a b : Expr) (ρ : Val) : val xs ρ (a+b) = val xs ρ a+val xs ρ b := rfl
@[local simp] private theorem variable_val (s : String) (ρ : Val) : val xs ρ (v s) = ρ s := rfl
@[local simp] private theorem k_val (ρ : Val) : val xs ρ k = palette xs := rfl
@[local simp] private theorem n_val (ρ : Val) : val xs ρ n = order xs := rfl
@[local simp] private theorem m_val (ρ : Val) : val xs ρ m = steps xs := rfl
@[local simp] private theorem w_val (ρ : Val) : val xs ρ w = span xs := rfl
@[local simp] private theorem edge_val (a b : Expr) (ρ : Val) : val xs ρ (edgeVal a b) = edge xs (val xs ρ a) (val xs ρ b) := rfl
@[local simp] private theorem part_val (i a b : Expr) (ρ : Val) : val xs ρ (partVal i a b) = part xs (val xs ρ i) (val xs ρ a) (val xs ρ b) := rfl
@[local simp] private theorem shade_val (a : Expr) (ρ : Val) : val xs ρ (shade a) = color xs (val xs ρ a) := rfl

private theorem forall_vertices (s : String) (p : Formula) (ρ : Val) (hn : order xs ≤ xs.length) :
    holds xs ρ (all s n p) ↔ ∀ a : Vertex xs, holds xs (assign ρ s a.val) p := by
  rw [true_all,n_val,min_eq_left hn]
  exact ⟨fun h a => h _ a.isLt,fun h j hj => h ⟨j,hj⟩⟩

private theorem exists_vertex (s : String) (p : Formula) (ρ : Val) (hn : order xs ≤ xs.length) :
    holds xs ρ (.existsBelow s n p) ↔ ∃ a : Vertex xs, holds xs (assign ρ s a.val) p := by
  rw [holds,n_val,min_eq_left hn]
  exact ⟨fun ⟨j,hj,h⟩ => ⟨⟨j,hj⟩,h⟩,fun ⟨a,h⟩ => ⟨a,a.isLt,h⟩⟩

private theorem all_frames (p : Formula) (ρ : Val) (hm : steps xs+1 ≤ xs.length) :
    holds xs ρ (frames p) ↔ ∀ i ≤ steps xs, holds xs (assign ρ "i" i) p := by
  rw [frames,true_all,plus_val,m_val,num_val,min_eq_left hm]
  simp

private theorem and_val (a b : Formula) (ρ : Val) : holds xs ρ (a.and b) ↔ holds xs ρ a ∧ holds xs ρ b := Iff.rfl
private theorem neg_val (a : Formula) (ρ : Val) : holds xs ρ a.neg ↔ ¬holds xs ρ a := Iff.rfl

set_option maxRecDepth 4096 in
private theorem merges_spec (ρ : Val) (hn : order xs ≤ xs.length) (hm : steps xs+1 ≤ xs.length) :
    holds xs ρ mergesTest ↔ ∀ i < steps xs, merges (R xs i) (R xs (i+1)) := by
  have sm : steps xs ≤ xs.length := by omega
  simp (config := {decide := true}) only [mergesTest,true_all,m_val,min_eq_left sm,exists_vertex xs _ _ _ hn,and_val,neg_val,verts,
    forall_vertices xs _ _ _ hn,FiniteQueries.true_iff,true_disj,rel,eq_val,part_val,variable_val,plus_val,num_val,
    assign,↓reduceIte,merges,same,joined,R]

set_option maxRecDepth 4096 in
private theorem degrees_spec (ρ : Val) (hn : order xs ≤ xs.length) (hm : steps xs+1 ≤ xs.length) :
    holds xs ρ distinctTest ↔ ∀ i ≤ steps xs, degreeOK (E xs) (R xs i) := by
  simp (config := {decide := true}) only [distinctTest,all_frames xs _ _ hm,verts,forall_vertices xs _ _ _ hn,true_imp,true_disj,
    red,and_val,neg_val,crossing,direction,exists_vertex xs _ _ _ hn,
    adj,rel,eq_val,edge_val,part_val,variable_val,num_val,assign,
    ↓reduceIte,degreeOK,mixed,E,R,and_imp]

theorem correct (ρ : Val) : holds xs ρ test ↔ Valid xs := by
  simp (config := {implicitDefEqProofs := false}) only [test,and_val,le_val,n_val,len_val,plus_val,m_val,num_val]
  by_cases hn : order xs ≤ xs.length
  · by_cases hm : steps xs+1 ≤ xs.length
    · simp (config := {decide := true, implicitDefEqProofs := false}) only [hn,hm,true_and,eq_val,lt_val,len_val,plus_val,w_val,n_val,num_val,read_val,k_val,
        verts,all_frames xs _ _ hm,forall_vertices xs _ _ _ hn,le_val,edge_val,part_val,shade_val,
        true_imp,FiniteQueries.true_iff,neg_val,adj,rel,variable_val,m_val,assign,↓reduceIte,merges_spec xs _ hn hm,
        degrees_spec xs _ hn hm,Fin.val_inj]
      exact ⟨fun ⟨a,b,c,d,e,f,g,h,i,j,l,m,p⟩ => ⟨hn,hm,a,b,c,d,e,f,g,h,i,j,l,m,p⟩,
        fun h => ⟨h.sizeEq,h.delimiter,h.pos,h.adjacentBits,h.irref,h.symm,h.blockBits,h.start,h.finish,h.mergeStep,
          h.degree,h.colorBound,h.proper⟩⟩
    · simp only [hm,and_false,false_and]
      exact iff_of_false (by tauto) (fun h => hm h.stagesFit)
  · simp only [hn,false_and]
    exact iff_of_false id (fun h => hn h.orderFit)

end Lax528502Proofs.ColoringTests
