import Lax528502Proofs.PathCertificate
import Lax528502Proofs.QueryArithmetic

namespace Lax528502Proofs.PathFormatQuery

open FiniteQueries QueryArithmetic PathSchema PathCertificate

abbrev V := Expr.var
abbrev Reader := Expr → Expr

def n (f : Reader) := f 0
def m (f : Reader) := f (1+n f*n f)
def bytes (f : Reader) := 2+n f*n f+m f*2
def arc (f : Reader) (u v : Expr) := f (1+(u*n f+v))
def term (f : Reader) (h d : Expr) := f (2+n f*n f+(h*2+d))
def le (a b : Expr) := (Formula.lt b a).neg

private def vertices (f : Reader) (p : Formula) := all "u" (n f) (all "v" (n f) p)
private def side (f : Reader) (i d : String) (p : Formula) := all i (m f) (all d 2 p)

def format (f : Reader) :=
  (Formula.lt 0 (m f)).and ((vertices f (le (arc f (V "u") (V "v")) 1)).and
    ((vertices f (imp (.eq (arc f (V "u") (V "v")) 1) (.lt (V "u") (V "v")))).and
    ((side f "i" "d" (.lt (term f (V "i") (V "d")) (n f))).and
    (side f "i" "d" (side f "j" "e" (imp (.eq (term f (V "i") (V "d")) (term f (V "j") (V "e")))
      ((Formula.eq (V "i") (V "j")).and (.eq (V "d") (V "e")))))))))

def owned (f L : Reader) := all "h" (m f)
  ((Formula.eq (L (term f (V "h") 0)) (V "h"+1)).and (all "u" (n f)
    (imp (.eq (L (V "u")) (V "h"+1)) (disj (.eq (V "u") (term f (V "h") 1))
      (.existsBelow "v" (n f) ((Formula.eq (arc f (V "u") (V "v")) 1).and (.eq (L (V "v")) (V "h"+1))))))))

def Reads (xs : List ℕ) (get : Reader) (f : Fields) := ∀ ρ a, val xs ρ (get a)=f (val xs ρ a)

variable (xs : List ℕ) (get : Reader) (f : Fields) (rf : Reads xs get f)

include rf

theorem n_val (ρ : Val) : val xs ρ (n get)=order f := rf ρ 0
theorem m_val (ρ : Val) : val xs ρ (m get)=count f := by rw [m,rf ρ]; simp [n_val xs get f rf,count]
theorem bytes_val (ρ : Val) : val xs ρ (bytes get)=span f := by
  simp [bytes,n_val xs get f rf,m_val xs get f rf,span]
theorem arc_val (ρ : Val) (u v : Expr) :
    val xs ρ (arc get u v)=edge f (val xs ρ u) (val xs ρ v) := by rw [arc,rf ρ]; simp [n_val xs get f rf,edge]
theorem term_val (ρ : Val) (i d : Expr) :
    val xs ρ (term get i d)=terminal f (val xs ρ i) (val xs ρ d) := by rw [term,rf ρ]; simp [n_val xs get f rf,terminal]

omit rf

theorem allFin (s : String) (bound : Expr) (p : Formula) (ρ : Val) (B : ℕ) (value : val xs ρ bound=B) (fit : B≤xs.length) :
    holds xs ρ (all s bound p) ↔ ∀ i : Fin B, holds xs (assign ρ s i.val) p := by
  rw [true_all,value,min_eq_left fit]
  exact ⟨fun h i => h _ i.isLt,fun h j hj => h ⟨j,hj⟩⟩

private theorem exFin (s : String) (bound : Expr) (p : Formula) (ρ : Val) (B : ℕ) (value : val xs ρ bound=B) (fit : B≤xs.length) :
    holds xs ρ (.existsBelow s bound p) ↔ ∃ i : Fin B, holds xs (assign ρ s i.val) p := by
  rw [exists_value,value,min_eq_left fit]
  exact ⟨fun ⟨j,hj,h⟩ => ⟨⟨j,hj⟩,h⟩,fun ⟨i,h⟩ => ⟨i,i.isLt,h⟩⟩

theorem le_val (ρ : Val) (a b : Expr) : holds xs ρ (le a b) ↔ val xs ρ a≤val xs ρ b := by simp [le]

include rf

theorem format_spec (ρ : Val) (nt : order f≤xs.length) (mt : count f≤xs.length) (dt : 2≤xs.length) :
    holds xs ρ (format get) ↔ Schema f := by
  simp (config := {decide := true}) only [format,and_value,lt_value,numeral_value,m_val xs get f rf,vertices,side,
    allFin xs _ _ _ _ _ (n_val xs get f rf _) nt,allFin xs _ _ _ _ _ (m_val xs get f rf _) mt,
    allFin xs _ (2 : Expr) _ _ 2 rfl dt,le_val,true_imp,equal_value,arc_val xs get f rf,term_val xs get f rf,
    n_val xs get f rf,variable_value,assign,↓reduceIte,Fin.val_inj]
  exact ⟨fun ⟨pos,bits,forward,fit,unique⟩ => ⟨pos,bits,forward,fit,fun h j d e => unique h d j e⟩,
    fun S => ⟨S.positive,S.bits,S.forward,S.terminalFit,fun h d j e => S.distinct h j d e⟩⟩

theorem owned_spec (L : Reader) (label : Fields) (reads : Reads xs L label) (ρ : Val)
    (nt : order f≤xs.length) (mt : count f≤xs.length) :
    holds xs ρ (owned get L) ↔ Ownership f label := by
  unfold Reads at reads
  simp (config := {decide := true}) only [owned,allFin xs _ _ _ _ _ (m_val xs get f rf _) mt,and_value,
    equal_value,reads,term_val xs get f rf,arc_val xs get f rf,allFin xs _ _ _ _ _ (n_val xs get f rf _) nt,
    exFin xs _ _ _ _ _ (n_val xs get f rf _) nt,true_imp,true_disj,variable_value,numeral_value,
    add_value,assign,↓reduceIte,Ownership]

end Lax528502Proofs.PathFormatQuery
