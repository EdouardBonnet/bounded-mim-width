import Lax528502Proofs.SatQueries

namespace Lax528502Proofs.RailArcs

open RailPaths RailNumbering SatMarks SatOccurrences FiniteQueries QueryArithmetic

private def Shape {v c : ℕ} (F : Occurs v c) (x y : Node v c) (i : Fin v) (j : Fin c) (b : Bool) :=
  (x = .variableSource i ∧ y = .site i b 0) ∨
  (x = .site i b j.castSucc ∧ y = .site i b j.succ) ∨
  (x = .site i b (Fin.last c) ∧ y = .variableSink i) ∨
  (x = .clauseSource j ∧ y = .site i b j.castSucc ∧ F j i b) ∨
  (x = .site i b j.castSucc ∧ y = .clauseSink j)

private theorem shapes {v c : ℕ} (F : Occurs v c) (pos : 0<c) (x y : Node v c) :
    (∃ i j b, Shape F x y i j b) ↔ Arc F x y := by
  constructor
  · rintro ⟨i,j,b,h⟩
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl,occ⟩|⟨rfl,rfl⟩
    · exact .enter ..
    · exact .along ..
    · exact .leave ..
    · exact .choose occ
    · exact .close ..
  · intro h; cases h with
    | enter i b => exact ⟨i,⟨0,pos⟩,b,Or.inl ⟨rfl,rfl⟩⟩
    | along i b j => exact ⟨i,j,b,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    | leave i b => exact ⟨i,⟨0,pos⟩,b,Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))⟩
    | choose occ => exact ⟨_,_,_,Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,occ⟩)))⟩
    | close i b j => exact ⟨i,j,b,Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩)))⟩

private abbrev V := Expr.var
private def d := Expr.len / 2 + 1
private def base := d+d
private def stop := base + (d*2)*(d+1)
private def site (level : Expr) := base + (level+(d+1)*(V "sign"+2*V "index"))

private def edge (a b : Expr) := (Formula.eq (V "u") a).and (.eq (V "v") b)
private def body := disj (edge (V "index") (site 0)) (disj (edge (site (V "head")) (site (V "head"+1)))
  (disj (edge (site d) (stop+V "index")) (disj
    ((edge (d+V "head") (site (V "head"))).and SatQueries.query)
    (edge (site (V "head")) (stop+(d+V "head"))))))

private def through (s : String) (p : Formula) :=
  disj (.letValue s 0 p) (.existsBelow s (.len/2) (.letValue s (V s+1) p))
private def truth (s : String) (p : Formula) := disj (.letValue s 0 p) (.letValue s 1 p)
def query := through "index" (through "head" (truth "sign" body))

private theorem assign_twice (ρ : Val) (s : String) (a b : ℕ) : assign (assign ρ s a) s b = assign ρ s b := by
  funext t; by_cases e : t=s <;> simp [assign,e]

private theorem through_spec (ts : List Tag) (ρ : Val) (s : String) (p : Formula) :
    holds (native ts) ρ (through s p) ↔ ∃ i : Fin (slots ts), holds (native ts) (assign ρ s i.val) p := by
  have len := native_length ts
  have lim : min ((native ts).length/2) (native ts).length = ts.length := by omega
  simp only [through,true_disj,holds,div_value,length_value,numeral_value,add_value,variable_value,lim]
  simp only [assign_twice,show ∀j, assign ρ s j s=j from fun j => by simp [assign]]
  constructor
  · rintro (z|⟨j,lim,hj⟩)
    · exact ⟨0,z⟩
    · exact ⟨⟨j+1,Nat.succ_lt_succ lim⟩,hj⟩
  · rintro ⟨⟨j,hj⟩,e⟩
    cases j with
    | zero => exact Or.inl e
    | succ j => exact Or.inr ⟨j,Nat.lt_of_succ_lt_succ hj,e⟩

private theorem truth_spec (ts : List Tag) (ρ : Val) (s : String) (p : Formula) :
    holds (native ts) ρ (truth s p) ↔ ∃ b : Bool, holds (native ts) (assign ρ s b.toNat) p := by
  rw [truth,true_disj]
  constructor
  · exact fun h => h.elim (fun a => ⟨false,a⟩) (fun a => ⟨true,a⟩)
  · rintro ⟨b,h⟩; cases b
    · exact Or.inl h
    · exact Or.inr h

private theorem num_eq {v c : ℕ} (x y : Node v c) : (number x).val = (number y).val ↔ x=y :=
  Fin.val_inj.trans number.injective.eq_iff

private theorem d_val (ts : List Tag) (ρ : Val) : val (native ts) ρ d = slots ts := by
  simp [d,native_length,slots]

private theorem body_spec (ts : List Tag) (ρ : Val) (x y : Node (slots ts) (slots ts))
    (i j : Fin (slots ts)) (b : Bool) (u : ρ "u"=(number x).val) (v : ρ "v"=(number y).val)
    (ix : ρ "index"=i.val) (jh : ρ "head"=j.val) (sg : ρ "sign"=b.toNat) :
    holds (native ts) ρ body ↔ Shape (relation ts) x y i j b := by
  have srcI : (number (Node.variableSource (c := slots ts) i)).val = i.val := rfl
  have srcJ : (number (Node.clauseSource (v := slots ts) j)).val = slots ts+j.val := rfl
  have snkI : (number (Node.variableSink (c := slots ts) i)).val = slots ts+slots ts+(sites (slots ts) (slots ts)+i.val) := rfl
  have snkJ : (number (Node.clauseSink (v := slots ts) j)).val = slots ts+slots ts+(sites (slots ts) (slots ts)+(slots ts+j.val)) := rfl
  simp only [body,true_disj,edge,and_value,equal_value,site,stop,base,add_value,mul_value,numeral_value,variable_value,d_val,
    u,v,ix,jh,sg,SatQueries.correct ts ρ b sg]
  simp only [Shape,← num_eq,number_site,srcI,srcJ,snkI,snkJ,Fin.val_zero,Fin.val_castSucc,Fin.val_succ,
    Fin.val_last,sites,relation,ix,jh,Nat.add_assoc,and_assoc]

theorem correct (ts : List Tag) (u v : Fin (size (slots ts) (slots ts))) (ρ : Val)
    (eu : ρ "u"=u.val) (ev : ρ "v"=v.val) :
    holds (native ts) ρ query ↔ Arc (relation ts) (number.symm u) (number.symm v) := by
  rw [← shapes (relation ts) (Nat.succ_pos _) (number.symm u) (number.symm v)]
  simp only [query,through_spec,truth_spec]
  apply exists_congr; intro i
  apply exists_congr; intro j
  apply exists_congr; intro b
  apply body_spec <;> simp (config := {decide := true}) [assign,eu,ev]

end Lax528502Proofs.RailArcs
