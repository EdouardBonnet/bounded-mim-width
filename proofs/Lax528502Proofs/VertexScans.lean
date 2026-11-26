import Lax528502Proofs.ComponentQueries
import Lax528502Proofs.HierarchyGeometry

namespace Lax528502Proofs.VertexScans

open Lax528502 Lax528502.Fringes Lax228581.TwinWidth
open Lax528502Proofs.CountingTerms Lax528502Proofs.CountingLogic Lax528502Proofs.GraphQueries
open Lax528502Proofs.ComponentQueries Lax528502Proofs.HierarchyGeometry Lax528502Proofs.AuxiliaryParts

variable {α β V : Type} {k : ℕ}

/-- Accumulate one summand per index in the indicated initial segment. -/
def scan (bound : Term k) (f : Term (k+1)) := (positive (lift bound-here)*f).sum

theorem scan_value (xs : List ℕ) (N : ℕ) (ρ : Fin k → ℕ) (n : Term k) (f : Term (k+1))
    {m : ℕ} (eq : n.eval xs N ρ = m) (small : m ≤ N) (g : Fin m → ℕ)
    (body : ∀ j : Fin m, f.eval xs N (Fin.cases j.val ρ) = g j) :
    (scan n f).eval xs N ρ = ∑ j, g j := by
  let a (j : ℕ) := f.eval xs N (Fin.cases j ρ)
  have h (j : ℕ) : (positive (lift n-here)*f).eval xs N (Fin.cases j ρ) = if j < m then a j else 0 := by
    simp (config := {implicitDefEqProofs := false}) only [eval_mul,eval_positive,eval_sub,eval_lift,eval_here,eq,Nat.sub_pos_iff_lt]
    split_ifs <;> simp [a]
  change (∑ j ∈ Finset.range N, (positive (lift n-here)*f).eval xs N (Fin.cases j ρ)) = _
  simp only [h,← Finset.sum_filter]
  have cut : (Finset.range N).filter (· < m) = Finset.range m := by ext j; simp; omega
  rw [cut,← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl (fun j _ => body j)

def lookup (i : Term k) (f : ℕ → Term k) : ℕ → Term k
  | 0 => 0
  | m+1 => choose (equal i (.lit m)) (f m) (lookup i f m)

theorem lookup_value (xs : List ℕ) (N : ℕ) (ρ : Fin k → ℕ) (i : Term k) (f : ℕ → Term k)
    (m : ℕ) (h : i.eval xs N ρ < m) : (lookup i f m).eval xs N ρ = (f (i.eval xs N ρ)).eval xs N ρ := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [lookup,eval_choose,equal_pos,Term.eval]
    split_ifs with eq
    · rw [eq]
    · exact ih (by omega)

/-- A child is named by its first vertex in input order. -/
def least (i : α) (x : β) : Query α β :=
  (exVertex fun l y => (Query.before y (l x)).both (auxiliarySame i y (l x))).neg

/-- The candidate precedes every vertex of the indicated child. -/
def beforePart (i : α) (a x : β) : Query α β :=
  (exVertex fun l y => ((Query.before (l a) y).neg).both (auxiliarySame i y (l x))).neg

def childName (i j : α) (v x : β) : Query α β := (least i x).both (auxiliarySame j x v)

def earlierName (i j : α) (v x : β) : Query α β := (childName i j v x).both (beforePart i x v)

def pairTerm (p : Query Bool Bool) (i j v x : Term k) :=
  compiled p (fun q => if q then j else i) (fun q => if q then x else v)

def eqPart (i a b : Term k) := pairTerm (auxiliarySame false false true) i i a b
def member (i v x : Term k) := pairTerm (childName false true false true) i (i+1) v x
def prior (i v x : Term k) := pairTerm (earlierName false true false true) i (i+1) v x
def blockSize (i v : Term k) := scan vertexCount (positive (eqPart (lift i) (lift v) here))

variable [Fintype V] [DecidableEq V] {n : ℕ} (o : Fin n ≃ V) {G : SimpleGraph V} (S : PartitionSequence G 2)

theorem vertex_sum (ρ : Fin k → ℕ) (a : Term (k+1)) (g : V → ℕ)
    (ha : ∀ v, GraphQueries.read o G S a (Fin.cases (o.symm v).val ρ) = g v) :
    GraphQueries.read o G S (scan vertexCount a) ρ = ∑ v, g v := by
  rw [← o.sum_comp g]
  exact scan_value _ _ _ _ _ (read_vertices o G S ρ) (MatrixRead.dimensions o G S).1 _
    (fun j => by simpa using ha (o j))

theorem stage_sum (ρ : Fin k → ℕ) (a : Term (k+1)) (g : ℕ → ℕ)
    (ha : ∀ j < S.stepCount, GraphQueries.read o G S a (Fin.cases j ρ) = g j) :
    GraphQueries.read o G S (scan (stagesCount-1) a) ρ = ∑ j ∈ Finset.range S.stepCount, g j := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact scan_value _ _ _ _ _ (by simp only [eval_sub,eval_num,read_stages,Nat.add_sub_cancel]) (by
    exact (Nat.le_succ _).trans (MatrixRead.dimensions o G S).2) _ (fun j => ha j j.isLt)

theorem aux_equals (t : α → Stage S) (u : β → V) (i : α) (a b : β) :
    meaning o G S (auxiliarySame i a b) t u ↔ part S (t i) (u a) = part S (t i) (u b) := by
  have hi := Nat.le_of_lt_succ (t i).isLt
  rw [auxiliary_spec]
  exact ⟨fun ⟨X,hx,ax,bx⟩ => (part_eq S hi hx ax).trans (part_eq S hi hx bx).symm,
    fun e => ⟨_,(part_spec S hi (u b)).1,e ▸ (part_spec S hi (u a)).2,(part_spec S hi (u b)).2⟩⟩

theorem least_spec (t : α → Stage S) (u : β → V) (i : α) (x : β) :
    meaning o G S (least i x) t u ↔ (o.symm (u x)).val = first o (part S (t i) (u x)) := by
  have hi := Nat.le_of_lt_succ (t i).isLt
  have hx := part_spec S hi (u x)
  obtain ⟨a,eq,mem,lower⟩ := first_spec o (show (part S (t i) (u x)).Nonempty from ⟨u x,hx.2⟩)
  simp only [least,exVertex,meaning,aux_equals,extend]
  constructor
  · intro min
    have lo := lower (o.symm (u x)) (by simpa using hx.2)
    have up : ¬ a < o.symm (u x) := fun h => min ⟨o a,by simpa using h,part_eq S hi hx.1 mem⟩
    exact (congrArg Fin.val (le_antisymm (le_of_not_gt up) lo)).trans eq
  · rintro h ⟨y,lt,ey⟩
    have inPart := ey ▸ (part_spec S hi y).2
    have lo := lower (o.symm y) (by simpa using inPart)
    change (o.symm y).val < (o.symm (u x)).val at lt
    change a.val ≤ (o.symm y).val at lo
    omega

theorem before_spec (t : α → Stage S) (u : β → V) (i : α) (y x : β) :
    meaning o G S (beforePart i y x) t u ↔ (o.symm (u y)).val < first o (part S (t i) (u x)) := by
  have hi := Nat.le_of_lt_succ (t i).isLt
  have hx := part_spec S hi (u x)
  obtain ⟨a,eq,mem,lower⟩ := first_spec o (show (part S (t i) (u x)).Nonempty from ⟨u x,hx.2⟩)
  simp only [beforePart,exVertex,meaning,aux_equals,extend]
  constructor
  · intro h
    by_contra! bad
    exact h ⟨o a,by simpa [eq,Fin.lt_def] using (Nat.not_lt.mpr bad),part_eq S hi hx.1 mem⟩
  · rintro h ⟨z,no,ez⟩
    have lo := lower (o.symm z) (by simpa using (ez ▸ (part_spec S hi z).2))
    exact no (lt_of_lt_of_le (show (o.symm (u y)).val < a.val by rwa [eq]) lo)

theorem pair_spec (p : Query Bool Bool) (i j v x : Term k) (ρ : Fin k → ℕ) (a b : Stage S) (c d : V)
    (ha : GraphQueries.read o G S i ρ = a) (hb : GraphQueries.read o G S j ρ = b)
    (hc : GraphQueries.read o G S v ρ = o.symm c) (hd : GraphQueries.read o G S x ρ = o.symm d) :
    Holds (pairTerm p i j v x) (words o G S) (words o G S).length ρ ↔
      meaning o G S p (fun q => if q then b else a) (fun q => if q then d else c) := by
  apply correct
  · intro z; cases z <;> assumption
  · intro z; cases z <;> assumption

theorem eq_spec (i a b : Term k) (ρ : Fin k → ℕ) (s : Stage S) (v w : V)
    (hi : GraphQueries.read o G S i ρ = s) (ha : GraphQueries.read o G S a ρ = o.symm v)
    (hb : GraphQueries.read o G S b ρ = o.symm w) :
    Holds (eqPart i a b) (words o G S) (words o G S).length ρ ↔ part S s v = part S s w :=
  (pair_spec o S _ i i a b ρ s s v w hi hi ha hb).trans (aux_equals o S ..)

theorem size_spec (i v : Term k) (ρ : Fin k → ℕ) (s : Stage S) (u : V)
    (hi : GraphQueries.read o G S i ρ = s) (hv : GraphQueries.read o G S v ρ = o.symm u) :
    GraphQueries.read o G S (blockSize i v) ρ = (part S s u).card := by
  classical
  have hs := Nat.le_of_lt_succ s.isLt
  have asFilter : (part S s u) = Finset.univ.filter (· ∈ part S s u) := by ext; simp
  rw [blockSize,asFilter,Finset.card_eq_sum_ones,Finset.sum_filter]
  apply vertex_sum
  intro w
  have q := eq_spec o S (lift i) (lift v) here (Fin.cases (o.symm w).val ρ) s u w
    (by simpa [GraphQueries.read] using hi) (by simpa [GraphQueries.read] using hv) rfl
  have e : part S s u = part S s w ↔ w ∈ part S s u :=
    ⟨fun e => e ▸ (part_spec S hs w).2,fun h => (part_eq S hs (part_spec S hs u).1 h).symm⟩
  simp only [Holds] at q
  simp only [GraphQueries.read,eval_positive,q,e]

end Lax528502Proofs.VertexScans
