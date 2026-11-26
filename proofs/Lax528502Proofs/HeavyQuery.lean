import Lax528502Proofs.BagTape

namespace Lax528502Proofs.HeavyQuery

open Lax528502 Lax528502.AuxiliaryTree Lax228581.TwinWidth
open Lax528502Proofs.CountingTerms Lax528502Proofs.CountingLogic Lax528502Proofs.BagTape
open Lax528502Proofs.TupleWitness Lax528502Proofs.StageMarks

variable {V : Type} {k : ℕ}

def every (n : Term k) (test : Term (k+1)) := 1-someBelow n (1-test)

theorem holds_every (xs : List ℕ) (N : ℕ) (ρ : Fin k → ℕ) (n : Term k) (test : Term (k+1))
    (h : n.eval xs N ρ ≤ N) : Holds (every n test) xs N ρ ↔ ∀ j < n.eval xs N ρ, Holds test xs N (Fin.cases j ρ) := by
  classical
  simp only [every,holds_not,holds_below _ _ _ _ _ h,not_exists,not_and,not_not]

def neighborDigit (p u z j : Term k) :=
  let d := digitAt z j
  (orderSize-d) * (support p d * adjacent d u)

def distinctDigits (z i j : Term k) :=
  let a := digitAt z i
  let b := digitAt z j
  equal i j + ((1-equal a b) * (1-adjacent a b))

def witness (p u z : Term k) := (every tupleSize (neighborDigit (lift p) (lift u) (lift z) here)) *
  (every tupleSize (every tupleSize (distinctDigits (lift (lift z)) (lift here) here)))

def heavyTest (p u : Term k) := (1-support p u) * (someBelow .domain (witness (lift p) (lift u) here))

variable [Fintype V] [DecidableEq V] {n : ℕ} (o : Fin n ≃ V) {G : SimpleGraph V}
variable (S : PartitionSequence G 2) (t : ℕ)

abbrev Yes (e : Term k) (ρ : Fin k → ℕ) := Holds e (data o S t) (domain n t) ρ

theorem neighbor_spec (p u z j : Term k) (ρ : Fin k → ℕ)
    {s : AuxiliaryTree.Tree V} (mark : (rootMarks o S)[ev o S t p ρ]? = some (some s))
    (v : V) (uv : ev o S t u ρ = o.symm v) (bound : ev o S t j ρ < tupleLength t) :
    Yes o S t (neighborDigit p u z j) ρ ↔ ∃ a : Fin n, digit (n+2) (ev o S t z ρ) (ev o S t j ρ) = a.val ∧
      o a ∈ s.support ∧ G.Adj (o a) v := by
  let d := digit (n+2) (ev o S t z ρ) (ev o S t j ρ)
  have val : ev o S t (digitAt z j) ρ = d := digit_value o S t z j ρ (bound.trans_le (Nat.le_add_right ..))
  change Holds _ _ _ _ ↔ _
  simp only [neighborDigit,holds_and,holds_lt]
  change (ev o S t (digitAt z j) ρ < n ∧ _ ∧ _) ↔ _
  rw [val]
  have inside (a : Fin n) (ha : d = a.val) := (support_spec' o S t p (digitAt z j) ρ (o a)
    (by simpa using val.trans ha)).trans (below_iff o S mark (o a))
  have edge (a : Fin n) (ha : d = a.val) := adj_spec o S t (digitAt z j) u ρ a (o.symm v) (val.trans ha) uv
  constructor
  · rintro ⟨hn,hx,ad⟩
    let a : Fin n := ⟨d,hn⟩
    exact ⟨a,rfl,(inside a rfl).mp hx,by simpa using (edge a rfl).mp ad⟩
  · rintro ⟨a,ha,hx,ad⟩
    exact ⟨(ha : d = a.val).trans_lt a.isLt,(inside a ha).mpr hx,(edge a ha).mpr (by simpa using ad)⟩

theorem distinct_spec (z i j : Term k) (ρ : Fin k → ℕ) (bi : ev o S t i ρ < tupleLength t)
    (bj : ev o S t j ρ < tupleLength t) (a b : Fin n)
    (ha : digit (n+2) (ev o S t z ρ) (ev o S t i ρ) = a.val)
    (hb : digit (n+2) (ev o S t z ρ) (ev o S t j ρ) = b.val) :
    Yes o S t (distinctDigits z i j) ρ ↔ ev o S t i ρ = ev o S t j ρ ∨ (a ≠ b ∧ ¬ G.Adj (o a) (o b)) := by
  have va := (digit_value o S t z i ρ (bi.trans_le (Nat.le_add_right ..))).trans ha
  have vb := (digit_value o S t z j ρ (bj.trans_le (Nat.le_add_right ..))).trans hb
  have edge := adj_spec o S t (digitAt z i) (digitAt z j) ρ a b va vb
  simp only [Yes,distinctDigits,holds_or,holds_and,holds_not,holds_equal,edge]
  change _ ∨ (¬ ev o S t (digitAt z i) ρ = ev o S t (digitAt z j) ρ ∧ _) ↔ _
  rw [va,vb,Fin.val_inj]

theorem witness_spec (p u z : Term k) (ρ : Fin k → ℕ) {s : AuxiliaryTree.Tree V}
    (mark : (rootMarks o S)[ev o S t p ρ]? = some (some s)) (v : V) (uv : ev o S t u ρ = o.symm v) :
    Yes o S t (witness p u z) ρ ↔ ∃ f : Fin (tupleLength t) → Fin n,
      (∀ j : Fin (tupleLength t), digit (n+2) (ev o S t z ρ) j = f j) ∧ Valid o G s.support v f := by
  classical
  let m := tupleLength t
  let d (j : Fin m) := digit (n+2) (ev o S t z ρ) j
  have bound {h : ℕ} (η : Fin h → ℕ) : (tupleSize : Term h).eval (data o S t) (domain n t) η ≤ domain n t :=
    (Nat.le_add_right (tupleLength t) 6).trans (rounds_fit n t).le
  let η (j : Fin m) := (Fin.cases j.val ρ : Fin (k+1) → ℕ)
  have one (j : Fin m) :
      Yes o S t (neighborDigit (lift p) (lift u) (lift z) here) (η j) ↔
        ∃ a : Fin n, d j = a.val ∧ o a ∈ s.support ∧ G.Adj (o a) v := by
    have h := neighbor_spec o S t (lift p) (lift u) (lift z) here (η j) (s := s)
      (by simpa only [ev,η,eval_lift] using mark) v (by simpa only [ev,η,eval_lift] using uv) j.isLt
    simpa only [η,ev,eval_lift,eval_here,d] using h
  have two (i j : Fin m) (a b : Fin n) (ai : d i = a.val) (bj : d j = b.val) :
      Yes o S t (distinctDigits (lift (lift z)) (lift here) here) (Fin.cases j.val (η i)) ↔
        i = j ∨ a ≠ b ∧ ¬ G.Adj (o a) (o b) := by
    have h := distinct_spec (k := k+2) o S t (lift (lift z)) (lift here) here (Fin.cases j.val (η i))
      (by simpa only [ev,η,eval_lift,eval_here] using i.isLt) (by simpa only [ev,eval_here] using j.isLt) a b
      (by simpa only [ev,η,eval_lift,eval_here,d] using ai) (by simpa only [ev,η,eval_lift,eval_here,d] using bj)
    simpa only [ev,η,eval_lift,eval_here,Fin.val_inj] using h
  simp only [Yes,witness,holds_and,holds_every _ _ _ _ _ (bound _)]
  constructor
  · rintro ⟨singles,pairs⟩
    have choice (j : Fin m) := (one j).mp (singles j j.isLt)
    choose f coords props using choice
    refine ⟨f,coords,props,fun i j ne => ?_⟩
    exact ((two i j (f i) (f j) (coords i) (coords j)).mp (pairs i i.isLt j j.isLt)).resolve_left ne
  · rintro ⟨f,coords,props,apart⟩
    refine ⟨fun j hj => (one ⟨j,hj⟩).mpr ⟨_,coords _,props _⟩,?_⟩
    intro i hi j hj
    let a : Fin m := ⟨i,hi⟩
    let b : Fin m := ⟨j,hj⟩
    apply (two a b (f a) (f b) (coords a) (coords b)).mpr
    by_cases e : a = b
    · exact .inl e
    · exact .inr (apart a b e)

theorem heavy_spec (p u : Term k) (ρ : Fin k → ℕ) {s : AuxiliaryTree.Tree V}
    (mark : (rootMarks o S)[ev o S t p ρ]? = some (some s)) (v : V) (uv : ev o S t u ρ = o.symm v) :
    Yes o S t (heavyTest p u) ρ ↔ v ∈ ChainCuts.heavy G s.support (4*(t-1)) := by
  have supp := (support_spec' o S t p u ρ v uv).trans (below_iff o S mark v)
  rw [TupleWitness.heavy_codes o G s.support v _ (domain n t) (tuple_fits n t)]
  change Holds ((1-support p u) * (someBelow .domain (witness (lift p) (lift u) here))) _ _ _ ↔ _
  rw [holds_and,holds_not,supp,holds_below (data o S t) (domain n t) _ .domain ρ le_rfl]
  apply and_congr_right
  intro _
  apply exists_congr
  intro z
  apply and_congr_right
  intro _
  have h := witness_spec (k := k+1) o S t (lift p) (lift u) here (Fin.cases z ρ)
    (by simpa only [ev,eval_lift] using mark) v (by simpa only [ev,eval_lift] using uv)
  simpa only [ev,eval_here,tupleLength] using h

end Lax528502Proofs.HeavyQuery
