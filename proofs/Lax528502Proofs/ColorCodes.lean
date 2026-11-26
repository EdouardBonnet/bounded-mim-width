import Lax528502Proofs.ColorProfiles
import Mathlib.Data.List.GetD

namespace Lax528502Proofs.ColorCodes

open ColorProfiles

def digit (b a i : ℕ) := a/b^i%b

def pack (b : ℕ) : (k : ℕ) → (Fin k → ℕ) → ℕ
  | 0,_ => 0
  | k+1,f => f 0+b*pack b k (fun i => f i.succ)

theorem pack_lt {b : ℕ} (_positive : 0<b) (k : ℕ) (f : Fin k → ℕ) (small : ∀ i, f i<b) :
    pack b k f<b^k := by
  induction k with
  | zero => simp [pack]
  | succ k ih =>
    have limit := ih (fun i => f i.succ) (fun i => small i.succ)
    calc pack b (k+1) f < b*(pack b k (fun i => f i.succ)+1) := by
           rw [pack,Nat.mul_succ]; have := small 0; omega
         _ ≤ b*b^k := Nat.mul_le_mul_left _ limit
         _ = _ := (pow_succ' ..).symm

theorem digit_pack {b : ℕ} (positive : 0<b) (k : ℕ) (f : Fin k → ℕ) (small : ∀ i, f i<b) (i : Fin k) :
    digit b (pack b k f) i.val=f i := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [digit,pack,Nat.mod_eq_of_lt (small 0)]
    · change (f 0+b*pack b k (fun j => f j.succ))/b^(j.val+1)%b=f j.succ
      rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ positive,Nat.div_eq_of_lt (small 0),Nat.zero_add]
      exact ih _ (fun j => small j.succ) j

def vertices (n w a : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun v => ∃ j : Fin w, digit (n+1) a j.val=v.val+1

@[simp] theorem mem_vertices {n w a : ℕ} (v : Fin n) : v∈vertices n w a ↔ ∃ j : Fin w, digit (n+1) a j.val=v.val+1 := by
  simp [vertices]

theorem atMost (n w a : ℕ) : (vertices n w a).card≤w := by
  classical
  choose slot eq using fun v : vertices n w a => (mem_vertices v.val).mp v.property
  have inject : Function.Injective slot := by
    intro v u h
    apply Subtype.ext; apply Fin.ext
    have same := (eq v).symm.trans ((congrArg (fun j : Fin w => digit (n+1) a j.val) h).trans (eq u))
    omega
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective slot inject

theorem encodeSet {n w : ℕ} (S : Finset (Fin n)) (bound : S.card≤w) :
    ∃ a<(n+1)^w, vertices n w a=S := by
  classical
  let vs := S.toList.map fun v => v.val+1
  have len : vs.length=S.card := by simp [vs]
  have entry (j : Fin vs.length) : ∃ v∈S, vs.get j=v.val+1 := by
    obtain ⟨v,mem,eq⟩ := List.mem_map.mp (List.get_mem vs j)
    exact ⟨v,Finset.mem_toList.mp mem,eq.symm⟩
  let f (j : Fin w) := vs.getD j.val 0
  have small (j : Fin w) : f j<n+1 := by
    by_cases jIn : j.val<vs.length
    · obtain ⟨v,_,eq⟩ := entry ⟨j.val,jIn⟩
      have e : f j=v.val+1 := (List.getD_eq_get vs 0 ⟨j.val,jIn⟩).trans eq
      rw [e]; exact Nat.succ_lt_succ v.isLt
    · change vs.getD j.val 0 < n+1
      rw [List.getD_eq_default _ _ (Nat.le_of_not_gt jIn)]; omega
  refine ⟨pack (n+1) w f,pack_lt (by omega) _ _ small,?_⟩
  ext v; rw [mem_vertices]
  constructor
  · rintro ⟨j,hit⟩
    rw [digit_pack (by omega) _ _ small] at hit
    by_cases lim : j.val<vs.length
    · obtain ⟨u,member,eq⟩ := entry ⟨j.val,lim⟩
      have e := ((List.getD_eq_get vs 0 ⟨j.val,lim⟩).trans eq).symm.trans hit
      exact (Fin.ext (Nat.succ.inj e) : u=v) ▸ member
    · change vs.getD j.val 0=v.val+1 at hit
      rw [List.getD_eq_default _ _ (Nat.le_of_not_gt lim)] at hit; omega
  · intro member
    have hit : v.val+1∈vs := List.mem_map.mpr ⟨v,Finset.mem_toList.mpr member,rfl⟩
    obtain ⟨i,hi,atI⟩ := List.mem_iff_getElem.mp hit
    let j : Fin w := ⟨i,hi.trans_le (len ▸ bound)⟩
    exact ⟨j,(digit_pack (by omega) _ _ small j).trans ((List.getD_eq_getElem _ _ hi).trans atI)⟩

def count (n w k : ℕ) := ((n+1)^w)^k
def family (n w k a : ℕ) (c : Fin k) := vertices n w (digit ((n+1)^w) a c.val)

theorem encodeFamily {n w k : ℕ} (S : Family (Fin n) k) (bounds : ∀ c, (S c).card≤w) :
    ∃ a<count n w k, family n w k a=S := by
  choose r lim eq using fun c => encodeSet (S c) (bounds c)
  have pos : 0<(n+1)^w := by positivity
  refine ⟨pack _ k r,pack_lt pos _ _ lim,?_⟩
  funext c; rw [family,digit_pack pos k r lim c,eq]

end Lax528502Proofs.ColorCodes
