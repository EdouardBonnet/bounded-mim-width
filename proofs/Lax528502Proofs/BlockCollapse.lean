import Lax528502Proofs.BlockGrid
import Lax528502Proofs.MergeChecks

namespace Lax528502Proofs.BlockCollapse

open BlockGrid MergeChecks SequenceRelations

def group (t b : ℕ) := if b≤t then 0 else b
def representative {n : ℕ} (g : Grid n) (t : ℕ) (v : Fin n) := g.base (group t (g.block v))
def nextGroup (M t b : ℕ) := if b=0 then t+1 else if b+1=M then 0 else b+1
def prevGroup (M t b : ℕ) := if b=0 then M-1 else if b=t+1 then 0 else b-1

variable {n : ℕ} (g : Grid n) {G : SimpleGraph (Fin n)}

theorem base_inj : Function.Injective g.base := fun _ _ eq => Nat.eq_of_mul_eq_mul_left g.pos eq

theorem rel_iff (t : ℕ) (u v : Fin n) :
    relation (representative g t) u v ↔ group t (g.block u)=group t (g.block v) :=
  ⟨fun e => base_inj g e,congrArg g.base⟩

private theorem nearby {t a b : ℕ} (ha : a<g.M) (hb : b<g.M) (ne : group t a≠group t b)
    (arc : a=b ∨ g.Next a b ∨ g.Next b a) :
    group t b=nextGroup g.M t (group t a) ∨ group t b=prevGroup g.M t (group t a) := by
  unfold Grid.Next at arc
  unfold group at ne ⊢
  unfold nextGroup prevGroup
  by_cases first : a≤t <;> by_cases second : b≤t <;> simp only [first,second,if_true,if_false] at ne ⊢ <;>
    (try split_ifs) <;> omega

theorem degree (H : g.Band G) (t : ℕ) : degreeOK G.Adj (relation (representative g t)) := by
  intro a x y z ax ay az
  let c (u : Fin n) := group t (g.block u)
  have pair (u : Fin n) (h : mixed G.Adj (relation (representative g t)) a u) :
      c u=nextGroup g.M t (c a) ∨ c u=prevGroup g.M t (c a) := by
    obtain ⟨v,w,va,wu,edge⟩ := h.2.2
    have p := (rel_iff g t ..).mp va
    have q := (rel_iff g t ..).mp wu
    have ne : group t (g.block v)≠group t (g.block w) := fun e => h.1 ((rel_iff g t ..).mpr (p.symm.trans (e.trans q)))
    simpa only [c,← p,← q] using nearby g (g.block_lt v) (g.block_lt w) ne (H.near _ _ edge)
  have same : c x=c y ∨ c x=c z ∨ c y=c z := by have := pair x ax; have := pair y ay; have := pair z az; omega
  exact same.imp ((rel_iff g t ..).mpr) (fun p => p.imp ((rel_iff g t ..).mpr) ((rel_iff g t ..).mpr))

def steps (r : ℕ) := (List.range r).map fun j => (0,g.base (j+1))

theorem executed (H : g.Band G) (r : ℕ) (hr : r<g.M) :
    Certified G (representative g 0) (steps g r) (representative g r) := by
  induction r with
  | zero => exact Certified.nil (degree g H 0)
  | succ r ih =>
    have old := ih (by omega)
    have after : changeLabel (representative g r) 0 (g.base (r+1))=representative g (r+1) := by
      funext u
      change (if g.base (group r (g.block u))=g.base (r+1) then 0 else g.base (group r (g.block u)))=g.base (group (r+1) (g.block u))
      simp only [(base_inj g).eq_iff]
      unfold group
      by_cases le : g.block u≤r
      · simp [le,show g.block u≤r+1 by omega]
      · by_cases eq : g.block u=r+1
        · simp [eq]
        · simp [le,eq,show ¬g.block u≤r+1 by omega]
    let a := g.vertex 0 0 (by omega) g.pos
    let b := g.vertex (r+1) 0 hr g.pos
    have eA : representative g r a=0 := by simp [representative,group,a]
    have eB : representative g r b=g.base (r+1) := by simp [representative,group,b]
    have ne : 0≠g.base (r+1) := by rw [← g.base_zero]; exact fun e => (by omega : 0≠r+1) (base_inj g e)
    rw [steps,List.range_succ,List.map_append]
    exact old.append (Certified.one _ _ a b eA eB ne after (degree g H r) (degree g H (r+1)))

theorem finish : representative g (g.M-1)=fun _ => 0 := by
  funext u; have := g.block_lt u
  simp [representative,group,show g.block u≤g.M-1 by omega]

end Lax528502Proofs.BlockCollapse
