import Lax528502Proofs.BlockGeometry

namespace Lax528502Proofs.BlockGrid

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure Grid (n : ℕ) where
  m : ℕ
  M : ℕ
  wide : 2≤m
  many : 3≤M
  full : n=m*M

namespace Grid

variable {n : ℕ} (g : Grid n)
abbrev block (u : Fin n) := u.val/g.m
abbrev off (u : Fin n) := u.val%g.m
def base (b : ℕ) := g.m*b
theorem pos : 0<g.m := by have := g.wide; omega
theorem block_lt (u : Fin n) : g.block u<g.M := (Nat.div_lt_iff_lt_mul g.pos).mpr (by have := u.isLt; simpa [Nat.mul_comm,g.full] using this)
theorem off_lt (u : Fin n) : g.off u<g.m := Nat.mod_lt _ g.pos
theorem value (u : Fin n) : u.val=g.base (g.block u)+g.off u := (Nat.div_add_mod _ _).symm
@[simp] theorem base_zero : g.base 0=0 := Nat.mul_zero _
theorem base_next (j : ℕ) : g.base (j+1)=g.base j+g.m := Nat.mul_succ ..
theorem mono {b c : ℕ} (h : b≤c) : g.base b≤g.base c := Nat.mul_le_mul_left _ h
theorem coord_inj {u v : Fin n} (b : g.block u=g.block v) (q : g.off u=g.off v) : u=v :=
  Fin.ext (by rw [g.value u,g.value v,b,q])
def vertex (b q : ℕ) (hb : b<g.M) (hq : q<g.m) : Fin n :=
  ⟨g.base b+q,by have lim := g.mono hb; rw [g.base_next] at lim; change g.base b+q<n; have all : n=g.base g.M := g.full; omega⟩
@[simp] theorem block_vertex (b q hb hq) : g.block (g.vertex b q hb hq)=b := by
  change (g.m*b+q)/g.m=b; rw [Nat.mul_add_div g.pos,Nat.div_eq_of_lt hq,Nat.add_zero]
@[simp] theorem off_vertex (b q hb hq) : g.off (g.vertex b q hb hq)=q := by
  change (g.m*b+q)%g.m=q; rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hq]

def Next (b c : ℕ) := b+1=c ∨ b+1=g.M ∧ c=0

structure Band (G : SimpleGraph (Fin n)) : Prop where
  inside : ∀ u v, g.block u=g.block v → u≠v → G.Adj u v
  near : ∀ u v, G.Adj u v → g.block u=g.block v ∨ g.Next (g.block u) (g.block v) ∨ g.Next (g.block v) (g.block u)
  forward : ∀ u v, g.block v=g.block u+1 → (g.off u=0 ∧ g.off v≤1) ∨ (G.Adj u v ↔ g.off v≤g.off u)
  close : ∀ u v, g.block u+1=g.M → g.block v=0 → (G.Adj u v ↔ g.off v<g.off u)

private theorem before {u v : Fin n} (h : g.block u<g.block v) : u<v := by
  have ord := g.mono h
  rw [g.base_next] at ord
  have a := g.value u; have b := g.value v; have c := g.off_lt u
  change u.val<v.val; omega

private theorem same_adj {G : SimpleGraph (Fin n)} (H : BlockGeometry.Regular g.m G)
    (u v : Fin n) (lt : u<v) (eq : g.block u=g.block v) : G.Adj u v := by
  have a := g.value u; have b := g.value v
  rw [eq] at a
  have := g.off_lt v
  rcases H u v lt with ex|test
  · have dist := ex.2; omega
  · exact test.mpr (Or.inl (by omega))

private theorem near_ord {G : SimpleGraph (Fin n)} (H : BlockGeometry.Regular g.m G)
    (u v : Fin n) (lt : u<v) (edge : G.Adj u v) :
    g.block u=g.block v ∨ g.Next (g.block u) (g.block v) ∨ g.Next (g.block v) (g.block u) := by
  have a := g.value u; have b := g.value v
  have offA := g.off_lt u; have offB := g.off_lt v
  have bound := g.block_lt v
  have m := g.wide
  have sorted : g.block u≤g.block v := Nat.div_le_div_right lt.le
  by_cases close : g.block v≤g.block u+1
  · exact (eq_or_lt_of_le sorted).elim Or.inl (fun _ => Or.inr (Or.inl (Or.inl (by omega))))
  have apart := g.mono (by omega : g.block u+1+1≤g.block v)
  rw [g.base_next,g.base_next] at apart
  have mustWrap : n+u.val<v.val+g.m := by
    rcases H u v lt with ⟨zero,diff⟩|test
    · change g.off u=0 at zero; omega
    · exact (test.mp edge).resolve_left (by omega)
  have small : g.block u=0 := Nat.div_eq_of_lt (by have := v.isLt; omega)
  have last : g.block v+1=g.M := by
    by_contra ne
    have margin := g.mono (by omega : g.block v+1+1≤g.M)
    rw [g.base_next,g.base_next] at margin
    have all : n=g.base g.M := g.full; omega
  exact Or.inr (Or.inr (Or.inr ⟨last,small⟩))

theorem band {G : SimpleGraph (Fin n)} (H : BlockGeometry.Regular g.m G) : g.Band G where
  inside u v eq ne := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact g.same_adj H u v lt eq
    · exact (g.same_adj H v u gt eq.symm).symm
  near u v edge := by
    rcases lt_or_gt_of_ne edge.ne with lt|gt
    · exact g.near_ord H u v lt edge
    · rcases g.near_ord H v u gt edge.symm with eq|next|prev
      · exact Or.inl eq.symm
      · exact Or.inr (Or.inr next)
      · exact Or.inr (Or.inl prev)
  forward u v step := by
    have a := g.value u; have b := g.value v
    have qa := g.off_lt u; have qb := g.off_lt v
    rw [step,g.base_next] at b
    have order := g.before (by omega : g.block u<g.block v)
    have span := g.mono g.many
    have all : n=g.base g.M := g.full
    have base3 : g.base 3=g.m+g.m+g.m := by simp [base,Nat.mul_succ]
    rw [base3] at span
    rcases H u v order with ⟨z,d⟩|test
    · change g.off u=0 at z; exact Or.inl ⟨z,by omega⟩
    · right; rw [test]; omega
  close u v last first := by
    have a := g.value u; have b := g.value v
    have qa := g.off_lt u; have qb := g.off_lt v
    have m := g.wide; have M := g.many
    have all : n=g.base (g.block u)+g.m :=
      g.full.trans ((congrArg g.base last.symm).trans (g.base_next _))
    have span := g.mono (by omega : 2≤g.block u)
    have base2 : g.base 2=g.m+g.m := by simp [base,Nat.mul_succ]
    rw [base2] at span
    rw [first,g.base_zero,Nat.zero_add] at b
    have order := g.before (by omega : g.block v<g.block u)
    rcases H v u order with ⟨z,d⟩|test
    · change g.off v=0 at z; omega
    · rw [G.adj_comm,test]; omega

end Grid
end Lax528502Proofs.BlockGrid
