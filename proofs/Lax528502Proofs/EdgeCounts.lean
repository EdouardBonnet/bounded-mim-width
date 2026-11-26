import Lax528502Proofs.BoundaryConnectivity
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace Lax528502Proofs.EdgeCounts

open BoundaryConnectivity
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def rectangle (E : Edges V) (S T : Finset V) := ∑ u∈S, ∑ v∈T, if E u v then 1 else 0
def marked (G : SimpleGraph V) (M : Finset V) : Edges V := fun u v => G.Adj u v ∧ (u∈M ∨ v∈M)

theorem expansion (E : Edges V) (S T : Finset V) :
    rectangle E S T=∑ u, ∑ v, if u∈S ∧ v∈T ∧ E u v then 1 else 0 := by
  classical
  calc
    rectangle E S T = rectangle E (Finset.univ.filter (·∈S)) (Finset.univ.filter (·∈T)) := by simp
    _ = _ := by
      simp only [rectangle,Finset.sum_filter]
      apply Finset.sum_congr rfl; intro u _
      by_cases a : u∈S
      · simp only [a,if_true,true_and]
        apply Finset.sum_congr rfl; intro v _; by_cases b : v∈T <;> simp [b]
      · simp [a]

theorem bound (E : Edges V) (S T : Finset V) : rectangle E S T≤Fintype.card V*Fintype.card V := by
  classical
  rw [expansion]
  calc
    _ ≤ ∑ _u : V, ∑ _v : V, 1 := by
      apply Finset.sum_le_sum; intro u _; apply Finset.sum_le_sum; intro v _; split_ifs <;> omega
    _ = _ := by simp

omit [Fintype V] in
theorem leftUnion (E : Edges V) {S R : Finset V} (apart : Disjoint S R) (T : Finset V) :
    rectangle E (S∪R) T=rectangle E S T+rectangle E R T := Finset.sum_union apart

omit [Fintype V] in
theorem rightUnion (E : Edges V) (S : Finset V) {R T : Finset V} (apart : Disjoint R T) :
    rectangle E S (R∪T)=rectangle E S R+rectangle E S T := by
  classical
  simp only [rectangle,Finset.sum_union apart,Finset.sum_add_distrib]

omit [Fintype V] [DecidableEq V] in
theorem swap {E : Edges V} (sym : ∀ u v, E u v ↔ E v u) (S T : Finset V) : rectangle E S T=rectangle E T S := by
  classical
  unfold rectangle; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => if_congr (sym u v) rfl rfl

theorem sdiff (G : SimpleGraph V) (M S T : Finset V) :
    rectangle (marked G M) S T=rectangle G.Adj (S∩M) T+rectangle G.Adj (S\M) (T∩M) := by
  classical
  simp only [expansion,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro v _
  simp only [marked,Finset.mem_inter,Finset.mem_sdiff]
  by_cases a : u∈S <;> by_cases b : v∈T <;> by_cases c : u∈M <;> by_cases d : v∈M <;>
    by_cases e : G.Adj u v <;> simp [a,b,c,d,e]

theorem markPartition (G : SimpleGraph V) (M U : Finset V) :
    rectangle G.Adj U U=rectangle G.Adj (U\M) (U\M)+rectangle (marked G M) U U := by
  classical
  simp only [expansion,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro v _
  simp only [marked,Finset.mem_sdiff]
  by_cases a : u∈U <;> by_cases b : v∈U <;> by_cases c : u∈M <;> by_cases d : v∈M <;>
    by_cases e : G.Adj u v <;> simp [a,b,c,d,e]

theorem union (G : SimpleGraph V) (M : Finset V) {S T : Finset V} (apart : Disjoint S T) :
    rectangle (marked G M) (S∪T) (S∪T) =
    rectangle (marked G M) S S + rectangle (marked G M) T T +
    2*(rectangle G.Adj (S∩M) T+rectangle G.Adj (S\M) (T∩M)) := by
  rw [leftUnion _ apart,rightUnion _ S apart,rightUnion _ T apart]
  rw [swap (E := marked G M) (fun a b => and_congr (G.adj_comm a b) or_comm) T S,sdiff G M S T]
  omega

omit [Fintype V] [DecidableEq V] in
theorem zero {G : SimpleGraph V} {S T : Finset V} (none : ∀ u∈S, ∀ v∈T, ¬G.Adj u v) : rectangle G.Adj S T=0 := by
  classical
  unfold rectangle; apply Finset.sum_eq_zero; intro u hu
  exact Finset.sum_eq_zero fun v hv => if_neg (none u hu v hv)

end Lax528502Proofs.EdgeCounts
