import Lax528502Proofs.BlockPrefixes
import Lax528502Proofs.BlockCollapse

namespace Lax528502Proofs.BlockGrowth

open BlockGrid BlockPrefixes MergeChecks

variable {n : ℕ} (g : Grid n) {G : SimpleGraph (Fin n)}

def widths (s b c : ℕ) := s+(if b≤c then 1 else 0)
abbrev state (s b : ℕ) := representative g (widths s b)
abbrev uniform (s : ℕ) := representative g (fun _ => s)

private theorem balanced (s b : ℕ) (hs : 0<s) : Balanced g (widths s b) where
  positive i := by unfold widths; split_ifs <;> omega
  forward i := by unfold widths; split_ifs <;> omega
  close i _ := by unfold widths; split_ifs <;> omega

theorem at_start (s : ℕ) : state g s g.M=uniform g s := by
  funext u
  simp only [state,uniform,representative,widths,if_neg (Nat.not_le_of_lt (g.block_lt u)),Nat.add_zero]

theorem at_end (s : ℕ) : state g s 0=uniform g (s+1) := by
  funext u; simp [state,uniform,representative,widths]

theorem initial : uniform g 1=Fin.val := by
  funext u
  have eq : offset 1 (g.off u)=g.off u := by unfold offset; split_ifs <;> omega
  exact (congrArg (g.base (g.block u)+·) eq).trans (g.value u).symm

theorem whole : uniform g g.m=BlockCollapse.representative g 0 := by
  funext u
  simp only [uniform,representative,offset,if_pos (g.off_lt u),Nat.add_zero,BlockCollapse.representative,BlockCollapse.group]
  split_ifs with h
  · have zero : g.block u=0 := by omega
    rw [zero]
  · rfl

private theorem advance (s b : ℕ) (hs : 0<s) (bound : s<g.m) :
    changeLabel (state g s (b+1)) (g.base b) (g.base b+s)=state g s b := by
  funext u
  by_cases same : g.block u=b
  · simp only [changeLabel,state,representative,same,widths,Nat.not_succ_le_self,Nat.le_refl,if_true,if_false,Nat.add_zero,offset,Nat.add_right_inj]
    split_ifs <;> omega
  · have fixed : state g s (b+1) u=state g s b u := by
      simp only [state,representative,widths,show b+1≤g.block u ↔ b≤g.block u by omega]
    have ne : state g s (b+1) u≠g.base b+s := by
      intro hit
      have coord := congrArg (· / g.m) hit
      rw [quotient] at coord
      change g.block u=(g.m*b+s)/g.m at coord
      rw [Nat.mul_add_div g.pos,Nat.div_eq_of_lt bound,Nat.add_zero] at coord
      exact same coord
    unfold changeLabel; rw [if_neg ne,fixed]

def row (s b : ℕ) := (List.range b).reverse.map fun c => (g.base c,g.base c+s)

theorem row_cert (H : g.Band G) (s : ℕ) (hs : 0<s) (bound : s<g.m) (b : ℕ) (hb : b≤g.M) :
    Certified G (state g s b) (row g s b) (state g s 0) := by
  induction b with
  | zero => exact Certified.nil (degree g _ H (balanced g s 0 hs))
  | succ b ih =>
    have rest := ih (by omega)
    let a := g.vertex b 0 hb g.pos
    let d := g.vertex b s hb bound
    have old : state g s (b+1) a=g.base b := by simp [state,representative,a,widths,offset,hs]
    have newPart : state g s (b+1) d=g.base b+s := by simp [state,representative,d,widths,offset]
    have ne : g.base b≠g.base b+s := by omega
    have head := Certified.one _ _ a d old newPart ne (advance g s b hs bound)
      (degree g _ H (balanced g s (b+1) hs)) (degree g _ H (balanced g s b hs))
    rw [row,List.range_succ,List.reverse_append,List.map_append]
    exact head.append rest

def rows (r : ℕ) := (List.range r).flatMap fun j => row g (j+1) g.M

theorem rows_cert (H : g.Band G) (r : ℕ) (bounds : r<g.m) :
    Certified G Fin.val (rows g r) (uniform g (r+1)) := by
  induction r with
  | zero =>
    rw [initial]
    have h := degree g _ H (balanced g 1 g.M (by omega))
    change SequenceRelations.degreeOK G.Adj (relation (state g 1 g.M)) at h
    rw [at_start,initial] at h
    exact Certified.nil h
  | succ r ih =>
    have completed := ih (by omega)
    have work := row_cert g H (r+1) (by omega) bounds g.M le_rfl
    rw [at_start,at_end] at work
    rw [rows,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    exact completed.append work

theorem entire (H : g.Band G) : Certified G Fin.val (Lax528502.CliqueConstruction.merges g.m g.M) (fun _ => 0) := by
  have wide := g.wide; have many := g.many
  have A := rows_cert g H (g.m-1) (by omega)
  rw [show g.m-1+1=g.m by omega,whole] at A
  have B := BlockCollapse.executed g H (g.M-1) (by omega)
  rw [BlockCollapse.finish] at B
  simpa only [Lax528502.CliqueConstruction.merges,rows,row,BlockCollapse.steps,Grid.base,Nat.add_assoc] using A.append B

end Lax528502Proofs.BlockGrowth
