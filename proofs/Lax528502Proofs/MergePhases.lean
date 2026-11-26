import Lax528502.CliqueConstruction

namespace Lax528502Proofs.MergePhases

open Lax528502.CliqueConstruction

abbrev Pair := ℕ × ℕ
def early (m M : ℕ) : List Pair := (List.range (m-1)).flatMap fun j =>
  (List.range M).reverse.map fun i => (m*i,m*i+j+1)
def late (m M : ℕ) : List Pair := (List.range (M-1)).map fun i => (0,m*(i+1))
def moved (xs : List Pair) (v : ℕ) := ∃ e∈xs, e.2=v

private theorem tail_closed {xs : List Pair} {a : Pair} {v : ℕ} (h : ¬moved (a::xs) v) : ¬moved xs v :=
  fun ⟨e,mem,eq⟩ => h ⟨e,List.mem_cons_of_mem _ mem,eq⟩

theorem stable (xs : List Pair) (v : ℕ) (unchanged : ¬moved xs v) : representative xs v=v := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    have ne : v≠e.2 := fun eq => unchanged ⟨e,List.mem_cons_self,eq.symm⟩
    change representative xs (if v=e.2 then e.1 else v)=_
    rw [if_neg ne]; exact ih (tail_closed unchanged)

def Safe (xs : List Pair) (dest : ℕ → ℕ) := ∀ e∈xs, e.1=dest e.2 ∧ ¬moved xs e.1

theorem restrict {xs ys : List Pair} {dest : ℕ → ℕ} (h : Safe xs dest) (subset : ys⊆xs) : Safe ys dest := by
  intro e mem
  obtain ⟨eq,free⟩ := h e (subset mem)
  exact ⟨eq,fun ⟨a,ha,hit⟩ => free ⟨a,subset ha,hit⟩⟩

theorem changed (xs : List Pair) (dest : ℕ → ℕ) (safe : Safe xs dest) (v : ℕ) (hit : moved xs v) :
    representative xs v=dest v := by
  induction xs with
  | nil => obtain ⟨e,h,_⟩ := hit; cases h
  | cons e xs ih =>
    change representative xs (if v=e.2 then e.1 else v)=_
    obtain ⟨value,free⟩ := safe e List.mem_cons_self
    by_cases found : v=e.2
    · rw [if_pos found,stable xs _ (tail_closed free),value,found]
    · rw [if_neg found]
      apply ih (restrict safe (List.subset_cons_self e xs))
      obtain ⟨a,mem,atA⟩ := hit
      rcases List.mem_cons.mp mem with rfl|mem
      · exact False.elim (found atA.symm)
      · exact ⟨a,mem,atA⟩

open scoped Classical in
theorem evaluate (xs : List Pair) (dest : ℕ → ℕ) (safe : Safe xs dest) (v : ℕ) :
    representative xs v=if moved xs v then dest v else v := by
  split_ifs with h
  · exact changed xs dest safe v h
  · exact stable xs v h

theorem early_shape {m M : ℕ} {e : Pair} (mem : e∈early m M) :
    ∃ c s, 0<s ∧ s<m ∧ e=(m*c,m*c+s) := by
  obtain ⟨j,hj,rest⟩ := List.mem_flatMap.mp mem
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp rest
  have := List.mem_range.mp hj
  exact ⟨c,j+1,by omega,by omega,by simp [Nat.add_assoc]⟩

theorem early_safe {m : ℕ} (M : ℕ) (pos : 0<m) : Safe (early m M) (fun v => m*(v/m)) := by
  intro e mem
  obtain ⟨c,s,nonzero,bound,rfl⟩ := early_shape mem
  refine ⟨by simp [Nat.mul_add_div pos,Nat.div_eq_of_lt bound],?_⟩
  rintro ⟨a,ha,hit⟩
  obtain ⟨b,r,hr,lim,rfl⟩ := early_shape ha
  change m*b+r=m*c at hit
  have h := congrArg (· % m) hit
  simp [Nat.add_mod,Nat.mod_eq_of_lt lim] at h
  omega

theorem late_safe {m : ℕ} (M : ℕ) (pos : 0<m) : Safe (late m M) (fun _ => 0) := by
  intro e mem
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
  refine ⟨rfl,?_⟩
  rintro ⟨a,hit,atZero⟩
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hit
  exact (Nat.mul_pos pos (Nat.succ_pos j)).ne' atZero

theorem phases (m M i v : ℕ) :
    representative ((merges m M).take i) v =
      representative ((late m M).take (i-(early m M).length)) (representative ((early m M).take i) v) := by
  change representative (((early m M)++(late m M)).take i) v=_
  rw [List.take_append,representative,List.foldl_append]; rfl

end Lax528502Proofs.MergePhases
