import Lax528502Proofs.SatWindows
import Lax528502Proofs.RailNumbering
import Lax528502Proofs.MatrixRead

namespace Lax528502Proofs.SatOccurrences

open SatMarks SatWindows RailPaths RailNumbering Lax429075.CNF Lax429075.Satisfiability

abbrev slots (ts : List Tag) := ts.length+1

def occurs (ts : List Tag) (h i : ℕ) (b : Bool) :=
  ts ≠ [] ∧ (read ts h ≠ .clause ∨ Has (shift (read ts) (h+1)) i b)

def relation (ts : List Tag) : Occurs (slots ts) (slots ts) := fun h i => occurs ts h.val i.val

def instanceOfWord (w : Lax434930.PolynomialTime.Word) :=
  instanceOf (relation (parse w)) (by unfold slots; omega)

theorem tag_bound {ts : List Tag} {j : ℕ} {t : Tag} (ne : t ≠ .blank) (atJ : read ts j = t) :
    j < ts.length := by
  by_contra! ge
  exact ne (atJ.symm.trans (List.getD_eq_default ts .blank ge))

theorem end_bound {ts : List Tag} {h p i : ℕ} {b : Bool}
    (hit : MatchAt (shift (shift (read ts) (h+1)) p) i b) : h+1+(p+(i+2)) < ts.length :=
  tag_bound (by simp) hit.1

theorem finite_iff (ts : List Tag) : Satisfied (relation ts) ↔ ts ≠ [] ∧ ∃ ρ, Accepts (read ts) ρ := by
  constructor
  · rintro ⟨σ,ok⟩
    obtain ⟨_,non,_⟩ := ok 0
    let ρ : Assignment := fun i => if hi : i < slots ts then σ ⟨i,hi⟩ else false
    refine ⟨non,ρ,fun h head => ?_⟩
    have bound := tag_bound (by decide) head
    obtain ⟨i,_,good⟩ := ok ⟨h,Nat.lt_succ_of_lt bound⟩
    exact ⟨i,by simpa only [ρ,dif_pos i.isLt] using good.resolve_left (not_not_intro head)⟩
  · rintro ⟨non,ρ,ok⟩
    refine ⟨fun i => ρ i.val,fun h => ?_⟩
    by_cases head : read ts h.val = .clause
    · obtain ⟨i,hit⟩ := ok h.val head
      obtain ⟨p,start,quiet,m⟩ := hit
      have bound := end_bound m
      refine ⟨⟨i,by unfold slots; omega⟩,non,Or.inr ?_⟩
      exact ⟨p,start,quiet,m⟩
    · exact ⟨0,non,Or.inl head⟩

theorem routable_iff_sat (w : Lax434930.PolynomialTime.Word) :
    (instanceOfWord w).Routable ↔ w ∈ SAT := by
  classical
  rw [instanceOfWord,routable_iff,finite_iff]
  rcases parse_cases w with ⟨F,rfl,form⟩ | ⟨bad,impossible⟩
  · rw [form]
    have non : tape F ≠ [] := by simp [tape]
    constructor
    · rintro ⟨_,ρ,h⟩
      exact ⟨F,rfl,ρ,(accepts_tape F ρ).mp h⟩
    · rintro ⟨G,eq,ρ,good⟩
      have same : tape G = tape F := parse_cnf G ▸ (congrArg parse eq).trans (parse_cnf F)
      exact ⟨non,ρ,same ▸ (accepts_tape G ρ).mpr good⟩
  · rw [bad]
    exact iff_of_false (fun h => h.1 rfl) (fun ⟨F,e,_⟩ => impossible ⟨F,e⟩)

def high : Tag → ℕ
  | .literal _ => 1
  | _ => 0

def low : Tag → ℕ
  | .blank => 0
  | .clause => 1
  | .literal b => b.toNat

theorem native_length (ts : List Tag) : (native ts).length = ts.length*2 := by
  rw [native,List.length_map,MatrixRead.flat_length _ _ 2 (fun t _ => by cases t <;> rfl)]

theorem native_read (ts : List Tag) (j : ℕ) :
    (native ts).getD (2*j) 0 = high (read ts j) ∧ (native ts).getD (2*j+1) 0 = low (read ts j) := by
  induction ts generalizing j with
  | nil => exact ⟨rfl,rfl⟩
  | cons t ts ih =>
    cases j with
    | zero => cases t <;> exact ⟨rfl,rfl⟩
    | succ j =>
      have hi := ih j
      rw [show 2*(j+1)=(2*j+1)+1 by omega]
      cases t <;> exact hi

theorem head_iff (t : Tag) : high t=0 ∧ low t=1 ↔ t=.clause := by cases t <;> simp [high,low]
theorem blank_iff (t : Tag) : high t=0 ∧ low t=0 ↔ t=.blank := by cases t <;> simp [high,low]
theorem sign_iff (t : Tag) (b : Bool) : high t=1 ∧ low t=b.toNat ↔ t=.literal b := by
  cases t <;> cases b <;> simp [high,low]
theorem literal_iff (t : Tag) : high t=1 ↔ ∃ b, t=.literal b := by cases t <;> simp [high]

end Lax528502Proofs.SatOccurrences
