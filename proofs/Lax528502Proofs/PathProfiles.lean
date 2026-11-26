import Lax528502Proofs.PathDegrees
import Lax528502Proofs.DominationProfiles

namespace Lax528502Proofs.PathProfiles

open Lax528502.MimWidth ColorCodes Representatives PathDegrees
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n))
abbrev Sets (n : ℕ) := Finset (Fin n)

def test (A X Y E R : Sets n) :=
  DegreeProfiles.Same G 3 A X R ∧
  (∀ v∈R, DegreeProfiles.count G R v+DegreeProfiles.count G Y v≤2) ∧
  (∀ v∈E, v∈R ∧ DegreeProfiles.count G R v+DegreeProfiles.count G Y v≤1)

theorem replace {A S T X Y : Sets n} (inside : S⊆A) (outside : T⊆Aᶜ)
    (hx : DegreeProfiles.Same G 3 A X S) (hy : DegreeProfiles.Same G 3 Aᶜ Y T)
    (sol : degrees G (S∪T)) :
    ∃ E : Sets n, E.card≤1 ∧ test G A X Y E S ∧ ∀ R⊆A, test G A X Y E R → degrees G (R∪T) := by
  classical
  have dis {P : Sets n} (h : P⊆A) : Disjoint P T :=
    Finset.disjoint_left.mpr (fun v pv tv => Finset.mem_compl.mp (outside tv) (h pv))
  have atS {v : Fin n} (h : v∈A) := hy v (by simpa using h)
  have atT {v : Fin n} (h : v∈T) := hx v (Finset.mem_compl.mp (outside h))
  obtain ⟨upper,e,es,low⟩ := sol
  let E := {e}∩S
  have card : E.card≤1 := (Finset.card_le_card Finset.inter_subset_left).trans_eq (Finset.card_singleton e)
  have same {v : Fin n} (h : v∈S) : DegreeProfiles.count G Y v=DegreeProfiles.count G T v := by
    have eq := atS (inside h); have lim := upper v (Finset.mem_union_left _ h)
    rw [DegreeProfiles.add G v (dis inside)] at lim; omega
  refine ⟨E,card,⟨hx,?_,?_⟩,?_⟩
  · intro v vS; rw [same vS,← DegreeProfiles.add G v (dis inside)]; exact upper _ (Finset.mem_union_left _ vS)
  · intro v mem; obtain ⟨eq,vS⟩ := Finset.mem_inter.mp mem; obtain rfl := Finset.mem_singleton.mp eq
    exact ⟨vS,by rw [same vS,← DegreeProfiles.add G v (dis inside)]; exact low⟩
  · rintro R hR ⟨sameX,bounded,last⟩
    have right {v : Fin n} (vt : v∈T) : DegreeProfiles.count G R v=DegreeProfiles.count G S v := by
      have a := sameX v (Finset.mem_compl.mp (outside vt)); have b := atT vt
      have h := upper v (Finset.mem_union_right _ vt); rw [DegreeProfiles.add G _ (dis inside)] at h
      omega
    have left {v : Fin n} (vr : v∈R) : DegreeProfiles.count G Y v=DegreeProfiles.count G T v := by
      have a := atS (hR vr); have b := bounded v vr; omega
    constructor
    · intro v mem; rw [DegreeProfiles.add G _ (dis hR)]
      rcases Finset.mem_union.mp mem with vr|vt
      · rw [← left vr]; exact bounded v vr
      · rw [right vt,← DegreeProfiles.add G _ (dis inside)]; exact upper _ (Finset.mem_union_right _ vt)
    · rcases Finset.mem_union.mp es with se|te
      · obtain ⟨vr,cap⟩ := last e (Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _,se⟩)
        exact ⟨e,Finset.mem_union_left _ vr,by rw [DegreeProfiles.add G _ (dis hR),← left vr]; exact cap⟩
      · exact ⟨e,Finset.mem_union_right _ te,by rw [DegreeProfiles.add G _ (dis hR),right te,← DegreeProfiles.add G _ (dis inside)]; exact low⟩

noncomputable def system (w : ℕ) : System G w where
  feasible := degrees G
  score := Finset.card
  extend := fun a b h => by rw [Finset.card_union_of_disjoint a,Finset.card_union_of_disjoint b]; omega
  labels := ColorCodes.count n (3*w+1) 3
  eligible A q := let f := family n (3*w+1) 3 q
                  test G A (f 0) (f 1) (f 2)
  classify := by
    intro A S T width inside outside sol
    obtain ⟨X,_,sizeX,hX⟩ := DegreeProfiles.small G 3 A S inside
    obtain ⟨Y,_,sizeY,hY⟩ := DegreeProfiles.small G 3 Aᶜ T outside
    obtain ⟨E,cE,ok,all⟩ := replace G inside outside hX hY sol
    rw [CutMatching.complement] at sizeY
    let f : Fin 3 → Sets n := ![X,Y,E]
    have small : ∀ i, (f i).card≤3*w+1 := by intro i; fin_cases i <;> dsimp [f] <;> omega
    obtain ⟨q,le,eq⟩ := encodeFamily f small
    refine ⟨q,le,?_⟩; rw [eq]; exact ⟨ok,all⟩

end Lax528502Proofs.PathProfiles
