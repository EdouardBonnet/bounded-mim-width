import Lax528502Proofs.CliqueCoordinates
import Lax528502Proofs.CliqueTrace

namespace Lax528502Proofs.CliqueColoring

open Lax528502.CliqueConstruction Lax528502.ColoringGadgets CliqueCoordinates CliqueTrace CliquePalette CliqueSwitches

variable {k : ℕ} {ops : List Step}

/-- The full color table gives a graph coloring after the dummy is deleted. -/
theorem color_of_closed (hk : 0<k) (closed : Closed k ops) : (graph k ops).Colorable k := by
  obtain ⟨P,last,steps⟩ := closed
  let color (u : Vertex k ops) := P (column hk u).val (position hk u)
  have directed (u v : Vertex k ops) (edge : forward hk u v) : color u≠color v := by
    rcases edge with ⟨next,cross⟩|⟨endCol,startCol,lt⟩
    · have bound := (column hk v).isLt
      have i : (column hk u).val < ops.length := by omega
      rw [List.getElem?_eq_getElem i] at cross
      unfold color; rw [next]
      exact steps _ i _ _ cross
    · unfold color; rw [endCol,startCol,last]
      exact fun eq => (Fin.ne_of_lt (show position hk u<position hk v from lt)) ((P 0).injective eq)
  refine ⟨SimpleGraph.Coloring.mk color (fun {u v} adj => ?_)⟩
  obtain ⟨ne,same|toRight|toLeft⟩ := (adjacency hk u v).mp adj
  · intro eq
    unfold color at eq; rw [same] at eq
    exact ne (place_inj hk same ((P _).injective eq))
  · exact directed u v toRight
  · exact (directed v u toLeft).symm

def top (hk : 0<k) : Fin k := ⟨k-1,by omega⟩
private def second (hs : 0<ops.length) : Columns ops := ⟨1,by omega⟩
private def lastCol : Columns ops := Fin.last _
private theorem present_second (hk : 0<k) (hs : 0<ops.length) : Present (second hs) (top hk) :=
  (present_iff hk ..).mpr (Or.inl (show 0<1 from Nat.zero_lt_one))

private theorem missing (hk : 0<k) {i : Columns ops} {a : Fin k} (no : ¬Present i a) :
    i.val=0 ∧ a=top hk := by
  rw [present_iff hk i a] at no
  have := a.isLt
  exact ⟨by omega,Fin.ext (by change a.val=k-1; omega)⟩

variable (hk : 0<k) (hs : 0<ops.length) (firstStep : ops[0]?=some .copy)
variable (color : (graph k ops).Coloring (Fin k))

private noncomputable def shade (i : Columns ops) (a : Fin k) : Fin k := by
  classical exact if ok : Present i a then color (vertex i a ok) else color (vertex (second hs) (top hk) (present_second hk hs))

private theorem shade_present {i : Columns ops} {a : Fin k} (ok : Present i a) :
    shade hk hs color i a=color (vertex i a ok) := by simp [shade,ok]

include firstStep

private theorem none_of_first {i : Columns ops} (zero : i.val=0) {a : Fin k} (ok : Present i a) :
    color (vertex i a ok) ≠ color (vertex (second hs) (top hk) (present_second hk hs)) := by
  have small := (present_iff hk i a).mp ok
  apply color.valid (across hk i (second hs) (by change 1=i.val+1; omega) _ _ ok (present_second hk hs) ?_)
  rw [zero,firstStep]
  change a.val < k-1; omega

private theorem shade_injective (i : Columns ops) : Function.Injective (shade hk hs color i) := by
  intro a b equality
  by_contra ne
  by_cases pa : Present i a
  · by_cases pb : Present i b
    · exact color.valid (within hk i pa pb ne) ((shade_present hk hs color pa).symm.trans (equality.trans (shade_present hk hs color pb)))
    · have zero := (missing hk pb).1
      exact none_of_first hk hs firstStep color zero pa (by simpa [shade,pa,pb] using equality)
  · by_cases pb : Present i b
    · exact none_of_first hk hs firstStep color (missing hk pa).1 pb (by simpa [shade,pa,pb] using equality.symm)
    · exact ne ((missing hk pa).2.trans (missing hk pb).2.symm)

private noncomputable def palette (i : Columns ops) : Palette k :=
  Equiv.ofBijective (shade hk hs color i) ⟨shade_injective hk hs firstStep color i,
    Finite.injective_iff_surjective.mp (shade_injective hk hs firstStep color i)⟩

private theorem neighbors (i j : Columns ops) (next : j.val=i.val+1) :
    Cross (ops[i.val]?.getD .copy) (palette hk hs firstStep color i) (palette hk hs firstStep color j) := by
  intro a b edge
  change shade hk hs color i a≠shade hk hs color j b
  have pb : Present j b := (present_iff hk j b).mpr (Or.inl (by omega))
  by_cases pa : Present i a
  · rw [shade_present hk hs color pa,shade_present hk hs color pb]
    exact color.valid (across hk i j next a b pa pb edge)
  · obtain ⟨zero,e⟩ := missing hk pa
    rw [zero,firstStep,e] at edge
    change k-1<b.val at edge
    have := b.isLt; omega

include hk hs color

/-- Restore the deleted vertex with the color in the dummy position of
column 1. This position is fixed through the entire sequence of cliques. -/
theorem closed_of_color (legal : ∀ op∈ops,Legal k op) : Closed k ops := by
  let P := palette hk hs firstStep color
  let s (j : ℕ) : Palette k := if h : j<ops.length+1 then P ⟨j,h⟩ else Equiv.refl _
  have step (j : ℕ) (lt : j<ops.length) : Cross ops[j] (s j) (s (j+1)) := by
    have here := neighbors hk hs firstStep color (⟨j,by omega⟩ : Columns ops) ⟨j+1,by omega⟩ rfl
    simpa only [s,P,dif_pos (by omega : j<ops.length+1),dif_pos (Nat.succ_lt_succ lt),
      List.getElem?_eq_getElem lt,Option.getD_some] using here
  have dummy (j : ℕ) (hj : j≤ops.length) : s j (top hk)=s 0 (top hk) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have lt : j<ops.length := hj
      exact (dummy_fixed _ (legal _ (List.getElem_mem lt)) _ _ (step j lt) _ rfl).trans (ih lt.le)
  have startEq : s 0=P (0 : Columns ops) := by simp [s]
  have endEq : s ops.length=P lastCol := by simp [s]; rfl
  have cross : Cross .copy (s ops.length) (s 0) := by
    intro a b edge
    change a.val<b.val at edge
    by_cases pb : Present (0 : Columns ops) b
    · have pa : Present (lastCol : Columns ops) a := (present_iff hk ..).mpr (Or.inl hs)
      rw [startEq,endEq]
      change shade hk hs color lastCol a ≠ shade hk hs color 0 b
      rw [shade_present hk hs color pa,shade_present hk hs color pb]
      exact color.valid (closing hk hs lastCol 0 rfl rfl _ _ pa pb edge)
    · obtain rfl := (missing hk pb).2
      rw [← dummy _ le_rfl]
      exact fun e => (Nat.ne_of_lt edge) (congrArg Fin.val ((s _).injective e))
  have close := (cross_iff .copy trivial _ _).mp cross
  exact ⟨s,(embed_inj (show embed (s 0)=embed (s ops.length) from close)).symm,step⟩

omit color

theorem colorable_iff (legal : ∀ op∈ops,Legal k op) : (graph k ops).Colorable k ↔ Walk ops (Equiv.refl _) (Equiv.refl _) := by
  rw [← closed_iff ops legal]
  exact ⟨fun ⟨c⟩ => closed_of_color hk hs firstStep c legal,color_of_closed hk⟩

end Lax528502Proofs.CliqueColoring
