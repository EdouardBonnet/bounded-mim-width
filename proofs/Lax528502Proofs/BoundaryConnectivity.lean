import Lax528502Proofs.NeighborProfiles
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace Lax528502Proofs.BoundaryConnectivity

open Relation
open scoped Classical

variable {V W : Type}
abbrev Edges (V : Type) := V → V → Prop

def either (L K : Edges V) : Edges V := fun u v => L u v ∨ K u v

def within (G : SimpleGraph V) (S : Finset V) : Edges V := fun u v => u∈S ∧ v∈S ∧ G.Adj u v

theorem map {E : Edges V} {F : Edges W} (f : V → W) (edge : ∀ u v, E u v → EqvGen F (f u) (f v))
    {u v : V} (h : EqvGen E u v) : EqvGen F (f u) (f v) := by
  induction h with
  | rel a b h => exact edge a b h
  | refl a => exact .refl _
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b c _ _ u v => exact .trans _ _ _ u v

theorem invariant {E : Edges V} (p : V → Prop) (edge : ∀ u v, E u v → (p u ↔ p v))
    {u v : V} (h : EqvGen E u v) : p u ↔ p v := by
  induction h with
  | rel a b h => exact edge a b h
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h k => exact h.trans k

theorem equivReach (G : SimpleGraph V) {u v : V} : EqvGen G.Adj u v ↔ G.Reachable u v := by
  letI : Std.Symm G.Adj := G.symm
  rw [SimpleGraph.reachable_iff_reflTransGen,Relation.EqvGen.eqvGen_eq_reflTransGen]

theorem insideReach (G : SimpleGraph V) (S : Finset V) (u v : S) :
    EqvGen (within G S) u.val v.val ↔ (G.induce (S : Set V)).Reachable u v := by
  rw [← equivReach]
  constructor
  · intro h
    let proj (a : V) : S := if ha : a∈S then ⟨a,ha⟩ else u
    have e (a b : V) (h : within G S a b) : EqvGen (G.induce (S : Set V)).Adj (proj a) (proj b) := by
      apply EqvGen.rel; simpa [proj,h.1,h.2.1] using h.2.2
    simpa [proj,u.property,v.property] using map proj e h
  · exact map Subtype.val (fun a b h => .rel _ _ ⟨a.property,b.property,h⟩)

def spans (E : Edges V) (S : Finset V) := S.Nonempty ∧ ∀u∈S, ∀v∈S, EqvGen E u v

theorem connected (G : SimpleGraph V) (S : Finset V) :
    spans (within G S) S ↔ (G.induce (S : Set V)).Connected := by
  rw [SimpleGraph.connected_iff]
  exact ⟨fun h => ⟨fun u v => (insideReach G S u v).mp (h.2 _ u.property _ v.property),
    (show Nonempty S from let ⟨u,mem⟩ := h.1; ⟨⟨u,mem⟩⟩)⟩,
    fun ⟨reach,⟨u⟩⟩ => ⟨⟨u.val,u.property⟩,fun x hx y hy => (insideReach G S ⟨x,hx⟩ ⟨y,hy⟩).mpr (reach _ _)⟩⟩

def supported (E : Edges V) (S : Finset V) := ∀ u v, E u v → u∈S ∧ v∈S
def virtual (K : Edges V) (B : Finset V) : Edges V := fun u v => u∈B ∧ v∈B ∧ EqvGen K u v

private noncomputable def port (B : Finset V) (K : Edges V) (u : V) := B.filter fun v => EqvGen K u v

private theorem samePort (B : Finset V) (K : Edges V) {u v : V} (h : EqvGen K u v) : port B K u=port B K v := by
  ext b; simp only [port,Finset.mem_filter]; exact and_congr_right fun _ =>
    ⟨fun e => .trans _ _ _ (.symm _ _ h) e,fun e => .trans _ _ _ h e⟩

private noncomputable def pick (B : Finset V) (d : V) := B.toList.head?.getD d

private theorem picked {B : Finset V} (d : V) (ne : B.Nonempty) : pick B d∈B := by
  have h : B.toList≠[] := by simpa using ne.ne_empty
  rw [pick,List.head?_eq_some_head h]; exact Finset.mem_toList.mp (List.head_mem h)

variable [DecidableEq V] {D N B : Finset V} {L K : Edges V}

/-- Eliminate segments of a path through the other side, remembering
just which pairs of boundary vertices it connects. -/
theorem project (left : supported L D) (right : supported K N) (border : D∩N⊆B)
    {u v : V} (hu : u∈D) (hv : v∈D) (path : EqvGen (either L K) u v) :
    EqvGen (either L (virtual K B)) u v := by
  classical
  let f (a : V) := if a∈D then a else pick (port B K a) u
  have rep {a : V} (aN : a∈N) (hit : (port B K a).Nonempty) : f a∈B ∧ EqvGen K a (f a) := by
    by_cases aD : a∈D
    · exact ⟨by simpa [f,aD] using border (Finset.mem_inter.mpr ⟨aD,aN⟩),by simp [f,aD]; exact EqvGen.refl _⟩
    · simpa [f,aD,port] using picked u hit
  have edge (a b : V) (h : either L K a b) : EqvGen (either L (virtual K B)) (f a) (f b) := by
    rcases h with l|k
    · simpa [f,(left _ _ l).1,(left _ _ l).2] using (EqvGen.rel a b (Or.inl l) : EqvGen (either L (virtual K B)) a b)
    · have link : EqvGen K a b := .rel _ _ k
      have same := samePort B K link
      by_cases hit : (port B K a).Nonempty
      · have x := rep (right _ _ k).1 hit
        have y := rep (right _ _ k).2 (same ▸ hit)
        exact .rel _ _ (Or.inr ⟨x.1,y.1,.trans _ _ _ (.symm _ _ x.2) (.trans _ _ _ link y.2)⟩)
      · have away {v : V} (vN : v∈N) (empty : ¬(port B K v).Nonempty) : v∉D := fun vD =>
          empty ⟨v,Finset.mem_filter.mpr ⟨border (Finset.mem_inter.mpr ⟨vD,vN⟩),.refl _⟩⟩
        have e : f a=f b := by simp [f,away (right _ _ k).1 hit,away (right _ _ k).2 (same ▸ hit),same]
        rw [e]; exact .refl _
  simpa [f,hu,hv] using map f edge path

/-- In a connected union, every component on the outside meets the
boundary whenever the boundary contains an active vertex. -/
theorem attached (left : supported L D) (right : supported K N) (border : D∩N⊆B)
    {m v : V} (mB : m∈B) (vN : v∈N) (path : EqvGen (either L K) m v) : ∃ b∈B, EqvGen K v b := by
  let p (a : V) := a∈D ∨ ∃ b∈B, EqvGen K a b
  have carry {a b : V} (ha : a∈N) (link : EqvGen K a b) : p a → p b := by
    rintro (aD|⟨c,bc,ac⟩)
    · exact Or.inr ⟨a,border (Finset.mem_inter.mpr ⟨aD,ha⟩),.symm _ _ link⟩
    · exact Or.inr ⟨c,bc,.trans _ _ _ (.symm _ _ link) ac⟩
  have edge (a b : V) (h : either L K a b) : p a ↔ p b := by
    rcases h with l|k
    · exact ⟨fun _ => Or.inl (left _ _ l).2,fun _ => Or.inl (left _ _ l).1⟩
    · exact ⟨carry (right _ _ k).1 (.rel _ _ k),carry (right _ _ k).2 (.symm _ _ (.rel _ _ k))⟩
  rcases (invariant p edge path).mp (Or.inr ⟨m,mB,.refl _⟩) with vd|hit
  · exact ⟨v,border (Finset.mem_inter.mpr ⟨vd,vN⟩),.refl _⟩
  · exact hit

end Lax528502Proofs.BoundaryConnectivity
