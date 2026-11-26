import Lax528502Proofs.BlockGrid
import Lax528502Proofs.MergeChecks

namespace Lax528502Proofs.BlockPrefixes

open BlockGrid BlockGrid.Grid MergeChecks SequenceRelations

def offset (s q : ℕ) := if q<s then 0 else q
def representative {n : ℕ} (g : Grid n) (L : ℕ → ℕ) (u : Fin n) := g.base (g.block u)+offset (L (g.block u)) (g.off u)

structure Balanced {n : ℕ} (g : Grid n) (L : ℕ → ℕ) : Prop where
  positive : ∀ b, 0<L b
  forward : ∀ b, L b≤L (b+1) ∧ L (b+1)≤L b+1
  close : ∀ b, b+1=g.M → L 0≤L b ∧ L b≤L 0+1

variable {n : ℕ} (g : Grid n) (L : ℕ → ℕ)
abbrev R := relation (representative g L)
abbrev In (u : Fin n) := g.off u<L (g.block u)

theorem quotient (w : Fin n) : representative g L w/g.m=g.block w := by
  have bound : offset (L (g.block w)) (g.off w)<g.m := by
    unfold offset; split <;> first | exact g.pos | exact g.off_lt w
  change (g.m*g.block w+_)/g.m=_; rw [Nat.mul_add_div g.pos,Nat.div_eq_of_lt bound,Nat.add_zero]

theorem prefix_eq (u v : Fin n) : R g L u v ↔ g.block u=g.block v ∧
    offset (L (g.block u)) (g.off u)=offset (L (g.block v)) (g.off v) := by
  constructor
  · intro eq
    have same := (quotient g L u).symm.trans ((congrArg (· / g.m) eq).trans (quotient g L v))
    refine ⟨same,?_⟩
    change g.base (g.block u)+_=g.base (g.block v)+_ at eq
    rw [same] at eq ⊢; exact Nat.add_left_cancel eq
  · rintro ⟨b,q⟩
    exact congrArg₂ (·+·) (congrArg g.base b) q

theorem both (u v : Fin n) (h : g.block u=g.block v) (p : In g L u) (q : In g L v) : R g L u v :=
  (prefix_eq ..).mpr ⟨h,by simp only [offset,if_pos p,if_pos q]⟩

theorem inside {B : Balanced g L} {u v : Fin n} (r : R g L u v) (hv : In g L v) : In g L u := by
  obtain ⟨b,q⟩ := (prefix_eq ..).mp r
  by_contra no
  simp only [offset,if_pos hv,if_neg no] at q
  have := B.positive (g.block u)
  change ¬g.off u<L (g.block u) at no; omega

theorem single (B : Balanced g L) {u v : Fin n} (r : R g L u v) (h : ¬In g L v ∨ L (g.block v)≤1) : u=v := by
  obtain ⟨b,q⟩ := (prefix_eq ..).mp r
  apply g.coord_inj b
  rw [b] at q
  have pos := B.positive (g.block v)
  change (¬g.off v<L (g.block v)) ∨ _ at h
  unfold offset at q
  split_ifs at q <;> omega

variable {G : SimpleGraph (Fin n)}

private theorem symmetry {x y : Fin n} (h : mixed G.Adj (R g L) x y) : mixed G.Adj (R g L) y x := by
  obtain ⟨ne,⟨a,b,ax,by',absent⟩,⟨c,d,cx,dy,present⟩⟩ := h
  exact ⟨fun e => ne e.symm,⟨b,a,by',ax,fun edge => absent edge.symm⟩,d,c,dy,cx,present.symm⟩

private theorem discrepancy {x y : Fin n} (h : mixed G.Adj (R g L) x y) {t : Prop}
    (all : ∀ a b, R g L a x → R g L b y → (G.Adj a b ↔ t)) : False := by
  obtain ⟨_,⟨a,b,ax,by',absent⟩,⟨c,d,cx,dy,present⟩⟩ := h
  exact absent ((all a b ax by').mpr ((all c d cx dy).mp present))

private theorem adjacent (H : g.Band G) {x y : Fin n} (h : mixed G.Adj (R g L) x y) :
    g.Next (g.block x) (g.block y) ∨ g.Next (g.block y) (g.block x) := by
  obtain ⟨a,b,ax,by',edge⟩ := h.2.2
  have near := H.near a b edge
  rw [((prefix_eq ..).mp ax).1,((prefix_eq ..).mp by').1] at near
  apply near.resolve_left
  intro same
  obtain ⟨a,b,ax,by',absent⟩ := h.2.1
  exact absent (H.inside _ _ (((prefix_eq ..).mp ax).1.trans (same.trans ((prefix_eq ..).mp by').1.symm))
    (fun e => h.1 (ax.symm.trans (e ▸ by'))))

private theorem mixed_inside (H : g.Band G) (B : Balanced g L) {x y : Fin n}
    (h : mixed G.Adj (R g L) x y) : In g L x := by
  by_contra outX
  have oneX {u : Fin n} (uClass : R g L u x) : u=x := single g L B uClass (Or.inl outX)
  have thick : In g L y ∧ 1<L (g.block y) := by
    by_contra no
    have thin : ¬In g L y ∨ L (g.block y)≤1 := by by_cases insideY : In g L y <;> grind
    exact discrepancy g L h (t := G.Adj x y) (fun a b ax by' => by rw [oneX ax,single g L B by' thin])
  have loc {u : Fin n} (hu : R g L u y) : g.block u=g.block y ∧ g.off u<L (g.block y) := by
    have eq := ((prefix_eq ..).mp hu).1
    exact ⟨eq,by rw [← eq]; exact inside g L (B := B) hu thick.1⟩
  have outside : L (g.block x)≤g.off x := Nat.le_of_not_gt outX
  have positive := B.positive (g.block x)
  rcases adjacent g L H h with (step|⟨last,first⟩)|(step|⟨last,first⟩)
  · apply discrepancy g L h (t := True)
    intro a b ax by'; have e := oneX ax; subst a
    obtain ⟨atY,limit⟩ := loc by'
    have span := B.forward (g.block x); rw [step] at span
    rcases H.forward x b (atY.trans step.symm) with ex|rel
    · omega
    · exact iff_true_intro (rel.mpr (by omega))
  · apply discrepancy g L h (t := True)
    intro a b ax by'; have e := oneX ax; subst a
    obtain ⟨atY,limit⟩ := loc by'
    have span := B.close _ last; rw [← first] at span
    exact iff_true_intro ((H.close x b last (atY.trans first)).mpr (by omega))
  · apply discrepancy g L h (t := False)
    intro a b ax by'; have e := oneX ax; subst a
    obtain ⟨atY,limit⟩ := loc by'
    have span := B.forward (g.block y); rw [step] at span
    rcases H.forward b x (by omega) with ex|rel
    · omega
    · exact iff_false_intro (fun e => by have := rel.mp e.symm; omega)
  · apply discrepancy g L h (t := False)
    intro a b ax by'; have e := oneX ax; subst a
    obtain ⟨atY,limit⟩ := loc by'
    have span := B.close _ last; rw [← first] at span
    exact iff_false_intro (fun e => by have := (H.close b x (atY ▸ last) first).mp e.symm; omega)

def right (M b : ℕ) := if b+1=M then 0 else b+1
def left (M b : ℕ) := if b=0 then M-1 else b-1

theorem next_right {b c : ℕ} (hc : c<g.M) (h : g.Next b c) : c=right g.M b := by
  unfold right; rcases h with e|⟨last,zero⟩ <;> split_ifs <;> omega
theorem next_left {b c : ℕ} (h : g.Next c b) : c=left g.M b := by
  unfold left; rcases h with e|⟨last,zero⟩ <;> split_ifs <;> omega

theorem degree (H : g.Band G) (B : Balanced g L) : degreeOK G.Adj (R g L) := by
  intro a x y z ax ay az
  have near (u : Fin n) (h : mixed G.Adj (R g L) a u) :
      g.block u=left g.M (g.block a) ∨ g.block u=right g.M (g.block a) :=
    (adjacent g L H h).elim (fun e => Or.inr (next_right g (g.block_lt u) e)) (fun e => Or.inl (next_left g e))
  have pair : g.block x=g.block y ∨ g.block x=g.block z ∨ g.block y=g.block z := by
    have := near x ax; have := near y ay; have := near z az; omega
  have marked (u : Fin n) (h : mixed G.Adj (R g L) a u) := mixed_inside g L H B (symmetry g L h)
  exact pair.elim (fun e => Or.inl (both g L _ _ e (marked x ax) (marked y ay)))
    (fun p => Or.inr (p.imp (fun e => both g L _ _ e (marked x ax) (marked z az)) (fun e => both g L _ _ e (marked y ay) (marked z az))))

end Lax528502Proofs.BlockPrefixes
