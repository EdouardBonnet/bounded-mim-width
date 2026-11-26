import Lax528502Proofs.FringeQueries
import Lax528502Proofs.PartitionHierarchy

namespace Lax528502Proofs.ComponentQueries

open Lax228581.TwinWidth Lax528502.Fringes
open Lax528502Proofs.GraphQueries Lax528502Proofs.MatrixRead Lax528502Proofs.RedQueries
open Lax528502Proofs.FringeQueries Lax528502Proofs.PartitionStages Lax528502Proofs.RedComponents
open Lax528502Proofs.AuxiliaryParts Lax528502Proofs.Receivers

variable {α β V : Type}

def step (i : α) (a b : β) : Query α β := red i a b ⋏ (selected i a b).neg

def connected (i : α) (a b : β) : Query α β :=
  .same i a b ⋎ step i a b ⋎
    (exVertex fun l x => step i (l a) x ⋏ step i x (l b)) ⋎
    (exVertex fun l x => exVertex fun m y => step i (m (l a)) (m x) ⋏ step i (m x) y ⋏ step i y (m (l b)))

def auxiliarySame (i : α) (a b : β) : Query α β :=
  exVertex fun l x => exVertex fun m y =>
    receiver i (m (l a)) (m x) ⋏ receiver i (m (l b)) y ⋏ connected i (m x) y

private def Short {T : Type} (r : T → T → Prop) (a b : T) :=
  a = b ∨ r a b ∨ (∃ x, r a x ∧ r x b) ∨ ∃ x y, r a x ∧ r x y ∧ r y b

private theorem shorten [DecidableEq V] {G : SimpleGraph V} {P : Finset (Finset V)} {A B : Finset V}
    (a : A ∈ P) (small : (group G P A).card ≤ 4) (h : Linked G P A B) : Short (Remaining G P) A B := by
  induction h with
  | refl => exact .inl rfl
  | @tail C D _ cd ih =>
    rcases ih with rfl | ac | ⟨x,ax,xc⟩ | ⟨x,y,ax,xy,yc⟩
    · exact .inr (.inl cd)
    · exact .inr (.inr (.inl ⟨C,ac,cd⟩))
    · exact .inr (.inr (.inr ⟨x,C,ax,xc,cd⟩))
    · by_contra no
      have ay : A ≠ y := fun e => no (.inr (.inr (.inl ⟨C,e ▸ yc,cd⟩)))
      have ac : A ≠ C := fun e => no (.inr (.inl (e ▸ cd)))
      have ad : A ≠ D := fun e => no (.inl e)
      have xc : x ≠ C := fun e => no (.inr (.inr (.inl ⟨x,ax,e ▸ cd⟩)))
      have xd : x ≠ D := fun e => no (.inr (.inl (e ▸ ax)))
      have yd : y ≠ D := fun e => no (.inr (.inr (.inl ⟨x,ax,e ▸ xy⟩)))
      have lx : Linked G P A x := .single ax
      have ly := lx.tail xy
      have lc := ly.tail yc
      have sub : ({A,x,y,C,D} : Finset (Finset V)) ⊆ group G P A := by
        intro U hu
        simp only [Finset.mem_insert,Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl
        · exact mem_group.mpr ⟨a,.refl⟩
        · exact mem_group.mpr ⟨ax.1.2.1,lx⟩
        · exact mem_group.mpr ⟨xy.1.2.1,ly⟩
        · exact mem_group.mpr ⟨yc.1.2.1,lc⟩
        · exact mem_group.mpr ⟨cd.1.2.1,lc.tail cd⟩
      have lower := (Finset.card_le_card sub).trans small
      simp [ax.1.2.2.1,ay,ac,ad,xy.1.2.2.1,xc,xd,yc.1.2.2.1,yd,cd.1.2.2.1] at lower

variable [Fintype V] [DecidableEq V] {n : ℕ} (o : Fin n ≃ V) (G : SimpleGraph V) (S : PartitionSequence G 2)
variable (t : α → Stage S) (u : β → V)

theorem step_spec (i : α) (a b : β) : meaning o G S (step i a b) t u ↔
    Remaining G (S.partition (t i)) (block G S (t i) (u a)) (block G S (t i) (u b)) := by
  simp only [step,meaning,red_spec,selected_spec]

theorem connected_spec (i : α) (a b : β) : meaning o G S (connected i a b) t u ↔
    Linked G (S.partition (t i)) (block G S (t i) (u a)) (block G S (t i) (u b)) := by
  simp only [connected,meaning_either,exVertex,meaning,step_spec,extend]
  constructor
  · rintro (e | h | ⟨_,h,k⟩ | ⟨_,_,h,k,l⟩)
    · exact e ▸ Relation.ReflTransGen.refl
    · exact .single h
    · exact (.single h : Linked _ _ _ _).tail k
    · exact ((.single h : Linked _ _ _ _).tail k).tail l
  · intro link
    have hi := Nat.le_of_lt_succ (t i).isLt
    have ha := (block_spec G S hi (u a)).1
    rcases shorten ha (PartitionHierarchy.group_card ha (fun _ h => S.redDegree_le _ hi h)) link with
      e | h | ⟨X,ax,xb⟩ | ⟨X,Y,ax,xy,yb⟩
    · exact .inl e
    · exact .inr (.inl h)
    · obtain ⟨x,hx⟩ := named G S ax.1.2.1
      exact .inr (.inr (.inl ⟨x,by simpa only [hx] using And.intro ax xb⟩))
    · obtain ⟨x,hx⟩ := named G S ax.1.2.1
      obtain ⟨y,hy⟩ := named G S xy.1.2.1
      exact .inr (.inr (.inr ⟨x,y,by simpa only [hx,hy] using And.intro ax (And.intro xy yb)⟩))

theorem auxiliary_spec (i : α) (a b : β) : meaning o G S (auxiliarySame i a b) t u ↔
    ∃ X ∈ auxiliary G S (t i), u a ∈ X ∧ u b ∈ X := by
  have hi := Nat.le_of_lt_succ (t i).isLt
  simp only [auxiliarySame,exVertex,meaning,receiver_spec,connected_spec,extend]
  constructor
  · rintro ⟨x,y,rx,ry,lk⟩
    have va := (receiver_region hi rx (R := block G S (t i) x)).mpr .refl
    exact ⟨_,mem_aux.mpr ⟨Finset.ne_empty_of_mem va,_,receiver_mem rx,rfl⟩,va,(receiver_region hi ry).mpr lk⟩
  · rintro ⟨X,hX,va,vb⟩
    obtain ⟨_,R,_,rfl⟩ := mem_aux.mp hX
    obtain ⟨A,ra,la⟩ := mem_region.mp va
    obtain ⟨B,rb,lb⟩ := mem_region.mp vb
    obtain ⟨x,hx⟩ := named G S (receiver_mem ra)
    obtain ⟨y,hy⟩ := named G S (receiver_mem rb)
    exact ⟨x,y,by simpa only [hx] using ra,by simpa only [hy] using rb,
      by simpa only [hx,hy] using (linked_symm la).trans lb⟩

end Lax528502Proofs.ComponentQueries
