import Lax528502Proofs.WordPositions
import Lax528502Proofs.TreeTopology

namespace Lax528502Proofs.TreeMarkers

open Lax528502 Lax528502.AuxiliaryTree Lax528502.TreeBags
open Lax528502Proofs.HierarchyTree Lax528502Proofs.PrefixLayout

variable {V : Type} {n : ℕ}

/-- Real subtree roots occupy the original fork and leaf positions in the
binary prefix encoding. Inserted forks have an empty marker. -/
def marks : AuxiliaryTree.Tree V → List (Option (AuxiliaryTree.Tree V))
  | s@(.leaf _) => [some s]
  | s@(.two a b) => some s :: marks a ++ marks b
  | s@(.three a b c) => some s :: marks a ++ [none] ++ marks b ++ marks c
  | s@(.four a b c d) => [some s,none] ++ marks a ++ marks b ++ [none] ++ marks c ++ marks d
  | s@(.five a b c d e) => some s :: marks a ++ [none,none] ++ marks b ++ marks c ++ [none] ++ marks d ++ marks e

def label (o : Fin n ≃ V) : Option (AuxiliaryTree.Tree V) → ℕ
  | none => 1
  | some (.leaf v) => (o.symm v).val+2
  | some _ => 0

theorem real_marks (t : AuxiliaryTree.Tree V) : (marks t).filterMap id = subtrees t := by
  induction t <;> simp_all [marks,subtrees,List.append_assoc]

theorem labels (o : Fin n ≃ V) (t : AuxiliaryTree.Tree V) : (marks t).map (label o) = t.word o := by
  induction t <;> simp_all [marks,label,Tree.word,List.append_assoc]

theorem marks_length (o : Fin n ≃ V) (t : AuxiliaryTree.Tree V) : (marks t).length = (t.word o).length := by
  rw [← labels o,List.length_map]

theorem marks_start (t : AuxiliaryTree.Tree V) : (marks t)[0]? = some (some t) := by cases t <;> rfl

theorem real_label (o : Fin n ≃ V) (t : AuxiliaryTree.Tree V) : label o (some t) ≠ 1 := by
  cases t <;> simp [label]

def place (t : AuxiliaryTree.Tree V) (k j : ℕ) := (tags k j).map (fun z => if z = 0 then some t else none)

def frameMarks (t : AuxiliaryTree.Tree V) (k : ℕ) :
    ℕ → List (List (Option (AuxiliaryTree.Tree V))) → List (Option (AuxiliaryTree.Tree V))
  | _, [] => []
  | j, w::ws => place t k j ++ w ++ frameMarks t k (j+1) ws

theorem marks_join (ts : List (AuxiliaryTree.Tree V)) {t : AuxiliaryTree.Tree V} (h : join ts = some t) :
    marks t = frameMarks t ts.length 0 (ts.map marks) := by
  match ts with
  | [] | _::_::_::_::_::_::_ => simp [join] at h
  | [a] | [a,b] | [a,b,c] | [a,b,c,d] | [a,b,c,d,e] =>
    obtain rfl := Option.some.inj h
    simp [marks,frameMarks,place,tags,List.append_assoc]

theorem children_join (ts : List (AuxiliaryTree.Tree V)) {t : AuxiliaryTree.Tree V} (h : join ts = some t)
    (genuine : 2 ≤ ts.length) : children t = ts := by
  match ts with
  | [] | [_] => simp at genuine
  | _::_::_::_::_::_::_ => simp [join] at h
  | [a,b] | [a,b,c] | [a,b,c,d] | [a,b,c,d,e] => obtain rfl := Option.some.inj h; rfl

theorem marks_interval (t : AuxiliaryTree.Tree V) (k s : ℕ)
    (a : List (List (Option (AuxiliaryTree.Tree V)))) (w : List (Option (AuxiliaryTree.Tree V)))
    (b : List (List (Option (AuxiliaryTree.Tree V)))) :
    Interval (frameMarks t k s (a++w::b))
      (a.flatten.length + (tagCount k (s+a.length+1)-tagCount k s)) w := by
  induction a generalizing s with
  | nil => exact ⟨place t k s,frameMarks t k (s+1) b,by simp [place,tagCount],rfl⟩
  | cons u a ih =>
    obtain ⟨l,r,len,eq⟩ := ih (s+1)
    refine ⟨place t k s ++ u ++ l,r,?_,?_⟩
    · have mono : Monotone (tagCount k) := monotone_nat_of_le_succ fun j => by simp [tagCount]
      have lb := mono (show s+1 ≤ s+1+a.length+1 by omega)
      rw [show s+(u::a).length+1 = s+1+a.length+1 by simp; omega]
      simp only [List.length_append,place,List.length_map,List.flatten_cons,tagCount] at len lb ⊢
      omega
    · simp only [List.cons_append,frameMarks,eq,List.append_assoc]

end Lax528502Proofs.TreeMarkers
