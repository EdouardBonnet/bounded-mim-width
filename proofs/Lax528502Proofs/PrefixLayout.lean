import Lax528502Proofs.HierarchyTree

namespace Lax528502Proofs.PrefixLayout

open Lax528502 Lax528502.AuxiliaryTree Lax528502Proofs.HierarchyTree

variable {V : Type} {n : ℕ}

/-- Tags written directly before the indicated child. The first fork of a
genuine node carries 0, and every inserted fork carries 1. -/
def tags : ℕ → ℕ → List ℕ
  | 2, 0 | 3, 0 | 5, 0 => [0]
  | 4, 0 => [0,1]
  | 3, 1 | 4, 2 | 5, 3 => [1]
  | 5, 1 => [1,1]
  | _, _ => []

def tagCount (arity : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => tagCount arity j + (tags arity j).length

def frame (arity : ℕ) : ℕ → List (List ℕ) → List ℕ
  | _, [] => []
  | j, w::ws => tags arity j ++ w ++ frame arity (j+1) ws

theorem word_join (o : Fin n ≃ V) (ts : List (AuxiliaryTree.Tree V)) {t : AuxiliaryTree.Tree V} (h : join ts = some t) :
    t.word o = frame ts.length 0 (ts.map (Tree.word o)) := by
  match ts with
  | [] | _::_::_::_::_::_::_ => simp [join] at h
  | [a] | [a,b] | [a,b,c] | [a,b,c,d] | [a,b,c,d,e] =>
    obtain rfl := Option.some.inj h
    simp [Tree.word,frame,tags,List.append_assoc]

theorem word_length (t : AuxiliaryTree.Tree V) (o : Fin n ≃ V) :
    (t.word o).length + 1 = 2 * t.refine.leaves.length := by
  induction t <;> simp_all [Tree.word,Tree.refine,Lax183560.BranchDecompositions.BinaryTree.leaves] <;> omega

theorem valid_length [DecidableEq V] (o : Fin n ≃ V) {t : AuxiliaryTree.Tree V} {X : Finset V} (h : t.refine.Valid X) :
    (t.word o).length = 2*X.card-1 := by
  have := word_length t o
  rw [← h.2,List.toFinset_card_of_nodup h.1]
  omega

theorem frame_append (k s : ℕ) (a b : List (List ℕ)) :
    frame k s (a++b) = frame k s a ++ frame k (s+a.length) b := by
  induction a generalizing s with
  | nil => simp [frame]
  | cons w a ih =>
    simp only [List.cons_append,frame,ih,List.append_assoc,List.length_cons]
    rw [show s+1+a.length = s+(a.length+1) by omega]

theorem frame_length (k s : ℕ) (a : List (List ℕ)) :
    (frame k s a).length + tagCount k s = a.flatten.length + tagCount k (s+a.length) := by
  induction a generalizing s with
  | nil => simp [frame]
  | cons w a ih =>
    have h := ih (s+1)
    simp only [tagCount] at h
    simp only [frame,List.length_append,List.flatten_cons,List.length_cons]
    rw [show s+(a.length+1) = s+1+a.length by omega]
    omega

def displacement (k : ℕ) (earlier : List (List ℕ)) :=
  earlier.flatten.length + tagCount k (earlier.length+1)

/-- A contiguous interval starting at position `i`. -/
def Interval {α : Type} (xs : List α) (i : ℕ) (ys : List α) := ∃ a b, a.length = i ∧ xs = a++ys++b

theorem Interval.start {α : Type} (xs : List α) : Interval xs 0 xs := ⟨[],[],rfl,by simp⟩

theorem Interval.trans {α : Type} {xs ys zs : List α} {i j : ℕ} (a : Interval xs i ys) (b : Interval ys j zs) :
    Interval xs (i+j) zs := by
  obtain ⟨p,q,rfl,rfl⟩ := a
  obtain ⟨l,r,rfl,rfl⟩ := b
  exact ⟨p++l,r++q,by simp,by simp [List.append_assoc]⟩

theorem Interval.get {α : Type} {xs ys : List α} {i j : ℕ} {v : α} (h : Interval xs i ys) (atJ : ys[j]? = some v) :
    xs[i+j]? = some v := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  have lt := (List.getElem?_eq_some_iff.mp atJ).choose
  simp [List.append_assoc,List.getElem?_append_right,List.getElem?_append_left lt,atJ]

theorem child_interval (k : ℕ) (a : List (List ℕ)) (w : List ℕ) (b : List (List ℕ)) :
    Interval (frame k 0 (a++w::b)) (displacement k a) w := by
  refine ⟨frame k 0 a ++ tags k a.length,frame k (a.length+1) b,?_,?_⟩
  · have h := frame_length k 0 a
    simp only [tagCount,zero_add,add_zero] at h
    simp [displacement,tagCount,h,Nat.add_assoc]
  · simp [frame_append,frame,List.append_assoc]

theorem tags_symbol {k j p v : ℕ} (atP : (tags k j)[p]? = some v) :
    v = 1 ∨ (v = 0 ∧ j = 0 ∧ p = 0 ∧ 2 ≤ k) := by
  unfold tags at atP
  split at atP <;> first
    | simp at atP
    | cases p with
      | zero => simp_all
      | succ p => cases p <;> simp_all

private theorem locate_from (k s : ℕ) (ws : List (List ℕ)) {p v : ℕ} (hit : (frame k s ws)[p]? = some v) :
    ∃ a w b, ws = a++w::b ∧
      ((∃ j, (tags k (s+a.length))[j]? = some v ∧ p = (frame k s a).length+j) ∨
       ∃ j, w[j]? = some v ∧ p = (frame k s a).length + (tags k (s+a.length)).length + j) := by
  induction ws generalizing s p with
  | nil => simp [frame] at hit
  | cons w ws ih =>
    let t := tags k s
    change ((t++w)++frame k (s+1) ws)[p]? = some v at hit
    by_cases front : p < t.length
    · have both : p < (t++w).length := by simp; omega
      rw [List.getElem?_append_left both,List.getElem?_append_left front] at hit
      exact ⟨[],w,ws,rfl,.inl ⟨p,by simpa [t] using hit,by simp [frame]⟩⟩
    by_cases mid : p < (t++w).length
    · rw [List.getElem?_append_left mid,List.getElem?_append_right (Nat.le_of_not_gt front)] at hit
      refine ⟨[],w,ws,rfl,.inr ⟨p-t.length,hit,?_⟩⟩
      simp [frame,t] at *; omega
    rw [List.getElem?_append_right (Nat.le_of_not_gt mid)] at hit
    obtain ⟨a,u,b,eq,hl⟩ := ih (s+1) hit
    refine ⟨w::a,u,b,by simp [eq],?_⟩
    have off : s+(w::a).length = (s+1)+a.length := by simp; omega
    rw [off]
    rcases hl with ⟨j,hj,pos⟩ | ⟨j,hj,pos⟩
    · refine .inl ⟨j,hj,?_⟩
      simp [frame,t] at *; omega
    · refine .inr ⟨j,hj,?_⟩
      simp [frame,t] at *; omega

/-- A symbol other than an inserted fork is the initial real fork or
belongs to a child at its computed displacement. -/
theorem locate (ws : List (List ℕ)) {p v : ℕ} (hit : (frame ws.length 0 ws)[p]? = some v) :
    v = 1 ∨ (v = 0 ∧ p = 0 ∧ 2 ≤ ws.length) ∨
      ∃ a w b j, ws = a++w::b ∧ w[j]? = some v ∧ p = displacement ws.length a+j := by
  obtain ⟨a,w,b,eq,⟨j,h,pos⟩ | ⟨j,h,pos⟩⟩ := locate_from ws.length 0 ws hit
  · rcases tags_symbol h with h | ⟨rfl,az,rfl,bound⟩
    · exact .inl h
    · obtain rfl : a = [] := List.length_eq_zero_iff.mp (by simpa using az)
      exact .inr (.inl ⟨rfl,by simpa [frame] using pos,bound⟩)
  · have len := frame_length ws.length 0 a
    simp only [tagCount,zero_add,add_zero] at len
    exact .inr (.inr ⟨a,w,b,j,eq,h,by simpa only [displacement,tagCount,len,zero_add,Nat.add_assoc] using pos⟩)

theorem first_fork {ws : List (List ℕ)} (lo : 2 ≤ ws.length) (hi : ws.length ≤ 5) :
    (frame ws.length 0 ws)[0]? = some 0 := by
  match ws with
  | [] | [_] | _::_::_::_::_::_::_ => simp_all <;> omega
  | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] => rfl

end Lax528502Proofs.PrefixLayout
