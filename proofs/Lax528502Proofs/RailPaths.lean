import Lax528502.DisjointPaths

namespace Lax528502Proofs.RailPaths

variable {v c : ℕ}

/-- One path chooses a rail for each variable. A clause path can use a
literal vertex on the other rail at that clause's own position. -/
inductive Node (v c : ℕ) where
  | variableSource (i : Fin v)
  | clauseSource (j : Fin c)
  | site (i : Fin v) (sign : Bool) (j : Fin (c+1))
  | variableSink (i : Fin v)
  | clauseSink (j : Fin c)
  deriving DecidableEq

abbrev Occurs (v c : ℕ) := Fin c → Fin v → Bool → Prop
abbrev Terminal (v c : ℕ) := Fin v ⊕ Fin c

def source : Terminal v c → Node v c := Sum.elim .variableSource .clauseSource
def sink : Terminal v c → Node v c := Sum.elim .variableSink .clauseSink

inductive Arc (F : Occurs v c) : Node v c → Node v c → Prop where
  | enter (i b) : Arc F (.variableSource i) (.site i b 0)
  | along (i b) (j : Fin c) : Arc F (.site i b j.castSucc) (.site i b j.succ)
  | leave (i b) : Arc F (.site i b (Fin.last c)) (.variableSink i)
  | choose {j i b} (h : F j i b) : Arc F (.clauseSource j) (.site i b j.castSucc)
  | close (i b) (j : Fin c) : Arc F (.site i b j.castSucc) (.clauseSink j)

def Routes (F : Occurs v c) := ∃ p : Terminal v c → List (Node v c),
  (∀ t, (p t).head? = some (source t) ∧ (p t).getLast? = some (sink t) ∧ (p t).IsChain (Arc F)) ∧
  ∀ a b, a ≠ b → Disjoint (p a).toFinset (p b).toFinset

def Satisfied (F : Occurs v c) := ∃ σ : Fin v → Bool, ∀ j, ∃ i, F j i (σ i)

private def rail (i : Fin v) (b : Bool) : List (Node v c) :=
  .variableSource i :: List.ofFn (Node.site i b) ++ [.variableSink i]

private def clauseRoute (j : Fin c) (i : Fin v) (b : Bool) : List (Node v c) :=
  [.clauseSource j,.site i b j.castSucc,.clauseSink j]

private theorem rail_chain (F : Occurs v c) (i : Fin v) (b : Bool) : (rail i b).IsChain (Arc F) := by
  let rs : List (Node v c) := List.ofFn (Node.site i b)
  have linear : rs.IsChain (Arc F) := by
    apply List.isChain_iff_getElem.mpr
    intro j hj
    have lim : j < c := by simpa [rs] using hj
    simp only [rs,List.getElem_ofFn]
    exact Arc.along (F := F) i b ⟨j,lim⟩
  have first : rs.head? = some (.site i b 0) := by simp [rs,List.ofFn_succ]
  have last : rs.getLast? = some (.site i b (Fin.last c)) := by dsimp only [rs]; rw [List.ofFn_succ']; simp
  change ((Node.variableSource i :: rs) ++ [Node.variableSink i]).IsChain (Arc F)
  refine List.IsChain.append ?_ (by simp) ?_
  · refine List.isChain_cons.mpr ⟨?_,linear⟩
    intro y hy
    obtain rfl : Node.site i b 0 = y := by simpa [first] using hy
    exact Arc.enter i b
  · intro x hx y hy
    have ne : rs ≠ [] := by intro e; simp [e] at first
    have eq := (List.getLast?_cons_of_ne_nil (x := Node.variableSource i) ne).trans last
    obtain rfl : Node.site i b (Fin.last c) = x := by simpa [eq] using hx
    obtain rfl : Node.variableSink i = y := by simpa using hy
    exact Arc.leave i b

private theorem rail_mem (i : Fin v) (b : Bool) (x : Node v c) :
    x ∈ rail i b ↔ x = .variableSource i ∨ x = .variableSink i ∨ ∃ j, .site i b j = x := by
  change x ∈ ((Node.variableSource i :: List.ofFn (Node.site i b)) ++ [Node.variableSink i]) ↔ _
  simp only [List.mem_append,List.mem_cons,List.mem_ofFn,List.mem_singleton]
  tauto

theorem routes_of (F : Occurs v c) (s : Satisfied F) : Routes F := by
  classical
  obtain ⟨σ,ok⟩ := s
  choose var lit using ok
  let p : Terminal v c → List (Node v c) := Sum.elim (fun i => rail i (!σ i)) (fun j => clauseRoute j (var j) (σ (var j)))
  refine ⟨p,?_,?_⟩
  · rintro (i|j)
    · refine ⟨rfl,?_,rail_chain F i (!σ i)⟩
      change ((_ :: List.ofFn (Node.site i (!σ i))) ++ [Node.variableSink i]).getLast? = _
      rw [List.getLast?_append]; rfl
    · exact ⟨rfl,rfl,(List.isChain_cons_cons.mpr ⟨Arc.choose (lit j),List.isChain_cons_cons.mpr ⟨Arc.close ..,by simp⟩⟩)⟩
  · rintro (i|j) (l|r) ne <;> apply Finset.disjoint_left.mpr <;> intro x hx hy <;>
      simp only [p,Sum.elim_inl,Sum.elim_inr,List.mem_toFinset,rail_mem,clauseRoute,List.mem_cons,List.mem_singleton] at hx hy <;>
      cases x <;> simp_all <;> grind

private theorem first_edge {F : Occurs v c} {p : List (Node v c)} {s t : Node v c}
    (start : p.head? = some s) (endp : p.getLast? = some t) (ne : s ≠ t) (chain : p.IsChain (Arc F)) :
    ∃ y ∈ p, Arc F s y := by
  cases p with
  | nil => cases start
  | cons a ps =>
    obtain rfl : a = s := Option.some.inj start
    cases ps with
    | nil => exact (ne (Option.some.inj endp)).elim
    | cons y ys => exact ⟨y,by simp,(List.isChain_cons_cons.mp chain).1⟩

private theorem sink_only {F : Occurs v c} (t : Terminal v c) (tail : List (Node v c))
    (path : (sink t :: tail).IsChain (Arc F)) : tail = [] := by
  cases tail with
  | nil => rfl
  | cons a xs =>
    have arc := (List.isChain_cons_cons.mp path).1
    rcases t with i|j <;> cases arc

private theorem forced_sites {F : Occurs v c} (tail : List (Node v c)) (i : Fin v) (b : Bool) (j : Fin (c+1))
    (t : Fin v) (endp : (.site i b j :: tail).getLast? = some (.variableSink t))
    (path : (.site i b j :: tail).IsChain (Arc F)) :
    ∀ l : Fin (c+1), j ≤ l → Node.site i b l ∈ .site i b j :: tail := by
  induction tail generalizing i b j with
  | nil => cases endp
  | cons y ys ih =>
    obtain ⟨arc,rest⟩ := List.isChain_cons_cons.mp path
    cases arc with
    | along i b a =>
      intro l ge
      by_cases atJ : l = a.castSucc
      · simp [atJ]
      · have lt : a.succ ≤ l := by
          change a.val ≤ l.val at ge
          have diff : l.val ≠ a.val := fun e => atJ (Fin.ext e)
          change a.val+1 ≤ l.val; omega
        exact List.mem_cons_of_mem _ (ih i b a.succ endp rest l lt)
    | leave i b =>
      intro l ge
      have eq : l = Fin.last c := le_antisymm (Fin.le_last _) ge
      simp [eq]
    | close i b a =>
      obtain rfl : ys = [] := sink_only (.inr a) ys rest
      cases endp

private theorem chosen_rail {F : Occurs v c} (i : Fin v) (p : List (Node v c))
    (head : p.head? = some (.variableSource i)) (endp : p.getLast? = some (.variableSink i)) (path : p.IsChain (Arc F)) :
    ∃ b, ∀ l : Fin (c+1), Node.site i b l ∈ p := by
  cases p with
  | nil => cases head
  | cons a ps =>
    obtain rfl : a = .variableSource i := Option.some.inj head
    cases ps with
    | nil => cases endp
    | cons y ys =>
      obtain ⟨arc,rest⟩ := List.isChain_cons_cons.mp path
      cases arc with
      | enter i b => exact ⟨b,fun l => List.mem_cons_of_mem _ (forced_sites ys i b 0 i endp rest l (Fin.zero_le _))⟩

theorem satisfied_of (F : Occurs v c) (h : Routes F) : Satisfied F := by
  classical
  obtain ⟨p,ok,separate⟩ := h
  have railChoice (i : Fin v) := chosen_rail i (p (.inl i)) (ok (.inl i)).1 (ok (.inl i)).2.1 (ok (.inl i)).2.2
  choose block member using railChoice
  refine ⟨fun i => !(block i),fun j => ?_⟩
  obtain ⟨y,hy,arc⟩ := first_edge (ok (.inr j)).1 (ok (.inr j)).2.1 (by simp [source,sink]) (ok (.inr j)).2.2
  change Arc F (.clauseSource j) y at arc
  cases arc with
  | choose lit =>
    rename_i i b
    have diff : b ≠ block i := by
      rintro rfl
      exact Finset.disjoint_left.mp (separate (.inl i) (.inr j) (by simp))
        (List.mem_toFinset.mpr (member i j.castSucc)) (List.mem_toFinset.mpr hy)
    have eq : b = !(block i) := by cases b <;> cases x : block i <;> simp_all
    exact ⟨i,by change F j i (!(block i)); rw [← eq]; exact lit⟩

theorem routes_iff (F : Occurs v c) : Routes F ↔ Satisfied F := ⟨satisfied_of F,routes_of F⟩

end Lax528502Proofs.RailPaths
