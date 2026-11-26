import Lax528502Proofs.RailPaths
import Mathlib.Logic.Equiv.Fin.Basic

namespace Lax528502Proofs.RailNumbering

open RailPaths Lax528502.DisjointPaths

variable {v c : ℕ}

abbrev Site (v c : ℕ) := (Fin v × Bool) × Fin (c+1)
abbrev Groups (v c : ℕ) := Terminal v c ⊕ (Site v c ⊕ Terminal v c)

private def groups : Node v c ≃ Groups v c where
  toFun
    | .variableSource i => .inl (.inl i)
    | .clauseSource j => .inl (.inr j)
    | .site i b j => .inr (.inl ((i,b),j))
    | .variableSink i => .inr (.inr (.inl i))
    | .clauseSink j => .inr (.inr (.inr j))
  invFun
    | .inl (.inl i) => .variableSource i
    | .inl (.inr j) => .clauseSource j
    | .inr (.inl ((i,b),j)) => .site i b j
    | .inr (.inr (.inl i)) => .variableSink i
    | .inr (.inr (.inr j)) => .clauseSink j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (i|j)|(⟨⟨i,b⟩,j⟩|(i|j)) <;> rfl

abbrev sites (v c : ℕ) := (v*2)*(c+1)
abbrev size (v c : ℕ) := (v+c)+(sites v c+(v+c))

private def siteIndex : Site v c ≃ Fin (sites v c) :=
  (((((Equiv.refl (Fin v)).prodCongr finTwoEquiv.symm).trans finProdFinEquiv).prodCongr
      (Equiv.refl (Fin (c+1)))).trans finProdFinEquiv)

def number : Node v c ≃ Fin (size v c) :=
  groups.trans ((finSumFinEquiv.sumCongr ((siteIndex.sumCongr finSumFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv)

@[simp] theorem number_source (t : Terminal v c) : (number (source t)).val = (finSumFinEquiv t).val := by
  cases t <;> rfl

@[simp] theorem number_sink (t : Terminal v c) :
    (number (sink t)).val = v+c+(sites v c+(finSumFinEquiv t).val) := by cases t <;> rfl

@[simp] theorem number_site (i : Fin v) (b : Bool) (j : Fin (c+1)) :
    (number (.site i b j)).val = v+c+(j.val+(c+1)*(b.toNat+2*i.val)) := by cases b <;> rfl

private theorem site_bound (i : Fin v) (b : Bool) (j : Fin (c+1)) :
    j.val+(c+1)*(b.toNat+2*i.val) < sites v c := by
  cases b
  · exact (siteIndex ((i,false),j)).isLt
  · exact (siteIndex ((i,true),j)).isLt

theorem forward {F : Occurs v c} {x y : Node v c} (arc : Arc F x y) : number x < number y := by
  cases arc with
  | enter i b =>
    change (number (source (.inl i))).val < (number (.site i b 0)).val
    rw [number_source,number_site]
    exact (finSumFinEquiv (Sum.inl i) : Fin (v+c)).isLt.trans_le (Nat.le_add_right ..)
  | along i b j =>
    change (number (.site i b j.castSucc)).val < (number (.site i b j.succ)).val
    simp only [number_site,Fin.val_castSucc,Fin.val_succ]; omega
  | leave i b =>
    change (number (.site i b (Fin.last c))).val < (number (sink (.inl i))).val
    rw [number_site,number_sink]
    have := site_bound i b (Fin.last c); omega
  | choose h =>
    rename_i j i b
    change (number (source (.inr j))).val < (number (.site i b j.castSucc)).val
    rw [number_source,number_site]
    exact (finSumFinEquiv (Sum.inr j) : Fin (v+c)).isLt.trans_le (Nat.le_add_right ..)
  | close i b j =>
    change (number (.site i b j.castSucc)).val < (number (sink (.inr j))).val
    rw [number_site,number_sink]
    have := site_bound i b j.castSucc; omega

def endpoints (h : Fin (v+c)) : Fin (size v c) × Fin (size v c) :=
  (number (source (finSumFinEquiv.symm h)),number (sink (finSumFinEquiv.symm h)))

@[simp] theorem start_val (h : Fin (v+c)) : (endpoints h).1.val = h.val := by simp [endpoints]
@[simp] theorem stop_val (h : Fin (v+c)) : (endpoints h).2.val = v+c+(sites v c+h.val) := by simp [endpoints]

private theorem nodup : ((List.ofFn (@endpoints v c)).flatMap fun p => [p.1,p.2]).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨?_,List.pairwise_ofFn.mpr ?_⟩
  · rintro p hp
    obtain ⟨h,rfl⟩ := List.mem_ofFn.mp hp
    have lt := h.isLt
    have ne : (endpoints h).1 ≠ (endpoints h).2 := by intro eq; have := congrArg Fin.val eq; simp at this; omega
    simp [ne]
  · intro i j lt
    apply List.disjoint_left.mpr
    intro a ha hb
    have il := i.isLt
    have jl := j.isLt
    change i.val < j.val at lt
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with he|he <;> have := congrArg Fin.val he <;> simp at this <;> omega

def instanceOf (F : Occurs v c) (pos : 0 < v+c) : Instance where
  n := size v c
  arc u w := Arc F (number.symm u) (number.symm w)
  forward u w e := by simpa using forward e
  terminals := List.ofFn endpoints
  nonempty := fun e => (Nat.ne_of_gt pos) (List.ofFn_eq_nil_iff.mp e)
  distinct := nodup

private def terminalIndex (F : Occurs v c) (pos : 0 < v+c) :
    Fin (instanceOf F pos).terminals.length ≃ Terminal v c :=
  (finCongr (List.length_ofFn)).trans finSumFinEquiv.symm

private theorem ends (F : Occurs v c) (pos : 0 < v+c) (i : Fin (instanceOf F pos).terminals.length) :
    (instanceOf F pos).terminals.get i =
      (number (source (terminalIndex F pos i)),number (sink (terminalIndex F pos i))) := by
  exact List.get_ofFn endpoints i

private theorem separate_map {A B : Type} [DecidableEq A] [DecidableEq B] (e : A ≃ B) {xs ys : List A}
    (h : Disjoint xs.toFinset ys.toFinset) : Disjoint (xs.map e).toFinset (ys.map e).toFinset := by
  apply Finset.disjoint_left.mpr
  intro z hx hy
  obtain ⟨x,xmem,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  obtain ⟨y,ymem,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
  obtain rfl := e.injective eq
  exact Finset.disjoint_left.mp h (List.mem_toFinset.mpr xmem) (List.mem_toFinset.mpr ymem)

private theorem map_first {A B : Type} (f : A → B) {xs : List A} {x : A} (start : xs.head? = some x) :
    (xs.map f).head? = some (f x) := by rw [List.head?_map,start]; rfl

private theorem map_last {A B : Type} (f : A → B) {xs : List A} {x : A} (stop : xs.getLast? = some x) :
    (xs.map f).getLast? = some (f x) := by rw [List.getLast?_map,stop]; rfl

theorem routable_iff (F : Occurs v c) (pos : 0 < v+c) : (instanceOf F pos).Routable ↔ Satisfied F := by
  rw [← routes_iff]
  let e := terminalIndex F pos
  constructor
  · rintro ⟨p,ok,separate⟩
    refine ⟨fun t => (p (e.symm t)).map number.symm,?_,?_⟩
    · intro t
      obtain ⟨start,stop,chain⟩ := ok (e.symm t)
      rw [ends] at start stop
      change _ = some (number (source (e (e.symm t)))) at start
      change _ = some (number (sink (e (e.symm t)))) at stop
      simp only [Equiv.apply_symm_apply] at start stop
      exact ⟨(map_first number.symm start).trans (congrArg some (number.symm_apply_apply _)),
        (map_last number.symm stop).trans (congrArg some (number.symm_apply_apply _)),(List.isChain_map _).mpr chain⟩
    · exact fun t s ne => separate_map number.symm (separate _ _ (fun eq => ne (e.symm.injective eq)))
  · rintro ⟨p,ok,separate⟩
    refine ⟨fun i => (p (e i)).map number,?_,?_⟩
    · intro i
      obtain ⟨start,stop,chain⟩ := ok (e i)
      rw [ends]
      refine ⟨map_first number start,map_last number stop,(List.isChain_map _).mpr ?_⟩
      simpa [instanceOf] using chain
    · exact fun i j ne => separate_map number (separate _ _ (fun eq => ne (e.injective eq)))

end Lax528502Proofs.RailNumbering
