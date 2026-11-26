import Lax528502Proofs.BoundaryConnectivity
import Lax528502Proofs.DegreeProfiles
import Lax528502.GraphProblems
import Mathlib.Data.List.Nodup

namespace Lax528502Proofs.PathDegrees

open Lax528502.GraphProblems DegreeProfiles BoundaryConnectivity Relation
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n))
abbrev V (n : ℕ) := Fin n

def line (p : List (Fin n)) := ∀ i j : Fin p.length,
    G.Adj (p.get i) (p.get j) ↔ i.val+1=j.val ∨ j.val+1=i.val

def degrees (S : Finset (Fin n)) := (∀ v∈S, count G S v≤2) ∧ ∃ v∈S, count G S v≤1

private theorem countTwo {p : List (Fin n)} (order : line G p) (i : Fin p.length) :
    count G p.toFinset (p.get i)≤2 := by
  classical
  let N := p.toFinset.filter (fun v => G.Adj v (p.get i))
  have pos (v : N) : ∃ j : Fin p.length, p.get j=v.val ∧ (j.val+1=i.val ∨ i.val+1=j.val) := by
    obtain ⟨mem,adj⟩ := Finset.mem_filter.mp v.property
    obtain ⟨j,e⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp mem)
    exact ⟨j,e,(order j i).mp (e ▸ adj)⟩
  choose index eq near using pos
  let flag (v : N) : Bool := decide ((index v).val < i.val)
  have inj : Function.Injective flag := by
    intro a b same
    have ea := near a; have eb := near b
    have d : (index a).val < i.val ↔ (index b).val < i.val := by
      by_cases x : (index a).val < i.val <;> by_cases y : (index b).val < i.val <;> simp_all [flag]
    have h : index a=index b := Fin.ext (by omega)
    exact Subtype.ext ((eq a).symm.trans ((congrArg p.get h).trans (eq b)))
  calc
    count G p.toFinset (p.get i)=N.card := by unfold count; apply congrArg Finset.card; ext v; simp [N]
    _ ≤ 2 := by simpa only [Fintype.card_coe,Fintype.card_bool] using Fintype.card_le_of_injective flag inj

private theorem countFirst {p : List (Fin n)} (order : line G p) (pos : 0<p.length) :
    count G p.toFinset (p.get ⟨0,pos⟩)≤1 := by
  classical
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨ma,ea⟩ := Finset.mem_filter.mp ha; obtain ⟨mb,eb⟩ := Finset.mem_filter.mp hb
  obtain ⟨i,ei⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp ma)
  obtain ⟨j,ej⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp mb)
  have pi := (order i ⟨0,pos⟩).mp (ei ▸ ea)
  have pj := (order j ⟨0,pos⟩).mp (ej ▸ eb)
  change i.val+1=0 ∨ 0+1=i.val at pi
  change j.val+1=0 ∨ 0+1=j.val at pj
  exact ei.symm.trans ((congrArg p.get (Fin.ext (by omega) : i=j)).trans ej)

theorem forward {S : Finset (Fin n)} (h : InducesPath G S) : degrees G S ∧ spans (within G S) S := by
  obtain ⟨p,ne,_,rfl,order⟩ := h
  have live : 0<p.length := List.length_pos_iff.mpr ne
  let first : Fin p.length := ⟨0,live⟩
  have mem (j : Fin p.length) : p.get j∈p.toFinset := List.mem_toFinset.mpr (List.get_mem ..)
  have all (i : ℕ) (hi : i<p.length) : EqvGen (within G p.toFinset) (p.get first) (p.get ⟨i,hi⟩) := by
    induction i with
    | zero => exact .refl _
    | succ i ih =>
      have pi : i<p.length := by omega
      exact .trans _ _ _ (ih pi) (.rel _ _ ⟨mem _,mem _,(order ⟨i,pi⟩ ⟨i+1,hi⟩).mpr (Or.inl rfl)⟩)
  have walk (v) (hv : v∈p.toFinset) : EqvGen (within G p.toFinset) (p.get first) v := by
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hv)
    exact all i.val i.isLt
  refine ⟨⟨?_,p.get first,mem first,countFirst G order live⟩,⟨p.get first,mem first⟩,?_⟩
  · intro v hv; obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hv); exact countTwo G order i
  · intro u hu v hv; exact .trans _ _ _ (.symm _ _ (walk _ hu)) (walk _ hv)

private theorem three {S : Finset (Fin n)} {a b c v : Fin n} (aS : a∈S) (bS : b∈S) (cS : c∈S)
    (aE : G.Adj a v) (bE : G.Adj b v) (cE : G.Adj c v) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    3≤count G S v := by
  classical
  have sub : ({a,b,c} : Finset (Fin n))⊆S.filter (fun x => G.Adj x v) :=
    Finset.insert_subset (Finset.mem_filter.mpr ⟨aS,aE⟩) (Finset.insert_subset (Finset.mem_filter.mpr ⟨bS,bE⟩)
      (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨cS,cE⟩)))
  simpa [ab,ac,bc,count] using Finset.card_le_card sub

private theorem boundary {S : Finset (Fin n)} (bound : ∀ v∈S, count G S v≤2) {p : List (Fin n)}
    (path : line G p) (nd : p.Nodup) (sub : p.toFinset⊆S) (nonempty : 0<p.length)
    (low : count G S (p.get ⟨0,nonempty⟩)≤1) {v : Fin n} (vS : v∈S) (out : v∉p)
    (i : Fin p.length) (edge : G.Adj (p.get i) v) : i.val+1=p.length := by
  classical
  by_contra bad
  have next : i.val+1<p.length := by have := i.isLt; omega
  let j : Fin p.length := ⟨i.val+1,next⟩
  have adj := (path i j).mpr (Or.inl rfl)
  have mem (k : Fin p.length) : p.get k∈S := sub (List.mem_toFinset.mpr (List.get_mem ..))
  have neq (k : Fin p.length) : p.get k≠v := fun e => out (e ▸ List.get_mem ..)
  by_cases zero : i.val=0
  · have eq : i=⟨0,nonempty⟩ := Fin.ext zero
    have lim : count G S (p.get i)≤1 := eq ▸ low
    apply neq j
    exact Finset.card_le_one.mp lim _ (Finset.mem_filter.mpr ⟨mem j,adj.symm⟩) _ (Finset.mem_filter.mpr ⟨vS,edge.symm⟩)
  · let k : Fin p.length := ⟨i.val-1,by have := i.isLt; omega⟩
    have prev := (path k i).mpr (Or.inl (show i.val-1+1=i.val by omega))
    have distinct : p.get k≠p.get j := fun eq => by
      have h := congrArg Fin.val (nd.get_inj_iff.mp eq); change i.val-1=i.val+1 at h; omega
    have lo := three G (mem k) (mem j) vS prev adj.symm edge.symm distinct (neq k) (neq j)
    have hi := bound _ (mem i); omega

private theorem appendLine {p : List (Fin n)} (lineP : line G p) {v : Fin n}
    (atEnd : ∀ i : Fin p.length, G.Adj (p.get i) v ↔ i.val+1=p.length) : line G (p++[v]) := by
  intro i j
  have ip := i.isLt; have jp := j.isLt
  simp only [List.length_append,List.length_singleton] at ip jp
  have left (k : Fin (p++[v]).length) (h : k.val<p.length) :
      (p++[v]).get k=p.get ⟨k.val,h⟩ := List.getElem_append_left h
  have last (k : Fin (p++[v]).length) (h : k.val=p.length) : (p++[v]).get k=v := by
    rw [List.get_eq_getElem,List.getElem_append_right (by omega)]; simp
  by_cases a : i.val<p.length <;> by_cases b : j.val<p.length
  · rw [left i a,left j b]; exact lineP _ _
  · have e : j.val=p.length := by omega
    rw [left i a,last j e,atEnd]; change i.val+1=p.length ↔ _; omega
  · have e : i.val=p.length := by omega
    rw [last i e,left j b,G.adj_comm,atEnd]; change j.val+1=p.length ↔ _; omega
  · have e : i.val=p.length := by omega
    have f : j.val=p.length := by omega
    rw [last i e,last j f]; simp; omega

theorem backward {S : Finset (Fin n)} (deg : degrees G S) (conn : spans (within G S) S) : InducesPath G S := by
  classical
  obtain ⟨bound,v,hv,small⟩ := deg
  let P (k : ℕ) := ∃ p : List (Fin n), p.length=k ∧ p.head?=some v ∧ p.Nodup ∧ p.toFinset⊆S ∧ line G p
  have one : P 1 := ⟨[v],rfl,rfl,by simp,by simpa using hv,by
    intro i j; fin_cases i; fin_cases j; simp⟩
  have sz : 1≤S.card := Finset.card_pos.mpr ⟨v,hv⟩
  obtain ⟨p,hp,head,nd,sub,lineP⟩ := Nat.findGreatest_spec sz one
  have nonempty : p≠[] := by rintro rfl; cases head
  have pos := List.length_pos_iff.mpr nonempty
  have first : p.get ⟨0,pos⟩=v := by
    cases p with | nil => cases nonempty rfl | cons a xs => exact Option.some.inj head
  have vo : v∈p := first ▸ List.get_mem ..
  have degree : count G S (p.get ⟨0,pos⟩)≤1 := first ▸ small
  have noCross (a b : Fin n) (inA : a∈p) (bS : b∈S) (out : b∉p) (adj : G.Adj a b) : False := by
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp inA
    have atJ := boundary G bound lineP nd sub pos degree bS out j adj
    have adjLast (i : Fin p.length) : G.Adj (p.get i) b ↔ i.val+1=p.length :=
      ⟨boundary G bound lineP nd sub pos degree bS out i,fun h => (Fin.ext (by omega) : i=j) ▸ adj⟩
    have newNd : (p++[b]).Nodup := List.nodup_append.mpr ⟨nd,by simp,fun u hu v hv eq => by
      have e : v=b := List.mem_singleton.mp hv; exact out (e ▸ eq ▸ hu)⟩
    have newSub : (p++[b]).toFinset⊆S := by simpa using Finset.union_subset sub (Finset.singleton_subset_iff.mpr bS)
    have le := Finset.card_le_card newSub
    rw [List.toFinset_card_of_nodup newNd] at le
    have longer : P (p++[b]).length := ⟨_,rfl,by simpa [List.head?_append,head],newNd,newSub,appendLine G lineP adjLast⟩
    have best := Nat.le_findGreatest le longer
    simp at best; omega
  have contained (b : Fin n) (bS : b∈S) : b∈p := by
    have edge (a c : Fin n) (e : within G S a c) : a∈p ↔ c∈p := by
      constructor
      · intro aP; by_contra out; exact noCross a c aP e.2.1 out e.2.2
      · intro cP; by_contra out; exact noCross c a cP e.1 out e.2.2.symm
    exact (invariant (·∈p) edge (conn.2 v hv b bS)).mp vo
  exact ⟨p,nonempty,nd,Finset.Subset.antisymm sub (fun b h => List.mem_toFinset.mpr (contained b h)),lineP⟩

theorem characterization (S : Finset (Fin n)) : InducesPath G S ↔ degrees G S ∧ spans (within G S) S :=
  ⟨forward G,fun h => backward G h.1 h.2⟩

end Lax528502Proofs.PathDegrees
