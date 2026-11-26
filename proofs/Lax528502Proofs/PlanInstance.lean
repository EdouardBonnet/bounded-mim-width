import Lax528502Proofs.PlanLayout
import Lax528502Proofs.SweepComplete

namespace Lax528502Proofs.PlanInstance

open Lax528502.DisjointPaths PlanLayout RoutingSweep SweepSound

variable (I : Instance)

def pairs := I.terminals.map fun (s,t) => (s.val,t.val)

noncomputable def arcs : List Pair := by
  classical exact (List.ofFn fun (u : Fin I.n) => (List.ofFn id).filterMap fun v =>
    if I.arc u v then some (u.val,v.val) else none).flatten

@[simp] theorem pair_count : (pairs I).length=I.terminals.length := by simp [pairs]

theorem mem_arcs (x : Pair) : x∈arcs I ↔ ∃ u v : Fin I.n, I.arc u v ∧ x=(u.val,v.val) := by
  classical
  simp only [arcs,List.mem_flatten,List.mem_ofFn]
  constructor
  · rintro ⟨_,⟨u,rfl⟩,hit⟩
    obtain ⟨w,_,eq⟩ := List.mem_filterMap.mp hit
    split_ifs at eq with h
    · exact ⟨u,w,h,(Option.some.inj eq).symm⟩
  · rintro ⟨u,v,h,rfl⟩
    exact ⟨_,⟨u,rfl⟩,List.mem_filterMap.mpr ⟨v,List.mem_ofFn.mpr ⟨v,rfl⟩,by simp [h]⟩⟩

abbrev count := total I.terminals.length I.n
noncomputable abbrev edges := augmented I.terminals.length (arcs I) (pairs I)
noncomputable abbrev net := network I.n (arcs I) (pairs I)

@[simp] theorem vertices : (net I).vertices=count I := by simp [net,network]

abbrev V := Fin (net I).vertices
abbrev T := Fin I.terminals.length

def src (i : T I) : V I := ⟨i.val,by rw [vertices]; unfold count total; have := i.isLt; omega⟩
def orig (u : Fin I.n) : V I := ⟨I.terminals.length+u.val,by rw [vertices]; unfold count total; have := u.isLt; omega⟩
def sink (i : T I) : V I := ⟨I.terminals.length+I.n+i.val,by rw [vertices]; unfold count total; have := i.isLt; omega⟩
abbrev source (i : T I) := (I.terminals.get i).1
abbrev target (i : T I) := (I.terminals.get i).2

theorem indexed_pairs (f : Pair → ℕ → Pair) (x : Pair) :
    x∈indexed (pairs I) f ↔ ∃ i : T I, x=f ((source I i).val,(target I i).val) i.val := by
  constructor
  · rintro hit
    obtain ⟨⟨e,j⟩,inside,rfl⟩ := List.mem_map.mp hit
    obtain ⟨hj,rfl⟩ := (in_index ..).mp inside
    let i : T I := ⟨j,by simpa using hj⟩
    exact ⟨i,by simp [pairs,i,source,target,List.get_eq_getElem]⟩
  · rintro ⟨i,rfl⟩
    apply List.mem_map.mpr
    refine ⟨(_,i.val),(in_index ..).mpr ⟨by simpa using i.isLt,rfl⟩,?_⟩
    simp [pairs,source,target,List.get_eq_getElem]

def EdgeForm (u v : V I) :=
  (∃ i, u=src I i ∧ v=orig I (source I i)) ∨
  (∃ a b, I.arc a b ∧ u=orig I a ∧ v=orig I b) ∨
  (∃ i, u=orig I (target I i) ∧ v=sink I i)

abbrev pos (u : V I) := position I.terminals.length I.n u.val

@[simp] theorem pos_src (i : T I) : pos I (src I i)=2*i.val := pos_source i.isLt
@[simp] theorem pos_orig (u : Fin I.n) : pos I (orig I u)=old I.terminals.length u.val := pos_old u.isLt
@[simp] theorem pos_end (i : T I) : pos I (sink I i)=2*i.val+1 := pos_sink

theorem phys (u : V I) : (net I).position u=pos I u := by simp [net,network,pos]

theorem pos_inj : Function.Injective (pos I) := by
  intro u v eq
  have hu : u.val<count I := (vertices I) ▸ u.isLt
  have hv : v.val<count I := (vertices I) ▸ v.isLt
  exact Fin.ext ((time_position hu).symm.trans ((congrArg (time I.terminals.length I.n) eq).trans (time_position hv)))

theorem mem_edges (e : Pair) : e∈edges I ↔ ∃ u v : V I, EdgeForm I u v ∧ e=(pos I u,pos I v) := by
  simp only [edges,augmented,List.mem_append,indexed_pairs,List.mem_map]
  constructor
  · rintro ((⟨i,rfl⟩|⟨_,mem,rfl⟩)|⟨i,rfl⟩)
    · exact ⟨_,_,Or.inl ⟨i,rfl,rfl⟩,by simp⟩
    · obtain ⟨u,v,h,rfl⟩ := (mem_arcs I _).mp mem
      exact ⟨_,_,Or.inr (Or.inl ⟨u,v,h,rfl,rfl⟩),by simp⟩
    · exact ⟨_,_,Or.inr (Or.inr ⟨i,rfl,rfl⟩),by simp⟩
  · rintro ⟨u,v,(⟨i,rfl,rfl⟩|⟨a,b,h,rfl,rfl⟩|⟨i,rfl,rfl⟩),rfl⟩
    · exact Or.inl (Or.inl ⟨i,by simp⟩)
    · exact Or.inl (Or.inr ⟨_,(mem_arcs I _).mpr ⟨a,b,h,rfl⟩,by simp⟩)
    · exact Or.inr ⟨i,by simp⟩

theorem form_forward {u v : V I} (e : EdgeForm I u v) : u<v := by
  rcases e with ⟨i,rfl,rfl⟩|⟨a,b,h,rfl,rfl⟩|⟨i,rfl,rfl⟩
  · change i.val<I.terminals.length+_; have := i.isLt; omega
  · exact Nat.add_lt_add_left (I.forward a b h) _
  · change I.terminals.length+(target I i).val<I.terminals.length+I.n+i.val
    have := (target I i).isLt; omega

noncomputable abbrev edgeAt (p : ℕ) := (edges I).getD (p-count I) (0,0)

theorem edge_at {p : ℕ} (hp : (net I).Port p) :
    ∃ u v : V I, EdgeForm I u v ∧ edgeAt I p=(pos I u,pos I v) := by
  apply (mem_edges I _).mp
  have mem := list_edge I.n (arcs I) (pairs I) p hp
  simpa only [pair_count] using mem

theorem tail_at (p : ℕ) : (net I).tail p=time I.terminals.length I.n (edgeAt I p).1 := by
  simp only [net,network,pair_count,edgeAt,edges,count]
theorem head_at (p : ℕ) : (net I).head p=time I.terminals.length I.n (edgeAt I p).2 := by
  simp only [net,network,pair_count,edgeAt,edges,count]

theorem back (u : V I) : time I.terminals.length I.n (pos I u)=u.val :=
  time_position (by simpa only [vertices] using u.isLt : u.val<count I)

theorem ordered : (net I).Ordered where
  position_lt j hj := by simpa [net,network] using position_lt (l := I.terminals.length) (n := I.n) (j := j) (by simpa using hj)
  position_inj i hi j hj eq := by
    exact congrArg Fin.val (pos_inj I ((phys I ⟨i,hi⟩).symm.trans (eq.trans (phys I ⟨j,hj⟩))))
  forward p hp := by
    obtain ⟨u,v,h,eq⟩ := edge_at I hp
    simpa only [tail_at,head_at,eq,back] using (show u.val<v.val from form_forward I h)
  head_lt p hp := by
    obtain ⟨u,v,_,eq⟩ := edge_at I hp
    simpa only [head_at,eq,back] using v.isLt
  incoming j hj p := by
    let v : V I := ⟨j,hj⟩
    change p∈ports _ _ Prod.snd _ ↔ _
    rw [ports_iff]
    simp only [pair_count,head_at]
    change (count I≤p ∧ p<count I+(edges I).length ∧ (edgeAt I p).2=pos I v) ↔
      (net I).Port p ∧ time I.terminals.length I.n (edgeAt I p).2=j
    have port : (net I).Port p ↔ count I≤p ∧ p<count I+(edges I).length := by simp [RoutingSweep.Network.Port,net,network,edges,count]
    rw [port,and_assoc]
    refine and_congr_right fun lo => and_congr_right fun hi => ?_
    obtain ⟨_,w,_,eq⟩ := edge_at I (port.mpr ⟨lo,hi⟩)
    rw [eq,back]
    exact ⟨fun e => congrArg Fin.val (pos_inj I e),fun e => congrArg (pos I) (Fin.ext e : w=v)⟩
  outgoing j hj p := by
    let v : V I := ⟨j,hj⟩
    change p∈ports _ _ Prod.fst _ ↔ _
    rw [ports_iff]
    simp only [pair_count,tail_at]
    change (count I≤p ∧ p<count I+(edges I).length ∧ (edgeAt I p).1=pos I v) ↔
      (net I).Port p ∧ time I.terminals.length I.n (edgeAt I p).1=j
    have port : (net I).Port p ↔ count I≤p ∧ p<count I+(edges I).length := by simp [RoutingSweep.Network.Port,net,network,edges,count]
    rw [port,and_assoc]
    refine and_congr_right fun lo => and_congr_right fun hi => ?_
    obtain ⟨w,_,_,eq⟩ := edge_at I (port.mpr ⟨lo,hi⟩)
    rw [eq,back]
    exact ⟨fun e => congrArg Fin.val (pos_inj I e),fun e => congrArg (pos I) (Fin.ext e : w=v)⟩

theorem arc_iff (u v : V I) : Arc (net I) u v ↔ EdgeForm I u v := by
  constructor
  · rintro ⟨p,hp,tail,head⟩
    obtain ⟨a,b,h,eq⟩ := edge_at I hp
    simp only [tail_at,head_at,eq,back] at tail head
    exact (Fin.ext tail : a=u) ▸ (Fin.ext head : b=v) ▸ h
  · intro h
    have mem := (mem_edges I _).mpr ⟨u,v,h,rfl⟩
    obtain ⟨j,lim,eq⟩ := List.getElem_of_mem mem
    let p := count I+j
    have atP : edgeAt I p=(pos I u,pos I v) := by simp only [edgeAt,p,Nat.add_sub_cancel_left,List.getD_eq_getElem _ _ lim,eq]
    refine ⟨p,?_,by rw [tail_at,atP,back],by rw [head_at,atP,back]⟩
    simpa only [RoutingSweep.Network.Port,net,network,pair_count,edges,count,p,Nat.le_add_right,
      true_and,Nat.add_lt_add_iff_left] using lim

end Lax528502Proofs.PlanInstance
