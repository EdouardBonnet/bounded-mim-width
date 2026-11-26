import Lax528502.CliqueConstruction
import Lax528502Proofs.RoutingSweep
import Mathlib.Data.List.GetD

namespace Lax528502Proofs.PlanLayout

open Lax528502.CliqueConstruction RoutingSweep

abbrev Pair := ℕ × ℕ
def total (l n : ℕ) := (l+n)+l
def old (l v : ℕ) := 2*l+v

/-- The private terminals are interleaved in the cliques. Their time order
puts all sources first, all original vertices next, and all sinks last. -/
def position (l n j : ℕ) :=
  if j<l then 2*j else if j<l+n then old l (j-l) else 2*(j-(l+n))+1
def time (l n p : ℕ) :=
  if p<2*l then if p%2=0 then p/2 else l+n+p/2 else l+(p-2*l)

@[simp] theorem pos_source {l n j : ℕ} (hj : j<l) : position l n j=2*j := by simp [position,hj]
@[simp] theorem pos_old {l n j : ℕ} (hj : j<n) : position l n (l+j)=old l j := by
  simp [position,show ¬l+j<l by omega,hj]
@[simp] theorem pos_sink {l n j : ℕ} : position l n (l+n+j)=2*j+1 := by
  simp [position,show ¬l+n+j<l by omega,show ¬l+n+j<l+n by omega]
@[simp] theorem time_source {l n j : ℕ} (hj : j<l) : time l n (2*j)=j := by
  simp [time,show 2*j<2*l by omega]
@[simp] theorem time_sink {l n j : ℕ} (hj : j<l) : time l n (2*j+1)=l+n+j := by
  simp only [time,if_pos (by omega : 2*j+1<2*l),show (2*j+1)%2=1 by omega,show (2*j+1)/2=j by omega]
  simp
@[simp] theorem time_old (l n v : ℕ) : time l n (old l v)=l+v := by simp [time,old]

theorem position_lt {l n j : ℕ} (hj : j<total l n) : position l n j<total l n := by
  unfold total at *
  unfold position old; split_ifs <;> omega

theorem time_position {l n j : ℕ} (hj : j<total l n) : time l n (position l n j)=j := by
  unfold total at hj
  rcases lt_or_ge j l with first|later
  · rw [pos_source first,time_source first]
  rcases lt_or_ge j (l+n) with mid|last
  · obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le later
    rw [pos_old (by omega),time_old]
  · obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le last
    rw [pos_sink,time_sink (by omega)]

theorem position_time {l n p : ℕ} (hp : p<total l n) : position l n (time l n p)=p := by
  unfold total at hp
  by_cases first : p<2*l
  · by_cases even : p%2=0
    · have e : p=2*(p/2) := by omega
      conv_lhs => rw [time,if_pos first,if_pos even,pos_source (by omega)]
      omega
    · have e : p=2*(p/2)+1 := by omega
      rw [time,if_pos first,if_neg even,pos_sink]; omega
  · rw [time,if_neg first,pos_old (by omega),old]; omega

theorem time_lt {l n p : ℕ} (hp : p<total l n) : time l n p<total l n := by
  unfold total time at *; split_ifs <;> omega

def indexed (xs : List Pair) (f : Pair → ℕ → Pair) := xs.zipIdx.map fun e => f e.1 e.2
def augmented (l : ℕ) (arcs pairs : List Pair) :=
  indexed pairs (fun x i => (2*i,old l x.1)) ++ arcs.map (fun e => (old l e.1,old l e.2)) ++
  indexed pairs (fun x i => (old l x.2,2*i+1))

def ports (count : ℕ) (edges : List Pair) (side : Pair → ℕ) (v : ℕ) :=
  (edges.zipIdx.filter (fun e => side e.1 == v)).map fun e => count+e.2

theorem in_index {A : Type} (xs : List A) (x : A) (j : ℕ) :
    (x,j)∈xs.zipIdx ↔ ∃ bound : j<xs.length, x=xs[j] := by
  constructor
  · intro mem
    obtain ⟨_,lim,eq⟩ := List.mem_zipIdx mem
    simp only [Nat.zero_add,Nat.sub_zero] at lim eq
    exact ⟨lim,eq⟩
  · rintro ⟨bound,rfl⟩
    have mem := List.getElem_mem (l := xs.zipIdx) (n := j) (by simpa using bound)
    simpa only [List.getElem_zipIdx,Nat.zero_add] using mem

theorem ports_iff (nv : ℕ) (es : List Pair) (side : Pair → ℕ) (v p : ℕ) :
    p∈ports nv es side v ↔ nv≤p ∧ p<nv+es.length ∧ side (es.getD (p-nv) (0,0))=v := by
  constructor
  · rintro mem
    obtain ⟨⟨x,i⟩,hit,rfl⟩ := List.mem_map.mp mem
    obtain ⟨inList,test⟩ := List.mem_filter.mp hit
    obtain ⟨bound,rfl⟩ := (in_index ..).mp inList
    simp only [Nat.add_sub_cancel_left,List.getD_eq_getElem es _ bound]
    exact ⟨by omega,by omega,beq_iff_eq.mp test⟩
  · rintro ⟨ge,lim,eq⟩
    let j := p-nv
    have bound : j<es.length := by dsimp [j]; omega
    apply List.mem_map.mpr
    refine ⟨(es[j],j),List.mem_filter.mpr ⟨(in_index ..).mpr ⟨bound,rfl⟩,?_⟩,?_⟩
    · apply beq_iff_eq.mpr
      exact (congrArg side (List.getD_eq_getElem es (0,0) bound).symm).trans eq
    · dsimp [j]; omega

theorem indices {A B : Type} (xs : List A) (f : ℕ → B) :
    xs.zipIdx.map (fun e => f e.2) = (List.range xs.length).map f := by
  change xs.zipIdx.map (f ∘ Prod.snd) = _
  rw [← List.map_map, List.zipIdx_map_snd, List.range_eq_range']

def labels (n : ℕ) (pairs : List Pair) :=
  pairs.zipIdx.map (fun e => 2*e.2) ++ (List.range n).map (old pairs.length) ++ pairs.zipIdx.map (fun e => 2*e.2+1)

theorem labels_eq (n : ℕ) (pairs : List Pair) :
    labels n pairs=(List.range (total pairs.length n)).map (position pairs.length n) := by
  let l := pairs.length
  unfold labels
  rw [indices pairs (fun i => 2*i),indices pairs (fun i => 2*i+1),total,
    List.range_add,List.range_add,List.map_append,List.map_append,List.map_map,List.map_map]
  simp only [List.append_assoc]
  apply congrArg₂ List.append
  · apply List.map_congr_left; intro i hi; exact (pos_source (List.mem_range.mp hi)).symm
  · apply congrArg₂ List.append
    · apply List.map_congr_left; intro i hi; exact (pos_old (List.mem_range.mp hi)).symm
    · apply List.map_congr_left; intro i _; exact pos_sink.symm

theorem labels_length (n : ℕ) (pairs : List Pair) : (labels n pairs).length=total pairs.length n := by simp [labels_eq]

def network (n : ℕ) (arcs pairs : List Pair) : Network :=
  let l := pairs.length
  let nv := total l n
  let es := augmented l arcs pairs
  let pos := position l n
  let arcAt := fun p => es.getD (p-nv) (0,0)
  { vertices := nv
    edges := es.length
    position := pos
    enter := fun j => ports nv es Prod.snd (pos j)
    leave := fun j => ports nv es Prod.fst (pos j)
    tail := fun p => time l n (arcAt p).1
    head := fun p => time l n (arcAt p).2 }

theorem list_edge (n : ℕ) (arcs pairs : List Pair) (p : ℕ) (hp : (network n arcs pairs).Port p) :
    (augmented pairs.length arcs pairs).getD (p-total pairs.length n) (0,0) ∈ augmented pairs.length arcs pairs := by
  let es := augmented pairs.length arcs pairs
  let nv := total pairs.length n
  change nv≤p ∧ p<nv+es.length at hp
  have bound : p-nv<es.length := by omega
  change es.getD (p-nv) (0,0) ∈ es
  rw [List.getD_eq_getElem es _ bound]
  exact List.getElem_mem _

end Lax528502Proofs.PlanLayout
