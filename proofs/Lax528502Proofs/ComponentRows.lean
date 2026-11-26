import Lax528502Proofs.ArchiveComponents

set_option backward.isDefEq.respectTransparency false

namespace Lax528502Proofs.ComponentRows

open Lax271696.GraphEncoding ArchiveComponents WordPrograms WordEnumeration
open scoped Classical

variable {n : ℕ}

def block (r : Fin n → Tape) (i : Fin n) := r i++r i
def rows (r : Fin n → Tape) := List.ofFn (block r)
def count (r : Fin n → Tape) := (List.ofFn r).flatten.length
def start (r : Fin n → Tape) (j : ℕ) := ((rows r).take j).flatten.length
def offsets (r : Fin n → Tape) := List.ofFn (fun i : Fin (n+1) => start r i.val)
def encode (r : Fin n → Tape) := n::count r::(offsets r++(rows r).flatten)

@[simp] theorem length_rows (r : Fin n → Tape) : (rows r).length=n := List.length_ofFn
@[simp] theorem length_offsets (r : Fin n → Tape) : (offsets r).length=n+1 := List.length_ofFn

theorem spans (r : Fin n → Tape) : (rows r).flatten.length=2*count r := by
  have eq : rows r=(List.ofFn r).map (fun x => x++x) := by
    apply List.ext_getElem (by simp); intro i h k; simp [rows,block]
  have lengths (x : List Tape) : (x.map (fun t => t++t)).flatten.length=2*x.flatten.length := by
    induction x with
    | nil => simp
    | cons a x h => simp only [List.map_cons,List.flatten_cons,List.length_append,h]; omega
  rw [eq]; exact lengths _

theorem after (r : Fin n → Tape) (u : Fin n) : start r (u.val+1)=start r u.val+(block r u).length := by
  have h : u.val<(rows r).length := by rw [length_rows]; exact u.isLt
  simp only [start,List.take_succ_eq_append_getElem h,List.flatten_append,List.flatten_singleton,List.length_append]
  simp [rows]

theorem position (r : Fin n → Tape) {j : ℕ} (h : j≤n) : offset (encode r) j=start r j := by
  have lim : j<(offsets r).length := by simp; omega
  rw [offset,show 2+j=(j+1)+1 by omega]
  change (offsets r++(rows r).flatten).getD j 0=_
  rw [MatrixRead.get_left _ _ _ _ lim,List.getD_eq_getElem _ _ lim]
  simp only [offsets,List.getElem_ofFn]

theorem cell (r : Fin n → Tape) (j : ℕ) : target (encode r) j=(rows r).flatten.getD j 0 := by
  unfold target; change (n::count r::(offsets r++(rows r).flatten)).getD (3+n+j) 0=_
  rw [show 3+n+j=(((offsets r).length+j)+1)+1 by simp; omega]
  exact MatrixRead.get_right ..

theorem spanCell (r : Fin n → Tape) (u : Fin n) (j : ℕ) (h : j<(block r u).length) :
    target (encode r) (start r u.val+j)=(block r u).getD j 0 := by
  have lim : u.val<(rows r).length := by rw [length_rows]; exact u.isLt
  have part := (List.take_append_drop u.val (rows r)).symm
  rw [List.drop_eq_getElem_cons lim] at part
  have eq : (rows r)[u.val]=block r u := by simp [rows]
  rw [eq] at part
  rw [cell]
  change (rows r).flatten.getD (((rows r).take u.val).flatten.length+j) 0=_
  conv_lhs => enter [1]; rw [part,List.flatten_append,List.flatten_cons]
  rw [MatrixRead.get_right,MatrixRead.get_left _ _ _ _ h]

theorem valid (G : SimpleGraph (Fin n)) (r : Fin n → Tape)
    (bounds : ∀ u v, v∈r u → v<n) (edges : ∀ u v : Fin n, v.val∈r u ↔ G.Adj u v) :
    EncodesGraph (encode r) n G := by
  have m : edgeCount (encode r)=count r := rfl
  refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
  · rw [m]; simp only [encode,List.length_cons,List.length_append,length_offsets,spans]; omega
  · rw [position _ (by omega)]; simp [start]
  · rw [position _ le_rfl,start,List.take_of_length_le (length_rows _).le,spans,m]
  · intro j hj
    rw [position _ hj.le,position _ hj]; exact (after r ⟨j,hj⟩) ▸ Nat.le_add_right _ _
  · intro j hj
    have lim : j<(rows r).flatten.length := by rwa [spans,←m]
    rw [cell,List.getD_eq_getElem _ _ lim]
    obtain ⟨row,mem,hit⟩ := List.mem_flatten.mp (List.getElem_mem (l := (rows r).flatten) lim)
    obtain ⟨u,eq⟩ := List.mem_ofFn.mp mem
    subst row; exact bounds u _ (by simpa [block] using hit)
  · intro u v
    rw [position _ u.isLt.le,position _ u.isLt,after,← edges]
    have inBlock : v.val∈block r u ↔ v.val∈r u := by simp [block]
    constructor
    · intro hit
      obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp (inBlock.mpr hit)
      exact ⟨start r u.val+j,Nat.le_add_right ..,Nat.add_lt_add_left hj _,
        (spanCell r u j hj).trans ((List.getD_eq_getElem _ _ hj).trans eq)⟩
    · rintro ⟨j,lo,hi,hit⟩
      let k := j-start r u.val
      have ok : k<(block r u).length := by dsimp [k]; omega
      have rewrite : j=start r u.val+k := by dsimp [k]; omega
      have word := spanCell r u k ok
      rw [← rewrite,hit,List.getD_eq_getElem _ _ ok] at word
      exact inBlock.mp (word ▸ (List.getElem_mem (l := block r u) ok))

noncomputable def neighbors (G : SimpleGraph (Fin n)) (u : Fin n) : Tape := by
  classical exact ((List.finRange n).filter fun v => decide (G.Adj u v)).map Fin.val

noncomputable def ofGraph (G : SimpleGraph (Fin n)) : CSR where
  n := n
  graph := G
  words := encode (neighbors G)
  valid := valid G _ (fun u v h => by
    obtain ⟨j,_,eq⟩ := List.mem_map.mp h; exact eq ▸ j.isLt) (fun u v => by
      classical simp only [neighbors,List.mem_map,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
                exact ⟨fun ⟨a,h,e⟩ => (Fin.ext e : a=v) ▸ h,fun h => ⟨v,h,rfl⟩⟩)

end Lax528502Proofs.ComponentRows
