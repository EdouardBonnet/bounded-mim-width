import Lax528502.CliqueConstruction

namespace Lax528502Proofs.CliqueCoordinates

open Lax528502.CliqueConstruction

abbrev Columns (ops : List Step) := Fin (ops.length+1)
abbrev Vertex (k : ℕ) (ops : List Step) := Fin (vertexCount k ops)
variable {k : ℕ} {ops : List Step}

def raw (i : Columns ops) (a : Fin k) := k*i.val+(k-1-a.val)
def Present (i : Columns ops) (a : Fin k) := 0 < raw i a

theorem present_iff (hk : 0<k) (i : Columns ops) (a : Fin k) :
    Present i a ↔ (0 < i.val ∨ a.val < k-1) := by
  by_cases h : i.val=0
  · simp [Present,raw,h]
  · have hi : 0 < i.val := by omega
    have pos := Nat.mul_pos hk hi
    simp only [Present,raw]; omega

def vertex (i : Columns ops) (a : Fin k) (p : Present i a) : Vertex k ops := by
  have hk : 0<k := Nat.zero_lt_of_lt a.isLt
  have hi := Nat.mul_le_mul_left k i.isLt
  rw [Nat.mul_succ] at hi
  exact ⟨raw i a-1,by unfold vertexCount raw; unfold Present raw at p; omega⟩

def column (hk : 0<k) (u : Vertex k ops) : Columns ops :=
  ⟨(u.val+1)/k,(Nat.div_lt_iff_lt_mul hk).mpr (by
    have h := u.isLt; unfold vertexCount at h; rw [Nat.mul_comm]; omega)⟩

def position (hk : 0<k) (u : Vertex k ops) : Fin k :=
  ⟨k-1-(u.val+1)%k,by omega⟩

@[simp] theorem raw_vertex (i : Columns ops) (a : Fin k) (p : Present i a) : (vertex i a p).val+1=raw i a := by
  change raw i a-1+1=raw i a; unfold Present at p; omega

@[simp] theorem column_vertex (hk : 0<k) (i : Columns ops) (a : Fin k) (p : Present i a) :
    column hk (vertex i a p)=i := by
  apply Fin.ext
  change ((vertex i a p).val+1)/k=i.val
  rw [raw_vertex,raw,Nat.mul_add_div hk,Nat.div_eq_of_lt (by omega),Nat.add_zero]

@[simp] theorem position_vertex (hk : 0<k) (i : Columns ops) (a : Fin k) (p : Present i a) :
    position hk (vertex i a p)=a := by
  apply Fin.ext
  change k-1-((vertex i a p).val+1)%k=a.val
  rw [raw_vertex,raw,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]
  have := a.isLt; omega

theorem raw_place (hk : 0<k) (u : Vertex k ops) : raw (column hk u) (position hk u)=u.val+1 := by
  have small := Nat.mod_lt (u.val+1) hk
  have eq := Nat.mod_add_div (u.val+1) k
  change k*((u.val+1)/k)+(k-1-(k-1-(u.val+1)%k))=u.val+1
  omega

theorem present_place (hk : 0<k) (u : Vertex k ops) : Present (column hk u) (position hk u) := by
  unfold Present; rw [raw_place]; omega

@[simp] theorem vertex_place (hk : 0<k) (u : Vertex k ops) :
    vertex (column hk u) (position hk u) (present_place hk u)=u := by
  apply Fin.ext
  change raw _ _-1=u.val
  rw [raw_place]; omega

theorem place_inj (hk : 0<k) {u v : Vertex k ops} (col : column hk u=column hk v)
    (pos : position hk u=position hk v) : u=v := by
  have ru := raw_place hk u
  rw [col,pos,raw_place] at ru
  exact Fin.ext (Nat.add_right_cancel ru.symm)

def forward (hk : 0<k) (u v : Vertex k ops) :=
  ((column hk v).val=(column hk u).val+1 ∧ (ops[(column hk u).val]?.getD .copy).Edge (position hk u).val (position hk v).val) ∨
  ((column hk u).val=ops.length ∧ (column hk v).val=0 ∧ (position hk u).val<(position hk v).val)

theorem adjacency (hk : 0<k) (u v : Vertex k ops) :
    (graph k ops).Adj u v ↔ u≠v ∧ (column hk u=column hk v ∨ forward hk u v ∨ forward hk v u) := by
  change (_ ∧ (_ ∨ _ ∨ _)) ↔ _
  simp only [Fin.ext_iff,forward,column,position]

theorem within (hk : 0<k) (i : Columns ops) {a b : Fin k} (pa : Present i a) (pb : Present i b) (ne : a≠b) :
    (graph k ops).Adj (vertex i a pa) (vertex i b pb) := by
  apply (adjacency hk ..).mpr
  refine ⟨?_,Or.inl (by simp)⟩
  exact fun eq => ne (by simpa using congrArg (position hk) eq)

theorem across (hk : 0<k) (i j : Columns ops) (step : j.val=i.val+1) (a b : Fin k) (pa : Present i a) (pb : Present j b)
    (edge : (ops[i.val]?.getD .copy).Edge a.val b.val) : (graph k ops).Adj (vertex i a pa) (vertex j b pb) := by
  apply (adjacency hk ..).mpr
  refine ⟨?_,Or.inr (Or.inl (Or.inl ?_))⟩
  · intro eq
    have e : i=j := by simpa using congrArg (column hk) eq
    rw [e] at step; omega
  · simpa only [column_vertex,position_vertex] using And.intro step edge

theorem closing (hk : 0<k) (enough : 0<ops.length) (i j : Columns ops) (last : i.val=ops.length) (first : j.val=0)
    (a b : Fin k) (pa : Present i a) (pb : Present j b) (lt : a<b) :
    (graph k ops).Adj (vertex i a pa) (vertex j b pb) := by
  apply (adjacency hk ..).mpr
  refine ⟨?_,Or.inr (Or.inl (Or.inr ?_))⟩
  · intro eq
    have e : i=j := by simpa using congrArg (column hk) eq
    rw [e,first] at last; omega
  · simpa only [column_vertex,position_vertex] using And.intro last (And.intro first (show a.val<b.val from lt))

end Lax528502Proofs.CliqueCoordinates
