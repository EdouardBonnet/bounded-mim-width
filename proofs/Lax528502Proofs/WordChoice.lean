import Lax528502Proofs.WordLogic
import Lax528502Proofs.Representatives

set_option backward.isDefEq.respectTransparency false

namespace Lax528502Proofs.WordChoice

open Lax759944.BinaryWordEncoding WordPrograms WordEnumeration BudgetIteration CountingOutput
open scoped Classical

variable {X : Type}

/-- The second entry counts the position of the winning entry from the
right, starting at 1. A zero entry denotes an ineligible candidate. -/
def top : Tape → ℕ × ℕ
  | [] => (0,0)
  | v::vs =>
    if 0<v ∧ (top vs).1≤v then (v,vs.length+1) else top vs

theorem topBound (xs : Tape) : ((top xs).1=0 ∨ (top xs).1∈xs) ∧ (top xs).2≤xs.length := by
  induction xs with
  | nil => simp [top]
  | cons a xs ih =>
    rw [top]; split_ifs
    · simp
    · exact ⟨ih.1.imp_right (List.mem_cons_of_mem a),ih.2.trans (Nat.le_succ _)⟩

def suffix (xs : Tape) (j : ℕ) := xs.drop (xs.length-j)

theorem nextSuffix (xs : Tape) {j : ℕ} (hj : j<xs.length) :
    suffix xs (j+1)=xs.getD (xs.length-(j+1)) 0::suffix xs j := by
  let i := xs.length-(j+1)
  have fit : i<xs.length := by dsimp [i]; omega
  have adj : i+1=xs.length-j := by dsimp [i]; omega
  change xs.drop i=xs.getD i 0::xs.drop _
  rw [List.drop_eq_getElem_cons fit,List.getD_eq_getElem _ _ fit,adj]

theorem countRight (src : X → Tape) : Scalar src (fun x => (top (src x)).2) := by
  let n (x : X) := (src x).length
  let val (x : X) (j : ℕ) := top (suffix (src x) j)
  let stage (x : X) (j : ℕ) := pack (src x) [(val x j).1,(val x j).2]
  let input (t : Index n) := t.2.val::stage t.1 t.2.val
  let data : Realizes input (fun t => stage t.1 t.2.val) := WordPrograms.drop (identity input) (literal input 1)
  let raw : Realizes input (fun t => src t.1) := first data
  let vals : Realizes input (fun t => [(val t.1 t.2.val).1,(val t.1 t.2.val).2]) := rest data
  let i : Scalar input (fun t => t.2.val+1) := add (head (identity input)) (literal input 1)
  let v := read raw (sub (WordPrograms.length raw) i)
  let test := WordLogic.and (WordPrograms.compare (literal input 0) v) (WordLogic.le (head vals) v)
  let upd := branch test (v.append i) vals
  have one : Realizes input (fun t => stage t.1 (t.2.val+1)) := by
    apply (packed raw upd).congr
    rintro ⟨x,⟨j,hj⟩⟩
    have hlen : (suffix (src x) j).length=j := by simp [suffix]; change j<(src x).length at hj; omega
    let u := (src x).getD ((src x).length-(j+1)) 0
    let t := top (suffix (src x) j)
    change pack (src x) (@ite Tape (0<u ∧ t.1≤u) (Classical.propDecidable _) [u,j+1] [t.1,t.2]) =
      pack (src x) [(top (suffix (src x) (j+1))).1,(top (suffix (src x) (j+1))).2]
    rw [nextSuffix _ hj,top,hlen]
    change pack (src x) (@ite Tape (0<u ∧ t.1≤u) (Classical.propDecidable _) [u,j+1] [t.1,t.2]) =
      pack (src x) [(if 0<u ∧ t.1≤u then (u,j+1) else t).1,(if 0<u ∧ t.1≤u then (u,j+1) else t).2]
    by_cases win : 0<u ∧ t.1≤u <;> simp [win]
  have initial : Realizes src (fun x => stage x 0) :=
    (packed (identity src) ((literal src 0).append (literal src 0))).congr (fun _ => by simp [stage,val,suffix,top,pack])
  have space (x : X) (j : ℕ) (_ : j≤n x) : bitSize (stage x j)≤(5*Polynomial.X+5).eval (bitSize (src x)) := by
    let xs := src x
    have h := topBound (suffix xs j)
    have first : (val x j).1.size≤bitSize xs := by
      rcases h.1 with z|hit
      · change (top (suffix xs j)).1.size≤_; rw [z]; exact Nat.zero_le _
      · exact Nat.size_le.mpr (word_lt_bits (List.mem_of_mem_drop hit))
    have snd := h.2.trans (show (suffix xs j).length≤xs.length by simp [suffix])
    have d := length_le_bits xs
    have b := Nat.size_le.mpr (Nat.lt_two_pow_self (n := (val x j).2))
    have c := Nat.size_le.mpr (Nat.lt_two_pow_self (n := xs.length))
    change (val x j).2≤xs.length at snd
    change bitSize (pack xs [_,_])≤_
    simp only [pack,bit_cons,bit_append,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]
    change _+1+(bitSize xs+(_+1+(_+1+0)))≤5*bitSize xs+5
    omega
  have all := BudgetIteration.fold n stage (rawLength src) initial one Polynomial.X (5*Polynomial.X+5)
    (fun x => by simpa using length_le_bits (src x)) space
  have last : Realizes src (fun x => [(top (src x)).1,(top (src x)).2]) := by
    apply (rest all).congr; intro x; simp [val,suffix,n]
  exact read last (literal src 1)

variable {src : X → Tape} {A : X → Type}
variable (items : (x : X) → List (A x)) (can : (x : X) → A x → Prop) (score : (x : X) → A x → ℕ)

noncomputable def weight {α : Type} (p : α → Prop) (f : α → ℕ) (a : α) := if p a then f a+1 else 0
noncomputable def best {α : Type} (p : α → Prop) (f : α → ℕ) (xs : List α) :=
  (xs.filter fun a => decide (p a)).argmax f

private def Describes {α : Type} (f : α → ℕ) (xs : List α) (r : ℕ × ℕ) : Option α → Prop
  | none => r=(0,0)
  | some a => ∃ i : Fin xs.length, xs.get i=a ∧ r=(f a+1,xs.length-i.val)

private theorem indexSpec {α : Type} (p : α → Prop) (f : α → ℕ) (xs : List α) :
    Describes f xs (top (xs.map (weight p f))) (best p f xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    let v := weight p f a
    let tail := top (xs.map (weight p f))
    have original : Describes f xs tail (best p f xs) := ih
    have extend {b : α} (h : Describes f xs tail (some b)) : Describes f (a::xs) tail (some b) := by
      obtain ⟨i,e,k⟩ := h; exact ⟨i.succ,e,k.trans (by simp)⟩
    have win : Describes f (a::xs) (f a+1,xs.length+1) (some a) := ⟨0,rfl,by simp⟩
    by_cases ok : p a
    · have add : best p f (a::xs)=(best p f xs).casesOn (some a) (fun c => if f a<f c then some c else some a) := by
        simp [best,ok,List.argmax_cons]
      rw [add,List.map_cons,top,List.length_map,show weight p f a=f a+1 by simp [weight,ok]]
      cases eq : best p f xs with
      | none =>
        rw [eq] at original
        have h : tail=(0,0) := original
        change (top (xs.map (weight p f)))=(0,0) at h
        simpa only [h,Nat.zero_le,Nat.zero_lt_succ,and_self,if_true] using win
      | some b =>
        have h : Describes f xs tail (some b) := eq ▸ original
        obtain ⟨i,e,r⟩ := h
        have fst : (top (xs.map (weight p f))).1=f b+1 := congrArg Prod.fst r
        by_cases lt : f a<f b
        · simpa [fst,lt,show ¬f b≤f a by omega] using (extend (b := b) ⟨i,e,r⟩)
        · simpa [fst,lt,show f b≤f a by omega] using win
    · have eq : best p f (a::xs)=best p f xs := by simp [best,ok]
      rw [eq,List.map_cons,top,show weight p f a=0 by simp [weight,ok]]
      simp only [lt_self_iff_false,false_and,if_false]
      cases h : best p f xs with
      | none => rw [h] at original; exact original
      | some b => exact extend (h ▸ original)

/-- Return the requested representation of the first maximum-score
eligible candidate. An empty list is returned when no candidate qualifies. -/
theorem choose (emit : (x : X) → A x → Tape)
    (size : Number src (fun x => (items x).length))
    (test : Predicate (indexed src (fun x => (items x).length)) (fun t => can t.1 ((items t.1).get t.2)))
    (value : Scalar (indexed src (fun x => (items x).length)) (fun t => score t.1 ((items t.1).get t.2)))
    (entry : Realizes (indexed src (fun x => (items x).length)) (fun t => emit t.1 ((items t.1).get t.2))) :
    Realizes src (fun x => (best (can x) (score x) (items x)).elim [] (emit x)) := by
  let n (x : X) := (items x).length
  let weights (x : X) := (items x).map (weight (can x) (score x))
  let r (x : X) := (top (weights x)).2
  have scores : Realizes src weights := by
    apply (WordLogic.arrayFin n (fun x i => weight (can x) (score x) ((items x).get i)) size
      (select test (add value (literal _ 1)) (literal _ 0))).congr
    intro x; exact List.ofFn_getElem_eq_map ..
  have right : Scalar src r := scores.comp (countRight weights)
  have bound (x : X) : r x≤n x := by simpa [weights,n,r] using (topBound (weights x)).2
  apply WordLogic.casesOn (p := fun x => 0<r x) (WordPrograms.compare (literal src 0) right)
  · let pos (x : {x : X // 0<r x}) : Fin (n x.val) := ⟨n x.val-r x.val,by have := x.property; have := bound x.val; omega⟩
    let inject (x : {x : X // 0<r x}) : Index n := ⟨x.val,pos x⟩
    let a : Scalar (src ∘ Subtype.val) (fun x : {x : X // 0<r x} => (pos x).val) :=
      sub (size.scalar.pull Subtype.val) (right.pull Subtype.val)
    let prep := a.append (identity (src ∘ Subtype.val))
    apply (prep.comp (entry.pull inject)).congr
    intro x
    have h := indexSpec (can x.val) (score x.val) (items x.val)
    cases eq : best (can x.val) (score x.val) (items x.val) with
    | none =>
      rw [eq] at h
      have zero : r x.val=0 := congrArg Prod.snd h
      exact False.elim ((Nat.ne_of_gt x.property) zero)
    | some c =>
      rw [eq] at h
      obtain ⟨i,hi,top⟩ := h
      have dist : r x.val=n x.val-i.val := congrArg Prod.snd top
      have equal : pos x=i := Fin.ext (by change n x.val-r x.val=i.val; have h : i.val<n x.val := i.isLt; omega)
      change emit x.val ((items x.val).get (pos x))=emit x.val c
      rw [equal,hi]
  · apply (empty _).congr
    intro x
    have h := indexSpec (can x.val) (score x.val) (items x.val)
    cases eq : best (can x.val) (score x.val) (items x.val) with
    | none => rfl
    | some c =>
      rw [eq] at h
      obtain ⟨i,_,top⟩ := h
      have dist : r x.val=n x.val-i.val := congrArg Prod.snd top
      have lim : i.val<n x.val := i.isLt
      have zero := x.property
      exact False.elim (by omega)

end Lax528502Proofs.WordChoice
