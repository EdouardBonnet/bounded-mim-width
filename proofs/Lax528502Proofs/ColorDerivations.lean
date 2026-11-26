import Lax528502Proofs.IntervalColors

namespace Lax528502Proofs.ColorDerivations

open Lax528502.MimWidth Lax183560.BranchDecompositions ColorProfiles ColorCodes NeighborProfiles
open RuleEncoding IntervalColors

variable {n : ℕ} (D : Layout n) (G : SimpleGraph (Fin n))

private theorem nodeWidth (t : Tree n) :
    cutMim G t.leaves.toFinset ≤ t.cutWidth (cutMim G) := by
  cases t with
  | leaf v => simp [BinaryTree.leaves,BinaryTree.cutWidth]
  | fork a b => exact le_max_left .. 

theorem segment {pre post : List ℕ} {t : Tree n} (host : D.word=pre++preorder t++post) {i : ℕ}
    (valid : i<D.profiles) : D.group (D.index pre.length (pre.length+(preorder t).length) i)=t.leaves.toFinset := by
  have limit : pre.length+(preorder t).length<D.side := by simp [Layout.side,host]
  rw [D.at_group limit valid,host,ground_interval]

theorem complete (t : Tree n) (pre post : List ℕ) (host : D.word=pre++preorder t++post)
    (nodup : t.leaves.Nodup) (wide : t.cutWidth (cutMim G)≤D.width)
    (i : ℕ) (valid : i<D.profiles) (fit : Fits D.width t.leaves.toFinset (family n D.width D.colors i))
    (feas : Feasible G t.leaves.toFinset (family n D.width D.colors i)) :
    D.reaches G (preorder t).length (D.index pre.length (pre.length+(preorder t).length) i) := by
  induction t generalizing pre post i with
  | leaf v =>
    apply D.later G (Nat.zero_le _)
    change D.base G _
    rw [Layout.base,segment D host valid,D.at_profile valid]
    refine ⟨fit,Or.inr ⟨v,by simp [BinaryTree.leaves],?_⟩⟩
    apply (ColorProfiles.leaf G v _).mp
    simpa [BinaryTree.leaves] using feas
  | fork l r il ir =>
    let S := l.leaves.toFinset
    let T := r.leaves.toFinset
    have disjoint := (List.nodup_append.mp nodup).2.2
    have apart : Disjoint S T := Finset.disjoint_left.mpr fun a hl hr =>
      disjoint a (List.mem_toFinset.mp hl) a (List.mem_toFinset.mp hr) rfl
    have wa : l.cutWidth (cutMim G)≤D.width := (le_max_of_le_right (le_max_left ..)).trans wide
    have wb : r.cutWidth (cutMim G)≤D.width := (le_max_of_le_right (le_max_right ..)).trans wide
    have eq : (Lax183560.BranchDecompositions.BinaryTree.fork l r).leaves.toFinset=S∪T := List.toFinset_append ..
    obtain ⟨P,Q,fp,fq,hp,hq,joined⟩ := (merge G apart ((nodeWidth G l).trans wa) ((nodeWidth G r).trans wb) _).mp (eq ▸ feas)
    obtain ⟨p,sp,ep⟩ := encodeFamily P (fun c => (fp c).2)
    obtain ⟨q,sq,eq'⟩ := encodeFamily Q (fun c => (fq c).2)
    let left := pre++[0]
    let right := left++preorder l
    have lh : D.word=left++preorder l++(preorder r++post) := by
      simpa [left,preorder,treeWord,List.append_assoc] using host
    have rh : D.word=right++preorder r++post := by
      simpa [right,List.append_assoc] using lh
    let li := D.index left.length (left.length+(preorder l).length) p
    let ri := D.index right.length (right.length+(preorder r).length) q
    have groundL : D.group li=S := segment D lh sp
    have groundR : D.group ri=T := segment D rh sq
    have profL : D.profile li=P := (D.at_profile sp).trans ep
    have profR : D.profile ri=Q := (D.at_profile sq).trans eq'
    have boundL : li<D.size := D.bound (by simp [Layout.side,lh]) (by simp [Layout.side,lh]) sp
    have boundR : ri<D.size := D.bound (by simp [Layout.side,rh]) (by simp [Layout.side,rh]) sq
    have lFound := il left _ lh (List.nodup_append.mp nodup).1 wa p sp (ep.symm ▸ fp) (ep.symm ▸ hp)
    have rFound := ir right _ rh (List.nodup_append.mp nodup).2.1 wb q sq (eq'.symm ▸ fq) (eq'.symm ▸ hq)
    let height := (preorder l).length+(preorder r).length
    have hlen : (preorder (.fork l r)).length=height+1 := by simp [preorder,treeWord,height]
    have step : D.clause G (D.index pre.length (pre.length+(preorder (.fork l r)).length) i) li ri := by
      rw [Layout.clause,segment D host valid,D.at_profile valid,groundL,groundR,profL,profR,eq]
      exact ⟨eq ▸ fit,apart,rfl,joined⟩
    rw [hlen] at step ⊢
    rw [Layout.reaches,Function.iterate_succ_apply']
    exact Or.inr ⟨⟨li,boundL⟩,⟨ri,boundR⟩,D.later G (Nat.le_add_right ..) lFound,D.later G (Nat.le_add_left ..) rFound,step⟩

abbrev goal := D.index 0 D.word.length 0
theorem goal_lt : goal D<D.size := D.bound (Nat.succ_pos _) (Nat.lt_succ_self _) D.pos
theorem length_le : D.word.length≤D.size := by
  have mid : D.side≤D.side*D.side := Nat.le_mul_self _
  have top := Nat.mul_le_mul_left (D.side*D.side) D.pos
  simpa only [Nat.mul_one] using (Nat.le_succ D.word.length).trans (mid.trans (by simpa only [Nat.mul_one] using top))

theorem noColors : D.profile (goal D)=fun _ => ∅ := by
  rw [goal,D.at_profile D.pos]
  funext c; ext v; simp [family,vertices,digit]

noncomputable def programInput := state D.size D.size (goal D) (D.base G) (D.clause G)

theorem decision (T : Option (Tree n)) (labels : D.word=encode (Equiv.refl _) T) (valid : Decomposes G D.width T) :
    RuleMachine.solve (programInput D G)=[RuleMachine.truth (G.Colorable D.colors)] := by
  classical
  rw [programInput,solve_eq le_rfl (goal_lt D)]
  apply congrArg (fun p => [RuleMachine.truth p]); apply propext
  change D.reaches G D.size (goal D) ↔ G.Colorable D.colors
  cases T with
  | none =>
    have empty : IsEmpty (Fin n) := valid
    letI := empty
    have group : D.group (goal D)=∅ := Finset.eq_empty_of_forall_notMem (fun v => isEmptyElim v)
    refine ⟨fun _ => ⟨SimpleGraph.Coloring.mk isEmptyElim (fun {u} => isEmptyElim u)⟩,fun _ => ?_⟩
    apply D.later G (Nat.zero_le _)
    exact ⟨fun c => by rw [noColors,group]; simp,Or.inl group⟩
  | some t =>
    obtain ⟨⟨unique,all⟩,width⟩ := valid
    have host : D.word=[]++preorder t++[] := by simpa [encode,preorder] using labels
    have g : D.group (goal D)=Finset.univ := by
      have h := segment D host D.pos; simpa [goal,all,show D.word.length=(preorder t).length by simp [host]] using h
    constructor
    · intro h; apply (ColorProfiles.root G).mp
      exact ⟨D.profile (goal D),g ▸ (D.sound G _ _ h).2⟩
    · intro col
      obtain ⟨_,S,cov,_⟩ := (ColorProfiles.root G).mpr col
      have z : family n D.width D.colors 0=fun _ => ∅ := (D.at_profile (p := 0) (e := D.word.length) D.pos).symm.trans (noColors D)
      have cover : Feasible G t.leaves.toFinset (family n D.width D.colors 0) := by
        rw [all]; exact ⟨S,cov,fun c v hv => False.elim (hv (Finset.mem_univ v))⟩
      have fit : Fits D.width t.leaves.toFinset (family n D.width D.colors 0) := by
        rw [z]; intro c; simp
      have h := complete D G t [] [] host unique width 0 D.pos fit cover
      have eq : (preorder t).length=D.word.length := by simp [host]
      simp only [List.length_nil,Nat.zero_add,eq] at h
      exact D.later G (length_le D) h

end Lax528502Proofs.ColorDerivations
