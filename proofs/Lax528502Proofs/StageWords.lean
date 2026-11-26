import Lax528502Proofs.HierarchyGeometry

namespace Lax528502Proofs.StageWords

open Lax528502 Lax528502.Fringes Lax528502.AuxiliaryTree Lax228581.TwinWidth
open Lax528502Proofs.HierarchyTree Lax528502Proofs.HierarchyGeometry Lax528502Proofs.PrefixLayout

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (o : Fin n ≃ V) {G : SimpleGraph V}
variable (S : PartitionSequence G 2)

noncomputable def wordAt (i : ℕ) (X : Finset V) := (stageTree S (vertices o) i X).elim [] (Tree.word o)

theorem length_at {i : ℕ} (hi : i ≤ S.stepCount) {X : Finset V} (hx : X ∈ auxiliary G S i) :
    (wordAt o S i X).length = 2*X.card-1 := by
  obtain ⟨t,e,h,_⟩ := stage_correct S (all_vertices o) hi hx
  simpa only [wordAt,e,Option.elim_some] using valid_length o h

theorem leaf_word (v : V) : wordAt o S 0 (part S 0 v) = [(o.symm v).val+2] := by
  classical
  have hv : ({v} : Finset V) ∈ auxiliary G S 0 := by rw [starts]; simp [singletonPartition]
  rw [part_eq S (Nat.zero_le _) hv (Finset.mem_singleton_self _)]
  have find : (vertices o).find? (fun x => decide (x ∈ ({v} : Finset V))) = some v := by
    cases e : (vertices o).find? (fun x => decide (x ∈ ({v} : Finset V))) with
    | none => simpa using List.find?_eq_none.mp e v (all_vertices o v)
    | some u => simpa using List.find?_some e
  simp only [wordAt,stageTree,find,Option.map_some,Option.elim_some,Tree.word]

private theorem all_words {α β : Type} {f : α → Option β} (w : β → List ℕ) (xs : List α)
    (total : ∀ x ∈ xs, ∃ t, f x = some t) :
    (xs.filterMap f).length = xs.length ∧ (xs.filterMap f).map w = xs.map fun x => (f x).elim [] w := by
  induction xs with
  | nil => simp
  | cons a l ih =>
    obtain ⟨t,h⟩ := total a (by simp)
    obtain ⟨hl,hm⟩ := ih (fun x hx => total x (by simp [hx]))
    simp [h,hl,hm]

theorem joined {i : ℕ} (hi : i < S.stepCount) (v : V) :
    wordAt o S (i+1) (part S (i+1) v) =
      frame (blocks o S i v).length 0 ((blocks o S i v).map (wordAt o S i)) := by
  let ts := (blocks o S i v).filterMap (stageTree S (vertices o) i)
  obtain ⟨t,ht,_,_⟩ := stage_correct S (all_vertices o) hi (part_spec S hi v).1
  have hj : join ts = some t := ht
  have h := word_join o ts hj
  obtain ⟨len,words⟩ := all_words (Tree.word o) (blocks o S i v) (f := stageTree S (vertices o) i) (by
    intro X hx
    have u := (PartitionHierarchy.mem_constituents.mp ((mem_blocks o S hi v).mp hx)).1
    obtain ⟨x,e,_,_⟩ := stage_correct S (all_vertices o) hi.le u
    exact ⟨x,e⟩)
  unfold ts at h
  rw [len,words] at h
  change (stageTree S (vertices o) (i+1) (part S (i+1) v)).elim [] (Tree.word o) = _
  rw [ht]
  exact h

private theorem lengths_sum {α : Type} [DecidableEq α] {xs : List α} (w : α → List ℕ) (f : α → ℕ)
    (nd : xs.Nodup) (eq : ∀ x ∈ xs, (w x).length = f x) :
    (xs.map w).flatten.length = xs.toFinset.sum f := by
  induction xs with
  | nil => simp
  | cons a l ih =>
    obtain ⟨na,nl⟩ := List.nodup_cons.mp nd
    simp [na,eq a (by simp),ih nl (fun x hx => eq x (by simp [hx]))]

theorem gap {i : ℕ} (hi : i < S.stepCount) (v : V) {a b : List (Finset V)}
    (eq : blocks o S i v = a++part S i v::b) :
    displacement (blocks o S i v).length (a.map (wordAt o S i)) = shift o S i v := by
  have nd : (a++part S i v::b).Nodup := eq ▸ (show (blocks o S i v).Nodup from ordered_nodup ..)
  have before := earlier_split o S hi v eq
  have earlierLength (X : Finset V) (h : X ∈ a) := length_at o S hi.le
    (PartitionHierarchy.mem_constituents.mp ((mem_blocks o S hi v).mp (eq ▸ List.mem_append_left _ h))).1
  rw [displacement,shift,lengths_sum _ _ nd.of_append_left earlierLength,before,List.length_map,
    ← List.toFinset_card_of_nodup nd.of_append_left,before,blocks_length o S hi v]

theorem child {i : ℕ} (hi : i < S.stepCount) (v : V) :
    Interval (wordAt o S (i+1) (part S (i+1) v)) (shift o S i v) (wordAt o S i (part S i v)) := by
  have inc := (mem_blocks o S hi v).mpr (family_self S hi v)
  obtain ⟨a,b,h⟩ := List.append_of_mem inc
  rw [joined o S hi v,← gap o S hi v h]
  have w : (blocks o S i v).map (wordAt o S i) =
      a.map (wordAt o S i) ++ wordAt o S i (part S i v)::b.map (wordAt o S i) := by simp [h]
  rw [w]
  exact child_interval ..

noncomputable def root := wordAt o S S.stepCount Finset.univ

theorem last_part (v : V) : part S S.stepCount v = Finset.univ := by
  let _ : Nonempty V := ⟨v⟩
  exact part_eq S le_rfl (ends S) (Finset.mem_univ v)

theorem embedded (i : ℕ) (hi : i ≤ S.stepCount) (v : V) :
    Interval (root o S) (origin o S i v) (wordAt o S i (part S i v)) := by
  by_cases last : i = S.stepCount
  · subst i
    rw [last_part S v,origin_last]
    exact Interval.start _
  · have step : i < S.stepCount := by omega
    rw [origin_step o S step v]
    exact (embedded (i+1) step v).trans (child o S step v)
termination_by S.stepCount-i

theorem leaf_position (v : V) : (root o S)[origin o S 0 v]? = some ((o.symm v).val+2) := by
  have leaf := embedded o S 0 (Nat.zero_le _) v
  rw [leaf_word] at leaf
  exact leaf.get (j := 0) rfl

theorem fork_position {i : ℕ} (hi : i < S.stepCount) (v : V) (branch : 2 ≤ (family S i v).card) :
    (root o S)[origin o S (i+1) v]? = some 0 := by
  have loc := embedded o S (i+1) hi v
  rw [joined o S hi v] at loc
  have bound := (PartitionHierarchy.child_bound G S i hi _ (part_spec S hi v).1).1
  change (family S i v).card ≤ 5 at bound
  have size := blocks_length o S hi v
  apply loc.get (j := 0)
  have forks := first_fork (ws := (blocks o S i v).map (wordAt o S i))
    (by simpa only [List.length_map,size] using branch) (by simpa only [List.length_map,size] using bound)
  simpa only [List.length_map] using forks

end Lax528502Proofs.StageWords
