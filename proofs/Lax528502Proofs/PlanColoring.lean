import Lax528502Proofs.PlanRoutes
import Lax528502Proofs.PlanClosing
import Lax528502Proofs.CliqueColoring

namespace Lax528502Proofs.PlanColoring

open Lax528502.DisjointPaths Lax528502.ColoringGadgets Lax528502.CliqueConstruction
open PlanLayout PlanInstance SweepSound CliqueSwitches FreePositions CliquePalette RoutingSweep

private def transfers (nv : ℕ) (es : List Pair) (v : ℕ) (side : Pair → ℕ) :=
  (es.zipIdx.filter (fun e => side e.1 == v)).flatMap fun e => exchange v (nv+e.2)

private theorem star_ports (nv : ℕ) (es : List Pair) (v : ℕ) (side : Pair → ℕ) :
    star v (ports nv es side v)=transfers nv es v side := by
  simp only [ports,FreePositions.star,List.flatMap_map,transfers,Function.comp_def]

theorem step_list (n : ℕ) (aa pp : List Pair) :
    let D := network n aa pp
    (plan n aa pp).steps = .copy :: (D.route ++ reorder (PlanClosing.free pp.length (D.vertices+D.edges)) ++ PlanClosing.swaps pp.length) := by
  let es := augmented pp.length aa pp
  let vs := labels n pp
  let nv := total pp.length n
  change (.copy :: (vs.flatMap (fun v => transfers vs.length es v Prod.snd ++ transfers vs.length es v Prod.fst) ++
    reorder (PlanClosing.free pp.zipIdx.length (vs.length+es.length)) ++ pp.zipIdx.map (fun e => EdgePattern.swap (2*e.2) (2*e.2+1)))) = _
  have len : vs.length=nv := labels_length ..
  rw [len,List.length_zipIdx,indices pp (fun i => EdgePattern.swap (2*i) (2*i+1))]
  change (EdgePattern.copy : Step) :: ((labels n pp).flatMap _ ++ _ ++ _) =
    (EdgePattern.copy : Step) :: ((List.range nv).flatMap _ ++ _ ++ _)
  rw [labels_eq,List.flatMap_map]
  have event : (network n aa pp).event = fun j => transfers nv es (position pp.length n j) Prod.snd ++
      transfers nv es (position pp.length n j) Prod.fst := by
    funext j; simp only [RoutingSweep.Network.event,network,star_ports]; rfl
  rw [event]
  rfl

noncomputable abbrev construction (I : Instance) := plan I.n (arcs I) (pairs I)
noncomputable abbrev active (I : Instance) := (net I).vertices+(net I).edges

theorem color_count (I : Instance) : (construction I).colors=active I+1 := by
  change (labels I.n (pairs I)).length+(augmented (pairs I).length (arcs I) (pairs I)).length+1=_
  rw [labels_length]
  simp only [active,net,network,edges,pair_count]

theorem terminal_bound (I : Instance) : 2*I.terminals.length≤(net I).vertices := by
  rw [vertices]; unfold count total; omega

private theorem legal_exchange {m p q : ℕ} (pq : p<q) (small : q<m) :
    ∀ op∈exchange p q, Legal (m+1) op := by
  intro op hit
  simp only [exchange,List.mem_append,List.mem_reverse,List.mem_map,List.mem_range,List.mem_singleton] at hit
  rcases hit with (⟨i,lim,rfl⟩|rfl)|⟨i,lim,rfl⟩
  · exact ⟨rfl,by omega⟩
  · exact ⟨by omega,by omega⟩
  · exact ⟨rfl,by omega⟩

private theorem legal_star {m p : ℕ} {xs : List ℕ} (bounds : ∀ q∈xs, p<q ∧ q<m) :
    ∀ op∈star p xs, Legal (m+1) op := by
  intro op hit
  obtain ⟨q,hq,atQ⟩ := List.mem_flatMap.mp hit
  exact legal_exchange (bounds q hq).1 (bounds q hq).2 op atQ

private theorem legal_route (D : Network) (O : D.Ordered) :
    ∀ op∈D.route, Legal (D.vertices+D.edges+1) op := by
  intro op hit
  obtain ⟨i,hi,atI⟩ := List.mem_flatMap.mp hit
  have bound := List.mem_range.mp hi
  rcases List.mem_append.mp atI with h|h
  · exact legal_star (fun q hq => by
      obtain ⟨hp,_⟩ := (O.incoming _ bound _).mp hq
      exact ⟨(O.position_lt _ bound).trans_le hp.1,hp.2⟩) op h
  · exact legal_star (fun q hq => by
      obtain ⟨hp,_⟩ := (O.outgoing _ bound _).mp hq
      exact ⟨(O.position_lt _ bound).trans_le hp.1,hp.2⟩) op h

theorem legal (I : Instance) : ∀ op∈(construction I).steps, Legal (construction I).colors op := by
  rw [color_count,construction,step_list]
  simp only [pair_count]
  intro op hit
  rcases List.mem_cons.mp hit with rfl|h
  · trivial
  rcases List.mem_append.mp h with pre|post
  · rcases List.mem_append.mp pre with path|perm
    · exact legal_route _ (ordered I) op path
    · obtain ⟨p,_,atP⟩ := List.mem_flatMap.mp perm
      apply legal_star (xs := (PlanClosing.free I.terminals.length (active I)).filter (p<·)) _ op atP
      intro q hq
      obtain ⟨member,gt⟩ := List.mem_filter.mp hq
      exact ⟨of_decide_eq_true gt,((PlanClosing.mem_free ..).mp member).1⟩
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp post
    have := List.mem_range.mp hi
    have := terminal_bound I
    exact ⟨rfl,by dsimp [active]; omega⟩

theorem legal_pad {k : ℕ} (ops : List Step) (h : ∀ op∈ops, Legal k op) (m a : ℕ) :
    ∀ op∈pad m a ops, Legal k op := by
  induction ops generalizing a with
  | nil =>
    intro op hp
    obtain rfl : op=.copy := (List.mem_replicate.mp hp).2
    trivial
  | cons f fs ih =>
    intro op hit
    rw [pad.eq_def] at hit
    rcases List.mem_append.mp hit with copies|rest
    · obtain rfl : op=.copy := (List.mem_replicate.mp copies).2; trivial
    · rcases List.mem_cons.mp rest with rfl|later
      · exact h _ List.mem_cons_self
      · exact ih (fun s hs => h s (List.mem_cons_of_mem _ hs)) _ _ later

noncomputable abbrev operations (I : Instance) := pad ((construction I).colors-1) 0 (construction I).steps

theorem first (I : Instance) : (operations I)[0]?=some .copy := by
  change (pad _ 0 (plan _ _ _).steps)[0]?=_
  rw [step_list,pad.eq_def]; rfl

theorem colorable_iff (I : Instance) :
    (graph (construction I).colors (operations I)).Colorable (construction I).colors ↔ I.Routable := by
  have hk : 0<(construction I).colors := by rw [color_count]; omega
  have hs : 0<(operations I).length := by
    by_contra small
    have empty := List.length_eq_zero_iff.mp (by omega : (operations I).length=0)
    have hit := first I; rw [empty] at hit; cases hit
  rw [CliqueColoring.colorable_iff hk hs (first I) (legal_pad _ (legal I) _ _),operations,padding,construction,step_list,skip]
  simp only [pair_count]
  rw [PlanClosing.closed _ (ordered I) _ (terminal_bound I),← PlanRoutes.delivered_iff I]
  exact exists_congr fun Q => and_congr_right fun _ => by
    simp only [phys,pos_end,pos_src]

end Lax528502Proofs.PlanColoring
