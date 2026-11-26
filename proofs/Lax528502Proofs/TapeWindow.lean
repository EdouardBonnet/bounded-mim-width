import Lax528502Proofs.VertexScans

namespace Lax528502Proofs.TapeWindow

open Lax528502Proofs.CountingTerms Lax528502Proofs.CountingLogic Lax528502Proofs.VertexScans

variable {k l : ℕ}

/-- Evaluate a query on a logical tape held in a contiguous interval of
the working array. Each sum retains its logical domain. -/
def translate : {k : ℕ} → Term k → {l : ℕ} → Term l → Term l → Term l → (Fin k → Term l) → Term l
  | _, .lit a, _, _, _, _, _ => .lit a
  | _, .var j, _, _, _, _, vars => vars j
  | _, .length, _, _, len, _, _ => len
  | _, .domain, _, _, _, dom, _ => dom
  | _, .input a, _, off, len, dom, vars =>
    let j := translate a off len dom vars
    choose (len-j) (.input (off+j)) 0
  | _, .bin op a b, _, off, len, dom, vars =>
    .bin op (translate a off len dom vars) (translate b off len dom vars)
  | _, .sum a, _, off, len, dom, vars =>
    scan dom (translate a (lift off) (lift len) (lift dom) (Fin.cases here (lift ∘ vars)))

theorem value (a : Term k) (xs ys : List ℕ) (N M offset : ℕ) (hM : M ≤ N)
    (get : ∀ j < ys.length, xs.getD (offset+j) 0 = ys.getD j 0)
    (off len dom : Term l) (vars : Fin k → Term l) (ρ : Fin l → ℕ) (η : Fin k → ℕ)
    (hoff : off.eval xs N ρ = offset) (hlen : len.eval xs N ρ = ys.length) (hdom : dom.eval xs N ρ = M)
    (hvars : ∀ j, (vars j).eval xs N ρ = η j) :
    (translate a off len dom vars).eval xs N ρ = a.eval ys M η := by
  induction a generalizing l with
  | lit | length | domain => first | rfl | exact hlen | exact hdom
  | var j => exact hvars j
  | bin op a b ha hb => simp only [translate,Term.eval,ha off len dom vars ρ η hoff hlen hdom hvars,
      hb off len dom vars ρ η hoff hlen hdom hvars]
  | input a ih =>
    simp only [translate,eval_choose,eval_sub,hlen,ih off len dom vars ρ η hoff hlen hdom hvars,
      Nat.sub_pos_iff_lt,Term.eval,hoff]
    split_ifs with inside
    · exact get _ inside
    · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt inside)]
  | sum a ih =>
    rw [translate,scan_value xs N ρ _ _ hdom hM (fun j => a.eval ys M (Fin.cases j.val η))]
    · exact Fin.sum_univ_eq_sum_range (fun j => a.eval ys M (Fin.cases j η)) M
    · intro j
      apply ih _ _ _ _ _ (Fin.cases j.val η)
      · simpa using hoff
      · simpa using hlen
      · simpa using hdom
      · intro v; exact Fin.cases rfl (fun q => by simpa using hvars q) v

end Lax528502Proofs.TapeWindow
