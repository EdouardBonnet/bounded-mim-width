import Lax528502Proofs.BagTape
import Lax528502Proofs.CountingBuffer

namespace Lax528502Proofs.PowerBuffer

open Lax528502Proofs.CountingProgram Lax528502Proofs.CountingBuffer Lax528502Proofs.BagTape
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning Lax528502Proofs.MatrixRead

private def storePower := Com.seq
  (.store "words" (.add (.var (reg 1)) (.var "j")) (.var "power"))
  (.seq (.assign "power" (.mul (.var "power") (.var "base")))
    (.assign "j" (.add (.var "j") (.lit 1))))

private def finish := Com.seq (.store "words" (.add (.var (reg 1)) (.var "rounds")) (.lit 0))
  (.seq (.assign (reg 1) (.add (.var (reg 1)) (.var "rounds"))) (.assign (reg 0) (.var "power")))

/-- Append the place values for reading tuple digits, leaving the geometric
search bound in the domain register. -/
def prepare := Com.seq (.assign "base" (.add (.get "words" (.lit 1)) (.lit 2)))
  (.seq (.assign "rounds" (.add (.mul (.lit 4) (.sub (.get "words" (.lit 0)) (.lit 1))) (.lit 7)))
    (.seq (.assign "power" (.lit 1)) (.seq (.seq (.assign "j" (.lit 0))
      (.while (.lt (.var "j") (.var "rounds")) storePower)) finish)))

private structure Filled (xs : List ℕ) (n t : ℕ) (σ : Env) : Prop where
  length : σ.vars (reg 1) = xs.length
  base : σ.vars "base" = n+2
  rounds : σ.vars "rounds" = BagTape.rounds t
  index : σ.vars "j" ≤ BagTape.rounds t
  power : σ.vars "power" = (n+2)^σ.vars "j"
  capacity : (σ.arrs "words").length = xs.length+BagTape.rounds t+1
  original : ∀ j < xs.length, (σ.arrs "words")[j]? = some (xs.getD j 0)
  digits : ∀ j < σ.vars "j", (σ.arrs "words")[xs.length+j]? = some ((n+2)^j)

private theorem iteration (xs : List ℕ) (n t B : ℕ) (roomB : xs.length+rounds t+1 < B) (domB : domain n t < B) :
    Spec B (fun σ => Filled xs n t σ ∧ σ.vars "j" < rounds t) storePower
      (fun σ τ => Filled xs n t τ ∧ τ.vars "j" = σ.vars "j"+1) 13 := by
  rintro σ ⟨h,lt⟩
  let j := σ.vars "j"
  have pos : 0 < n+2 := by omega
  have domEq : domain n t = (n+2)^rounds t := rfl
  have jb : j < B := lt.trans (by omega)
  have old := (Nat.pow_le_pow_right pos h.index).trans_lt domB
  have powerB := (Nat.pow_le_pow_right pos lt).trans_lt domB
  have bSmall : n+2 < B := by
    apply lt_of_le_of_lt _ domB
    simpa only [domain,pow_one] using Nat.pow_le_pow_right pos (show 1 ≤ rounds t by simp [rounds])
  have room : xs.length+j < (σ.arrs "words").length := by rw [h.capacity]; omega
  let μ := σ.setArr "words" (xs.length+j) ((n+2)^j)
  let ν := μ.setVar "power" ((n+2)^(j+1))
  have addr := evalB_bin (op := .add) (readVar h.length (by omega : xs.length < B)) (readVar (x := "j") rfl jb)
    (show xs.length+j < B by omega)
  have write := Run.store (a := "words") addr (readVar h.power old) room
  have mult : Run B (.assign "power" (.mul (.var "power") (.var "base"))) μ ν 4 := by
    simpa [ν,j,pow_succ,Expr.size] using Run.assign (x := "power") (evalB_bin (σ := μ) (op := .mul)
      (readVar h.power old) (readVar h.base bSmall) (by simpa only [Bop.apply,pow_succ] using powerB))
  have idx : ν.vars "j" = j := by simp [ν,μ,j]
  have inc := Run.assign (x := "j") (evalB_bin (op := .add) (readVar idx jb) (evalB_lit (by omega : 1 < B))
    (show j+1 < B by omega))
  refine ⟨_,(write.seq (mult.seq inc)).mono (by simp [Expr.size]),?_,by simp [j]⟩
  refine ⟨by simpa [ν,μ,reg] using h.length,by simpa [ν,μ] using h.base,by simpa [ν,μ] using h.rounds,
    by simpa using lt,by simp [ν],by simpa [ν,μ] using h.capacity,?_,?_⟩
  · intro a ha
    simp only [Env.setVar,ν,μ,Env.setArr,ite_true,List.getElem?_set_ne (by omega : xs.length+j ≠ a)]
    exact h.original a ha
  · intro a ha
    have hle : a ≤ j := by simpa using ha
    rcases lt_or_eq_of_le hle with less | rfl
    · simp only [Env.setVar,ν,μ,Env.setArr,ite_true,List.getElem?_set_ne (by omega : xs.length+j ≠ xs.length+a)]
      exact h.digits a less
    · simp [ν,μ,Env.setArr,List.getElem?_set_self room]

theorem prepare_run (rest : List ℕ) (n t B : ℕ) (σ : Env)
    (ready : Ready (t::n::rest) (t::n::rest).length σ)
    (capacity : (σ.arrs "words").length = (t::n::rest).length+rounds t+1)
    (roomB : (t::n::rest).length+rounds t+1 < B) (domB : domain n t < B)
    (tB : t < B) (nB : n < B) :
    ∃ τ, Run B prepare σ τ (20*rounds t+60) ∧ Ready (prepared (n::rest) n t) (domain n t) τ ∧ τ.out = σ.out := by
  let xs := t::n::rest
  have digitsPos : 7 ≤ rounds t := by simp [rounds,tupleLength]
  have rB : rounds t < B := by omega
  have seven : 7 < B := by omega
  have baseB : n+2 < B := by
    apply lt_of_le_of_lt _ domB
    simpa only [domain,pow_one] using Nat.pow_le_pow_right (show 0 < n+2 by omega) (show 1 ≤ rounds t by omega)
  have readN := evalB_get (evalB_lit (σ := σ) (by omega : 1<B)) (ready.data 1 (by simp)) nB
  let μ := σ.setVar "base" (n+2)
  let ν := μ.setVar "rounds" (rounds t)
  let ο := ν.setVar "power" 1
  have initB : Run B (.assign "base" (.add (.get "words" (.lit 1)) (.lit 2))) σ μ 5 :=
    Run.assign (evalB_bin (op := .add) readN (evalB_lit (by omega)) baseB)
  have readT := evalB_get (evalB_lit (σ := μ) (by omega : 0<B)) (ready.data 0 (by simp)) tB
  have sub := evalB_bin (op := .sub) readT (evalB_lit (by omega : 1<B)) ((Nat.sub_le t 1).trans_lt tB)
  have prod := evalB_bin (op := .mul) (evalB_lit (by omega : 4<B)) sub (show 4*(t-1)<B by
    simp only [rounds,tupleLength] at rB; omega)
  have endR : 4*(t-1)+7 = rounds t := by simp [rounds,tupleLength,Nat.add_assoc]
  have sum := evalB_bin (op := .add) prod (evalB_lit seven) (show 4*(t-1)+7<B by rwa [endR])
  have initR : Run B (.assign "rounds" (.add (.mul (.lit 4) (.sub (.get "words" (.lit 0)) (.lit 1))) (.lit 7))) μ ν 9 := by
    simpa [ν,Expr.size,endR] using Run.assign (x := "rounds") sum
  have initP : Run B (.assign "power" (.lit 1)) ν ο 2 := Run.assign (evalB_lit (by omega))
  have start : Filled xs n t (ο.setVar "j" 0) := by
    refine ⟨by simpa [ο,ν,μ,reg,xs] using ready.length,by simp [ο,ν,μ],by simp [ο,ν],by simp,by simp [ο],
      capacity,fun j hj => ready.data j hj.le,by simp⟩
  obtain ⟨ς,loop,full,last⟩ := (Spec.forRangeZero "j" "rounds" (Filled xs n t) (rounds t) 13 rB
    (fun _ h => h.index) (fun _ h => h.rounds) (iteration xs n t B roomB domB)).run start
  have room : xs.length+rounds t < (ς.arrs "words").length := by rw [full.capacity]; omega
  change xs.length+rounds t+1 < B at roomB
  have rawB : xs.length < B := by omega
  have addrB : xs.length+rounds t < B := by omega
  have addr := evalB_bin (op := .add) (readVar full.length rawB) (readVar full.rounds rB) addrB
  have zero := Run.store (a := "words") addr (evalB_lit (by omega : 0<B)) room
  let ξ := ς.setArr "words" (xs.length+rounds t) 0
  let κ := ξ.setVar (reg 1) (xs.length+rounds t)
  let τ := κ.setVar (reg 0) (domain n t)
  have update : Run B (.assign (reg 1) (.add (.var (reg 1)) (.var "rounds"))) ξ κ 4 :=
    Run.assign (evalB_bin (op := .add) (readVar full.length rawB) (readVar full.rounds rB) addrB)
  have power : κ.vars "power" = domain n t := by
    simp only [κ,ξ,Env.setVar,Env.setArr,reg]; simpa [domain,last] using full.power
  have updateD : Run B (.assign (reg 0) (.var "power")) κ τ 2 := Run.assign (readVar power domB)
  have run : Run B prepare σ τ (20*rounds t+60) :=
    (initB.seq (initR.seq (initP.seq (loop.seq (zero.seq (update.seq updateD)))))).mono (by simp [Expr.size]; omega)
  refine ⟨τ,run,⟨by simp [τ],by simp [τ,κ,prepared,powers,xs]; omega,?_⟩,run.out_eq (by decide)⟩
  change ∀ a ≤ (xs++powers n t).length, (ξ.arrs "words")[a]? = some ((xs++powers n t).getD a 0)
  intro a ha
  have plen : (powers n t).length = rounds t := by simp [powers]
  by_cases orig : a < xs.length
  · rw [get_left _ _ _ _ orig]
    simpa only [ξ,Env.setArr,ite_true,List.getElem?_set_ne (by omega : xs.length+rounds t ≠ a)] using full.original a orig
  · let j := a-xs.length
    have split : a = xs.length+j := by dsimp [j]; omega
    have hj : j ≤ rounds t := by simp only [List.length_append,plen] at ha; omega
    rcases lt_or_eq_of_le hj with lt | eq
    · rw [split,get_right]
      have hv := full.digits j (last ▸ lt)
      simp only [ξ,Env.setArr,ite_true,List.getElem?_set_ne (by omega : xs.length+rounds t ≠ xs.length+j),hv,
        powers,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range,List.length_range,lt,dif_pos,
        Option.map_some,Option.getD_some]
    · rw [split,eq,get_right]
      simp [ξ,Env.setArr,List.getElem?_set_self room,List.getD_eq_getElem?_getD,List.getElem?_eq_none plen.le]

end Lax528502Proofs.PowerBuffer
