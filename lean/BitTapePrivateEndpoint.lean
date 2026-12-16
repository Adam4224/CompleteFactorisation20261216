module

public import BitTapePrivateClass
public import BitYSlotCredit

@[expose] public section

/-! Count the exact shared gcd guard and the chronological endpoint
step on two classes. Only their short pair codes cross tape boundaries. -/
noncomputable section
namespace BitTape.Private.Endpoint
open BitXCode (T num)
open BitYCost (Within Call)
open BitYPrivate (rowTree pairCodeTree)
open BitYSlotControl (outcome operationFee)
open PrivateCanonicalProduct (PairCode)
open KalaiClassLaw (Reduced)
open TreeIO (width state)
set_option maxRecDepth 34000
set_option maxHeartbeats 6600000

noncomputable abbrev result {N : ℕ} (I J : Reduced N) := PrivateChronological.step N (.ofAccepted I) (.ofAccepted J)
noncomputable def request {N : ℕ} (I J : Reduced N) := T.pair (num N)
  (.pair (pairCodeTree (.ofAccepted I)) (pairCodeTree (.ofAccepted J)))

noncomputable def body : T :=
  let f := BitYSeedBuild.curry 3 BitYSlotControl.wrapper
  let app := T.app (.app (.app f (.fst .arg)) (.fst (.snd .arg))) (.snd (.snd .arg))
  .mk app (.literal .nil)

noncomputable def code := T.pair body .nil

theorem computed (installed : BitYSlotControl.Installed) {N : ℕ} (I J : Reduced N) :
    Call code (request I J) (.pair (outcome (result I J)) (.bit false)) (operationFee N+100) := by
  apply Call.body
  let e := TreeIO.frame body (request I J) .nil
  let ρ := BitYSlotControl.wrapped e N (pairCodeTree (.ofAccepted I)) (pairCodeTree (.ofAccepted J))
  have val := BitYSlotControl.complete I J e (BitYSlotControl.paid_reduce I J installed e)
  have wn := Class.class_width J
  have ha := BitYSlotControl.guard_bound (N:=N) (a:=J.a) (by unfold BitYRetainGauss.width; omega)
  have hb := BitYSlotControl.guard_bound (N:=N) (a:=(BitYSlotControl.output I J).1.a)
    (BitYRetainGauss.endpoint I J).1
  have n := BitYSparseCode.idx 2 (num N) (env:=ρ) rfl
  have i := BitYSparseCode.idx 1 (pairCodeTree (.ofAccepted I)) (env:=ρ) rfl
  have j := BitYSparseCode.idx 0 (pairCodeTree (.ofAccepted J)) (env:=ρ) rfl
  have step : Within BitYSlotControl.wrapper ρ (outcome (result I J)) (operationFee N+50) := by
    unfold BitYSlotControl.wrapper
    rw [BitYSlotControl.core_shape]
    exact (Within.app (.app (.app (.app .lam n .lam) (BitYGuarded.disc n) .lam) i .lam) j val).mono
      (by unfold operationFee; omega)
  have arg : Within .arg e (request I J) 2 := .arg
  exact (Within.mk (.app (.app (.app .lam arg.left .lam) arg.right.left .lam) arg.right.right step) .literal).mono
    (by omega)

noncomputable def guardRequest {N : ℕ} (I : Reduced N) := T.pair (num N) (pairCodeTree (.ofAccepted I))
noncomputable def guardBody : T := .mk ((YPrograms.code.PrivateChronological.guard.app (.fst .arg)).app (.fst (.snd .arg))) (.literal .nil)
noncomputable def guardCode := T.pair guardBody .nil

noncomputable def guardResult {N : ℕ} (I : Reduced N) : T :=
  match PrivateChronological.guard N I.a with
  | none => .nil
  | some d => .pair (num d) .nil

theorem guard_run {N : ℕ} (I : Reduced N) : Call guardCode (guardRequest I)
    (.pair (guardResult I) (.bit false)) (BitYGuarded.allCost N) := by
  apply Call.body
  have a : Within .arg (TreeIO.frame guardBody (guardRequest I) .nil) (guardRequest I) 2 := Within.arg
  have h := BitYGuarded.guard_apply (a:=I.a) a.left a.right.left
  have out : BitYGuarded.result I.a N = guardResult I := by
    by_cases cop : I.a.gcd N=1 <;> simp [guardResult,PrivateChronological.guard,BitYGuarded.result,cop]
  rw [out] at h
  have := BitYGuarded.uniform I
  exact (Within.mk h Within.literal).mono (by omega)

theorem endpoint {N : ℕ} (I J : Reduced N) (pos : 0<N) {r : PrivateChronological.Row N}
    (hit : result I J=.accepted r) : ∃ K : Reduced N, r.endpoint=.ofAccepted K := by
  let _ := MainFivePrivateClasses.quadraticDomain pos
  have neg : KalaiClassLaw.disc N < 0 := by unfold KalaiClassLaw.disc; omega
  obtain ⟨K,eq,_⟩ := PrivateCanonicalProduct.exactEndpoint neg I J
  refine ⟨K,?_⟩
  unfold result PrivateChronological.step PrivateChronological.stepCore at hit
  dsimp only at hit
  rw [eq] at hit
  cases ha : PrivateChronological.guard N (PairCode.ofAccepted J).a with
  | some d => simp [ha] at hit
  | none =>
    cases hb : PrivateChronological.guard N (PairCode.ofAccepted K).a <;>
      simp only [ha,hb,PrivateChronological.Slot.accepted.injEq,reduceCtorEq] at hit
    cases hit
    rfl

end BitTape.Private.Endpoint
