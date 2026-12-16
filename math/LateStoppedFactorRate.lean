module

public import LateOriginalFactorRate
public import LatePacketStopped
public import LateOriginalRationalTape

@[expose] public section

/-! Astra 6.2. The lower contribution on the actual bounded packets
includes early gcds, failed slots and the good-table factor outcome. -/
noncomputable section
namespace LateStoppedFactorRate
open Filter Real FifthIncoming FifthIncomingPublic FifthWindowCase
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight fieldDegree)
open NativeLateMainJointLaw (Tape law accepted)
open LateOpenedFieldColumns (Seed)
open LateOpenedFamilyBudget (AuxDraw)
open LateUniformOpenedProbes (trip auxiliaryDraws)
open OriginalPhysicalSetupPool (physical execute auxRun)
open LateOriginalFactorRate (opened pay mass)
open LateOriginalRationalTape (packets extend typedMean)
open LatePacketStopped (withSetup stopped)
open MainPrivateGenusLimit (Rough squareMapCard)
open OriginalAuxiliaryPool (FieldDraw)
open NativeMixedLedger (FieldSlot)
open scoped Classical Topology
set_option maxHeartbeats 8500000
set_option maxRecDepth 30000
set_option synthInstance.maxSize 6500
section Program
variable {k u v n m : ℕ} [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)]
variable (S : Seed (u*v) n (M (u*v))) (T : Seed (u*v) m (fieldHeight k (u*v)))
    (large : 64≤(u*v).size) (jp : 0<(u*v).size)
    (env : 0<envSize (M (u*v))) (pool : 0<envSize (fieldHeight k (u*v)))
    (w : ∀i : FieldSlot (u*v).size,NativeMixedPrepared.Family.width (N:=(u*v)) i≤LateUniformProbeFamily.width (u*v))

abbrev rawPay := extend large jp env pool (pay S T large jp env pool w)
abbrev fullPay := withSetup (N:=(u*v)) S.base.form T.base.form (rawPay S T large jp env pool w)
def probability (test : ℕ→Bool) := stopped (k:=k) large test S.base.form T.base.form (fullPay S T large jp env pool w)

theorem attained
    (z : {z : Tape // z∈(law k (u*v) (M (u*v)) (n+2) large env).support}) (aux : Fin (u*v).size→AuxDraw k (u*v) m jp pool) :
    fullPay S T large jp env pool w (trip z.val) (auxiliaryDraws aux)=pay S T large jp env pool w z aux := by
  have ext:=LateOriginalRationalTape.extend_at large jp env pool (pay S T large jp env pool w) z aux
  by_cases acc : accepted (N:=(u*v)) S.base.form z.val
  · have given : physical (N:=u*v) S.base.form (trip z.val)=.row (MainParentChildIncidences.tapeForm z.val.1.1 z.val.1.2 (S.base.form z.val.1.1 z.val.1.2) z.val.2) := acc
    let D:=opened S T large jp env pool w z aux acc
    have changePay : pay S T large jp env pool w z aux=LateOpenedProbePayoff.mean D := dif_pos acc
    unfold fullPay withSetup execute
    rw [given]
    cases e : auxRun (physical (N:=u*v) T.base.form) (auxiliaryDraws aux) with
    | failed => exact (changePay.trans (LateOpenedProbePayoff.failedMean D e)).symm
    | factor d pf => exact (changePay.trans (LateOpenedProbePayoff.factorMean D d pf e)).symm
    | row fs => exact ext
  · unfold fullPay withSetup execute pay
    rw [dif_neg acc]
    cases e : physical (N:=(u*v)) S.base.form (trip z.val) with
    | failed => rfl
    | factor d pf => rfl
    | row f =>
      have canonical := (PhysicalFieldSetup.returned _ _ _ _ f e).coefficients
      exact False.elim (acc (e.trans (congrArg MainInternalChildLoop.Outcome.row canonical)))

theorem attached (test : ℕ→Bool) (correct : ∀p,test p=true ↔ p.Prime) :
    LatePacketSurvival.survival k (u*v)*mass S T large jp env pool w≤probability S T large jp env pool w test := by
  have eq:=LateOriginalRationalTape.packet_eq (n:=n) (m:=m) large jp env pool test correct (fullPay S T large jp env pool w)
  have hit:=LatePacketStopped.original (k:=k) large test S.base.form T.base.form (rawPay S T large jp env pool w)
  apply le_trans _ hit
  rw [show PhysicalRationalEpochTape.one test _ _ _ _ _=packets k (u*v) n m large test (fullPay S T large jp env pool w) from rfl,eq]
  apply le_of_eq
  apply congrArg (LateOriginalRationalTape.totalLive k (u*v) * ·)
  unfold mass typedMean
  apply FiniteExpectation.Law.congr
  intro z _
  apply FiniteExpectation.Law.congr
  intro aux _
  exact (attained S T large jp env pool w z aux).symm
end Program
end LateStoppedFactorRate
set_option linter.hashCommand false in
#print axioms LateStoppedFactorRate.attached
