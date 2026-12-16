module

public import LateOpenedEpoch
public import LatePhysicalRetainedMatrix
public import LatePhysicalCoveredLog
public import LatePhysicalPrivateEpoch
public import LateEpochMargins
public import LatePrivateAverage

@[expose] public section

/-! Astra 6.2. On one original supported and usable limiting field tuple,
the actual private recorder, ordered public pivot search and coded
marked solve give a proper divisor with the inverse-genus probability. -/
noncomputable section
namespace LateOpenedEpochRate
open Filter Finset Real IntegerInputScales FifthIncoming FifthIncomingPublic FifthWindowCase
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (reserve fieldDegree)
open NativeMixedLedger
open MainPrivateGenusLimit (Rough squareMapCard)
open MainPrivateStoppedDriver MainPrivateQuotaRun MainPrivateStoppedClassLaw MainPrivatePostQuota MainPrivateEpochProbability
open MainPrivateJointSign MainPrivateScreenScan
open LateAddressedSlots (tapes)
open LateOpenedEpoch (Tuple Work pivot Pre Toss post factorMass)
open LateAuxiliaryPivotQueue (covered)
open KalaiClassLaw KalaiCompositeRow KalaiCompositeHalving KalaiCompositeAmbient KalaiPhysicalPrivateRow
open PrivateWindowMinimum (represented)
open LatePrivateSourceCoverage (mask)
open LateMainSourceNativeSearch (bad)
open CantorPointCountFibres
open FastEllipticTargetOnly (TargetTriples)
open scoped Topology Classical BigOperators
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 150000

theorem actual {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : LPPPointCountFibres) {c : ℝ} (cp : 0<c) (models : TargetTriples c) :
    ∀ᶠ N : ℕ in atTop,Odd N → Rough N → ∀u v : ℕ,∀[Fact (2<u)] [Fact (2<v)] [NeZero (u*v)],
    u*v=N → u.Coprime (3*v) → ∀n m : ℕ,n+2=mainDegree (u*v) → m+2=fieldDegree k (u*v) →
    ∀A : Tuple k (u*v) n m,A.covers →
    let S:=represented (mask (k:=k) true A.large A.main.base.form (bad (k:=k) A.large A.main.base.form) A.z.val)
    ¬MainPhysicalPrivateQuota.misses (KalaiCompositeRow.positive (u:=u) (v:=v)) (KalaiOuterAcceptance.scale_covers (u*v)) S (reserve k/32) →
    (1/(squareMapCard (u*v):ℝ))*(1/4:ℝ)≤factorMass A := by
  have late' : 12≤k := by omega
  filter_upwards [LatePhysicalPrivateEpoch.reached late rh grh lpp cp models,LateEpochMargins.eventual k,
    LatePhysicalRetainedMatrix.marked late,LatePhysicalCoveredLog.actual late,
    LateOpenedAuxiliaryQuota.fixed rh grh (CantorPointCountFibres.publishedFibres lpp) late']
    with N preRate margins marked coveredLog auxRate
  intro odd rough u v hu hv nz eq
  subst N
  intro cop n m dn dm A covering S rich
  let N:=u*v
  let R:=LatePrivateCutoffs.raw k N
  let hK:=KalaiOuterAcceptance.scale_covers N
  let Hpre:=LateEpochMargins.pre k N
  let Hpost:=LateEpochMargins.post N
  have before (I : Classes u v) (good : GoodShared S I) :
      Hpre≤∑ b : Pre A,LatePrivateArray.physicalWeight A.source b*physicalEventMass hK
        (fun t=>profitable (recorded R A.limits (tapes A.source b) I (endpointClasses I t)).result) := by
    exact preRate odd rough u v rfl n m dn dm A.main A.auxSeed A.large A.positiveBits A.env A.auxEnv
      A.z A.aux A.mainOK rich (fun i q=>(A.probes i q).val) I good
  have after (I : Classes u v) (_ : GoodShared S I) (b : Pre A) (ends : Fin R→Classes u v) :
      let L:=recorded R A.limits (tapes A.source b) I (endpointClasses I ends)
      L.result=.rows → Hpost≤∑z : Toss A b,
        if ReplySuccess (post A b z L) then PublicReachedCoinLaw.weight z else 0 := by
    intro L reached
    have cover : LateAuxiliaryPivotQueue.covered N L :=
      coveredLog u v rfl rough n A.main.base A.large A.env A.z.val A.z.property A.mainOK
        (A.F.bad none) R A.limits I (endpointClasses I ends) b
    have abort:=auxRate rough m N.size R dm A.auxSeed A.positiveBits A.auxEnv A.aux A.auxForms A.auxOK covering L cover
    apply LateReachedMarkedPost.reached k A.F A.guards A.book A.usable A.pack (Work A) (pivot A)
      A.source A.limits b I ends L rfl (exp (-H N)) abort
    intro bits words ret
    exact marked u v rfl rough n m N.size A.main A.auxSeed A.large A.positiveBits A.env A.auxEnv A.z A.aux
      A.mainOK A.probes A.safe A.guards A.book b I (endpointClasses I ends) reached bits words ret
  have low:=LatePrivateAverage.fromReached hK cop S R A.limits (tapes A.source) (post A)
    (LatePrivateArray.physicalWeight A.source) (fun _ z=>PublicReachedCoinLaw.weight z)
    (LatePrivateArray.weight_nonneg A.source) (fun _ z=>PublicReachedCoinLaw.weight_nonneg z)
    (fun _=>PublicReachedCoinLaw.weight_sum) Hpre Hpost margins.1 margins.2.1 margins.2.2.1 before after
  exact (mul_le_mul_of_nonneg_left margins.2.2.2 (by positivity : 0≤1/(squareMapCard (u*v):ℝ))).trans low
end LateOpenedEpochRate
set_option linter.hashCommand false in
#print axioms LateOpenedEpochRate.actual
