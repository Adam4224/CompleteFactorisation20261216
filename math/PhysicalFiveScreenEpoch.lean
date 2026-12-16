module

public import PhysicalRealizedPost
public import PrivateAddressedPrintedDebit

@[expose] public section

/-! Astra 6.2. On an initialized tuple supplying the printed main,
auxiliary and probe populations, the five private screens and the
actual post-quota public algorithm return a proper factor with
probability at least one quarter of the inverse square-map index. -/
noncomputable section
namespace PhysicalFiveScreenEpoch
open Finset Filter Real IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingPublic
open FifthIncomingNormalization (M)
open MainTopRecursiveInterface MainPrivateStoppedDriver MainPrivateEpochSuccess MainPrivateJointSign
open MainPrivateStoppedClassLaw MainPrivateEpochProbability MainPrivatePostQuota MainPrivatePrintedEpochLimit
open KalaiClassLaw KalaiCompositeHalving KalaiCompositeRow KalaiCompositeAmbient KalaiPhysicalPrivateRow
open KalaiAdaptiveTranscript PrivateAddressedSlots PrivateAddressedArray
open PrivateWindowMinimum (represented)
open MainExecutedNormHeight (Supported)
open FastEllipticPublished (PublishedTriples)
open PhysicalNativeSetup PhysicalColumnAllowance PhysicalMarkedContinuation
open scoped Classical BigOperators Topology
set_option maxRecDepth 24000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 9000000
attribute [local irreducible] printedRaw MainPrivateStoppedDriver.printedCounter

def coefficient (N : ℕ) := (1-(nativeDebit N+exp (-H N)))*((1-exp (-H N))*(105/128:ℝ))/2

theorem eventually_quarter : ∀ᶠ N : ℕ in atTop,(1/4:ℝ)≤coefficient N := by
  have tail : Tendsto (fun N : ℕ=>exp (-H N)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp FifthOwnRationalPopulation.timeTop)
  have l : Tendsto coefficient atTop (𝓝 ((1-(0+0))*((1-0)*(105/128:ℝ))/2)) :=
    ((tendsto_const_nhds.sub (native_vanishes.add tail)).mul
      ((tendsto_const_nhds.sub tail).mul_const (105/128))).div_const 2
  exact (l.eventually (lt_mem_nhds (by norm_num : (1/4:ℝ)<(1-(0+0))*((1-0)*(105/128:ℝ))/2))).mono (fun _ h=>h.le)

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : CantorPointCountFibres.LPPPointCountFibres) {c : ℝ} (cp : 0<c) (models : PublishedTriples c)
    (reserve : ℚ) (resPos : 0<reserve) (power : ℕ) :
    ∀ᶠ N : ℕ in atTop, Odd N → MainPrivateGenusLimit.Rough N →
      ∀ u v : ℕ,∀ [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)],∀ (_eq : u*v=N) {n : ℕ}
      (degree : n+2=mainDegree (u*v)) (_cop : u.Coprime (3*v)),
      0<u*v → ¬(u*v).Prime →
      ∀(b : Polynomial (ZMod 2))(mo : b.Monic)(ir : Irreducible b)(bd : b.natDegree=n+2)
      (base : FifthIncomingPublic.BaseFamily (u*v) n (M (u*v)) b),
      let A := asInternal degree mo ir bd base
      ∀Q∈fieldPrimes (M (u*v)),∀r∈offsets (M (u*v)),IsUnit (Q:ZMod (u*v)) →
      ∀xs : List (Option ℤ),xs.length=n+2 → Supported (u*v) xs →
      ∀(bad : ℤ)(k : ℕ)(hK : cap (u*v)≤2^k),
      let X : Context (u*v) := ⟨n,A,Q,r,xs,bad,reserve⟩
      let S := represented (MainFivePrivateClasses.mask A base.form Q r xs)
      ∀ (xm : PhysicalRetainedLedger.admissible X) (P : Pool (u*v)) (p : Probes P X xm)
        (C : Checked P X xm p),
      let F:=family P X xm p
      metadata F≤N.size^power → P.covers →
      ¬MainPhysicalPrivateQuota.misses KalaiCompositeRow.positive hK S tiny →
      (1/(MainPrivateGenusLimit.squareMapCard (u*v):ℝ))*(1/4:ℝ)≤factorMass F C.guard C.book C.usable P.fields X hK := by
  have tail : Tendsto (fun N : ℕ=>exp (-H N)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp FifthOwnRationalPopulation.timeTop)
  have both : Tendsto (fun N : ℕ=>nativeDebit N+exp (-H N)) atTop (𝓝 0) := by
    simpa using native_vanishes.add tail
  filter_upwards [eventual_native_inputs rh grh,MainRoutedSchedule.windowBounds,
    PrivateAddressedPrintedDebit.original_printed_prequota rh grh lpp cp models reserve resPos,
    both.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),PhysicalColumnAllowance.sized power,
    PhysicalRealizedPost.original rh grh lpp, FifthOwnRationalPopulation.timeTop.eventually_gt_atTop 0,
    eventually_quarter] with N native widths pre small sized postRate hpos quarter
  intro odd rough u v hu hv nz eq n degree cop np composite b mo ir bd base A Q Qmem r rmem unit xs len sup
    bad k hK X S xm P p C F «meta» covers fit
  subst N
  have wins (j : Fin 5) q (hq : MainRoutedSchedule.Tagged (u*v) j q) :
      q≤MainPrivateScreenReports.cutoff (u*v) j :=
    MainPrivateScreenRepresented.bound_cutoff (fun i s h => (widths i s h).2) hq
  have e0 : 0≤1-exp (-H (u*v)) := by
    rw [sub_nonneg,Real.exp_le_one_iff]
    linarith only [hpos]
  have e1 : 1-exp (-H (u*v))≤1 := by linarith only [Real.exp_pos (-H (u*v))]
  have q0 : 0≤(1-exp (-H (u*v)))*(105/128:ℝ) := mul_nonneg e0 (by norm_num)
  have q1 : (1-exp (-H (u*v)))*(105/128:ℝ)≤1 :=
    (mul_le_mul_of_nonneg_right e1 (by norm_num : (0:ℝ)≤105/128)).trans (by norm_num)
  have first := native odd rough u v rfl k hK S (pages F) (PhysicalColumnAllowance.positive F)
    (sized P.k F «meta») fit
  apply le_trans (mul_le_mul_of_nonneg_left quarter (by positivity : 0≤1/(MainPrivateGenusLimit.squareMapCard (u*v):ℝ)))
  exact MainPrivateThreeWayAverage.averaged hK cop S (pages F) (tapes X)
    (post F C.guard C.book C.usable P.fields X) (physicalWeight X) (fun _ z=>PublicReachedCoinLaw.weight z)
    (weight_nonneg X) (weight_normalized X) (fun _ z=>PublicReachedCoinLaw.weight_nonneg z)
    (fun _=>PublicReachedCoinLaw.weight_sum) (nativeDebit (u*v)) (exp (-H (u*v))) _
    (sub_nonneg.mpr small.le) q0 q1 wins first
    (fun I _=>pre u v rfl degree np composite rough b mo ir bd base Q Qmem r rmem unit xs len sup bad k hK I)
    (fun I _ a t=>postRate u v rfl rough X xm P p C covers a I t)
end PhysicalFiveScreenEpoch
