module

public import PhysicalOpenedEpoch
public import RoutedPhysicalTargetElliptic
public import PrivateScreenTargetElliptic

@[expose] public section

/-! Astra 6.2. The same-field prequota debit and actual opened epoch,
using only the central elliptic order estimate on the high calls. -/
noncomputable section
namespace PrivateAddressedSlotTargetElliptic
open PrivateAddressedSlotPrices FastEllipticTargetOnly
open Filter Finset FifthWindowCase FifthIncoming FifthIncomingPublic FifthOwnRationalPopulation
open FifthIncomingNormalization (M)
open MainTopRecursiveInterface MainPrivateScreenReports MainPrivateScreenScan MainPrivateScreenRepresented
open PrivateExecutedScreenTape (reports)
open PrivateAddressedSlots PrivateVirtualUniform
open PrivateWindowPopulations PrivateWindowMinimum
open KalaiClassLaw CantorPointCountFibres
open MainExecutedNormHeight (Supported)
open scoped Classical BigOperators Topology
set_option maxRecDepth 18000
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 4096
theorem physical_prices (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : LPPPointCountFibres) {c : ℝ} (cp : 0<c) (models : TargetTriples c)
    (reserve : ℚ) (positive : 0<reserve) :
    ∀ᶠ N : ℕ in atTop,∀ {n : ℕ} [NeZero N] (degree : n+2=mainDegree N),
      0<N → ¬N.Prime → (∀q : ℕ,q.Prime → q≤2^topBits N → ¬q∣N) →
      ∀(b : Polynomial (ZMod 2))(mo : b.Monic)(ir : Irreducible b)(bd : b.natDegree=n+2)
      (base : FifthIncomingPublic.BaseFamily N n (M N) b),
      let A := asInternal degree mo ir bd base
      ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),IsUnit (Q:ZMod N) →
      ∀xs : List (Option ℤ),xs.length=n+2 → Supported N xs → ∀ bad : ℤ,
      Prices ⟨n,A,Q,r,xs,bad,reserve⟩
        (represented (MainFivePrivateClasses.mask A base.form Q r xs)) := by
  filter_upwards [eventually_covered_norm,PrivateScreenTargetElliptic.numericalFailure rh lpp cp models,
    RoutedPrivateTargetElliptic.completed rh grh lpp cp models reserve positive,
    PrivatePhysicalProduct.returned] with N clean numerical source verified
  intro n nz degree Npos composite rough b mo ir bd base A Q hQ r hr unit xs len supported bad
  let mask := MainFivePrivateClasses.mask A base.form Q r xs
  constructor
  · exact clean mask
  · intro z hz
    have h := numerical mask z hz (initial z.a z.positive)
    apply prob_le_card_data _ (PrivateExecutedScreenTape.unsafeTapes (N:=N) (initial z.a z.positive))
    · intro t
      simp only [PrivateExecutedScreenTape.unsafeTapes,mem_filter,mem_univ,true_and]
    · unfold screenRisk
      apply (div_le_div_iff₀ (by exact_mod_cast PrivateExecutedScreenTape.coinPositive N) (by positivity)).mpr
      rw [mul_comm]
      exact_mod_cast h
  · rintro a ⟨z,hz,rfl⟩ s ready
    let X : Context N := ⟨n,A,Q,r,xs,bad,reserve⟩
    let T := RoutedPrivateFactorSearch.RowTape N Q r reserve s.factors
    let orig := RoutedPrivateFactorSearch.run N n A Q r xs bad reserve s.factors
    have agree (t : T) : defectAt X s t ↔ (orig t).failedFlag=true := by
      change PrivateCheckedPhysicalRow.defect N Q r z.a s.factors (orig t) ↔ (orig t).failedFlag=true
      cases eq : orig t with
      | failed => simp [PrivateCheckedPhysicalRow.defect,MainInternalChildLoop.Outcome.failedFlag]
      | factor d proper => simp [PrivateCheckedPhysicalRow.defect,MainInternalChildLoop.Outcome.failedFlag]
      | row ws =>
        have ok := verified n A rough Q hQ r hr unit xs z.a s ready bad reserve t ws eq
        simp [PrivateCheckedPhysicalRow.defect,MainInternalChildLoop.Outcome.failedFlag,ok]
    have h := source degree Npos composite rough b mo ir bd base Q hQ r hr xs len supported z hz s ready bad
    change (16*2^N.size)*((univ : Finset T).filter (fun t=>(orig t).failedFlag=true)).card≤Fintype.card T at h
    change prob (defectAt X s) ≤ _
    have same : defectAt X s = (fun t : T => (orig t).failedFlag=true) := funext (fun t => propext (agree t))
    let p : T→Prop := fun t => (orig t).failedFlag=true
    let concrete : Finset T := @Finset.filter T p
      (fun t => instDecidableEqBool (orig t).failedFlag true) univ
    have h' : (16*2^N.size)*concrete.card≤Fintype.card T := h
    rw [same]
    apply prob_le_card_data _ concrete
    · intro t
      simp only [concrete,mem_filter,mem_univ,true_and,p]
    · unfold sourceRisk
      apply (div_le_div_iff₀ (by exact_mod_cast PrivatePhysicalRow.rowCoinsPositive N Q r reserve s.factors)
        (by positivity)).mpr
      rw [one_mul,mul_comm]
      exact_mod_cast h'

end PrivateAddressedSlotTargetElliptic
#print axioms PrivateAddressedSlotTargetElliptic.physical_prices

namespace PrivateAddressedDebitTargetElliptic
open FastEllipticTargetOnly
open Filter Finset Real FifthWindowCase FifthIncoming FifthIncomingPublic
open FifthIncomingNormalization (M)
open MainTopRecursiveInterface MainPrivateStoppedDriver MainPrivateEpochSuccess MainPrivateJointSign
open KalaiClassLaw KalaiCompositeHalving KalaiCompositeRow KalaiCompositeAmbient
open KalaiPhysicalPrivateRow KalaiAdaptiveTranscript
open PrivateAddressedSlots PrivateAddressedArray PrivateAddressedSlotPrices
open PrivateWindowMinimum (represented)
open MainExecutedNormHeight (Supported)
open CantorPointCountFibres
open scoped Classical BigOperators Topology
set_option maxRecDepth 18000
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 4096
theorem original_printed_prequota (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : LPPPointCountFibres) {c : ℝ} (cp : 0<c) (models : TargetTriples c)
    (reserve : ℚ) (positive : 0<reserve) :
    ∀ᶠ N : ℕ in atTop,∀u v : ℕ,∀ [Fact (2<u)] [Fact (2<v)],∀ (_eq : u*v=N)
      {n : ℕ} (degree : n+2=mainDegree (u*v)),
      0<u*v → ¬(u*v).Prime → (∀q : ℕ,q.Prime → q≤2^topBits (u*v) → ¬q∣u*v) →
      ∀(b : Polynomial (ZMod 2))(mo : b.Monic)(ir : Irreducible b)(bd : b.natDegree=n+2)
      (base : FifthIncomingPublic.BaseFamily (u*v) n (M (u*v)) b),
      let A := asInternal degree mo ir bd base
      ∀Q∈fieldPrimes (M (u*v)),∀r∈offsets (M (u*v)),IsUnit (Q:ZMod (u*v)) →
      ∀xs : List (Option ℤ),xs.length=n+2 → Supported (u*v) xs →
      ∀(bad : ℤ)(k : ℕ)(hK : cap (u*v)≤2^k)(I : Classes u v),
      let X : Context (u*v) := ⟨n,A,Q,r,xs,bad,reserve⟩
      let S := represented (MainFivePrivateClasses.mask A base.form Q r xs)
      (∑ book : ArrayBook X (printedRaw (u*v)),physicalWeight X book*
        physicalEventMass hK (prequotaFailure X S I book))≤exp (-IntegerInputScales.H N) := by
  filter_upwards [PrivateAddressedSlotTargetElliptic.physical_prices rh grh lpp cp models reserve positive,
    PrivateRawFailureBudget.affordable] with N prices raw
  intro u v hu hv eq n degree np comp rough b mo ir bd base A Q goodQ r goodr unit xs len sup bad k hK I X S
  subst N
  letI : NeZero (u*v) := ⟨np.ne'⟩
  have h := prices degree np comp rough b mo ir bd base Q goodQ r goodr unit xs len sup bad
  exact (original_law_debit hK X S I h).trans raw

end PrivateAddressedDebitTargetElliptic
#print axioms PrivateAddressedDebitTargetElliptic.original_printed_prequota

namespace PhysicalFiveScreenTargetElliptic
open PhysicalFiveScreenEpoch FastEllipticTargetOnly
open Finset Filter Real IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingPublic
open FifthIncomingNormalization (M)
open MainTopRecursiveInterface MainPrivateStoppedDriver MainPrivateEpochSuccess MainPrivateJointSign
open MainPrivateStoppedClassLaw MainPrivateEpochProbability MainPrivatePostQuota MainPrivatePrintedEpochLimit
open KalaiClassLaw KalaiCompositeHalving KalaiCompositeRow KalaiCompositeAmbient KalaiPhysicalPrivateRow
open KalaiAdaptiveTranscript PrivateAddressedSlots PrivateAddressedArray
open PrivateWindowMinimum (represented)
open MainExecutedNormHeight (Supported)
open PhysicalNativeSetup PhysicalColumnAllowance PhysicalMarkedContinuation
open scoped Classical BigOperators Topology
set_option maxRecDepth 24000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 10000000
attribute [local irreducible] printedRaw MainPrivateStoppedDriver.printedCounter
theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : CantorPointCountFibres.LPPPointCountFibres) {c : ℝ} (cp : 0<c) (models : TargetTriples c)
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
    PrivateAddressedDebitTargetElliptic.original_printed_prequota rh grh lpp cp models reserve resPos,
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

end PhysicalFiveScreenTargetElliptic
#print axioms PhysicalFiveScreenTargetElliptic.original

namespace PhysicalOpenedTargetElliptic
open PhysicalOpenedEpoch FastEllipticTargetOnly
open Filter Real PhysicalReturnedMain PhysicalReturnedSlots PhysicalNativeSetup
open NativeInitializedField NativeMixedLedger NativeProbeCheckedFamily
open PhysicalMarkedContinuation PhysicalColumnAllowance FifthIncoming FifthIncomingPublic FifthWindowCase
open MainPrivatePrintedEpochLimit KalaiClassLaw MainTopRecursiveInterface
open AuxiliaryPrintedProfile AuxiliaryPrintedScales OriginalAuxiliaryPool OriginalPhysicalSetupPool
open OriginalPhysicalSetupSelected (Seeds)
open PrivateAddressedSlots MainInternalChildLoop
open FieldIncidences (Form)
open scoped Classical BigOperators Topology
set_option maxRecDepth 23000
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 6000
theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : CantorPointCountFibres.LPPPointCountFibres) {c : ℝ} (cp : 0<c) (models : TargetTriples c)
    (reserve : ℚ) (rp : 0<reserve) (power : ℕ) :
    ∀ᶠ N : ℕ in atTop,Odd N → MainPrivateGenusLimit.Rough N →
    ∀ u v : ℕ,∀ [Fact (2<u)] [Fact (2<v)] [NeZero (u*v)],∀ (_eq : u*v=N),u.Coprime (3*v) →
    ∀ (pos : 0<u*v),¬(u*v).Prime → ∀{n m : ℕ} (S : Seeds (u*v) n m) (dn : n+2=mainDegree (u*v))
      (dm : m+2=ActualFieldDegree.degree d (u*v)) (a : FieldDraw) (as : List FieldDraw)
      (su : mainSupport (u*v) n a) (sa : ∀x∈as,auxSupport (u*v) m x)
      {f : Form (n+2)} {fs : List (Form (m+2))}
      (ran : execute (physical (N:=u*v) S.mainBase.form) (physical (N:=u*v) S.auxBase.form) a as=.row (f,fs)),
    ¬PhysicalFieldsSupply.loss S dn pos a as →
    ∀ p : Probes (initializedPool (P S dm a as sa ran)) (X S dn a reserve) (xm S dn a as su ran reserve),
    let Fam:=F S dn dm a as su sa ran reserve p
    metadata Fam≤(u*v).size^power → ∀ (draw : Drawn Fam) (usable : Separates Fam),
    let checked:=C S dn dm a as su sa ran reserve p draw usable
    (1/(MainPrivateGenusLimit.squareMapCard (u*v):ℝ))*(1/4:ℝ) ≤
      factorMass Fam checked.guard checked.book checked.usable (initializedPool (P S dm a as sa ran)).fields
        (X S dn a reserve) (KalaiOuterAcceptance.scale_covers (u*v)) := by
  filter_upwards [PhysicalFiveScreenTargetElliptic.original rh grh lpp cp models reserve rp power] with N epoch
  intro odd rough u v hu hv ne eq cop pos nc n m S dn dm a as su sa f fs ran no p Fam «meta» draw usable book
  subst N
  have loss : ¬(OriginalPhysicalSetupCoverage.missing (u*v) S.auxBase.form as ∨
      PhysicalFieldsSupply.mainLoss S dn pos a) := by simpa only [PhysicalFieldsSupply.loss,ran] using no
  have cover:=PhysicalReturnedSlots.covers S dm a as sa ran (fun h=>loss (Or.inl h))
  have r:=epoch odd rough u v rfl dn cop pos nc S.mainBinary S.mainMonic S.mainIrreducible S.mainDegree
    S.mainBase a.1 su.1 a.2.1 su.2.1 (xm S dn a as su ran reserve).2.2.1 a.2.2 su.2.2.2 su.2.2.1
    (X S dn a reserve).bad _ (KalaiOuterAcceptance.scale_covers (u*v)) (xm S dn a as su ran reserve)
    (initializedPool (P S dm a as sa ran)) p book «meta» ((NativeProbeCheckedFamily.covers _).mpr cover)
    (fun h=>loss (Or.inr h))
  exact r

end PhysicalOpenedTargetElliptic
#print axioms PhysicalOpenedTargetElliptic.original
