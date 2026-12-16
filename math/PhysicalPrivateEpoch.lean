module

public import MainPrivateThreeWayAverage
public import PrivateAddressedPrintedDebit

@[expose] public section

/-! Astra 6.2. On an accepted supported original main field, both
pre-quota losses in the fixed-schedule epoch are now discharged. -/
noncomputable section
namespace PhysicalPrivateEpoch
open Finset Filter Real IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingPublic
open FifthIncomingNormalization (M)
open MainTopRecursiveInterface MainPrivateStoppedDriver MainPrivateEpochSuccess MainPrivateJointSign
open MainPrivateStoppedClassLaw MainPrivateEpochProbability MainPrivatePostQuota MainPrivatePrintedEpochLimit
open KalaiClassLaw KalaiCompositeHalving KalaiCompositeRow KalaiCompositeAmbient KalaiPhysicalPrivateRow
open KalaiAdaptiveTranscript PrivateAddressedSlots PrivateAddressedArray
open PrivateWindowMinimum (represented)
open MainExecutedNormHeight (Supported)
open FastEllipticPublished (PublishedTriples)
open scoped Classical BigOperators Topology
set_option maxRecDepth 20000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 5000000
attribute [local irreducible] printedRaw MainPrivateStoppedDriver.printedCounter

variable {FieldIndex Aux B : Type*} {K Atom Probe : FieldIndex → Type*}
variable [∀ j, Field (K j)] [∀ j, NumberField (K j)] [∀ j, Fintype (Probe j)]

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : CantorPointCountFibres.LPPPointCountFibres) {c : ℝ} (cp : 0<c) (models : PublishedTriples c)
    (reserve : ℚ) (resPos : 0<reserve) :
    ∀ᶠ N : ℕ in atTop, Odd N → MainPrivateGenusLimit.Rough N →
      ∀ u v : ℕ,∀ [Fact (2<u)] [Fact (2<v)],∀ (_eq : u*v=N) {n : ℕ}
      (degree : n+2=mainDegree (u*v)) (_cop : u.Coprime (3*v)),
      0<u*v → ¬(u*v).Prime →
      ∀(b : Polynomial (ZMod 2))(mo : b.Monic)(ir : Irreducible b)(bd : b.natDegree=n+2)
      (base : FifthIncomingPublic.BaseFamily (u*v) n (M (u*v)) b),
      let A := asInternal degree mo ir bd base
      ∀Q∈fieldPrimes (M (u*v)),∀r∈offsets (M (u*v)),IsUnit (Q:ZMod (u*v)) →
      ∀xs : List (Option ℤ),xs.length=n+2 → Supported (u*v) xs →
      ∀(bad : ℤ)(k : ℕ)(hK : cap (u*v)≤2^k)(pages : ℕ),
      let X : Context (u*v) := ⟨n,A,Q,r,xs,bad,reserve⟩
      let S := represented (MainFivePrivateClasses.mask A base.form Q r xs)
      0<pages → (pages:ℝ)≤exp ((columnsRate+tiny)*H N) →
      ¬MainPhysicalPrivateQuota.misses KalaiCompositeRow.positive hK S tiny →
      ∀(Coin : ArrayBook X (printedRaw (u*v))→Type) [∀ a,Fintype (Coin a)]
      (post : ∀ a, Coin a → Continuation (u:=u) (v:=v) (Payload:=PrivateWordProduct.Records) (Aux:=Aux) (B:=B)
        (K:=K) (Atom:=Atom) (Probe:=Probe) (printedRaw (u*v)))
      (vW : ∀ a,Coin a→ℝ), (∀ a z,0≤vW a z) → (∀ a,(∑ z,vW a z)=1) →
      ∀q : ℝ, 0≤q → q≤1 →
      (∀ I,GoodShared S I → ∀ a (t : Fin (printedRaw (u*v))→Classes u v),
        let L := recorded _ (printedCaps (u*v) pages) (tapes X a) I (endpointClasses I t)
        L.result=.rows → q≤∑ z,if ReplySuccess (post a z L) then vW a z else 0) →
      (1/(MainPrivateGenusLimit.squareMapCard (u*v):ℝ))*((1-(nativeDebit N+exp (-H N)))*q/2) ≤
        ∑ a,physicalWeight X a*(∑ z,vW a z*physicalEventMass hK (fun t : Fin (printedRaw (u*v)+1)→Classes u v =>
          (execute (post a z) (printedCaps (u*v) pages) (tapes X a) (t 0) (fun i=>t i.succ)).isSome)) := by
  have tail : Tendsto (fun N : ℕ=>exp (-H N)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp FifthOwnRationalPopulation.timeTop)
  have both : Tendsto (fun N : ℕ=>nativeDebit N+exp (-H N)) atTop (𝓝 0) := by
    simpa using native_vanishes.add tail
  filter_upwards [eventual_native_inputs rh grh,MainRoutedSchedule.windowBounds,
    PrivateAddressedPrintedDebit.original_printed_prequota rh grh lpp cp models reserve resPos,
    both.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with N native widths pre small
  intro odd rough u v hu hv eq n degree cop np composite b mo ir bd base A Q Qmem r rmem unit xs len sup
    bad k hK pages X S pg fit rates Coin cfin post vW vn v1 q q0 q1 postRate
  subst N
  have wins (j : Fin 5) p (hp : MainRoutedSchedule.Tagged (u*v) j p) :
      p≤MainPrivateScreenReports.cutoff (u*v) j :=
    MainPrivateScreenRepresented.bound_cutoff (fun i s h => (widths i s h).2) hp
  exact MainPrivateThreeWayAverage.averaged hK cop S pages (tapes X) post (physicalWeight X) vW
    (weight_nonneg X) (weight_normalized X) vn v1 (nativeDebit (u*v)) (exp (-H (u*v))) q
    (sub_nonneg.mpr small.le) q0 q1 wins (native odd rough u v rfl k hK S pages pg fit rates)
    (fun I _=>pre u v rfl degree np composite rough b mo ir bd base Q Qmem r rmem unit xs len sup bad k hK I)
    postRate
end PhysicalPrivateEpoch
