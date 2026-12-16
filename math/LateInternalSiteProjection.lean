module

public import LateInternalPhysicalProjection
public import LateInternalReferenceBudget
public import LateInternalProxyMoment
public import PhysicalLateMainDensityTail
import all FifthIncomingPublic

@[expose] public section

/-! Astra 6.2. The printed denominator sum and the actual sum of point densities inside every main internal box. -/
noncomputable section
namespace LateInternalSiteProjection
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open NativeLateMainSchedule LateInternalGeometry LateInternalProfile NativeLateMainIncoming NativeLateMainRootTape
open NativeWeightedPooledCentre (primeBias)
open LateInternalReferenceBudget (anchor K Kp normalized scale)
open LateInternalBandReference (weight)
open LateInternalPhysicalProjection (total rate)
open OriginalMainCalibration (Mode)
open FifthIncomingPublic (markedMean)
open PhysicalLateCountArithmetic (exceeds)
open private markedMono markedScale markedAdd from FifthIncomingPublic
open scoped Classical BigOperators Topology
set_option maxHeartbeats 5000000
set_option maxRecDepth 19000
local instance {k N : ℕ} (q : Incoming k N) : NeZero q.val:=⟨(incomingData q).1.ne_zero⟩

def sumAt {q : ℕ} (k N e Q r : ℕ) (t : ZMod q) (o : PhysicalPointTest.Request (cut k N e)) :=
  ∑v∈childBox q (y N) (M N) (width k N e) Q r t,LateInternalProxyMoment.density k N q Q r o v

theorem compare {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (ω δ : ℝ) (ω0 : 0<ω) (dp : 0<δ) :
    ∀ᶠ N : ℕ in atTop,∀e,eligible k N e → ∀q : Incoming k N,q.val≤2^e →
      ∀(o : Mode e (cut k N e) ω ω0) (Q r : ℕ),Q∈fieldPrimes (M N) → r∈offsets (M N) →
      ∀t:ZMod q.val,let W:=total k N e q.val Q r t (weight k N e q.val o.ask)
      |sumAt k N e Q r t o.ask-W|≤δ*W:=by
  filter_upwards [LateInternalBandReference.siteSharp late rh grh ω δ ω0 dp,integers late,LateInternalProfile.actual late] with N near ints geo
  intro e good q qc o Q r hQ hr t W
  let V:=width k N e
  let S:=childBox q.val (y N) (M N) V Q r t
  have vp:0<V:=Nat.pow_pos (by decide)
  let w:=weight k N e q.val o.ask
  let g:=LateInternalProxyMoment.density k N q.val Q r o.ask
  have per (v) (hv:v∈S):|g v-w v.2|≤δ*w v.2:=by
    have data:=FifthChildAlgebra.pointData t hQ hr hv
    let site:=AuxiliaryEnvelopeAtPoint.site data
    have hN:site.h≤N:=(ints e good site.h 1 1 site.pos site.high Nat.one_pos
      (Nat.mul_pos (by decide : 0<2) (Nat.pow_pos vp)) Nat.one_pos (Nat.pow_pos (by decide))).1
    exact near e q.val site o good.1 good.2 (geo e good).1 (incomingData q).1.pos qc hN
  change |(∑v∈S,g v)-(∑v∈S,w v.2)|≤δ*∑v∈S,w v.2
  rw [←sum_sub_distrib,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum per)

theorem weighted {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (e₀ : ℕ→ℕ) (fit : ∀ᶠ N in atTop,eligible k N (e₀ N)) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀q : Incoming k N,q.val≤2^e₀ N →
      ∀o : Mode (e₀ N) (cut k N (e₀ N)) ω ω0,∀n,n+2=mainDegree N →
      ∀(large : 64≤N.size) (f : ℕ→ℕ→FieldIncidences.Form (n+2)),
      let e:=e₀ N
      let a:=scale k N e q.val o.ask
      let ν:=markedMean (originalSampler k N large) (M N) f (q:=q.val)
      let W:=fun Q r (t:ZMod q.val)=>total k N e q.val Q r t (weight k N e q.val o.ask)
      0<a ∧ 1/8≤ν (fun _ _ _ _=>1) ∧
        ν (fun Q r t _=>(W Q r t/a-primeBias (M N) Q)^2)≤3*rate N (1/K^2):=by
  have kp:0<1/K^2:=one_div_pos.mpr (sq_pos_of_pos Kp)
  filter_upwards [LateInternalPhysicalProjection.physical late rh grh (1/K^2) kp,
    LateInternalReferenceBudget.selected rh grh late e₀ fit ω ω0,fit] with N projection budget good
  intro q qc o n deg large f e a ν W
  have qq:=incomingData q
  obtain ⟨anc,_,_,_,ratio,_⟩:=budget q.val o qq.1 qq.2.1.le qc
  let d:=K*anchor k N e q.val o.ask
  have dp:0<d:=mul_pos Kp anc
  apply projection e good.1 good.2 q qc (weight k N e q.val o.ask) d dp _ n deg large f
  intro b hb
  obtain ⟨lo,hi⟩:=ratio b hb
  exact ⟨(le_div_iff₀ dp).mp lo,(div_le_one dp).mp hi⟩
end LateInternalSiteProjection
#print axioms LateInternalSiteProjection.compare
#print axioms LateInternalSiteProjection.weighted
