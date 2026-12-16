module

public import NativeLateMainProjection
public import PhysicalLateMainPair

@[expose] public section

/-! Astra 6.2. A common scalar ceiling and an exponentially populated expected band for the observed late main source points. -/
noncomputable section
namespace PhysicalLateMainCountScales
open Filter Real Finset IntegerInputScales FifthIncoming FifthWindowCase
open MainRoutedSchedule (Bands)
open MainRoutedRational (lowEdge)
open FifthIncomingNormalization (M y)
open FifthOwnRationalPopulation (workScale rootScale scaleTop timeTop)
open NativeLateMainSchedule NativeLateMainIncoming NativeLateMainDenominator
open NativeLateMainGeometry (childExponent)
open scoped Classical Topology
set_option maxRecDepth 15000
set_option maxHeartbeats 5000000

theorem actual {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(i : Fin 5) (s : ℕ),Bands N i s → ∀q : Incoming k N,q.val≤childCeiling k N i →
    let V:=sourceWidth k N i
    let P:=lowEdge s
    let m:=sourceReference q.val (y N) (M N) V P
    let b:=cap k N i q.val
    0<b ∧ exp (-(4/5:ℝ)*H N)≤b ∧ exp ((2/1000:ℝ)*H N)≤m*b ∧
    ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀t : ZMod q.val,∀v∈sourcePoints q.val (y N) (M N) V P Q r t,
      FixedContentBand.dens (childExponent k N i) ⌊pointRadius k N q.val Q r v⌋₊ 1≤b:=by
  filter_upwards [siteClose late rh,dividedAnchors late rh 0 (by norm_num),outerRange late,
    NativeLateMainPoolPrices.poolFloor late rh grh,actualGuards late,geometry,
    scaleTop.eventually_ge_atTop 1000,timeTop.eventually_ge_atTop 0] with N near anchors extent lower guard geo a1000 H0
  intro i s band q qc V P m b
  have gate:=guard i s band
  let a:=referenceSite gate V (div_le_self (Nat.cast_nonneg _) (by norm_num)) le_rfl
  have qp:=(incomingData q).1.pos
  let X:=edge k N i q.val V
  let d:=density k N i q.val V
  have Xp : 0<X:=(extent i q.val a.h a.b a.t qp qc a.pos a.high a.left a.right a.t0 a.t1).1
  have floor:=anchors i q.val a.h a.b 1 a.t X qp qc a.pos a.high a.left a.right a.t0 a.t1 (by decide)
    (Nat.pow_pos (by decide)) (by simpa only [rpow_zero,mul_one] using! div_le_self Xp.le (by norm_num : (1:ℝ)≤2)) le_rfl
  have dl : exp (-(4/5:ℝ)*H N)≤d:=floor.2.2.2.2
  have pos : 0<d:=(exp_pos _).trans_le dl
  have db : d≤b:=by change d≤2*d;linarith only [pos]
  have mass:=lower i s band q qc
  have full:=mul_le_mul mass (dl.trans db) (exp_pos _).le ((exp_pos _).le.trans mass)
  rw [←exp_add] at full
  have paid:=mul_le_mul_of_nonneg_right a1000 H0
  change 1000*H N≤workScale N at paid
  refine ⟨pos.trans_le db,dl.trans db,(exp_le_exp.mpr (by linarith only [paid,H0])).trans full,?_⟩
  intro Q hQ r hr t v hv
  have vv:=FifthChildAlgebra.pointData t hQ hr (MainRoutedMarked.sourceSubset gate.tagAboveSmooth hQ hr t hv)
  let u:=AuxiliaryEnvelopeAtPoint.site vv
  have diff:= (near i q.val qp qc u a).2
  let dv:=FixedContentBand.dens (childExponent k N i) ⌊pointRadius k N q.val Q r v⌋₊ 1
  change |dv-d|≤2*OriginalScalarScoreTypical.delta N*d at diff
  have small : 2*OriginalScalarScoreTypical.delta N≤1:=by
    unfold OriginalScalarScoreTypical.delta
    have h:=rpow_le_one_of_one_le_of_nonpos geo.1 (by norm_num : -(1/4:ℝ)≤0)
    linarith only [h]
  have pay:=mul_le_mul_of_nonneg_right small pos.le
  change dv≤2*d
  linarith only [le_abs_self (dv-d),diff,pay]
end PhysicalLateMainCountScales
#print axioms PhysicalLateMainCountScales.actual
