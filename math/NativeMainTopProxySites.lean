module

public import NativeMainTopScalar
public import NativeMainTopPointProxy
public import NativeMainTopDenominator
public import MainRoutedTopResidual
import all FifthOwnProxyLaw

@[expose] public section

/-! Astra 6.2. The top routed incoming one-point scalar exception, with the
base digits, divided observation and admissible root of the physical tape. -/
noncomputable section
namespace NativeMainTopProxySites
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open MainRoutedSchedule MainRoutedRational FifthIncomingNormalization
open FifthIncomingAllPrimes (Incoming incomingData incomingRootGuard)
open FifthChildAlgebra (PointData pointData stepPositive stepBound)
open FifthOwnProxyLaw (threshold exceptional)
open FifthChildAnyModulus (scalarRoot scalarChange)
open OriginalSignedRootTape GaussianFibres
open FifthChildPairAtSearch (radius strip)
open NativeMainTopDenominator (pointDensity cap)
open private scales compareCut from FifthOwnProxyLaw
open scoped Classical Topology BigOperators
set_option maxHeartbeats 9000000
set_option maxRecDepth 17000

def pointProxy {n : ℕ} (N q Q r : ℕ) (f : FieldIncidences.Form (n+2)) (v : ℕ×ℕ) (x : Fin (n+2)→ℤ) : ℝ :=
  FifthOwnProxy.proxy N (FifthSourceUnit.step Q r v).natAbs (radius N q Q r v) 1
    (FifthChildPointCase.value q Q r f v x)

def pointBad {n : ℕ} (N q Q r : ℕ) (f : FieldIncidences.Form (n+2)) (v : ℕ×ℕ) (x : Fin (n+2)→ℤ) : ℝ :=
  exceptional N (FifthSourceUnit.step Q r v).natAbs (radius N q Q r v)
    (FifthChildFieldCount.dividedValue q Q r f v x)

def K (N : ℕ) : ℝ := 2*(D N)^(193:ℝ)

theorem physical (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (b n : ℕ),route j=0 → Bands N j b → n+2=mainDegree N →
    ∀q : Incoming N,∀G : Polynomial (ZMod 2),
    ∀(base : FifthIncomingPublic.BaseFamily N n (M N) G),
    ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀t : ZMod q.val,admissible q.val Q r t →
    let P := lowEdge b
    let f := base.form Q r
    let E := FifthChildRootLaw.event (Q:=Q) (r:=r) f t
    let σ := ShortScorePhysicalWidth.sigma N
    0<finiteMass N.size σ E ∧ (q.val:ℝ)*finiteMass N.size σ E≤3 ∧
    ∀v∈sourcePoints q.val (y N) (M N) (V N) P Q r t,
      let d := pointDensity N q.val Q r v
      let U := pointProxy N q.val Q r f v
      let B := pointBad N q.val Q r f v
      0<d ∧ finiteMean N.size σ E B≤exp (-(70*ShortDescent.rate N)) ∧
      ∀x,|U x-d|≤d/64+(K N+1)*d*B x := by
  filter_upwards [MainRoutedTopOwn.topGeometry,actualGuards,FifthIncomingAllPrimes.incomingRootGuard,
    NativeMainTopScalar.scalarIdeal 1 zero_lt_one,NativeMainTopPointProxy.point rh 1 zero_lt_one,
    FifthSourcePositiveRows.sourcePointDensityNear rh 1 zero_lt_one,FifthChildProxy.finiteScalarPrice 1 zero_lt_one,
    FifthChildRootLaw.conditional,OriginalMainRootedResidual.actualCenter,
    FifthOwnSeparated.coefficientPrices,scales 1 zero_lt_one,firstOctaveUnderParent,
    MainRoutedMarked.actualRootLikelihood,IntegerInputScales.geometry]
    with N routeShape guards root ideal control near price law center sizes scales qWidth likelihood geo
  intro j b n top band deg req G base Q hQ r hr t ht P f E σ
  let q := req.val
  letI : Fact q.Prime := ⟨(incomingData req).1⟩
  have qp := (incomingData req).1.pos
  have qY := (incomingData req).2.2
  have q2 := (root req).1
  have qV : q≤V N := qY.trans (qWidth.trans (Nat.div_le_self _ _))
  have cut : childCeiling N j=childY N := (routeShape j top).2
  have m := likelihood j n q Q r deg q2 (cut.symm ▸ qY) f t ht
  have ep : 0<finiteMass N.size σ E :=
    (div_pos zero_lt_one (mul_pos (by norm_num : (0:ℝ)<4) (Nat.cast_pos.mpr qp))).trans_le m.1
  refine ⟨ep,m.2,?_⟩
  intro v hv d U B
  have sub := @MainRoutedMarked.sourceSubset q (y N) (M N) (V N) P Q r
    (guards j b band).tagAboveSmooth hQ hr t
  have vm : v∈childBox q (2*P) (M N) (V N) Q r t := @sub v hv
  have data : PointData q (2*P) (M N) (V N) Q r t v := by
    with_reducible exact @pointData q (2*P) (M N) (V N) Q r t hQ hr v vm
  let h := (FifthSourceUnit.step Q r v).natAbs
  let X := radius N q Q r v
  let rt := scalarRoot f q2 ht data
  have rq : rt.q=(q:ℤ) := rfl
  have hEq : rt.h.natAbs=h := (Int.natAbs_neg _).symm
  have rF : rt.F=FieldIncidences.evaluation f v := rfl
  have dp : 0<d := by
    have k := near q P Q r (y N) t qp qV hQ hr v hv
    exact (mul_pos (exp_pos _) k.1).trans_le k.2.1
  have ok := base.valid Q hQ r hr
  have centre := center n q (2*P) Q r (V N) (base.c Q r) (base.e Q r) t v deg qp hQ hr data
    (deg ▸ ok.1) (deg ▸ ok.2.1) ok.2.2.1
  have ct : |(rt.F:ℝ)/(rt.q:ℝ)|≤ShortScorePhysicalWidth.outer N q rt.h.natAbs v.2 ((v.1:ℝ)/v.2)/2 := by
    rw [rq,rF,hEq,Int.cast_natCast]
    exact centre
  obtain ⟨bL,t0,t1⟩ := strip data
  have bU := denominatorLe data.denominator
  have bp : 0<v.2 := (Nat.zero_le _).trans_lt data.below
  have hV := stepBound data
  have h0 : 0<h := Int.natAbs_pos.mpr (stepPositive data).ne'
  have small : n+2≤N.size := by omega
  have cash := ideal q n v.1 v.2 rt qp qY rq deg small data.primitive data.below.le bp bL bU
    (hEq.symm ▸ hV) ct
  change |FibreWeights.conditioned (CoefficientLaw.raw σ)
    (ScalarCoefficientPlane.target n v.1 v.2) rt.allowed
    (fun k=>exceptional N rt.h.natAbs (ShortScorePhysicalWidth.outer N q rt.h.natAbs v.2 ((v.1:ℝ)/v.2)) (rt.divide k))|≤_ at cash
  rw [hEq] at cash
  have br (x : Fin (n+2)→ℤ) : 0≤B x ∧ B x≤1 := by
    dsimp only [B,pointBad,exceptional,PhysicalScalarException.test]
    split <;> norm_num
  have approx := (law n Q r q deg q2 qY f t ht).2 B br
  change |FifthChildRootLaw.conditionalMean N n Q r q f t B-
    FibreWeights.conditioned (CoefficientLaw.raw σ) id E
      (fun x=>exceptional N h X (FifthChildFieldCount.dividedValue q Q r f v x))|≤_ at approx
  rw [scalarChange f q2 t ht data] at approx
  have same : FifthChildRootLaw.conditionalMean N n Q r q f t B=finiteMean N.size σ E B :=
    FifthChildFieldCount.expectationEq _ _ _
  rw [same] at approx
  have profit : finiteMean N.size σ E B≤exp (-(70*ShortDescent.rate N)) := by
    let β := FibreWeights.conditioned (CoefficientLaw.raw σ) (ScalarCoefficientPlane.target n v.1 v.2)
      rt.allowed (fun k=>exceptional N h X (rt.divide k))
    have a : finiteMean N.size σ E B-β≤exp (-((N.size:ℝ)^9)) := (abs_le.mp approx).2
    have u : |β|≤2*exp (-(75*ShortScoreDenominator.R N)) := cash
    have b := (le_abs_self β).trans u
    change _≤exp (-(70*ShortScoreDenominator.R N))
    linarith only [a,b,price]
  refine ⟨dp,profit,?_⟩
  intro x
  let z := FifthChildFieldCount.dividedValue q Q r f v x
  have c := control q h v.2 ((v.1:ℝ)/v.2) qp qY h0 bL bU t0 (t1.trans (by norm_num)) hV z.natAbs
  have u0 : 0≤U x := c.1
  have u1 : U x≤K N*d := by simpa only [K,show (64*(1+2)+1:ℝ)=193 by norm_num] using! c.2.1
  have cn : 0≤K N := mul_nonneg (by norm_num) (rpow_nonneg (zero_le_one.trans geo.1) _)
  let test := PhysicalScalarException.event h (ShortScoreDenominator.z N) (ShortScoreDenominator.U N 2048) (threshold N X) X z
  by_cases hit : test
  · have bu : B x=1 := if_pos hit
    rw [bu,mul_one,abs_le]
    constructor <;> nlinarith only [u0,u1,dp.le,mul_nonneg cn dp.le]
  · have bu : B x=0 := if_neg hit
    rw [bu,mul_zero,add_zero]
    change ¬PhysicalScalarException.event h (ShortScoreDenominator.z N) (ShortScoreDenominator.U N 2048) (threshold N X) X z at hit
    unfold PhysicalScalarException.event at hit
    push_neg at hit
    have az : (z.natAbs:ℝ)=|(z:ℝ)| := by rw [Nat.cast_natAbs,Int.cast_abs]
    have X0 : 0≤X := by dsimp only [X,FifthChildPairAtSearch.radius,ShortScorePhysicalWidth.outer];positivity
    have low := compareCut X0 scales.2.2.2.2.2.1
    obtain ⟨score,bot,sup⟩ := hit
    have near := c.2.2 score (low.trans_lt (az ▸ bot)) (az ▸ bot) (az ▸ sup)
    change |U x/d-1|≤1/64 at near
    rw [show U x/d-1=(U x-d)/d by field_simp [dp.ne'],abs_div,abs_of_pos dp] at near
    exact ((div_le_iff₀ dp).mp near).trans_eq (by ring)

end NativeMainTopProxySites
