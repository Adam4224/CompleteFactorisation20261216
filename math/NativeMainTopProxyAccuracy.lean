module

public import NativeMainTopAccurate
public import NativeMainTopProxySites
import all FifthOwnProxyLaw

@[expose] public section

/-! Astra 6.2. Arbitrarily small scalar proxy error off the original
exception, at each site of the actual upper incoming octave. -/
noncomputable section
namespace NativeMainTopProxyAccuracy
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open MainRoutedSchedule MainRoutedRational FifthIncomingNormalization
open FifthIncomingAllPrimes (Incoming incomingData)
open FifthChildAlgebra (PointData pointData stepPositive stepBound)
open FifthOwnProxyLaw (threshold exceptional)
open FifthChildPairAtSearch (radius strip)
open NativeMainTopProxySites (pointProxy pointBad K)
open NativeMainTopDenominator (pointDensity)
open private scales compareCut from FifthOwnProxyLaw
open scoped Classical Topology BigOperators
set_option maxHeartbeats 8400000
set_option maxRecDepth 18000

theorem physical (rh : RiemannHypothesis) (ε : ℝ) (εp : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (b n : ℕ),route j=0 → Bands N j b →
    ∀q : Incoming N,∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀t : ZMod q.val,
    ∀v∈sourcePoints q.val (y N) (M N) (V N) (lowEdge b) Q r t,
    ∀(f : FieldIncidences.Form (n+2)) (x : Fin (n+2)→ℤ),
    let d := pointDensity N q.val Q r v
    let U := pointProxy N q.val Q r f v x
    let B := pointBad N q.val Q r f v x
    0<d ∧ 0≤B ∧ B≤1 ∧ |U-d|≤ε*d+(K N+2)*d*B := by
  let δ := min (ε/4) 1
  have dp : 0<δ := lt_min (div_pos εp (by norm_num)) one_pos
  have du : δ≤1 := min_le_right _ _
  have small : 3*δ≤ε := by have h := min_le_left (ε/4) 1;linarith only [h,εp]
  filter_upwards [actualGuards,NativeMainTopAccurate.point rh 1 δ zero_lt_one dp du,
    FifthSourcePositiveRows.sourcePointDensityNear rh 1 zero_lt_one,
    scales 1 zero_lt_one,firstOctaveUnderParent,IntegerInputScales.geometry]
    with N guards control near scales qWidth geo
  intro j b n _top band req Q hQ r hr t v hv f x d U B
  let q := req.val
  let P := lowEdge b
  have qp := (incomingData req).1.pos
  have qY := (incomingData req).2.2
  have qV : q≤V N := qY.trans (qWidth.trans (Nat.div_le_self _ _))
  have sub := @MainRoutedMarked.sourceSubset q (y N) (M N) (V N) P Q r
    (guards j b band).tagAboveSmooth hQ hr t
  have vm : v∈childBox q (2*P) (M N) (V N) Q r t := @sub v hv
  have data : PointData q (2*P) (M N) (V N) Q r t v := by
    with_reducible exact @pointData q (2*P) (M N) (V N) Q r t hQ hr v vm
  let h := (FifthSourceUnit.step Q r v).natAbs
  let X := FifthChildPairAtSearch.radius N q Q r v
  let z := FifthChildFieldCount.dividedValue q Q r f v x
  have dpos : 0<d := by
    have k := near q P Q r (y N) t qp qV hQ hr v hv
    exact (mul_pos (exp_pos _) k.1).trans_le k.2.1
  obtain ⟨bL,t0,t1⟩ := strip data
  have bU := denominatorLe data.denominator
  have hV := stepBound data
  have h0 : 0<h := Int.natAbs_pos.mpr (stepPositive data).ne'
  have c := control q h v.2 ((v.1:ℝ)/v.2) qp qY h0 bL bU t0 (t1.trans (by norm_num)) hV z.natAbs
  have u0 : 0≤U := c.1
  have u1 : U≤K N*d := by simpa only [K,show (64*(1+2)+1:ℝ)=193 by norm_num] using! c.2.1
  have cn : 0≤K N := mul_nonneg (by norm_num) (rpow_nonneg (zero_le_one.trans geo.1) _)
  refine ⟨dpos,?_⟩
  let test := PhysicalScalarException.event h (ShortScoreDenominator.z N) (ShortScoreDenominator.U N 2048) (threshold N X) X z
  by_cases hit : test
  · have bu : B=1 := if_pos hit
    rw [bu,mul_one,abs_le]
    refine ⟨zero_le_one,le_rfl,?_⟩
    have e0 := mul_nonneg εp.le dpos.le
    constructor <;> nlinarith only [u0,u1,dpos.le,mul_nonneg cn dpos.le,e0]
  · have bu : B=0 := if_neg hit
    rw [bu,mul_zero,add_zero]
    refine ⟨le_rfl,zero_le_one,?_⟩
    change ¬PhysicalScalarException.event h (ShortScoreDenominator.z N) (ShortScoreDenominator.U N 2048) (threshold N X) X z at hit
    unfold PhysicalScalarException.event at hit
    push_neg at hit
    have az : (z.natAbs:ℝ)=|(z:ℝ)| := by rw [Nat.cast_natAbs,Int.cast_abs]
    have X0 : 0≤X := by dsimp only [X,FifthChildPairAtSearch.radius,ShortScorePhysicalWidth.outer];positivity
    have low := compareCut X0 scales.2.2.2.2.2.1
    obtain ⟨score,bot,sup⟩ := hit
    have near := c.2.2 score (low.trans_lt (az ▸ bot)) (az ▸ bot) (az ▸ sup)
    change |U/d-1|≤3*δ at near
    rw [show U/d-1=(U-d)/d by field_simp [dpos.ne'],abs_div,abs_of_pos dpos] at near
    exact ((div_le_iff₀ dpos).mp near).trans (mul_le_mul_of_nonneg_right small dpos.le)

end NativeMainTopProxyAccuracy
