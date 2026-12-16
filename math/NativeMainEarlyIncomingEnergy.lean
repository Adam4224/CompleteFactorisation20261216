module

public import NativeRoutedDenominatorEnergy
public import NativeMainEarlyProxyEnergy
public import NativeMainEarlyIncomingTail
import all FifthIncomingPublic

@[expose] public section

/-! Astra 6.2. The complete early incoming count in original normalized
mean square, with the actual Q-conditional deterministic centre. -/
noncomputable section
namespace NativeMainEarlyIncomingEnergy
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open MainRoutedSchedule MainRoutedRational FifthOwnRationalPopulation
open FifthIncomingNormalization (M y)
open FifthIncomingAllPrimes (Incoming incomingData)
open OriginalMainLocalCount NativeMainEarlyIncomingCount
open NativeWeightedPooledCentre (primeBias)
open NativeWeightedRoutedTail (center discrepancy)
open NativeMainIncomingWeights (weighted lowerWeight Cpos)
open MainRoutedEarlyResidual (capDensity closePrice)
open NativeMainEarlyIncomingProxy (points siteSum proxySum)
open OriginalMainProxyConcentration (error)
open FifthIncomingPublic (markedMean originalSampler)
open private markedAdd markedScale from FifthIncomingPublic
open scoped Classical Topology BigOperators
set_option maxHeartbeats 16000000
set_option maxRecDepth 21500

def shift (N : ℕ) : ℝ := 2*OriginalScalarScoreTypical.delta N

def energyPrice (N : ℕ) : ℝ := 4*((240+3*closePrice)*(D N)^(-7*B N)+
  312*(error N)^2+156*(shift N)^2+12/(mesh N:ℝ)^2)

theorem physicalShift (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s q : ℕ),j.val<3 → Bands N j s →
    0<q → q≤childCeiling N j → 0<capDensity N j q →
    ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀t : ZMod q,
      |siteSum N j s q Q r t-rationalSum N j s q Q r t|≤shift N*rationalSum N j s q Q r t := by
  filter_upwards [NativeMainIncomingDenominator.routedOrdinary rh] with N close
  intro j s q early band qp qY cap Q hQ r hr t
  let S := points N j s q Q r t
  let w := NativeMainIncomingDenominator.weight N j q
  let b := capDensity N j q
  have rwR : rationalSum N j s q Q r t=∑v∈S,w v.2 := by
    change b*(∑v∈S,weighted N j q v.2)=_
    rw [mul_sum]
    exact sum_congr rfl (fun v _=>by change b*(w v.2/b)=w v.2;field_simp [show b≠0 from cap.ne'])
  rw [rwR]
  change |(∑v∈S,MainRoutedEarlyPointPrices.pointDensity N j q Q r v)-(∑v∈S,w v.2)|≤_
  exact NativeJointRoutedBound.sumRelative S (MainRoutedEarlyPointPrices.pointDensity N j q Q r)
    (fun v=>w v.2) (shift N) (fun v hv=>close j s q early band qp qY Q hQ r hr t v hv)

theorem energy (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s n : ℕ),j.val<3 → Bands N j s →
      n+2=mainDegree N → (∀p : ℕ,p.Prime → p≤2^topBits N → ¬p∣N) →
      ∀q : Incoming N,q.val≤childCeiling N j → ∀A : BaseFamily N n,
      ∀(large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
      let m := sourceReference q.val (y N) (M N) (sourceWidth N j) (lowEdge s)
      let b := capDensity N j q.val
      let c := scale N j s q.val
      @markedMean (originalSampler N large sp) (n+2) q.val ⟨(FifthIncomingAllPrimes.incomingData q).1.ne_zero⟩ (M N) (fieldForm A)
        (fun Q r (t : ZMod q.val) xs=>(count N j s q.val Q r t (fieldForm A Q r) xs-c*primeBias (M N) Q)^2)≤
      energyPrice N*(m*b)^2 := by
  filter_upwards [physicalShift rh,NativeRoutedDenominatorEnergy.original rh grh,
    NativeMainIncomingWeights.bounded rh grh,NativeMainEarlyProxyEnergy.original rh grh,
    MainRoutedEarlyResidual.integrated rh grh,NativeRoutedMomentTools.rationalEnergy rh grh,
    MainRoutedEarlyNormalization.densityRatio rh,actualGuards,IntegerInputScales.geometry]
    with N gshape gp weights prox signed rat density guard geo
  intro j s n early band deg rough incoming qY A large sp m b c
  let q := incoming.val
  letI : Fact q.Prime := ⟨(incomingData incoming).1⟩
  let f := fieldForm A
  let u := originalSampler N large sp
  let w := weighted N j q
  let R := fun Q r (t : ZMod q) xs=>signedSum N j s q Q r t (f Q r) (PhysicalFiniteSampler.decode (n+2) xs)
  let P := fun Q r (t : ZMod q) xs=>proxySum N j s q Q r t (f Q r) (PhysicalFiniteSampler.decode (n+2) xs)-
    siteSum N j s q Q r t
  let H := fun Q r (t : ZMod q) (_ : List (Option ℤ))=>siteSum N j s q Q r t-rationalSum N j s q Q r t
  let W := fun Q r (t : ZMod q) (_ : List (Option ℤ))=>rationalSum N j s q Q r t-c*primeBias (M N) Q
  let total := fun Q r (t : ZMod q) xs=>count N j s q Q r t (f Q r) xs-c*primeBias (M N) Q
  let η := (D N)^(-7*B N)
  let J := (mesh N:ℝ)
  have qp : 0<q := (incomingData incoming).1.pos
  have gg := guard j s band
  have b0 : 0<b := mul_pos Cpos ((exp_pos _).trans_le (density j s q early band qp qY).2.1)
  have shift0 : 0≤shift N := mul_nonneg (by norm_num) (div_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) (by norm_num))
  have sw (b : ℕ) (hb : b∈childDenominators (sourceWidth N j)) : lowerWeight≤w b ∧ |w b|≤1 :=
    weights j s q early band qp qY b hb
  have geom : markedMean u (M N) f (fun Q r t xs=>(H Q r t xs)^2)≤156*(shift N)^2*(m*b)^2 :=
    gp j s n band deg incoming qY w (fun z hz=>⟨weightPos.le.trans (sw z hz).1,(le_abs_self _).trans (sw z hz).2⟩)
      b (shift N) b0.le shift0 (siteSum N j s q) (gshape j s q early band qp qY b0) f large sp
  have proxy : markedMean u (M N) f (fun Q r t xs=>(P Q r t xs)^2)≤312*(error N)^2*(m*b)^2 :=
    prox j s n early band deg incoming qY A large sp
  have residual : markedMean u (M N) f (fun Q r t xs=>(R Q r t xs)^2)≤(240+3*closePrice)*η*(m*b)^2 :=
    signed j s n early band deg rough incoming qY A large sp
  have grid : markedMean u (M N) f (fun Q r t xs=>(W Q r t xs)^2)≤(12/J^2)*(m*b)^2 := by
    let d := discrepancy q (y N) (M N) (sourceWidth N j) (lowEdge s) w
    have eq : (fun Q r t xs=>(W Q r t xs)^2)=(fun Q r t (_ : List (Option ℤ))=>b^2*(d Q r t)^2) := by
      funext Q r t _xs
      change (b*NativeWeightedRationalPoints.weighted (points N j s q Q r t) w-
        (b*center q (y N) (M N) (sourceWidth N j) (lowEdge s) w)*primeBias (M N) Q)^2=
        b^2*(NativeWeightedRationalPoints.weighted (points N j s q Q r t) w-
          center q (y N) (M N) (sourceWidth N j) (lowEdge s) w*primeBias (M N) Q)^2
      ring
    rw [eq,markedScale]
    exact (mul_le_mul_of_nonneg_left (rat j s n band deg incoming qY w (fun z hz=>(sw z hz).2) f large sp)
      (sq_nonneg b)).trans_eq (by ring)
  have split := MainRoutedEarlyExcess.orderedCompleteLength u (M N) f
      (fun Q r t xs=>(total Q r t xs)^2)
      (fun Q r t xs=>4*((R Q r t xs)^2+(P Q r t xs)^2+(H Q r t xs)^2+(W Q r t xs)^2))
    (fun Q hQ r hr t xs len hit=>by
      have eq : total Q r t xs=R Q r t xs+P Q r t xs+H Q r t xs+W Q r t xs := by
        dsimp only [total,R,P,H,W]
        rw [countOnMark j s t (f Q r) xs len hit gg.tagAboveSmooth hQ hr]
        ring
      change (total Q r t xs)^2≤4*((R Q r t xs)^2+(P Q r t xs)^2+(H Q r t xs)^2+(W Q r t xs)^2)
      rw [eq]
      exact NativeRoutedMomentTools.squares4 _ _ _ _)
  rw [markedScale,markedAdd,markedAdd,markedAdd] at split
  exact split.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add residual proxy) geom) grid) (by norm_num)).trans_eq
      (by dsimp only [energyPrice,η,J];ring))

end NativeMainEarlyIncomingEnergy
