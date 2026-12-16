module

public import NativeMainEarlyIncomingL2
public import NativeRoutedNarrow

@[expose] public section

/-! Astra 6.2. The exact twentieth-radius strong tail on the first three
printed complete incoming bands. -/
noncomputable section
namespace NativeMainEarlyIncomingTight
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
open FifthIncomingPublic (markedMean originalSampler)
open NativeRoutedNarrow (fail rationalFail proxyFail)
open scoped Classical Topology BigOperators
set_option maxHeartbeats 14000000
set_option maxRecDepth 20000

def C : ℝ := 12+(65536/lowerWeight^2)*(240+3*closePrice)

private theorem precision : ∀ᶠ N : ℕ in atTop, NativeMainEarlyIncomingEnergy.shift N≤1/1024 := by
  filter_upwards [geometry,
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp Dtop).eventually_ge_atTop 128]
    with N geo big
  change (128:ℝ)≤(D N)^(1/4:ℝ) at big
  change 2*((D N)^(-(1/4:ℝ))/16)≤_
  rw [rpow_neg (zero_le_one.trans geo.1),←one_div]
  have e : (1:ℝ)/(D N)^(1/4:ℝ)≤1/128 := one_div_le_one_div_of_le (by norm_num) big
  linarith only [e]

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s n : ℕ),j.val<3 → Bands N j s →
      n+2=mainDegree N → (∀p : ℕ,p.Prime → p≤2^topBits N → ¬p∣N) →
      ∀q : Incoming N,q.val≤childCeiling N j → ∀A : BaseFamily N n,
      ∀(large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
      let c := scale N j s q.val
      0<c ∧ @markedMean (originalSampler N large sp) (n+2) q.val ⟨(FifthIncomingAllPrimes.incomingData q).1.ne_zero⟩ (M N) (fieldForm A)
        (fun Q r (t : ZMod q.val) xs=>fail c (count N j s q.val Q r t (fieldForm A Q r) xs-c*primeBias (M N) Q))≤
      C*(D N)^(-7*B N) := by
  filter_upwards [scaleLowerActual rh grh,NativeMainEarlyIncomingEnergy.physicalShift rh,precision,
    NativeMainIncomingWeights.bounded rh grh,NativeMainEarlyIncomingProxy.original rh grh,
    MainRoutedEarlyResidual.integrated rh grh,NativeWeightedRoutedTight.markedTape rh grh lowerWeight weightPos,
    MainRoutedEarlyNormalization.densityRatio rh,actualGuards,IntegerInputScales.geometry]
    with N low geom prec weights prox signed rational density guard geo
  intro j s n early band deg rough req qY A large sp c
  let q := req.val
  letI : Fact q.Prime := ⟨(incomingData req).1⟩
  let m := sourceReference q (y N) (M N) (sourceWidth N j) (lowEdge s)
  let b := capDensity N j q
  let f := fieldForm A
  let u := originalSampler N large sp
  let η := (D N)^(-7*B N)
  let w := weighted N j q
  let Z := fun Q r (t : ZMod q) xs=>count N j s q Q r t (f Q r) xs
  let R := fun Q r (t : ZMod q) xs=>signedSum N j s q Q r t (f Q r) (PhysicalFiniteSampler.decode (n+2) xs)
  let U := fun Q r (t : ZMod q) xs=>proxySum N j s q Q r t (f Q r) (PhysicalFiniteSampler.decode (n+2) xs)
  let W := fun Q r (t : ZMod q) (_ : List (Option ℤ))=>rationalSum N j s q Q r t
  let S := fun Q r (t : ZMod q) (_ : List (Option ℤ))=>siteSum N j s q Q r t
  have qp : 0<q := (incomingData req).1.pos
  have η0 : 0≤η := rpow_nonneg (zero_le_one.trans geo.1) _
  have gg := guard j s band
  obtain ⟨mb,lc⟩ := low j s early band req qY
  change 0<m*b at mb
  change lowerWeight*(m*b)≤c at lc
  have b0 : 0<b := mul_pos Cpos ((exp_pos _).trans_le (density j s q early band qp qY).2.1)
  have c0 : 0<c := (mul_pos weightPos mb).trans_le lc
  have pa : 0≤(240+3*closePrice)*η := mul_nonneg (by unfold closePrice;norm_num) η0
  have sa : markedMean u (M N) f (fun Q r t xs=>proxyFail (S Q r t xs) (U Q r t xs))≤6*η :=
    prox j s n early band deg req qY A large sp
  have ra : markedMean u (M N) f (fun Q r t xs=>rationalFail c (W Q r t xs-c*primeBias (M N) Q))≤6*η := by
    have eq : (fun Q r t xs=>rationalFail c (W Q r t xs-c*primeBias (M N) Q))=
        fun Q r t (_ : List (Option ℤ))=>NativeWeightedRoutedTight.event q (y N) (M N) (sourceWidth N j) (lowEdge s) w Q r t := by
      funext Q r t _xs
      let a := center q (y N) (M N) (sourceWidth N j) (lowEdge s) w
      let d := discrepancy q (y N) (M N) (sourceWidth N j) (lowEdge s) w Q r t
      have id : rationalSum N j s q Q r t-c*primeBias (M N) Q=b*d := by
        change b*NativeWeightedRationalPoints.weighted (points N j s q Q r t) w-(b*a)*primeBias (M N) Q=
          b*(NativeWeightedRationalPoints.weighted (points N j s q Q r t) w-a*primeBias (M N) Q)
        ring
      change rationalFail (b*a) (rationalSum N j s q Q r t-c*primeBias (M N) Q)=_
      rw [id]
      exact NativeRoutedNarrow.rationalScale b0
    rw [eq]
    exact rational j s band req qY w (weights j s q early band qp qY) large sp n f
  have sg : markedMean u (M N) f (fun Q r t xs=>(R Q r t xs)^2)≤((240+3*closePrice)*η)*(m*b)^2 :=
    signed j s n early band deg rough req qY A large sp
  have decomp Q (hQ : Q∈fieldPrimes (M N)) r (hr : r∈offsets (M N))
      (t : ZMod q) (xs : List (Option ℤ)) (len : xs.length=n+2)
      (hit : FifthIncomingPublic.marked Q r (f Q r) t xs) :
      Z Q r t xs=U Q r t xs+R Q r t xs ∧ |S Q r t xs-W Q r t xs|≤W Q r t xs/1024 := by
    have eq : Z Q r t xs=U Q r t xs+R Q r t xs := countOnMark j s t (f Q r) xs len hit gg.tagAboveSmooth hQ hr
    have h := geom j s q early band qp qY b0 Q hQ r hr t
    have v : 0≤W Q r t xs := by
      change 0≤b*(∑v∈points N j s q Q r t,w v.2)
      apply mul_nonneg b0.le (sum_nonneg (fun v hv=>?_))
      have z := (sourcePointGeometry t hQ hr hv).2.2.2.2.1
      exact weightPos.le.trans (weights j s q early band qp qY v.2 z).1
    exact ⟨eq,h.trans ((mul_le_mul_of_nonneg_right prec v).trans_eq (by ring))⟩
  have e := NativeRoutedNarrow.raw u f gg.fieldLarge c (m*b) lowerWeight mb weightPos lc Z S U W R
    (6*η) (6*η) ((240+3*closePrice)*η) pa decomp ra sa sg
  exact ⟨c0,e.trans_eq (by dsimp only [C,η];ring)⟩

end NativeMainEarlyIncomingTight
