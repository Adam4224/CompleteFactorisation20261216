module

public import NativeMainTopIncomingTail
public import NativeMainTopProxyTight
public import NativeMainTopShiftAccurate

@[expose] public section

/-! Astra 6.2. The exact twentieth-radius strong tail on the upper two
printed complete incoming bands. -/
noncomputable section
namespace NativeMainTopIncomingTight
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainRoutedSchedule MainRoutedRational NativeMainTopIncomingCount
open FifthIncomingAllPrimes (Incoming incomingData)
open NativeWeightedPooledCentre (primeBias)
open NativeWeightedRoutedTail (center discrepancy)
open NativeMainTopDenominator (weight cap lowerWeight weightPos)
open NativeMainTopIncomingProxy (points siteSum proxySum)
open FifthIncomingPublic (markedMean originalSampler)
open NativeRoutedNarrow (fail rationalFail proxyFail)
open scoped Classical Topology BigOperators
set_option maxHeartbeats 14000000
set_option maxRecDepth 20000

def C : ℝ := 9+65536/lowerWeight^2

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s n : ℕ),route j=0 → Bands N j s →
      n+2=mainDegree N → (∀p : ℕ,p.Prime → p≤FifthOwnSeparated.roughCutoff N → ¬p∣N) →
      ∀q : Incoming N,∀G : Polynomial (ZMod 2),G.Monic → Irreducible G → G.natDegree=n+2 →
      ∀A : FifthIncomingPublic.BaseFamily N n (M N) G,
      ∀(large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
      let c := scale N q.val (lowEdge s)
      0<c ∧ @markedMean (originalSampler N large sp) (n+2) q.val ⟨(FifthIncomingAllPrimes.incomingData q).1.ne_zero⟩ (M N) A.form
        (fun Q r (t : ZMod q.val) xs=>fail c (NativeMainEarlyIncomingCount.count N j s q.val Q r t (A.form Q r) xs-
          c*primeBias (M N) Q))≤C*(D N)^(-7*B N) := by
  filter_upwards [NativeMainTopIncomingCount.positivity rh,NativeMainTopShiftAccurate.original rh (1/1024) (by norm_num),
    NativeMainTopDenominator.calibrate rh,NativeMainTopProxyTight.original rh,
    MainRoutedTopOriginalSquare.integrated rh grh,MainRoutedTopOriginalPrice.prices rh,
    NativeMainTopIncomingProxy.stretched 1 zero_lt_one,
    NativeWeightedRoutedTight.markedTape rh grh lowerWeight weightPos,actualGuards,
    MainRoutedTopOwn.topGeometry,IntegerInputScales.geometry]
    with N low geom weights prox signed price stretch rational guard routes geo
  intro j s n top band deg rough req G mon irr dg A large sp c
  let q := req.val
  letI : Fact q.Prime := ⟨(incomingData req).1⟩
  let F := lowEdge s
  let m := sourceReference q (y N) (M N) (V N) F
  let b := cap N q
  let f := A.form
  let u := originalSampler N large sp
  let η := (D N)^(-7*B N)
  let w := weight N q
  let Z := fun Q r (t : ZMod q) xs=>NativeMainEarlyIncomingCount.count N j s q Q r t (f Q r) xs
  let R := fun Q r (t : ZMod q) xs=>signedSum N q F Q r t (f Q r) (PhysicalFiniteSampler.decode (n+2) xs)
  let U := fun Q r (t : ZMod q) xs=>proxySum N q F Q r t (f Q r) (PhysicalFiniteSampler.decode (n+2) xs)
  let W := fun Q r (t : ZMod q) (_ : List (Option ℤ))=>rationalSum N q F Q r t
  let S := fun Q r (t : ZMod q) (_ : List (Option ℤ))=>siteSum N q F Q r t
  have η0 : 0≤η := rpow_nonneg (zero_le_one.trans geo.1) _
  have gg := guard j s band
  obtain ⟨width,cut⟩ := routes j top
  have qY : q≤childCeiling N j := cut.symm ▸ (incomingData req).2.2
  obtain ⟨mb,lc⟩ := low j s top band req
  change 0<m*b at mb
  change lowerWeight*(m*b)≤c at lc
  have b0 : 0<b := (weights req).1
  have c0 : 0<c := (mul_pos weightPos mb).trans_le lc
  have sa : markedMean u (M N) f (fun Q r t xs=>proxyFail (S Q r t xs) (U Q r t xs))≤3*η :=
    prox j s n top band deg req G A large sp
  have ra : markedMean u (M N) f (fun Q r t xs=>rationalFail c (W Q r t xs-c*primeBias (M N) Q))≤6*η := by
    have eq : (fun Q r t xs=>rationalFail c (W Q r t xs-c*primeBias (M N) Q))=
        fun Q r t (_ : List (Option ℤ))=>NativeWeightedRoutedTight.event q (y N) (M N) (V N) F w Q r t := by
      funext Q r t _xs
      let a := center q (y N) (M N) (V N) F w
      let d := discrepancy q (y N) (M N) (V N) F w Q r t
      have id : rationalSum N q F Q r t-c*primeBias (M N) Q=b*d := by
        change b*NativeWeightedRationalPoints.weighted (points N q F Q r t) w-(b*a)*primeBias (M N) Q=
          b*(NativeWeightedRationalPoints.weighted (points N q F Q r t) w-a*primeBias (M N) Q)
        ring
      change rationalFail (b*a) (rationalSum N q F Q r t-c*primeBias (M N) Q)=_
      rw [id]
      exact NativeRoutedNarrow.rationalScale b0
    rw [eq]
    have hw (x : ℕ) (hx : x∈childDenominators (sourceWidth N j)) : lowerWeight≤w x ∧ |w x|≤1 := by
      rw [width] at hx
      exact ((weights req).2 x hx).2.2
    have h := rational j s band req qY w hw large sp n f
    rw [width] at h
    exact h
  have sg : markedMean u (M N) f (fun Q r t xs=>(R Q r t xs)^2)≤η*(m*b)^2 := by
    have h := (signed j s n top band deg rough req G mon irr dg A large sp).trans (price j s top band req)
    have z : exp (-(69*ShortDescent.rate N))≤η := by simpa only [one_mul] using stretch
    have r0 : 0≤ShortDescent.rate N := rpow_nonneg (zero_le_one.trans geo.1) _
    have zz : exp (-(70*ShortDescent.rate N))≤exp (-(69*ShortDescent.rate N)) :=
      exp_le_exp.mpr (by linarith only [r0])
    exact h.trans (mul_le_mul_of_nonneg_right (zz.trans z) (sq_nonneg (m*b)))
  have decomp Q (hQ : Q∈fieldPrimes (M N)) r (hr : r∈offsets (M N))
      (t : ZMod q) (xs : List (Option ℤ)) (len : xs.length=n+2)
      (hit : FifthIncomingPublic.marked Q r (f Q r) t xs) :
      Z Q r t xs=U Q r t xs+R Q r t xs ∧ |S Q r t xs-W Q r t xs|≤W Q r t xs/1024 := by
    have eq : Z Q r t xs=U Q r t xs+R Q r t xs := countOnMark j s t (f Q r) xs len hit gg.tagAboveSmooth hQ hr width cut
    have h : |S Q r t xs-W Q r t xs|≤(1/1024:ℝ)*W Q r t xs := geom req F Q r t hQ hr
    exact ⟨eq,h.trans_eq (by ring)⟩
  have e := NativeRoutedNarrow.raw u f gg.fieldLarge c (m*b) lowerWeight mb weightPos lc Z S U W R
    (6*η) (3*η) η η0 decomp ra sa sg
  exact ⟨c0,e.trans_eq (by dsimp only [C,η];ring)⟩

end NativeMainTopIncomingTight
