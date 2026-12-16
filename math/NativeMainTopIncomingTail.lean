module

public import NativeMainTopIncomingCount
public import NativeRoutedMarkMass
public import MainRoutedTopOriginalPrice
import all FifthIncomingPublic

@[expose] public section

/-! Astra 6.2. The normalized original-law complete-band count on both
upper routed main windows, with the actual same-tape signed correction. -/
noncomputable section
namespace NativeMainTopIncomingTail
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainRoutedSchedule MainRoutedRational NativeMainTopIncomingCount
open FifthIncomingAllPrimes (Incoming incomingData)
open NativeWeightedPooledCentre (primeBias)
open NativeWeightedRoutedTail (center discrepancy)
open NativeWeightedRoutedTailBound (event)
open NativeMainTopDenominator (weight cap lowerWeight weightPos)
open NativeMainTopIncomingProxy (points siteSum proxySum fail)
open NativeJointRoutedBound (resFail)
open NativeJointRoutedWide (bad)
open FifthIncomingPublic (markedMean originalSampler)
open private markedAdd markedScale from FifthIncomingPublic
open scoped Classical Topology BigOperators
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000

local instance {N : ℕ} (q : Incoming N) : NeZero q.val :=
  ⟨(FifthIncomingAllPrimes.incomingData q).1.ne_zero⟩

def C : ℝ := 9+16384/lowerWeight^2

def failsCount {n : ℕ} (N : ℕ) (j : Fin 5) (s q Q r : ℕ) (t : ZMod q)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) : ℝ :=
  bad (scale N q (lowEdge s))
    (NativeMainEarlyIncomingCount.count N j s q Q r t f xs-scale N q (lowEdge s)*primeBias (M N) Q)

set_option maxHeartbeats 22000000 in
theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s n : ℕ),route j=0 → Bands N j s →
      n+2=mainDegree N → (∀p : ℕ,p.Prime → p≤FifthOwnSeparated.roughCutoff N → ¬p∣N) →
      ∀q : Incoming N,∀G : Polynomial (ZMod 2),G.Monic → Irreducible G → G.natDegree=n+2 →
      ∀A : FifthIncomingPublic.BaseFamily N n (M N) G,
      ∀(large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
      0<scale N q.val (lowEdge s) ∧
      markedMean (originalSampler N large sp) (M N) A.form
        (fun Q r (t : ZMod q.val) xs=>failsCount N j s q.val Q r t (A.form Q r) xs)≤C*(D N)^(-7*B N) := by
  filter_upwards [NativeMainTopIncomingCount.positivity rh,NativeMainTopIncomingCount.geometry rh,
    NativeMainTopDenominator.calibrate rh,NativeMainTopIncomingProxy.original rh,
    MainRoutedTopOriginalSquare.integrated rh grh,MainRoutedTopOriginalPrice.prices rh,
    NativeMainTopIncomingProxy.stretched 1 zero_lt_one,
    NativeWeightedRoutedTailBound.markedTape rh grh lowerWeight weightPos,actualGuards,
    MainRoutedTopOwn.topGeometry,IntegerInputScales.geometry]
    with N low geom weights proxy signed price stretch rational guard routes geo
  intro j s n top band deg rough incoming G mon irr dg A large sp
  let q := incoming.val
  letI : Fact q.Prime := ⟨(incomingData incoming).1⟩
  let F := lowEdge s
  let c := scale N q F
  let m := sourceReference q (y N) (M N) (V N) F
  let b := cap N q
  let f := A.form
  let u := originalSampler N large sp
  let η := (D N)^(-7*B N)
  let w := weight N q
  let R := fun Q r (t : ZMod q) xs=>signedSum N q F Q r t (f Q r) (PhysicalFiniteSampler.decode (n+2) xs)
  let P := fun Q r (t : ZMod q) xs=>fail (siteSum N q F Q r t)
    (proxySum N q F Q r t (f Q r) (PhysicalFiniteSampler.decode (n+2) xs))
  let W := fun Q r (t : ZMod q) (_ : List (Option ℤ))=>event q (y N) (M N) (V N) F w Q r t
  let tail := fun Q r (t : ZMod q) xs=>failsCount N j s q Q r t (f Q r) xs
  have η0 : 0≤η := rpow_nonneg (zero_le_one.trans geo.1) _
  have gg := guard j s band
  obtain ⟨width,cut⟩ := routes j top
  have qY : q≤childCeiling N j := cut.symm ▸ (incomingData incoming).2.2
  obtain ⟨mb,lc⟩ := low j s top band incoming
  change 0<m*b at mb
  change lowerWeight*(m*b)≤c at lc
  have b0 : 0<b := (weights incoming).1
  have c0 : 0<c := (mul_pos weightPos mb).trans_le lc
  have prox : markedMean u (M N) f P≤3*η := proxy j s n top band deg incoming G A large sp
  have rat : markedMean u (M N) f W≤6*η := by
    have hw (x : ℕ) (hx : x∈childDenominators (sourceWidth N j)) : lowerWeight≤w x ∧ |w x|≤1 := by
      have hz : x∈childDenominators (V N) := by rw [width] at hx;exact hx
      exact ((weights incoming).2 x hz).2.2
    have bound := rational j s band incoming qY w hw large sp n f
    rw [width] at bound
    exact bound
  have sr : markedMean u (M N) f (fun Q r t xs=>(R Q r t xs)^2)≤η*(m*b)^2 := by
    have h := (signed j s n top band deg rough incoming G mon irr dg A large sp).trans (price j s top band incoming)
    have z : exp (-(69*ShortDescent.rate N))≤η := by simpa only [one_mul] using stretch
    have r0 : 0≤ShortDescent.rate N := rpow_nonneg (zero_le_one.trans geo.1) _
    have zz : exp (-(70*ShortDescent.rate N))≤exp (-(69*ShortDescent.rate N)) :=
      exp_le_exp.mpr (by linarith only [r0])
    exact h.trans (mul_le_mul_of_nonneg_right (zz.trans z) (sq_nonneg (m*b)))
  have raw := MainRoutedEarlyExcess.orderedCompleteLength u (M N) f tail
      (fun Q r t xs=>W Q r t xs+P Q r t xs+resFail c (R Q r t xs))
    (fun Q hQ r hr t xs len hit=>by
      let x := PhysicalFiniteSampler.decode (n+2) xs
      let U := proxySum N q F Q r t (f Q r) x
      let Zr := rationalSum N q F Q r t
      let a := primeBias (M N) Q
      let Z := NativeMainEarlyIncomingCount.count N j s q Q r t (f Q r) xs
      have eq : Z=U+R Q r t xs := countOnMark j s t (f Q r) xs len hit gg.tagAboveSmooth hQ hr width cut
      have den := geom incoming F Q r t hQ hr
      have bias := (NativeJointRoutedBound.bias gg.fieldLarge hQ).2
      have h := NativeJointRoutedWide.combine c0.le bias eq den
      let rr := discrepancy q (y N) (M N) (V N) F w Q r t
      have e : Zr-c*a=b*rr := by
        change b*NativeWeightedRationalPoints.weighted (points N q F Q r t) w-
          (b*center q (y N) (M N) (V N) F w)*a=
            b*(NativeWeightedRationalPoints.weighted (points N q F Q r t) w-
               center q (y N) (M N) (V N) F w*a)
        ring
      have ratEq : (if c/20 < |Zr-c*a| then (1:ℝ) else 0)=W Q r t xs := by
        let v := center q (y N) (M N) (V N) F w/20
        change _ = if v < |rr| then 1 else 0
        rw [e,abs_mul,abs_of_pos b0]
        rw [show c/20=b*v by change (b*center q (y N) (M N) (V N) F w)/20=_;dsimp only [v];ring]
        have e : (b*v < b*|rr|)↔v < |rr| := mul_lt_mul_iff_right₀ b0
        by_cases ht : v < |rr|
        · rw [if_pos (e.mpr ht),if_pos ht]
        · rw [if_neg (fun h=>ht (e.mp h)),if_neg ht]
      rw [ratEq] at h
      exact h)
  rw [markedAdd,markedAdd] at raw
  have rpay := MainRoutedEarlyExcess.orderedCompleteLength u (M N) f
    (fun Q r t xs=>resFail c (R Q r t xs)) (fun Q r t xs=>(16384/c^2)*(R Q r t xs)^2)
    (fun Q _ r _ t xs _ _=>NativeJointRoutedBound.squareBound c0)
  rw [markedScale] at rpay
  have p := rpay.trans (mul_le_mul_of_nonneg_left sr (div_nonneg (by norm_num) (sq_nonneg c)))
  have a : (m*b)^2/c^2≤1/lowerWeight^2 := by
    have h : (m*b)/c≤1/lowerWeight := (div_le_div_iff₀ c0 weightPos).mpr
      (by simpa only [one_mul,mul_comm (m*b)] using lc)
    have k := pow_le_pow_left₀ (div_nonneg mb.le c0.le) h 2
    rwa [div_pow,div_pow,one_pow] at k
  have p' : (16384/c^2)*(η*(m*b)^2)≤(16384/lowerWeight^2)*η := by
    calc
      _ = (16384*η)*((m*b)^2/c^2) := by ring
      _ ≤ (16384*η)*(1/lowerWeight^2) := mul_le_mul_of_nonneg_left a (mul_nonneg (by norm_num) η0)
      _ = _ := by ring
  refine ⟨c0,?_⟩
  apply (raw.trans (add_le_add (add_le_add rat prox) (p.trans p'))).trans
  dsimp only [C]
  exact le_of_eq (by ring)

theorem normalized (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s n : ℕ),route j=0 → Bands N j s →
      n+2=mainDegree N → (∀p : ℕ,p.Prime → p≤FifthOwnSeparated.roughCutoff N → ¬p∣N) →
      ∀q : Incoming N,∀G : Polynomial (ZMod 2),G.Monic → Irreducible G → G.natDegree=n+2 →
      ∀A : FifthIncomingPublic.BaseFamily N n (M N) G,
      ∀(large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
      let u := originalSampler N large sp
      let f := A.form
      let mass := markedMean u (M N) f (fun _ _ (_ : ZMod q.val) _=>1)
      0<scale N q.val (lowEdge s) ∧ (1:ℝ)/8≤mass ∧
      markedMean u (M N) f (fun Q r (t : ZMod q.val) xs=>failsCount N j s q.val Q r t (f Q r) xs)/mass≤
      (D N)^(-6*B N) := by
  filter_upwards [original rh grh,NativeRoutedMarkMass.lower rh grh,
    IntegerInputScales.schedule 2,IntegerInputScales.geometry,Dtop.eventually_ge_atTop (8*C)]
    with N orig global sche geo big
  intro j s n top band deg rough q G mon irr dg A large sp u f mass
  have massLo : (1:ℝ)/8≤mass := global n deg q f large sp
  obtain ⟨c0,h⟩ := orig j s n top band deg rough q G mon irr dg A large sp
  refine ⟨c0,massLo,(div_le_iff₀ ((by norm_num : (0:ℝ)<1/8).trans_le massLo)).mpr ?_⟩
  have d := zero_lt_one.trans_le geo.1
  have one := sche.2.2.2.2.1
  have b : 8*C≤(D N)^(B N) := big.trans ((rpow_one _).symm.le.trans (rpow_le_rpow_of_exponent_le geo.1 one))
  have x := mul_le_mul_of_nonneg_right b (rpow_nonneg d.le (-7*B N))
  have eq : (D N)^(B N)*(D N)^(-7*B N)=(D N)^(-6*B N) := by rw [←rpow_add d];congr 1;ring
  rw [eq] at x
  have price := mul_le_mul_of_nonneg_left massLo (rpow_nonneg d.le (-6*B N))
  exact h.trans (by linarith only [x,price])

end NativeMainTopIncomingTail
