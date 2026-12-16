module

public import NativeMainEarlyIncomingCount
public import NativeMainEarlyIncomingProxy
public import NativeRoutedMarkMass
import all FifthIncomingPublic

@[expose] public section

/-! Astra 6.2. The observed count on the actual normalized original main
incoming law for each of the first three routed complete octaves. -/
noncomputable section
namespace NativeMainEarlyIncomingTail
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open MainRoutedSchedule MainRoutedRational FifthOwnRationalPopulation
open FifthIncomingNormalization (M y)
open FifthIncomingAllPrimes (Incoming incomingData)
open OriginalMainLocalCount NativeMainEarlyIncomingCount
open NativeWeightedPooledCentre (primeBias)
open NativeWeightedRoutedTail (center discrepancy)
open NativeWeightedRoutedTailBound (event)
open NativeMainIncomingWeights (weighted lowerWeight Cpos)
open MainRoutedEarlyResidual (capDensity closePrice)
open NativeMainEarlyIncomingProxy (points siteSum proxySum fails)
open NativeJointRoutedBound (bad resFail)
open FifthIncomingPublic (markedMean originalSampler)
open private markedAdd markedScale from FifthIncomingPublic
open scoped Classical Topology BigOperators
set_option maxHeartbeats 23000000
set_option maxRecDepth 26000

local instance {N : ℕ} (q : Incoming N) : NeZero q.val :=
  ⟨(FifthIncomingAllPrimes.incomingData q).1.ne_zero⟩

def C : ℝ := 12+(16384/lowerWeight^2)*(240+3*closePrice)

def failsCount {n : ℕ} (N : ℕ) (j : Fin 5) (s q Q r : ℕ) (t : ZMod q)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) : ℝ :=
  bad (scale N j s q) (count N j s q Q r t f xs-scale N j s q*primeBias (M N) Q)

set_option maxHeartbeats 30000000 in
theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s n : ℕ),j.val<3 → Bands N j s →
      n+2=mainDegree N → (∀p : ℕ,p.Prime → p≤2^topBits N → ¬p∣N) →
      ∀q : Incoming N,q.val≤childCeiling N j → ∀A : BaseFamily N n,
      ∀(large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
      0<scale N j s q.val ∧
      markedMean (originalSampler N large sp) (M N) (fieldForm A)
        (fun Q r (t : ZMod q.val) xs=>failsCount N j s q.val Q r t (fieldForm A Q r) xs)≤
      C*(D N)^(-7*B N) := by
  filter_upwards [scaleLowerActual rh grh,NativeMainEarlyIncomingCount.geometry rh,
    NativeMainIncomingWeights.bounded rh grh,NativeMainEarlyIncomingProxy.original rh grh,
    MainRoutedEarlyResidual.integrated rh grh,
    NativeWeightedRoutedTailBound.markedTape rh grh lowerWeight weightPos,actualGuards,
    IntegerInputScales.geometry] with N low geom weights proxy signed rational guard geo
  intro j s n early band deg rough incoming qY A large sp
  let q := incoming.val
  letI : Fact q.Prime := ⟨(incomingData incoming).1⟩
  let c := scale N j s q
  let m := sourceReference q (y N) (M N) (sourceWidth N j) (lowEdge s)
  let b := capDensity N j q
  let f := fieldForm A
  let u := originalSampler N large sp
  let η := (D N)^(-7*B N)
  let w := weighted N j q
  let R := fun Q r (t : ZMod q) xs=>signedSum N j s q Q r t (f Q r) (PhysicalFiniteSampler.decode (n+2) xs)
  let P := fun Q r (t : ZMod q) xs=>fails (siteSum N j s q Q r t)
    (proxySum N j s q Q r t (f Q r) (PhysicalFiniteSampler.decode (n+2) xs))
  let W := fun Q r (t : ZMod q) (_ : List (Option ℤ))=>event q (y N) (M N) (sourceWidth N j) (lowEdge s) w Q r t
  let tail := fun Q r (t : ZMod q) xs=>failsCount N j s q Q r t (f Q r) xs
  have qp : 0<q := (incomingData incoming).1.pos
  have η0 : 0≤η := rpow_nonneg (zero_le_one.trans geo.1) _
  have gg := guard j s band
  obtain ⟨mb,lc⟩ := low j s early band incoming qY
  change 0<m*b at mb
  change lowerWeight*(m*b)≤c at lc
  have b0 : 0<b := by
    by_contra! no
    have m0 : 0≤m := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    exact not_le_of_gt mb (mul_nonpos_of_nonneg_of_nonpos m0 no)
  have c0 : 0<c := (mul_pos weightPos mb).trans_le lc
  have prox : markedMean u (M N) f P≤6*η := proxy j s n early band deg incoming qY A large sp
  have rat : markedMean u (M N) f W≤6*η :=
    rational j s band incoming qY w (weights j s q early band qp qY) large sp n f
  have sr : markedMean u (M N) f (fun Q r t xs=>(R Q r t xs)^2)≤(240+3*closePrice)*η*(m*b)^2 :=
    signed j s n early band deg rough incoming qY A large sp
  have raw := MainRoutedEarlyExcess.orderedCompleteLength u (M N) f tail
      (fun Q r t xs=>W Q r t xs+P Q r t xs+resFail c (R Q r t xs))
    (fun Q hQ r hr t xs len hit=>by
      let x := PhysicalFiniteSampler.decode (n+2) xs
      let U := proxySum N j s q Q r t (f Q r) x
      let G := rationalSum N j s q Q r t
      let a := primeBias (M N) Q
      let Z := count N j s q Q r t (f Q r) xs
      have eq : Z=U+R Q r t xs := countOnMark j s t (f Q r) xs len hit gg.tagAboveSmooth hQ hr
      have den := geom j s q early band qp qY b0 Q hQ r hr t
      have bias := (NativeJointRoutedBound.bias gg.fieldLarge hQ).2
      have h := NativeJointRoutedBound.combine c0.le bias eq den
      let rr := discrepancy q (y N) (M N) (sourceWidth N j) (lowEdge s) w Q r t
      have e : G-c*a=b*rr := by
        change b*NativeWeightedRationalPoints.weighted (points N j s q Q r t) w-
          (b*center q (y N) (M N) (sourceWidth N j) (lowEdge s) w)*a=
            b*(NativeWeightedRationalPoints.weighted (points N j s q Q r t) w-
               center q (y N) (M N) (sourceWidth N j) (lowEdge s) w*a)
        ring
      have ratEq : (if c/20 < |G-c*a| then (1:ℝ) else 0)=W Q r t xs := by
        change _ = if center q (y N) (M N) (sourceWidth N j) (lowEdge s) w/20 < |rr| then 1 else 0
        rw [e,abs_mul,abs_of_pos b0]
        rw [show c/20=b*(center q (y N) (M N) (sourceWidth N j) (lowEdge s) w/20) by
          change (b*center q (y N) (M N) (sourceWidth N j) (lowEdge s) w)/20=_;ring]
        let c0 := center q (y N) (M N) (sourceWidth N j) (lowEdge s) w/20
        have e : (b*c0<b*|rr|)↔c0 < |rr| := mul_lt_mul_iff_right₀ b0
        by_cases ht : c0 < |rr|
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
  have p' : (16384/c^2)*((240+3*closePrice)*η*(m*b)^2)≤
      (16384/lowerWeight^2)*(240+3*closePrice)*η := by
    have hc : 0≤240+3*closePrice := by unfold closePrice;norm_num
    calc
      _ = (16384*(240+3*closePrice)*η)*((m*b)^2/c^2) := by ring
      _ ≤ (16384*(240+3*closePrice)*η)*(1/lowerWeight^2) :=
        mul_le_mul_of_nonneg_left a (mul_nonneg (mul_nonneg (by norm_num) hc) η0)
      _ = _ := by ring
  refine ⟨c0,?_⟩
  apply (raw.trans (add_le_add (add_le_add rat prox) (p.trans p'))).trans
  dsimp only [C]
  exact le_of_eq (by ring)

theorem normalized (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s n : ℕ),j.val<3 → Bands N j s →
      n+2=mainDegree N → (∀p : ℕ,p.Prime → p≤2^topBits N → ¬p∣N) →
      ∀q : Incoming N,q.val≤childCeiling N j → ∀A : BaseFamily N n,
      ∀(large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
      let u := originalSampler N large sp
      let f := fieldForm A
      let mass := markedMean u (M N) f (fun _ _ (_ : ZMod q.val) _=>1)
      0<scale N j s q.val ∧ (1:ℝ)/8≤mass ∧
      markedMean u (M N) f (fun Q r (t : ZMod q.val) xs=>failsCount N j s q.val Q r t (f Q r) xs)/mass≤
      (D N)^(-6*B N) := by
  filter_upwards [original rh grh,NativeRoutedMarkMass.lower rh grh,
    IntegerInputScales.schedule 2,IntegerInputScales.geometry,Dtop.eventually_ge_atTop (8*C)]
    with N orig global sche geo big
  intro j s n early band deg rough q qY A large sp u f mass
  have massLo : (1:ℝ)/8≤mass := global n deg q f large sp
  obtain ⟨c0,h⟩ := orig j s n early band deg rough q qY A large sp
  refine ⟨c0,massLo,(div_le_iff₀ ((by norm_num : (0:ℝ)<1/8).trans_le massLo)).mpr ?_⟩
  have d := zero_lt_one.trans_le geo.1
  have one := sche.2.2.2.2.1
  have b : 8*C≤(D N)^(B N) := big.trans ((rpow_one _).symm.le.trans (rpow_le_rpow_of_exponent_le geo.1 one))
  have x := mul_le_mul_of_nonneg_right b (rpow_nonneg d.le (-7*B N))
  have eq : (D N)^(B N)*(D N)^(-7*B N)=(D N)^(-6*B N) := by rw [←rpow_add d];congr 1;ring
  rw [eq] at x
  have price := mul_le_mul_of_nonneg_left massLo (rpow_nonneg d.le (-6*B N))
  exact h.trans (by linarith only [x,price])

end NativeMainEarlyIncomingTail
