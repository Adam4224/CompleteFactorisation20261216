module

public import NativeMainIncomingWeights
public import NativeMainEarlyIncomingProxyData
public import NativeJointRoutedBound
import all NativeWeightedRoutedTail

@[expose] public section

/-! Astra 6.2. The literal early routed main count and its deterministic
weighted-centre decomposition on every completed root mark. -/
noncomputable section
namespace NativeMainEarlyIncomingCount
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open MainRoutedSchedule MainRoutedRational FifthOwnRationalPopulation
open FifthIncomingNormalization (M y)
open FifthIncomingAllPrimes (Incoming incomingData)
open OriginalMainLocalCount
open NativeMainEarlyIncomingProxy (points siteSum proxySum)
open NativeWeightedPooledCentre (primeBias)
open NativeWeightedRoutedTail (center denominator numerator)
open NativeMainIncomingWeights (weighted lowerWeight Cpos)
open MainRoutedEarlyResidual (capDensity)
open private scaleLower from NativeWeightedRoutedTail
open scoped Classical Topology BigOperators
set_option maxHeartbeats 18000000
set_option maxRecDepth 20500

def count {n : ℕ} (N : ℕ) (j : Fin 5) (s q Q r : ℕ) (t : ZMod q)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) : ℝ :=
  if h : q=0 then 0 else
    letI : NeZero q := ⟨h⟩
    ∑v∈points N j s q Q r t,FifthIncoming.sourcePointTest q (childCeiling N j) Q r f t v xs

def signedSum {n : ℕ} (N : ℕ) (j : Fin 5) (s q Q r : ℕ) (t : ZMod q)
    (f : FieldIncidences.Form (n+2)) (x : Fin (n+2)→ℤ) : ℝ :=
  ∑v∈points N j s q Q r t,MainRoutedEarlyResidual.residualValue N j q Q r f v x

def scale (N : ℕ) (j : Fin 5) (s q : ℕ) : ℝ :=
  capDensity N j q*center q (y N) (M N) (sourceWidth N j) (lowEdge s) (weighted N j q)

def rationalSum (N : ℕ) (j : Fin 5) (s q Q r : ℕ) (t : ZMod q) : ℝ :=
  capDensity N j q*NativeWeightedRationalPoints.weighted (points N j s q Q r t) (weighted N j q)

theorem weightPos : 0<lowerWeight := div_pos one_pos (sq_pos_of_pos Cpos)

theorem countOnMark {N n q Q r : ℕ} [Fact q.Prime] (j : Fin 5) (s : ℕ)
    (t : ZMod q) (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (len : xs.length=n+2)
    (hit : FifthIncomingPublic.marked Q r f t xs) (yp : y N≤lowEdge s)
    (hQ : Q∈fieldPrimes (M N)) (hr : r∈offsets (M N)) :
    let x := PhysicalFiniteSampler.decode (n+2) xs
    count N j s q Q r t f xs=proxySum N j s q Q r t f x+signedSum N j s q Q r t f x := by
  intro x
  rw [count,dif_neg (NeZero.ne q)]
  dsimp only [proxySum,signedSum]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro v hv
  rw [MainRoutedEarlyExcess.ordinaryOnMark j f t xs len hit yp hQ hr v hv]
  dsimp only [OriginalMainProxyRadial.read,MainRoutedEarlyResidual.ordinaryValue,
    MainRoutedEarlyResidual.residualValue]
  ring

theorem scaleIdentity {N s q : ℕ} {j : Fin 5} (cap : 0<capDensity N j q) :
    scale N j s q=(∑b∈denominator (sourceWidth N j),NativeMainIncomingDenominator.weight N j q b)*
      (((numerator q (y N) (M N) (sourceWidth N j) (lowEdge s)).card:ℝ)/q.totient)/(M N:ℝ) := by
  unfold scale center NativeWeightedPooledCentre.scale
  rw [show ∀x a b : ℝ,(capDensity N j q)*(x*a/b)=((capDensity N j q)*x)*a/b by intros;ring,mul_sum]
  have eq : (∑b∈denominator (sourceWidth N j),capDensity N j q*weighted N j q b)=
      ∑b∈denominator (sourceWidth N j),NativeMainIncomingDenominator.weight N j q b :=
    sum_congr rfl (fun b _=>by
      change capDensity N j q*(NativeMainIncomingDenominator.weight N j q b/capDensity N j q)=_
      field_simp [cap.ne'])
  rw [eq]

theorem scaleLowerActual (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s : ℕ),j.val<3 → Bands N j s →
    ∀q : Incoming N,q.val≤childCeiling N j →
    let m := sourceReference q.val (y N) (M N) (sourceWidth N j) (lowEdge s)
    0<m*capDensity N j q.val ∧ lowerWeight*(m*capDensity N j q.val)≤scale N j s q.val := by
  filter_upwards [NativeMainIncomingWeights.bounded rh grh,MainRoutedEarlyNormalization.densityRatio rh,
    MainRoutedPoolPrices.poolFloor rh grh,actualGuards] with N weights dens floor guards
  intro j s early band q qY m
  have qp := (incomingData q).1.pos
  have mp : 0<M N := (by decide : 0<32).trans_le (guards j s band).fieldLarge
  have b : 0<capDensity N j q.val :=
    mul_pos Cpos ((exp_pos _).trans_le (dens j s q.val early band qp qY).2.1)
  have m0 : 0<m := (exp_pos _).trans_le (floor j s band q qY)
  have h := scaleLower q.val (y N) (M N) (sourceWidth N j) (lowEdge s) (weighted N j q.val)
    lowerWeight weightPos.le qp mp (fun z hz=>(weights j s q.val early band qp qY z hz).1)
  exact ⟨mul_pos m0 b,
    (show lowerWeight*(m*capDensity N j q.val)=capDensity N j q.val*(lowerWeight*m) by ring).le.trans
      (mul_le_mul_of_nonneg_left h b.le)⟩

theorem geometry (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s q : ℕ),j.val<3 → Bands N j s →
    0<q → q≤childCeiling N j → 0<capDensity N j q →
    ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀t : ZMod q,
      |siteSum N j s q Q r t-rationalSum N j s q Q r t|≤rationalSum N j s q Q r t/256 := by
  filter_upwards [NativeMainIncomingDenominator.routedOrdinary rh,IntegerInputScales.geometry,
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp Dtop).eventually_ge_atTop 32]
    with N close geo big
  intro j s q early band qp qY cap Q hQ r hr t
  let S := points N j s q Q r t
  let w := NativeMainIncomingDenominator.weight N j q
  let b := capDensity N j q
  have e : 2*OriginalScalarScoreTypical.delta N≤(1/256:ℝ) := by
    change 2*((D N)^(-(1/4:ℝ))/16)≤_
    rw [rpow_neg (zero_le_one.trans geo.1),←one_div]
    change (32:ℝ)≤(D N)^(1/4:ℝ) at big
    have h : (1:ℝ)/(D N)^(1/4:ℝ)≤1/32 := one_div_le_one_div_of_le (by norm_num) big
    linarith only [h]
  have read (v : ℕ×ℕ) : b*weighted N j q v.2=w v.2 := by
    change b*(w v.2/b)=w v.2
    field_simp [show b≠0 from cap.ne']
  have rwR : rationalSum N j s q Q r t=∑v∈S,w v.2 := by
    change b*(∑v∈S,weighted N j q v.2)=_
    rw [mul_sum]
    exact sum_congr rfl (fun v _=>read v)
  rw [rwR]
  change |(∑v∈S,MainRoutedEarlyPointPrices.pointDensity N j q Q r v)-(∑v∈S,w v.2)|≤_
  rw [div_eq_inv_mul,show (256:ℝ)⁻¹=1/256 by norm_num]
  apply NativeJointRoutedBound.sumRelative
  intro v hv
  have h := close j s q early band qp qY Q hQ r hr t v hv
  have w0 : 0≤w v.2 := PhysicalPointTest.refNonneg (.ordinary
    (e:=FifthHighBoxes.nextBits N (levelBits N (route j))))
      ⌊NativeMainIncomingDenominator.edge N (levelBits N (route j)) q v.2⌋₊ 1
  exact h.trans (mul_le_mul_of_nonneg_right e w0)

end NativeMainEarlyIncomingCount
