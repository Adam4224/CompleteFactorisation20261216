module

public import NativeMainEarlyIncomingCount
public import NativeMainTopIncomingProxy
public import NativeJointRoutedWide
import all NativeWeightedRoutedTail

@[expose] public section

/-! Astra 6.2. The top routed count reads the same physically marked norm
test as the early route, with the printed top Gaussian residual. -/
noncomputable section
namespace NativeMainTopIncomingCount
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainRoutedSchedule MainRoutedRational
open FifthIncomingAllPrimes (Incoming incomingData)
open NativeMainTopIncomingProxy (points siteSum proxySum)
open NativeMainTopDenominator (weight density cap lowerWeight weightPos)
open NativeWeightedRoutedTail (center numerator denominator)
open private scaleLower from NativeWeightedRoutedTail
open scoped Classical Topology BigOperators
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

def signedSum {n : ℕ} (N q P Q r : ℕ) (t : ZMod q) (f : FieldIncidences.Form (n+2))
    (x : Fin (n+2)→ℤ) : ℝ := ∑v∈points N q P Q r t,MainRoutedTopResidual.residual N q Q r f v x

def scale (N q P : ℕ) : ℝ := cap N q*center q (y N) (M N) (V N) P (weight N q)

def rationalSum (N q P Q r : ℕ) (t : ZMod q) : ℝ :=
  cap N q*NativeWeightedRationalPoints.weighted (points N q P Q r t) (weight N q)

theorem countOnMark {N n q Q r : ℕ} [Fact q.Prime] (j : Fin 5) (s : ℕ) (t : ZMod q)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (len : xs.length=n+2)
    (hit : FifthIncomingPublic.marked Q r f t xs) (yp : y N≤lowEdge s)
    (hQ : Q∈fieldPrimes (M N)) (hr : r∈offsets (M N))
    (width : sourceWidth N j=V N) (cut : childCeiling N j=childY N) :
    let x := PhysicalFiniteSampler.decode (n+2) xs
    NativeMainEarlyIncomingCount.count N j s q Q r t f xs=
      proxySum N q (lowEdge s) Q r t f x+signedSum N q (lowEdge s) Q r t f x := by
  intro x
  rw [NativeMainEarlyIncomingCount.count,dif_neg (NeZero.ne q)]
  dsimp only [proxySum,signedSum,NativeMainEarlyIncomingProxy.points,points]
  rw [width,←sum_add_distrib]
  apply sum_congr rfl
  intro v hv
  have hm : v∈sourcePoints q (y N) (M N) (sourceWidth N j) (lowEdge s) Q r t := width.symm ▸ hv
  rw [MainRoutedEarlyExcess.ordinaryOnMark j f t xs len hit yp hQ hr v hm]
  unfold MainRoutedEarlyResidual.ordinaryValue MainRoutedEarlyResidual.request
  have topEq : 2^FifthHighBoxes.nextBits N (levelBits N (route j))=childY N := cut
  simp only [PhysicalPointTest.test,PhysicalSignedPhase.Test.read,topEq,NativeMainTopProxySites.pointProxy,
    MainRoutedTopResidual.residual,FifthOwnProxy.proxy,FifthRetainedPair.ordinary]
  ring

theorem scaleIdentity {N q P : ℕ} (c0 : 0<cap N q) :
    scale N q P=(∑b∈denominator (V N),density N q b)*
      (((numerator q (y N) (M N) (V N) P).card:ℝ)/q.totient)/(M N:ℝ) := by
  unfold scale center NativeWeightedPooledCentre.scale
  rw [show ∀x a b : ℝ,cap N q*(x*a/b)=(cap N q*x)*a/b by intros;ring,mul_sum]
  have eq : (∑b∈denominator (V N),cap N q*weight N q b)=∑b∈denominator (V N),density N q b :=
    sum_congr rfl (fun b _=>by
      change cap N q*(density N q b/cap N q)=_
      field_simp [c0.ne'])
  rw [eq]

theorem positivity (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s : ℕ),route j=0 → Bands N j s → ∀q : Incoming N,
      let m := sourceReference q.val (y N) (M N) (V N) (lowEdge s)
      0<m*cap N q.val ∧ lowerWeight*(m*cap N q.val)≤scale N q.val (lowEdge s) := by
  filter_upwards [NativeMainTopDenominator.calibrate rh,MainRoutedTopBudget.poolLog rh,actualGuards]
    with N cmp pool guards
  intro j s top band q m
  have qp := (incomingData q).1.pos
  have mp : 0<M N := (by decide : 0<32).trans_le (guards j s band).fieldLarge
  have m0 : 0<m := (pool j s top band q).1
  have b0 := (cmp q).1
  have h := scaleLower q.val (y N) (M N) (V N) (lowEdge s) (weight N q.val) lowerWeight weightPos.le
    qp mp (fun z hz=>((cmp q).2 z hz).2.2.1)
  exact ⟨mul_pos m0 b0,(show lowerWeight*(m*cap N q.val)=cap N q.val*(lowerWeight*m) by ring).le.trans
    (mul_le_mul_of_nonneg_left h b0.le)⟩

theorem geometry (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀(q : Incoming N) (P Q r : ℕ) (t : ZMod q.val),
      Q∈fieldPrimes (M N) → r∈offsets (M N) →
      |siteSum N q.val P Q r t-rationalSum N q.val P Q r t|≤rationalSum N q.val P Q r t/256 := by
  filter_upwards [NativeMainTopDenominator.shift rh,NativeMainTopDenominator.calibrate rh] with N shift cmp
  intro q P Q r t hQ hr
  let S := points N q.val P Q r t
  let b := cap N q.val
  have bp : 0<b := (cmp q).1
  have eq : rationalSum N q.val P Q r t=∑v∈S,density N q.val v.2 := by
    change b*(∑v∈S,weight N q.val v.2)=_
    rw [mul_sum]
    exact sum_congr rfl (fun v _=>by change b*(density N q.val v.2/b)=_;field_simp [bp.ne'])
  rw [eq]
  change |(∑v∈S,NativeMainTopDenominator.pointDensity N q.val Q r v)-(∑v∈S,density N q.val v.2)|≤_
  rw [div_eq_inv_mul,show (256:ℝ)⁻¹=1/256 by norm_num]
  apply NativeJointRoutedBound.sumRelative
  intro v hv
  exact (shift q P Q r t hQ hr v hv).trans_eq (by ring)

end NativeMainTopIncomingCount
