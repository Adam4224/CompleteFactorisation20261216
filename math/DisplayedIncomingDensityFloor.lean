module

public import DisplayedIncomingParts
public import NativeLateMainRealizedFloor
public import NativeLateMainDeficiency

@[expose] public section

/-! Astra 6.2. The literal denominator-weighted centres of the five
displayed octaves give a constant physical density floor on every
populated rational fibre. -/
noncomputable section
namespace DisplayedIncomingDensityFloor

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainRoutedSchedule MainRoutedRational
open FifthIncomingAllPrimes (Incoming incomingData)
open NativeMainIncomingUnifiedData (scale upper)
open NativeWeightedRoutedTail (center numerator denominator)
open DisplayedIncomingParts (sites)
open scoped Classical BigOperators Topology
set_option maxHeartbeats 11000000
set_option maxRecDepth 22000

def lower : ℝ := min NativeMainIncomingWeights.lowerWeight NativeMainTopDenominator.lowerWeight
theorem lowerPos : 0<lower := lt_min NativeMainEarlyIncomingCount.weightPos NativeMainTopDenominator.weightPos

private theorem centerBound {q Y M V P : ℕ} (pr : q.Prime) (Mp : 0<M) (w : ℕ→ℝ)
    (cap : ∀b∈denominator V,w b≤1) : center q Y M V P w≤2*sourceReference q Y M V P := by
  let A := ((numerator q Y M V P).card:ℝ)
  let B := ((denominator V).card:ℝ)
  have qφ : (q:ℝ)≤2*(q.totient:ℝ) := by
    rw [Nat.totient_prime pr,Nat.cast_sub pr.pos,Nat.cast_one]
    have b : (2:ℝ)≤q := Nat.cast_le.mpr pr.two_le
    linarith only [b]
  have qp : 0<(q:ℝ) := Nat.cast_pos.mpr pr.pos
  have φp : 0<(q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr pr.pos)
  have Mp' : 0<(M:ℝ) := Nat.cast_pos.mpr Mp
  have a0 : 0≤A := Nat.cast_nonneg _
  have b0 : 0≤B := Nat.cast_nonneg _
  have sw : (∑b∈denominator V,w b)≤B := (sum_le_sum cap).trans_eq (by simp [B])
  have qb : A/q.totient≤A/((q:ℝ)/2) :=
    div_le_div_of_nonneg_left a0 (half_pos qp) (by linarith only [qφ])
  calc
    _ ≤ B*(A/((q:ℝ)/2))/(M:ℝ) := div_le_div_of_nonneg_right (mul_le_mul sw qb
      (div_nonneg a0 φp.le) b0) Mp'.le
    _ = _ := by
      change B*(A/((q:ℝ)/2))/(M:ℝ)=2*(A*B/((q:ℝ)*(M:ℝ)))
      field_simp [qp.ne',Mp'.ne']

private theorem siteBound {q Y M V P Q r : ℕ} (t : ZMod q) (hQ : Q∈fieldPrimes M) (hr : r∈offsets M)
    (w : ℕ→ℝ) (b c S : ℝ) (bp : 0<b) (lo : ∀b'∈denominator V,lower≤w b')
    (cU : c≤2*b*sourceReference q Y M V P)
    (near : |S-b*NativeWeightedRationalPoints.weighted (sourcePoints q Y M V P Q r t) w|≤
      b*NativeWeightedRationalPoints.weighted (sourcePoints q Y M V P Q r t) w/256)
    (big : sourceReference q Y M V P/2≤(sourcePoints q Y M V P Q r t).card) :
    lower*c/8≤S := by
  let m := sourceReference q Y M V P
  let T := sourcePoints q Y M V P Q r t
  let W := b*NativeWeightedRationalPoints.weighted T w
  have w0 : b*(lower*(T.card:ℝ))≤W := by
    apply mul_le_mul_of_nonneg_left _ bp.le
    have g := sum_le_sum (s:=T) (fun v hv=>lo v.2 (sourcePointGeometry t hQ hr hv).2.2.2.2.1)
    simpa only [NativeWeightedRationalPoints.weighted,sum_const,nsmul_eq_mul,mul_comm (T.card:ℝ)] using g
  have n : 0≤W := (mul_nonneg bp.le (mul_nonneg lowerPos.le (Nat.cast_nonneg T.card))).trans w0
  have wS : W/2≤S := by
    have h : |S-W|≤W/256 := near
    linarith only [n,(abs_le.mp h).1]
  have g : b*lower*(m/2)≤b*lower*(T.card:ℝ) := mul_le_mul_of_nonneg_left big (mul_nonneg bp.le lowerPos.le)
  have cp : lower*c≤lower*(2*b*m) := mul_le_mul_of_nonneg_left cU lowerPos.le
  linarith only [cp,g,wS,w0]

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s : ℕ),Bands N j s →
      ∀q : Incoming N,q.val≤childCeiling N j →
      ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀t : ZMod q.val,
      ¬NativeLateMainDeficiency.scarcity q.val (y N) (M N) (sourceWidth N j) (lowEdge s) Q r t →
      lower*scale N j s q.val/8≤sites N j s Q r t := by
  filter_upwards [NativeMainEarlyIncomingCount.geometry rh,MainRoutedEarlyNormalization.densityRatio rh,
    NativeMainIncomingWeights.bounded rh grh,NativeMainTopDenominator.calibrate rh,
    NativeMainTopIncomingCount.geometry rh,MainRoutedTopOwn.topGeometry,actualGuards]
    with N early earlyD earlyW topD top widths guards
  intro j s band q qc Q hQ r hr t enough
  let V := sourceWidth N j
  let P := lowEdge s
  let m := sourceReference q.val (y N) (M N) V P
  have qp := (incomingData q).1
  have Mp : 0<M N := (by decide : 0<32).trans_le (guards j s band).fieldLarge
  have pop : m/2≤(sourcePoints q.val (y N) (M N) V P Q r t).card := le_of_not_gt enough
  by_cases e : j.val<3
  · let b := MainRoutedEarlyResidual.capDensity N j q.val
    let w := NativeMainIncomingWeights.weighted N j q.val
    have bp : 0<b := mul_pos NativeMainIncomingWeights.Cpos
      ((exp_pos _).trans_le (earlyD j s q.val e band qp.pos qc).2.1)
    have wb := earlyW j s q.val e band qp.pos qc
    have l (v : ℕ) (hv : v∈denominator V) : lower≤w v :=
      (min_le_left _ _).trans (wb v hv).1
    have u (v : ℕ) (hv : v∈denominator V) : w v≤1 :=
      (le_abs_self _).trans (wb v hv).2
    have cmp := mul_le_mul_of_nonneg_left (centerBound (Y:=y N) (P:=P) qp Mp w u) bp.le
    simp only [scale,sites,if_pos e]
    exact siteBound t hQ hr w b _ _ bp l (cmp.trans_eq (by ring)) (early j s q.val e band qp.pos qc bp Q hQ r hr t) pop
  · obtain ⟨width,_⟩ := widths j (upper e)
    obtain ⟨bp,wb⟩ := topD q
    let b := NativeMainTopDenominator.cap N q.val
    let w := NativeMainTopDenominator.weight N q.val
    have l (v : ℕ) (hv : v∈denominator (FifthIncomingNormalization.V N)) : lower≤w v :=
      (min_le_right _ _).trans (wb v hv).2.2.1
    have u (v : ℕ) (hv : v∈denominator (FifthIncomingNormalization.V N)) : w v≤1 :=
      (le_abs_self _).trans (wb v hv).2.2.2
    have cmp := mul_le_mul_of_nonneg_left (centerBound (Y:=y N) (P:=P) qp Mp w u) bp.le
    simp only [scale,sites,if_neg e]
    have pop' : sourceReference q.val (y N) (M N) (FifthIncomingNormalization.V N) P/2≤
        (sourcePoints q.val (y N) (M N) (FifthIncomingNormalization.V N) P Q r t).card := by
      change sourceReference q.val (y N) (M N) V P/2≤_ at pop
      rwa [show V=FifthIncomingNormalization.V N from width] at pop
    exact siteBound t hQ hr w b _ _ bp l (cmp.trans_eq (by ring)) (top q P Q r t hQ hr) pop'

end DisplayedIncomingDensityFloor
#print axioms DisplayedIncomingDensityFloor.original
