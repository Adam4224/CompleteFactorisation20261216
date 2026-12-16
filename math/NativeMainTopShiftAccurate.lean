module

public import NativeMainTopDenominator

@[expose] public section

/-! Astra 6.2. Arbitrarily accurate original top-radius references at the
same physical denominator, including both printed source octaves. -/
noncomputable section
namespace NativeMainTopShiftAccurate
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainRoutedSchedule MainRoutedRational
open FifthIncomingAllPrimes (Incoming incomingData)
open FifthSourcePositiveRows (boxDensity)
open NativeMainTopDenominator (density pointDensity cap weight)
open scoped Classical Topology BigOperators
set_option maxHeartbeats 6300000
set_option maxRecDepth 18000

private theorem edge (rh : RiemannHypothesis) (δ : ℝ) (δp : 0<δ) :
    ∀ᶠ N : ℕ in atTop,∀q : Incoming N,∀b∈childDenominators (V N),
      exp (-δ)*boxDensity N q.val≤density N q.val b ∧
      density N q.val b≤exp δ*boxDensity N q.val := by
  filter_upwards [FifthSourcePositiveRows.boxDensityNear rh δ δp,
    FifthIncomingPooledBudget.parentDenominatorLower rh,firstOctaveUnderParent]
    with N near pop width
  intro q b hb
  let a := q.val
  have qp := (incomingData q).1.pos
  have qY := (incomingData q).2.2
  have qV : a≤V N := qY.trans (width.trans (Nat.div_le_self _ _))
  have Mp : 0<M N := (by decide : 0<32).trans_le pop.1
  have V2 : 2≤V N := (by decide : 2≤32).trans pop.2.1
  have Vp : 0<V N := (by decide : 0<2).trans_le V2
  have hp := Nat.mul_pos Mp Vp
  have cut : (V N:ℝ)/2≤b := by
    have z := (denominatorData hb).2.1
    have a : (V N:ℝ)≤2*(b:ℝ) := by exact_mod_cast (show V N≤2*b by omega)
    linarith only [a]
  have bd : q.val*1≤2*childY N*(V N)^2 := by
    rw [mul_one]
    exact qY.trans ((Nat.le_mul_of_pos_left _ (by decide : 0<(2:ℕ))).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos Vp)))
  exact (near a (M N*V N) b 1 0 Mp V2 qp qV hp Nat.one_pos cut (denominatorLe hb)
    bd le_rfl zero_le_one (by rw [Nat.cast_mul];exact div_le_self (by positivity) (by norm_num)) le_rfl).2

theorem point (rh : RiemannHypothesis) (ε : ℝ) (εp : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀q : Incoming N,∀(P Q r : ℕ) (t : ZMod q.val),
      Q∈fieldPrimes (M N) → r∈offsets (M N) →
      ∀v∈sourcePoints q.val (y N) (M N) (V N) P Q r t,
        |pointDensity N q.val Q r v-density N q.val v.2|≤ε*density N q.val v.2 := by
  let δ := min (ε/16) (1/16)
  have δp : 0<δ := lt_min (div_pos εp (by norm_num)) (by norm_num)
  have δlo : 4*δ≤ε := by have h := min_le_left (ε/16) (1/16);linarith only [h,εp]
  have δcap : δ≤1/16 := min_le_right _ _
  have ee : exp (2*δ)≤1+ε := by
    have p : 0≤2*δ := mul_nonneg (by norm_num) δp.le
    have q : 2*δ<1 := by linarith only [δcap]
    apply (exp_bound_div_one_sub_of_interval p q).trans
    have h : 1/(1-2*δ)≤1+4*δ := by
      apply (div_le_iff₀ (sub_pos.mpr q)).mpr
      nlinarith only [δp.le,δcap,mul_nonneg δp.le (show 0≤1-4*δ by linarith only [δcap])]
    exact h.trans (add_le_add_right δlo _)
  filter_upwards [edge rh δ δp,FifthSourcePositiveRows.sourcePointDensityNear rh δ δp,
    firstOctaveUnderParent] with N edge points width
  intro q P Q r t hQ hr v hv
  let a := q.val
  have qp := (incomingData q).1.pos
  have qV : a≤V N := (incomingData q).2.2.trans (width.trans (Nat.div_le_self _ _))
  have hb : v.2∈childDenominators (V N) := (sourcePointGeometry t hQ hr hv).2.2.2.2.1
  obtain ⟨l,u⟩ := edge q v.2 hb
  obtain ⟨d,L,U⟩ := points a P Q r (y N) t qp qV hQ hr v hv
  let R := density N a v.2
  let S := pointDensity N a Q r v
  let X := boxDensity N a
  have lower : exp (-δ)*X≤S := L
  have upper : S≤exp δ*X := U
  have pair {A B : ℝ} (ua : A≤exp δ*X) (lb : exp (-δ)*X≤B) (B0 : 0≤B) : A≤(1+ε)*B := by
    have h := mul_le_mul_of_nonneg_left lb (exp_pos (2*δ)).le
    rw [←mul_assoc,←exp_add,show 2*δ+ -δ=δ by ring] at h
    exact ua.trans (h.trans (mul_le_mul_of_nonneg_right ee B0))
  have Rp : 0≤R := (mul_pos (exp_pos _) d).le.trans l
  have Sp : 0≤S := (mul_pos (exp_pos _) d).le.trans lower
  have forward := pair upper l Rp
  have backward := pair u lower Sp
  change |S-R|≤ε*R
  rw [abs_le]
  constructor
  · by_cases hs : S≤R
    · have cap := mul_le_mul_of_nonneg_left hs εp.le
      linarith only [backward,cap]
    · exact (neg_nonpos.mpr (mul_nonneg εp.le Rp)).trans (sub_nonneg.mpr (le_of_not_ge hs))
  · linarith only [forward]

theorem original (rh : RiemannHypothesis) (ε : ℝ) (εp : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀(q : Incoming N) (P Q r : ℕ) (t : ZMod q.val),
      Q∈fieldPrimes (M N) → r∈offsets (M N) →
      let S := sourcePoints q.val (y N) (M N) (V N) P Q r t
      let R := cap N q.val*NativeWeightedRationalPoints.weighted S (weight N q.val)
      |(∑v∈S,pointDensity N q.val Q r v)-R|≤ε*R := by
  filter_upwards [point rh ε εp,NativeMainTopDenominator.calibrate rh] with N points cmp
  intro q P Q r t hQ hr S R
  let c := cap N q.val
  have cp : 0<c := (cmp q).1
  have eq : R=∑v∈S,density N q.val v.2 := by
    change c*(∑v∈S,weight N q.val v.2)=_
    rw [mul_sum]
    exact sum_congr rfl (fun v _=>by change c*(density N q.val v.2/c)=_;field_simp [cp.ne'])
  rw [eq]
  exact NativeJointRoutedBound.sumRelative S (pointDensity N q.val Q r) (fun v=>density N q.val v.2) ε
    (fun v hv=>points q P Q r t hQ hr v hv)

end NativeMainTopShiftAccurate
