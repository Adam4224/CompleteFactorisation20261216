module

public import MainTopRecursiveInterface

@[expose] public section

/-! Astra 6.2. A source window pays the square-root loss only once.
The estimate below includes every child prime and the original search weights. -/
noncomputable section
namespace MainTopRecursivePrice
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open FifthIncomingPublic FifthIncomingAllPrimes MainRoutedSchedule FifthSourceIncidence
open MainActualRecursiveMass MainActualRecursiveTree MainTopRecursiveInterface
open MainRoutedRational (lowEdge)
open scoped Classical Topology BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 15000

theorem polynomial : ∀ᶠ N : ℕ in atTop,
    prefactor N*sqrt (∑q∈incomingPrimes N,1/(q:ℝ))≤(D N)^(92500:ℝ) := by
  filter_upwards [geometry,MainActualDescentDepth.starts,eventually_gt_atTop (0:ℕ),
    Dtop.eventually_ge_atTop 700] with N geom starts N0 big
  let d := D N
  have d1 : 1≤d := geom.1
  have dp := zero_lt_one.trans_le d1
  have bit := logSize N0
  have logN : log (N:ℝ)=d*lam N := (div_mul_cancel₀ _ (zero_lt_one.trans_le geom.2.1).ne').symm
  have bits : (N.size:ℝ)≤d^3 := by
    have b0 := mul_le_mul_of_nonneg_left geom.2.2.2.2 dp.le
    have d3 : 3≤d := by linarith only [big]
    have d2 := one_le_pow₀ (n := 2) d1
    have dh := mul_le_mul_of_nonneg_right d3 (sq_nonneg d)
    nlinarith only [bit,logN,b0,d2,dh]
  have bx : (N.size:ℝ)^30760≤d^(92280:ℝ) := by
    have t := pow_le_pow_left₀ (Nat.cast_nonneg _) bits 30760
    rw [←pow_mul] at t
    simpa only [show (92280:ℝ)=((3*30760:ℕ):ℝ) by norm_num,rpow_natCast] using t
  let x := 66+624*(N.size:ℝ)^30760
  have x1 : 1≤x := by dsimp only [x]; linarith only [pow_nonneg (Nat.cast_nonneg N.size : (0:ℝ)≤N.size) 30760]
  have xp : x≤d^(92281:ℝ) := calc
    _ ≤ 690*d^(92280:ℝ) := by
      dsimp only [x]
      linarith only [bx,one_le_rpow d1 (by norm_num : (0:ℝ)≤92280)]
    _ ≤ d*d^(92280:ℝ) := mul_le_mul_of_nonneg_right (by linarith only [big]) (rpow_nonneg dp.le _)
    _ = _ := by nth_rw 1 [←rpow_one d];rw [←rpow_add dp];norm_num
  have hx : sqrt x≤x := (sqrt_le_left (zero_le_one.trans x1)).2 (by nlinarith only [x1,mul_nonneg (sub_nonneg.mpr x1) (zero_le_one.trans x1)])
  have coeff : prefactor N≤d^(92475:ℝ) := calc
    _ ≤ d^(92281:ℝ)*d^(194:ℝ) := mul_le_mul_of_nonneg_right (hx.trans xp) (rpow_nonneg dp.le _)
    _ = _ := by rw [←rpow_add dp];norm_num
  have sum : (∑q∈incomingPrimes N,1/(q:ℝ))≤1+log ((2^firstBits N:ℕ):ℝ) := by
    have f := MainPrintedCapPartition.reciprocal (show baseBits N≤firstBits N from le_max_left _ _)
    rw [MainPrintedCapPartition.octaves (show baseBits N≤firstBits N from le_max_left _ _)] at f
    exact f
  have log2 : log (2:ℝ)≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have mult := mul_le_mul_of_nonneg_left log2 (Nat.cast_nonneg (firstBits N) : (0:ℝ)≤firstBits N)
  have d3p := one_le_pow₀ (n := 3) d1
  have dh := mul_le_mul_of_nonneg_right (show (2:ℝ)≤d by linarith only [big]) (pow_nonneg dp.le 3)
  simp only [Nat.cast_pow,Nat.cast_ofNat,log_pow] at sum
  have raw : (∑q∈incomingPrimes N,1/(q:ℝ))≤d^4 := by
    nlinarith only [sum,mult,(Nat.cast_le.mpr starts : (firstBits N:ℝ)≤N.size),bits,d3p,dh]
  have d4p := one_le_pow₀ (n := 4) d1
  have sqr : sqrt (∑q∈incomingPrimes N,1/(q:ℝ))≤d^(4:ℝ) := by
    rw [show (4:ℝ)=((4:ℕ):ℝ) by norm_num,rpow_natCast]
    exact (sqrt_le_left (pow_nonneg dp.le 4)).2 (raw.trans (by
      nlinarith only [mul_nonneg (sub_nonneg.mpr d4p) (pow_nonneg dp.le 4)]))
  calc
    _ ≤ d^(92475:ℝ)*d^(4:ℝ) := mul_le_mul coeff sqr (sqrt_nonneg _) (rpow_nonneg dp.le _)
    _ ≤ d^(92500:ℝ) := by rw [←rpow_add dp];apply rpow_le_rpow_of_exponent_le d1;norm_num

theorem price : ∀ᶠ N : ℕ in atTop,
    prefactor N*sqrt (∑q∈incomingPrimes N,1/(q:ℝ))*sqrt ((D N)^(-3*B N))≤(D N)^(-B N) := by
  filter_upwards [polynomial,geometry,OriginalWeightedExcess.reserveTop.eventually_ge_atTop 200000] with N cost geom Bbig
  have dp := zero_lt_one.trans_le geom.1
  have rt : sqrt ((D N)^(-3*B N))=(D N)^(-(3/2:ℝ)*B N) := by
    rw [sqrt_eq_rpow,←rpow_mul dp.le];congr 1;ring
  rw [rt]
  refine (mul_le_mul_of_nonneg_right cost (rpow_nonneg dp.le _)).trans ?_
  rw [←rpow_add dp]
  exact rpow_le_rpow_of_exponent_le geom.1 (by linarith only [Bbig])

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ (j : Fin 5) (b n : ℕ),route j=0 → Bands N j b → (deg : n+2=mainDegree N) →
      (∀p : ℕ,p.Prime → p≤FifthOwnSeparated.roughCutoff N → ¬p∣N) →
      ∀(F : Polynomial (ZMod 2)) (monic : F.Monic) (irr : Irreducible F) (fd : F.natDegree=n+2)
        (base : BaseFamily N n (M N) F) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
      let A := asInternal deg monic irr fd base
      let u := originalSampler N large sp
      let bad := failedTree A N.size.size (firstBits N)
      originalLoss u (fun q : Incoming N=>q.val) (fun q=>bad q.val) N n (lowEdge b) base.form≤(D N)^(-B N) := by
  filter_upwards [recursive rh grh,price] with N bound debit
  intro j b n top band deg rough F monic irr fd base large sp
  exact (bound j b n top band deg rough F monic irr fd base large sp).trans debit
end MainTopRecursivePrice
#print axioms MainTopRecursivePrice.original
