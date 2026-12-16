module

public import MainTopRecursiveClean

@[expose] public section

/-! Astra 6.2. A single original field supplies all required bands
of both top source windows after deletion of full descendant failures. -/
noncomputable section
namespace MainTopRecursiveSupply
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingPublic
open FifthOwnRationalPopulation FifthIncomingNormalization MainRoutedSchedule
open FifthOwnFieldCount FifthSourcePairCase FifthSourceIncidence FifthIncomingAllPrimes
open MainRoutedRational (lowEdge)
open MainActualRecursiveMass MainActualRecursiveTree MainTopRecursiveInterface
open FifthCleanOctaves (onField fieldMono fieldScale fieldSum)
open MainRoutedTopClean (exponents member cardExponents)
open scoped Classical BigOperators Topology
set_option maxRecDepth 15000
set_option maxHeartbeats 3600000

def allowance (N : ℕ) := FifthCleanOctaves.octavePrice N+(64/7)*(D N)^(-B N)

def scarce (bad : Mask) (N n Q r : ℕ) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) : Prop :=
  ∃(j : Fin 5) (b : ℕ),route j=0 ∧ Bands N j b ∧ (1/4:ℝ)<MainTopRecursiveClean.fraction bad N n (lowEdge b) Q r f xs

theorem markAll {bad : Mask} {err : ℝ} (price : 0≤err) {N n : ℕ} (u : Sampler) (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (each : ∀ (j : Fin 5) (b : ℕ),route j=0 → Bands N j b →
      onField u N n (fun Q r xs => MainTopRecursiveClean.fraction bad N n (lowEdge b) Q r f xs)≤err) :
    onField u N n (fun Q r xs => if scarce bad N n Q r f xs then 1 else 0)≤
      4*(2*(2*(N.size:ℝ)+1))*err := by
  let J := exponents N
  let F (i : Σ _ : Fin 5,ℕ) (Q r : ℕ) (xs : List (Option ℤ)) :=
    MainTopRecursiveClean.fraction bad N n (lowEdge i.2) Q r f xs
  have non (i : Σ _ : Fin 5,ℕ) (Q r : ℕ) (xs : List (Option ℤ)) : 0≤F i Q r xs :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h : onField u N n (fun Q r xs => if scarce bad N n Q r f xs then 1 else 0)≤
      onField u N n (fun Q r xs => 4*∑i∈J,F i Q r xs) := by
    apply fieldMono
    intro Q _ r _ xs
    split
    · rename_i exc
      obtain ⟨j,b,top,band,few⟩ := exc
      have inc := single_le_sum (f:=fun i => F i Q r xs)
        (fun i _ => non i Q r xs) (member.mpr ⟨top,band⟩)
      change 1/4<F ⟨j,b⟩ Q r xs at few
      change F ⟨j,b⟩ Q r xs≤∑i∈J,F i Q r xs at inc
      linarith only [inc,few]
    · exact mul_nonneg (by norm_num) (sum_nonneg (fun i _ => non i Q r xs))
  rw [fieldScale,fieldSum] at h
  have b := sum_le_sum (s:=J) (fun i hi =>
    each i.1 i.2 (member.mp hi).1 (member.mp hi).2)
  change (∑i∈J,onField u N n (F i))≤∑_i∈J,err at b
  simp only [sum_const,nsmul_eq_mul] at b
  have cr : (J.card:ℝ)≤2*(2*(N.size:ℝ)+1) := by exact_mod_cast cardExponents N
  exact h.trans ((mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_right cr price)) (by norm_num)).trans_eq (by ring))

theorem reserve : ∀ᶠ N : ℕ in atTop,4*(2*(2*(N.size:ℝ)+1))*allowance N≤1/16 := by
  filter_upwards [MainRoutedTopClean.allPrice,geometry,Dtop.eventually_ge_atTop 10000,
    eventually_gt_atTop (0:ℕ)] with N old geom big N0
  let d := D N
  have dp := zero_lt_one.trans_le geom.1
  have d1 : 1≤d := geom.1
  have bit := logSize N0
  have logN : log (N:ℝ)=d*lam N := (div_mul_cancel₀ _ (zero_lt_one.trans_le geom.2.1).ne').symm
  have bits : (N.size:ℝ)≤3*d^2 := by
    nlinarith only [bit,logN,mul_le_mul_of_nonneg_left geom.2.2.2.2 dp.le,one_le_pow₀ (n := 2) d1]
  have r1 : 1≤ShortDescent.rate N := one_le_rpow geom.1 (by norm_num)
  have old' : 4*(2*(2*(N.size:ℝ)+1))*FifthCleanOctaves.octavePrice N ≤1/32 := by
    apply old.trans
    rw [exp_neg,←one_div]
    apply one_div_le_one_div_of_le (by norm_num : (0:ℝ)<32)
    have exp := Real.pow_div_factorial_le_exp (25*ShortDescent.rate N) (by linarith only [r1]) 2
    norm_num [Nat.factorial] at exp
    nlinarith only [exp,r1,sq_nonneg (ShortDescent.rate N-1)]
  have b4 : 4≤B N := by
    unfold B
    have x := Nat.cast_nonneg N.size.size (α:=ℝ)
    nlinarith only [x,sq_nonneg (N.size.size:ℝ),pow_nonneg x 3]
  have price := rpow_le_rpow_of_exponent_le d1 (neg_le_neg b4)
  change d^(-B N)≤d^(-(4:ℝ)) at price
  have eq : d^(-(4:ℝ))=(d^4)⁻¹ := by
    rw [rpow_neg dp.le,show (4:ℝ)=((4:ℕ):ℝ) by norm_num,rpow_natCast]
  rw [eq] at price
  have d2 : 1000000≤d^2 := (by norm_num : (1000000:ℝ)≤10000^2).trans (pow_le_pow_left₀ (by norm_num) big 2)
  have pay := mul_le_mul_of_nonneg_right d2 (sq_nonneg d)
  have high : 4*(2*(2*(N.size:ℝ)+1))*(64/7)≤d^4/32 := by
    nlinarith only [bits,pay,d2]
  have new : 4*(2*(2*(N.size:ℝ)+1))*(64/7)*d^(-B N)≤1/32 := by
    have cheap := mul_le_mul high price (rpow_nonneg dp.le _) (by positivity : 0≤d^4/32)
    exact cheap.trans_eq (by field_simp [dp.ne'] <;> ring)
  unfold allowance
  linarith only [old',new]

theorem simultaneous (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ n : ℕ,(deg : n+2=mainDegree N) →
      (∀p : ℕ,p.Prime → p≤FifthOwnSeparated.roughCutoff N → ¬p∣N) →
      ∀(F : Polynomial (ZMod 2)) (monic : F.Monic) (irr : Irreducible F) (fd : F.natDegree=n+2)
        (base : BaseFamily N n (M N) F) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
      let A := asInternal deg monic irr fd base
      let bad := failedTree A N.size.size (firstBits N)
      onField (originalSampler N large sp) N n (fun Q r xs=>if scarce bad N n Q r base.form xs then 1 else 0)≤1/16 := by
  filter_upwards [MainTopRecursiveClean.original rh grh,reserve,geometry] with N per price geom
  intro n deg rough F monic irr fd base large sp A bad
  have pos : 0≤allowance N := by
    unfold allowance FifthCleanOctaves.octavePrice
    have := rpow_nonneg (zero_le_one.trans geom.1) (-B N)
    positivity
  apply (markAll pos (originalSampler N large sp) base.form _).trans price
  intro j b top band
  have one := per j b n top band deg rough F monic irr fd base large sp
  apply one.trans
  unfold allowance FifthCleanOctaves.octavePrice
  linarith only [(exp_pos (-(26*ShortDescent.rate N))).le]

end MainTopRecursiveSupply
#print axioms MainTopRecursiveSupply.simultaneous
