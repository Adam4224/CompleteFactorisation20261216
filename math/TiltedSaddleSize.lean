module

public import TiltedPhysicalBand
public import TiltedPhysicalPrefix

@[expose] public section

/-! Astra 6.2. The top prime band bounds the physical saddle tilt on
both sides. The constant in the upper bound is uniform in the cutoff. -/
noncomputable section
namespace TiltedSaddleSize
open Real Filter Finset DyadicSaddle TiltedEuler TiltedDamping TiltedPrimeBand SmoothRatios
open scoped Classical BigOperators Topology

theorem weightMass {a y : ℕ} {b w S : ℝ} (wp : 0<w) (s8 : 8≤S)
    (err : ‖bandSum a y w b 0-1‖≤1/S^46) :
    w≤∑p : PrimeCharacteristic.primes a y,Real.log (p:ℕ)/(p:ℕ) := by
  have sp : 1≤S := by linarith
  have sq : S≤S^46 := by simpa using pow_le_pow_right₀ sp (by decide : 1≤46)
  have tiny : 1/S^46≤1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith only [s8,sq])
  have re := (Complex.abs_re_le_norm (bandSum a y w b 0-1)).trans (err.trans tiny)
  simp only [Complex.sub_re,Complex.one_re,bandSum,Complex.re_sum,zero_mul,RoundedPrimePhases.wave,
    Complex.ofReal_zero,Complex.exp_zero,mul_one,Complex.ofReal_re] at re
  have low : (1:ℝ)/2≤∑p : PrimeCharacteristic.primes a y,PrimeIntervalCount.logWeight w p := by
    linarith only [(abs_le.mp re).1]
  have eq : (2*w)*(∑p : PrimeCharacteristic.primes a y,PrimeIntervalCount.logWeight w p)=
      ∑p : PrimeCharacteristic.primes a y,Real.log (p:ℕ)/(p:ℕ) := by
    rw [mul_sum];apply sum_congr rfl;intro p _
    have pr := (mem_filter.mp p.property).2
    have pp : 0<((p:ℕ):ℝ) := Nat.cast_pos.mpr pr.pos
    dsimp only [PrimeIntervalCount.logWeight];field_simp [wp.ne',pp.ne'] <;> ring
  rw [←eq]
  linarith only [mul_le_mul_of_nonneg_left low (show 0≤2*w by positivity)]

theorem fromRH (rh : RiemannHypothesis) :
    ∀ᶠ u : ℝ in atTop,∀e : ℕ,64≤e →
      let y : ℕ := 2^e
      let Y := Real.log y
      let β := saddle e (u*Y)
      u≤Y → u/8≤tilt y β ∧ tilt y β≤512*u*L u := by
  filter_upwards [TiltedPhysicalBand.parameters,TiltedPhysicalBand.bandData rh] with u pars supplied
  intro e wide y Y β uy
  obtain ⟨big,l1,slow⟩ := pars
  have up : 0<u := by linarith only [big]
  have lp : 0<L u := zero_lt_one.trans_le l1
  have Yp := up.trans_le uy
  have yp : 0<y := pow_pos (by decide) _
  obtain ⟨bp,bo,sad⟩ := TiltedPhysicalPrefix.saddleAt e wide big slow uy
  have half : 1/2≤β := by linarith only [bp]
  have endp := endpoint yp half bo (dyadicScales e wide).2.2.2 sad
  have flat := (steep e wide u β big half bo sad).1
  let w := width Y u
  let b := Y-w
  let a := ⌊Real.exp (b-w)⌋₊
  let S := Real.exp (b/100)
  obtain ⟨wp,_,s8,band⟩ := supplied y yp uy
  change 1≤w at wp
  have zero := band 0 (by rw [abs_zero];exact (Real.exp_pos _).le)
  change ‖bandSum a y w b 0-(PrimeIntervalSupply.sinc (w*0):ℂ)‖≤1/S^46 at zero
  rw [mul_zero,show PrimeIntervalSupply.sinc 0=1 by simp [PrimeIntervalSupply.sinc],Complex.ofReal_one] at zero
  have lower := weightMass (zero_lt_one.trans_le wp) s8 zero
  let P := PrimeCharacteristic.primes a y
  have idx : P⊆(y+1).primesBelow := by
    intro p ph;obtain ⟨mem,pr⟩ := mem_filter.mp ph
    exact Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le (mem_Ioc.mp mem).2,pr⟩
  have ratio (p : P) : tilt y β≤2*tilt p β := by
    have ph := p.property
    have eq : b-w=Y-2*w := by dsimp only [b];ring
    have fit : (p:ℕ)∈PrimeCharacteristic.primes ⌊Real.exp (Y-2*w)⌋₊ y := by
      change (p:ℕ)∈PrimeCharacteristic.primes ⌊Real.exp (b-w)⌋₊ y at ph
      simpa only [eq] using ph
    exact relativeTilt lp bo flat ⟨p,fit⟩
  have Tz : 0≤tilt y β/2 := div_nonneg (Real.exp_pos _).le (by norm_num)
  have sum : (∑p:P,Real.log (p:ℕ)/(p:ℕ))*(tilt y β/2)≤pressure y β := by
    rw [sum_mul]
    calc
      _ ≤ ∑p:P,gram p β := by
        apply sum_le_sum;intro p _
        have pr := (mem_filter.mp p.property).2
        have ratio' : tilt y β/2≤tilt p β := by linarith only [ratio p]
        exact (mul_le_mul_of_nonneg_left ratio' (div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))).trans (localBounds pr half).1
      _ ≤ _ := by
        rw [sum_coe_sort P (fun p : ℕ => gram p β)]
        exact sum_le_sum_of_subset_of_nonneg idx (fun p hp _ => by
          have b := (localBounds (Nat.prime_of_mem_primesBelow hp) half).1
          exact (mul_nonneg (div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)) (Real.exp_pos _).le).trans b)
  have main := (mul_le_mul_of_nonneg_right lower Tz).trans sum
  rw [sad] at main
  refine ⟨by linarith only [endp],?_⟩
  calc
    tilt y β = (w*(tilt y β/2))*(512*L u/Y) := by dsimp only [w,width,q];field_simp [Yp.ne',lp.ne'] <;> ring
    _ ≤ (u*Y)*(512*L u/Y) := mul_le_mul_of_nonneg_right main (by positivity)
    _ = 512*u*L u := by field_simp [Yp.ne'] <;> ring

end TiltedSaddleSize
#print axioms TiltedSaddleSize.fromRH
