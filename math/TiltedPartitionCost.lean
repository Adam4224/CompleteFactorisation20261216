module

public import TiltedSaddleSize

@[expose] public section

/-! Astra 6.2. The finite Euler product at the physical saddle costs
only O(u) in the logarithm. All sums here are over the actual primes. -/
noncomputable section
namespace TiltedPartitionCost
open Real Filter Finset DyadicSaddle TiltedEuler TiltedPrimeBand TiltedLimits SmoothRatios
open scoped Classical BigOperators Topology

theorem reciprocal (y : ℕ) (Yp : 0<Real.log y) :
    (∑p∈(y+1).primesBelow,1/(p:ℝ))≤Real.exp 1*Real.log (1+Real.log y) := by
  let Y := Real.log y
  let t := 1/Y
  have tp : 0<t := one_div_pos.mpr Yp
  have neg : -1-t<0 := by linarith only [tp]
  have bound := (SmoothEuler.reciprocalLower y neg).trans
    (Real.log_le_log (SmoothEuler.eulerPos y neg) (SmoothEuler.rightEuler y tp))
  have eq : 1/t=Y := by simp [t]
  rw [eq] at bound
  apply le_trans _ (mul_le_mul_of_nonneg_left bound (Real.exp_pos _).le)
  rw [mul_sum];apply sum_le_sum;intro p ph
  obtain ⟨small,prime⟩ := Nat.mem_primesBelow.mp ph
  have pp : 0<(p:ℝ) := Nat.cast_pos.mpr prime.pos
  have cut : Real.log p≤Y := Real.log_le_log pp (Nat.cast_le.mpr (Nat.le_of_lt_succ small))
  have rt : (p:ℝ)^t≤Real.exp 1 := by
    rw [Real.rpow_def_of_pos pp,Real.exp_le_exp]
    change Real.log p*(1/Y)≤1
    rwa [←div_eq_mul_one_div,div_le_iff₀ Yp,one_mul]
  have mob := mul_le_mul_of_nonneg_right rt (Real.rpow_nonneg pp.le (-1-t))
  rw [←Real.rpow_add pp,show t+(-1-t)=-1 by ring,Real.rpow_neg_one] at mob
  simpa only [one_div] using mob

def charge (p : ℕ) (β : ℝ) := Real.log (1-atom β p)⁻¹

theorem localCost {p : ℕ} (prime : p.Prime) {β : ℝ} (bp : 0<β) :
    0≤charge p β ∧ charge p β*Real.log p≤gram p β := by
  let a := atom β p
  have ⟨az,ao⟩ := atomSmall bp prime
  have ip : 0<1-a := sub_pos.mpr ao
  have lo : 1≤(1-a)⁻¹ := by
    rw [←one_div,le_div_iff₀ ip,one_mul];linarith only [az]
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr ip)
  have eq : (1-a)⁻¹-1=1/(Real.exp (β*Real.log p)-1) := by
    dsimp only [a,atom];rw [neg_mul,Real.exp_neg]
    have one : 1<Real.exp (β*Real.log p) := Real.one_lt_exp_iff.mpr
      (mul_pos bp (Real.log_pos (by exact_mod_cast prime.one_lt)))
    field_simp [sub_ne_zero.mpr one.ne',(Real.exp_pos _).ne'] <;> ring
  rw [eq] at h
  have cost := mul_le_mul_of_nonneg_right h (Real.log_natCast_nonneg p)
  exact ⟨Real.log_nonneg lo,cost.trans_eq (by unfold gram;ring)⟩

theorem logPrice (y : ℕ) {β : ℝ} (Yp : 0<Real.log y) (bp : 1/2≤β) (bo : β≤1) :
    0≤Real.log (partition y β) ∧ Real.log (partition y β)≤
      (2/Real.log y)*pressure y β+4*Real.sqrt (tilt y β)*(Real.exp 1*Real.log (1+Real.log y)) := by
  let Y := Real.log y
  let R := Real.sqrt (tilt y β)
  have bpos : 0<β := by linarith only [bp]
  have eq : Real.log (partition y β)=∑p∈(y+1).primesBelow,charge p β := by
    rw [partition,Real.log_prod (fun p ph => inv_ne_zero (sub_pos.mpr (atomSmall bpos (Nat.prime_of_mem_primesBelow ph)).2).ne')];rfl
  rw [eq];refine ⟨sum_nonneg (fun p ph => (localCost (Nat.prime_of_mem_primesBelow ph) bpos).1),?_⟩
  have point (p : ℕ) (ph : p∈(y+1).primesBelow) :
      charge p β≤(2/Y)*gram p β+(4*R)*(1/(p:ℝ)) := by
    have prime := Nat.prime_of_mem_primesBelow ph
    have pp : 0<(p:ℝ) := Nat.cast_pos.mpr prime.pos
    have logp := Real.log_pos (show 1<(p:ℝ) by exact_mod_cast prime.one_lt)
    have ⟨lz,lupper⟩ := localCost prime bpos
    have gp : 0≤gram p β := (mul_nonneg lz logp.le).trans lupper
    by_cases low : 2*Real.log p≤Y
    · have e := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left low (sub_nonneg.mpr bo))
      have sq : (tilt p β)^2≤tilt y β := by
        change (Real.exp ((1-β)*Real.log p))^2≤Real.exp ((1-β)*Y)
        rw [←Real.exp_nat_mul];push_cast;convert e using 2;ring
      have tR : tilt p β≤R := (Real.le_sqrt (Real.exp_pos _).le (Real.exp_pos _).le).mpr sq
      have upper := lupper.trans (localBounds prime bp).2.1
      have strong : charge p β≤(4*R)*(1/(p:ℝ)) := by
        apply (le_of_mul_le_mul_right _ logp)
        apply upper.trans
        have q := mul_le_mul_of_nonneg_left tR (show 0≤4*(Real.log p/(p:ℝ)) by positivity)
        exact q.trans_eq (by ring)
      exact strong.trans (le_add_of_nonneg_left (mul_nonneg (div_nonneg (by norm_num) Yp.le) gp))
    · have h := mul_le_mul_of_nonneg_left (le_of_not_ge low) lz
      have bound : charge p β≤(2/Y)*gram p β := by
        rw [div_mul_eq_mul_div,le_div_iff₀ Yp];linarith only [h,lupper]
      exact bound.trans (le_add_of_nonneg_right (by positivity))
  have all := sum_le_sum point
  rw [sum_add_distrib,←mul_sum,←mul_sum] at all
  apply all.trans
  exact add_le_add_right (mul_le_mul_of_nonneg_left (reciprocal y Yp) (show 0≤4*R by positivity)) _

theorem fromRH (rh : RiemannHypothesis) :
    ∀ᶠ u : ℝ in atTop,∀e : ℕ,64≤e →
      let y : ℕ := 2^e
      let Y := Real.log y
      let β := saddle e (u*Y)
      u≤Y → Y≤u^4 → 0≤Real.log (partition y β) ∧ Real.log (partition y β)≤3*u := by
  let C := 4*Real.sqrt 512*Real.exp 1*5
  have slow := polylog (C^2) 3 (by norm_num : (0:ℝ)<1)
  filter_upwards [TiltedPhysicalBand.parameters,TiltedSaddleSize.fromRH rh,slow] with u pars sz cut
  intro e wide y Y β uy yu
  obtain ⟨big,l1,ls⟩ := pars
  have up : 0<u := by linarith only [big]
  have up1 : 1≤u := by linarith only [big]
  have lp : 0<L u := zero_lt_one.trans_le l1
  have Yp := up.trans_le uy
  obtain ⟨bp,bo,sad⟩ := TiltedPhysicalPrefix.saddleAt e wide big ls uy
  have cost := logPrice y Yp (by linarith only [bp] : 1/2≤β) bo
  have tt := (sz e wide uy).2
  have rt := Real.sqrt_le_sqrt tt
  have logcap : Real.log (1+Y)≤5*L u := by
    have u4 := one_le_pow₀ (n := 4) up1
    have c := Real.log_le_log (show 0<1+Y by positivity) (show 1+Y≤2*u^4 by linarith only [yu,u4])
    rw [Real.log_mul (by norm_num) (pow_ne_zero _ up.ne'),Real.log_pow] at c
    norm_num only [Nat.cast_ofNat] at c
    rw [L,Real.log_mul (by norm_num) up.ne']
    linarith only [c,Real.log_le_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≤8),Real.log_nonneg up1,Real.log_nonneg (by norm_num : (1:ℝ)≤8)]
  have logz : 0≤Real.log (1+Y) := Real.log_nonneg (by linarith only [Yp])
  have bd := mul_le_mul (mul_le_mul_of_nonneg_left rt (by norm_num : (0:ℝ)≤4)) (mul_le_mul_of_nonneg_left logcap (Real.exp_pos 1).le)
    (mul_nonneg (Real.exp_pos 1).le logz) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have chargeBound : 4*Real.sqrt (512*u*L u)*(Real.exp 1*(5*L u))≤u := by
    rw [Real.rpow_one] at cut
    rw [Real.sqrt_mul (show 0≤512*u by positivity),Real.sqrt_mul (by norm_num : (0:ℝ)≤512)]
    have sU := Real.sq_sqrt up.le
    have sL := Real.sq_sqrt lp.le
    have square : (4*(Real.sqrt 512*Real.sqrt u*Real.sqrt (L u))*(Real.exp 1*(5*L u)))^2≤u^2 := by
      calc
        _ = u*(C^2*(L u)^3) := by
          dsimp only [C];simp only [mul_pow,sU,sL];ring
        _ ≤ u^2 := by simpa only [pow_two] using mul_le_mul_of_nonneg_left cut up.le
    nlinarith only [square,up,show 0≤4*(Real.sqrt 512*Real.sqrt u*Real.sqrt (L u))*(Real.exp 1*(5*L u)) by positivity]
  have price := bd.trans chargeBound
  rw [sad] at cost
  have first : (2/Y)*(u*Y)=2*u := by field_simp [Yp.ne'] <;> ring
  exact ⟨cost.1,by linarith only [cost.2,price,first]⟩

end TiltedPartitionCost
#print axioms TiltedPartitionCost.fromRH
