module

public import DeterminantContentMoment
public import PrimeHarmonic
public import TotientLoss
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! Astra 6.2. A uniform bound for the determinant-content Euler product.
The small-prime sum uses the factorial bound for the prime harmonic sum.
Large primes are charged to the binary length of the actual determinant. -/
noncomputable section
namespace DeterminantMomentBound
open Finset Filter Real DeterminantContentMoment
open scoped BigOperators Classical Topology

private theorem series {r : ℝ} (rz : 0≤r) (rs : r≤3/4) (a : ℕ) :
    ∑ j ∈ range a, r^j ≤ 4 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ']
    simp only [pow_succ', ←mul_sum, pow_zero]
    nlinarith only [mul_le_mul_of_nonneg_left ih rz, rs]

private theorem localBounds {p : ℕ} (hp : p.Prime) (a : ℕ) {s : ℝ}
    (sz : 0≤s) (ss : s≤1/4) :
    1 ≤ moment s (p^a) ∧ moment s (p^a) ≤ 1+4*((p:ℝ)^s-1)/p := by
  have two : (2:ℝ)≤p := by exact_mod_cast hp.two_le
  have one : (1:ℝ)≤p := by linarith
  have pos : 0<(p:ℝ) := by linarith
  have ps : 1≤(p:ℝ)^s := Real.one_le_rpow one sz
  have sqrtLp : (p:ℝ)^s ≤ Real.sqrt p := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le one (by linarith)
  have sqrtbound : Real.sqrt p/(p:ℝ)≤3/4 := by
    rw [div_le_iff₀ pos]
    nlinarith only [Real.sq_sqrt pos.le, Real.sqrt_nonneg (p:ℝ), two,
      mul_nonneg (by linarith : 0≤(p:ℝ)-2) pos.le,
      sq_nonneg (Real.sqrt p-4/3)]
  have rb := (div_le_div_of_nonneg_right sqrtLp pos.le).trans sqrtbound
  have rz : 0 ≤ (p:ℝ)^s/(p:ℝ) := div_nonneg (ps.trans' zero_le_one) pos.le
  have extra := div_nonneg (sub_nonneg.mpr ps) pos.le
  rw [primePower s hp a]
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg extra (sum_nonneg (fun j _ => pow_nonneg rz j)))
  · have t := mul_le_mul_of_nonneg_left (series rz rb a) extra
    apply add_le_add_right
    convert t using 1
    ring

theorem priced (s : ℝ) (K b : ℕ) (kp : 0<K) (bp : 0<b)
    (sz : 0≤s) (ss : s≤1/4) (small : s*log b≤1) :
    1 ≤ moment s K ∧ moment s K ≤
      exp (8*s*(log b+log 4)+4*(K.size:ℝ)*(b:ℝ)^(-(3/4:ℝ))) := by
  let S := K.primeFactors
  let w (p : ℕ) : ℝ := if p≤b then 8*s*(log p/(p:ℝ)) else 4*(b:ℝ)^(-(3/4:ℝ))
  have lb (p) (hp : p∈S) := (localBounds (Nat.prime_of_mem_primeFactors hp) (K.factorization p) sz ss).1
  have upper (p) (hp : p∈S) : moment s (p^K.factorization p) ≤ exp (w p) := by
    have prime := Nat.prime_of_mem_primeFactors hp
    have pp : 0<(p:ℝ) := by exact_mod_cast prime.pos
    have po : (1:ℝ)≤p := by exact_mod_cast prime.one_le
    have bb : 0<(b:ℝ) := by exact_mod_cast bp
    apply (localBounds prime (K.factorization p) sz ss).2.trans
    apply le_trans _ (by simpa [add_comm] using Real.add_one_le_exp (w p))
    apply add_le_add_right
    by_cases low : p≤b
    · have lo := mul_nonneg (Real.log_nonneg po) sz
      have hi := (mul_le_mul_of_nonneg_left (Real.log_le_log pp (Nat.cast_le.mpr low)) sz).trans small
      have e := Real.abs_exp_sub_one_le (x:=log p*s) (by rw [abs_of_nonneg lo, mul_comm]; exact hi)
      rw [abs_of_nonneg lo] at e
      have price := (le_abs_self _).trans e
      rw [←Real.rpow_def_of_pos pp] at price
      have bound := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right price pp.le) (by norm_num : (0:ℝ)≤4)
      simp only [w, if_pos low]
      convert bound using 1 <;> ring
    · have pb : (b:ℝ)≤p := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge low))
      have r : (p:ℝ)^s/p ≤ (b:ℝ)^(-(3/4:ℝ)) := by
        rw [←Real.rpow_sub_one pp.ne']
        exact (Real.rpow_le_rpow_of_exponent_le po (by linarith : s-1≤-(3/4:ℝ))).trans
          (Real.rpow_le_rpow_of_nonpos bb pb (by norm_num))
      simp only [w,if_neg low]
      have e := (div_le_div_of_nonneg_right (sub_le_self ((p:ℝ)^s) zero_le_one) pp.le).trans r
      convert mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ)≤4) using 1
      ring
  have comp : (∑ p ∈ S.filter (fun p => p≤b), log p/(p:ℝ)) ≤ PrimeHarmonic.H b := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro p h
      obtain ⟨mem, low⟩ := mem_filter.mp h
      exact Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le low, Nat.prime_of_mem_primeFactors mem⟩
    · intro p hp _
      exact div_nonneg (log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_le)) (Nat.cast_nonneg p)
  have split : (∑ p ∈ S, w p) ≤ 8*s*(log b+log 4)+4*(K.size:ℝ)*(b:ℝ)^(-(3/4:ℝ)) := by
    rw [←sum_filter_add_sum_filter_not S (fun p => p≤b) w]
    have first : (∑ p ∈ S.filter (fun p => p≤b), w p) =
        8*s*∑ p ∈ S.filter (fun p => p≤b), log p/(p:ℝ) := by
      rw [mul_sum]
      exact sum_congr rfl (fun p h => if_pos (mem_filter.mp h).2)
    have last : (∑ p ∈ S.filter (fun p => ¬p≤b),w p) =
        ((S.filter (fun p => ¬p≤b)).card : ℝ)*(4*(b:ℝ)^(-(3/4:ℝ))) := by
      rw [← nsmul_eq_mul, ←sum_const]
      exact sum_congr rfl (fun p h => if_neg (mem_filter.mp h).2)
    rw [first,last]
    apply add_le_add (mul_le_mul_of_nonneg_left (comp.trans (PrimeHarmonic.upper b bp)) (by positivity))
    have card : ((S.filter (fun p => ¬p≤b)).card:ℝ)≤K.size := by
      exact_mod_cast ((card_filter_le S _).trans (TotientLoss.primeCount K kp).le)
    have bpos : 0 ≤ (b:ℝ)^(-(3/4:ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg b) _
    nlinarith only [mul_le_mul_of_nonneg_right card (mul_nonneg (by norm_num : (0:ℝ)≤4) bpos)]
  rw [primeProduct s kp]
  constructor
  · calc (1:ℝ) = ∏ _p ∈ K.primeFactors, (1:ℝ) := by simp
         _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) lb
  · exact (Finset.prod_le_prod₀ (fun p hp => zero_le_one.trans (lb p hp)) upper).trans
      (by rw [←Real.exp_sum]; exact Real.exp_le_exp.mpr split)

/-- Fixed schedules have s = O(1/d) and a determinant of at most d^4 bits.
The comparison is uniform in K, in its prime powers, and in the selected s. -/
theorem uniform (A ε : ℝ) (ep : 0<ε) :
    ∀ᶠ d : ℕ in atTop, ∀ (K : ℕ) (s : ℝ), 0<K → (K.size:ℝ)≤(d:ℝ)^4 →
      0≤s → s≤A/(d:ℝ) → 1≤moment s K ∧ moment s K < 1+ε := by
  have logRate : Tendsto (fun d : ℕ => log (d:ℝ)/(d:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  have inverse : Tendsto (fun d : ℕ => (d:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have scaled : Tendsto (fun d : ℕ => 12*A*(log (d:ℝ)/(d:ℝ))) atTop (𝓝 0) := by
    simpa using logRate.const_mul (12*A)
  have coefficient : Tendsto (fun d : ℕ => A*(d:ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using inverse.const_mul A
  have priceRate : Tendsto (fun d : ℕ => exp (96*A*(log (d:ℝ)/(d:ℝ)) +
      (8*A*log 4)*(d:ℝ)⁻¹ + 4*((d:ℝ)⁻¹)^5)) atTop (𝓝 1) := by
    have h := ((logRate.const_mul (96*A)).add (inverse.const_mul (8*A*log 4))).add
      ((inverse.pow 5).const_mul 4)
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto _).comp h
  filter_upwards [eventually_ge_atTop 1, scaled.eventually (gt_mem_nhds zero_lt_one),
    coefficient.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)),
    priceRate.eventually (gt_mem_nhds (by linarith only [ep] : (1:ℝ)<1+ε))] with d dp small cap price
  intro K s kp bits sz ss
  have dpos : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have done : (1:ℝ)≤d := by exact_mod_cast dp
  have bpos : 0<d^12 := pow_pos (Nat.cast_pos.mp dpos) _
  have bLog : log (((d^12:ℕ):ℝ))=12*log d := by simp
  have bs : s*log (((d^12:ℕ):ℝ))≤1 := by
    rw [bLog]
    apply le_trans (mul_le_mul_of_nonneg_right ss (mul_nonneg (by norm_num) (log_nonneg done)))
    convert small.le using 1
    ring
  obtain ⟨lo,upper⟩ := priced s K (d^12) kp bpos sz
    (ss.trans (by simpa only [div_eq_mul_inv] using cap.le)) bs
  refine ⟨lo,upper.trans_lt ((exp_le_exp.mpr ?_).trans_lt price)⟩
  rw [bLog, Nat.cast_pow]
  have tail : ((d:ℝ)^12)^(-(3/4:ℝ))=((d:ℝ)^9)⁻¹ := by
    rw [←Real.rpow_natCast (d:ℝ) 12,←Real.rpow_mul dpos.le]
    norm_num
  rw [tail]
  have first := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ss (by norm_num : (0:ℝ)≤8))
    (add_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤12) (log_nonneg done)) (log_nonneg (by norm_num : (1:ℝ)≤4)))
  have last := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bits (by norm_num : (0:ℝ)≤4))
    (inv_nonneg.mpr (pow_nonneg dpos.le 9))
  apply (add_le_add first last).trans_eq
  field_simp [dpos.ne'] <;> ring

end DeterminantMomentBound
#print axioms DeterminantMomentBound.priced
#print axioms DeterminantMomentBound.uniform
