module

public import TiltedEuler
public import PrimeCharacteristic

@[expose] public section

/-! Astra 6.2. Absolute damping of the actual smooth-number characteristic
function, including a quantitative deficit on a chosen log-prime band. -/
noncomputable section
namespace TiltedDamping
open Finset Complex TiltedEuler RoundedPrimePhases PrimeIntervalSupply PrimeIntervalCount
open scoped Classical BigOperators

theorem realWave (θ : ℝ) : (wave θ).re=Real.cos θ := by simp [wave,Complex.exp_re]

theorem realTerm (a θ : ℝ) (j : ℕ) :
    (term a θ j).re=coefficient a j*(Real.cos (j*θ)-1) := by
  simp only [term,Complex.re_ofReal_mul,Complex.sub_re,realWave,Complex.one_re]

theorem localDecay {a : ℝ} (az : 0≤a) (ao : a<1) (θ : ℝ) :
    (logLocal a θ).re≤ -a*(1-Real.cos θ) := by
  have h := (RCLike.hasSum_re ℂ (expansion az ao θ)).neg
  change HasSum (fun j => -(term a θ j).re) (-(logLocal a θ).re) at h
  have pos (j : ℕ) : 0≤ -(term a θ j).re := by
    rw [realTerm,neg_nonneg]
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (pow_nonneg az _) (Nat.cast_nonneg _))
      (sub_nonpos.mpr (Real.cos_le_one _))
  have cost : -(term a θ 1).re ≤ ∑' j, -(term a θ j).re := by
    simpa only [sum_singleton] using h.summable.sum_le_tsum {1} (fun i _ => pos i)
  rw [h.tsum_eq,realTerm] at cost
  simp only [coefficient,Nat.cast_one,pow_one,div_one,one_mul] at cost
  linarith only [cost,show -a*(1-Real.cos θ)=a*(Real.cos θ-1) by ring]

def deficit (y : ℕ) (β v : ℝ) := ∑p∈(y+1).primesBelow,atom β p*(1-Real.cos (v*Real.log p))

theorem decay (y : ℕ) {β : ℝ} (bp : 0<β) (v : ℝ) :
    ‖characteristic y β v‖≤Real.exp (-deficit y β v) := by
  rw [←logProduct y bp v,Complex.norm_exp,Complex.re_sum]
  apply Real.exp_le_exp.mpr
  rw [deficit,←sum_neg_distrib]
  apply sum_le_sum
  intro p hp
  obtain ⟨z,o⟩ := atomSmall bp (Nat.prime_of_mem_primesBelow hp)
  simpa only [neg_mul] using localDecay z.le o (v*Real.log p)

def bandSum (a c : ℕ) (w b v : ℝ) :=
  ∑p : PrimeCharacteristic.primes a c,(logWeight w p:ℂ)*wave (v*(Real.log (p:ℕ)-b))

theorem cosineSum (a c : ℕ) (w b v : ℝ) :
    (bandSum a c w b 0).re-(wave (v*b)*bandSum a c w b v).re=
      ∑p : PrimeCharacteristic.primes a c,logWeight w p*(1-Real.cos (v*Real.log (p:ℕ))) := by
  unfold bandSum
  rw [mul_sum,Complex.re_sum,Complex.re_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  rw [zero_mul,show wave 0=1 by simp [wave],mul_one,Complex.ofReal_re,
    show wave (v*b)*((logWeight w p:ℂ)*wave (v*(Real.log (p:ℕ)-b)))=
      (logWeight w p:ℂ)*wave (v*Real.log (p:ℕ)) by
        rw [mul_left_comm,←waveAdd];congr 2;ring,Complex.re_ofReal_mul,realWave]
  ring

theorem bandDeficit {a c : ℕ} {w b v η : ℝ}
    (atZero : ‖bandSum a c w b 0-1‖≤η)
    (atV : ‖bandSum a c w b v-(PrimeIntervalSupply.sinc (w*v):ℂ)‖≤η) :
    1-|PrimeIntervalSupply.sinc (w*v)|-2*η≤
      ∑p : PrimeCharacteristic.primes a c,logWeight w p*(1-Real.cos (v*Real.log (p:ℕ))) := by
  rw [←cosineSum a c w b v]
  have z := Complex.abs_re_le_norm (bandSum a c w b 0-1)
  rw [Complex.sub_re,Complex.one_re] at z
  have hv := norm_add_le (bandSum a c w b v-(sinc (w*v):ℂ)) (sinc (w*v):ℂ)
  rw [sub_add_cancel,Complex.norm_real,Real.norm_eq_abs] at hv
  have upper := Complex.re_le_norm (wave (v*b)*bandSum a c w b v)
  rw [norm_mul,waveNorm,one_mul] at upper
  linarith only [(abs_le.mp (z.trans atZero)).1,atV,hv,upper]

theorem extract {a c y : ℕ} {β v w b k η : ℝ} (kz : 0≤k)
    (sub : PrimeCharacteristic.primes a c⊆(y+1).primesBelow)
    (floor : ∀p : PrimeCharacteristic.primes a c,k*logWeight w p≤atom β p)
    (atZero : ‖bandSum a c w b 0-1‖≤η)
    (atV : ‖bandSum a c w b v-(sinc (w*v):ℂ)‖≤η) :
    k*(1-|sinc (w*v)|-2*η)≤deficit y β v := by
  apply (mul_le_mul_of_nonneg_left (bandDeficit atZero atV) kz).trans
  rw [mul_sum]
  calc
    _ ≤ ∑p : PrimeCharacteristic.primes a c,atom β p*(1-Real.cos (v*Real.log (p:ℕ))) := by
      apply sum_le_sum;intro p _
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (floor p) (sub_nonneg.mpr (Real.cos_le_one _))
    _ = ∑p∈PrimeCharacteristic.primes a c,atom β p*(1-Real.cos (v*Real.log p)) :=
      sum_coe_sort _ (fun p : ℕ => atom β p*(1-Real.cos (v*Real.log p)))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.cos_le_one _)))

end TiltedDamping
#print axioms TiltedDamping.decay
#print axioms TiltedDamping.extract
