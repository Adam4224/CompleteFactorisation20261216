module

public import EulerCutoff

@[expose] public section

/-! Astra 6.2. A uniform log-weighted prime estimate supplies every
primitive Euler product used by the actual sharp progression bounds. -/
noncomputable section
namespace EulerFromPrimes
open Finset CharacterPhases EulerPrimeShells EulerCutoff SmoothPrefixTransfer
open SmoothEulerSeries PrimitivePrefix
open scoped BigOperators Classical

theorem productOfPrimes {A : ℝ} (az : 0≤A) (input : PrimeEstimate A) :
    ∃C : ℝ,0<C ∧ PrimitiveProductBound C := by
  have ep : 0<eta := by norm_num [eta]
  have eo : eta≤1 := by norm_num [eta]
  have sp : 0<1-sigma := by norm_num [sigma,eta]
  let H := (2:ℝ)^(1-sigma)/(1-sigma)+multiplier*A
  have hz : 0≤H := add_nonneg (div_nonneg (Real.rpow_nonneg (by norm_num) _) sp.le) (mul_nonneg multPositive.le az)
  obtain ⟨K,price⟩ := sublinear hz ep ep eo
  let R := EulerLogBound.remainder sigma
  refine ⟨Real.exp (R+K+2*eta),Real.exp_pos _,?_⟩
  intro m mp χ non primitive y s sr
  let t := s.im
  let U := size m t
  let q := (m:ℝ)*(2+|t|)
  have mq : 1≤(m:ℝ) := by exact_mod_cast mp
  have qbase : 2≤2+|t| := le_add_of_nonneg_right (_root_.abs_nonneg t)
  have qlo : 2≤q := by
    change 2≤(m:ℝ)*(2+|t|)
    exact qbase.trans (le_mul_of_one_le_left (by positivity) mq)
  have qp : 0<q := by linarith only [qlo]
  have u₂ : 2≤U := by
    change 2≤2+Real.log q
    exact le_add_of_nonneg_right (Real.log_nonneg (by linarith only [qlo]))
  have u1 : 1≤U := by linarith only [u₂]
  let z := ⌈U^2⌉₊
  have z₂ : 2≤z := by
    have v := Nat.le_ceil (U^2)
    change U^2≤(z:ℝ) at v
    exact_mod_cast (show (2:ℝ)≤z by nlinarith only [v,u₂,sq_nonneg (U-1)])
  have sl : line sigma t=s := by
    unfold line;rw [←sr];exact Complex.re_add_im s
  have short := primeSum χ t y z₂ (mul_nonneg az (by linarith only [u₂]))
    (input m mp χ non primitive t)
  rw [sl] at short
  have log := EulerLogBound.uniform χ y (s := s) (by rw [sr];norm_num [sigma,eta])
  rw [sr] at log
  have re := Complex.re_le_norm (∑p∈(y+1).primesBelow,coefficient χ s p)
  change _ ≤ ‖∑p∈(y+1).primesBelow,coefficient χ s p‖ at re
  have cap := cutPrice u₂ az
  change _≤H*U^(1-eta) at cap
  have lim := price U u1
  have ex : R+K+eta*U=(R+K+2*eta)+Real.log q*eta := by change _+_+eta*(2+Real.log q)=_;ring
  have bound : Real.log ‖product χ y s‖≤R+K+eta*U := by
    calc
      _ ≤ (∑p∈(y+1).primesBelow,coefficient χ s p).re+R := log
      _ ≤ _ := add_le_add_left (re.trans (short.trans (cap.trans lim))) R
      _ = _ := by ring
  rw [ex] at bound
  by_cases zero : product χ y s=0
  · rw [zero,norm_zero];exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg qp.le _)
  · have e := Real.exp_le_exp.mpr bound
    rw [Real.exp_log (norm_pos_iff.mpr zero),Real.exp_add,←Real.rpow_def_of_pos qp] at e
    exact e

theorem sharpFromPrimes {A : ℝ} (az : 0≤A) (input : PrimeEstimate A) :
    ∃C : ℝ,0≤C ∧ ∀y : ℕ,SmoothPhaseBounds.PrefixBound y (1/2+loss) loss C := by
  obtain ⟨K,kp,h⟩ := productOfPrimes az input
  exact allThresholds kp.le h

end EulerFromPrimes
#print axioms EulerFromPrimes.sharpFromPrimes
