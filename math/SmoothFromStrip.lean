module

public import MangoldtStrip

@[expose] public section

/-! Astra 6.2. The fixed-width logarithmic-derivative strip suffices
for all sharp smooth-number prefixes used in the progression estimates. -/
noncomputable section
namespace SmoothFromStrip
open CharacterPhases EulerPrimeShells EulerCutoff SmoothPrefixTransfer MangoldtStrip SmoothFromMangoldt

theorem primeError {n : ℕ} (np : 0<n) :
    Real.sqrt n*(Nat.log 2 n:ℕ)*Real.log n≤(1/(theta^2*Real.log 2))*(n:ℝ)^tau := by
  have nx : 0<(n:ℝ) := Nat.cast_pos.mpr np
  have t₀ : 0<theta := by norm_num [theta,eta]
  have ln := Real.log_natCast_nonneg n
  have lmax := Real.log_natCast_le_rpow_div n t₀
  have sq := pow_le_pow_left₀ ln lmax 2
  have natLog := logTwo n np
  have up := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left natLog (Real.sqrt_nonneg (n:ℝ))) ln
  have factor : Real.sqrt n*((n:ℝ)^theta)^2=(n:ℝ)^tau := by
    rw [Real.sqrt_eq_rpow,show ((n:ℝ)^theta)^2=(n:ℝ)^(theta*2) by rw [Real.rpow_mul nx.le,Real.rpow_two]]
    rw [←Real.rpow_add nx];congr 1;norm_num [tau,sigma,delta,theta,eta]
  apply up.trans
  have r := mul_le_mul_of_nonneg_left sq (show 0≤Real.sqrt n/Real.log 2 by positivity)
  rw [←factor]
  convert r using 1 <;> ring

theorem sharp {C : ℝ} (cz : 0≤C) (source : Source C) :
    ∃D : ℝ,0≤D ∧ ∀y : ℕ,SmoothPhaseBounds.PrefixBound y (1/2+loss) loss D := by
  obtain ⟨A,az,weak⟩ := MangoldtStrip.weak cz source
  let J := 1/(theta^2*Real.log 2)
  have t₀ : 0<theta := by norm_num [theta,eta]
  have jz : 0≤J := by dsimp only [J];positivity
  apply EulerFromPrimes.sharpFromPrimes (A:=A+J) (add_nonneg az jz)
  intro m mp χ non pr t n n₂
  have np : 0<n := by omega
  have err := primeError np
  have U₁ := sizeOne mp t
  have scale := le_mul_of_one_le_right jz U₁
  have cap := mul_le_mul_of_nonneg_right scale (Real.rpow_nonneg (Nat.cast_nonneg n) tau)
  exact ((removePowers χ t np).trans (add_le_add (weak m mp χ non pr t n n₂) (err.trans cap))).trans_eq (by ring)

end SmoothFromStrip
#print axioms SmoothFromStrip.sharp
