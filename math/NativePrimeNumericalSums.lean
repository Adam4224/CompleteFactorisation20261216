module

public import NativePrimeTwistConstant

@[expose] public section

/-! Astra 6.2. The explicit strip constants give one literal numerical
ordinary and nonprincipal prime-prefix price. -/
noncomputable section
namespace NativePrimeNumericalSums

open Finset Real CharacterPhases PrivateSplitSupply NativePrimeCharacterBound
open EulerPrimeShells NativePrimeTwistConstant RoundedPrimePhases PrimePowerRemoval
open scoped Classical BigOperators
set_option maxHeartbeats 1600000

def D : ℝ := (10:ℝ)^20

theorem estimates (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (n : ℕ) (n2 : 2≤n) :
    |logMass (allPrimes n)-(n:ℝ)| ≤ D*tauBound n ∧
    ∀ m,0<m → ∀ ψ : Character m,ψ≠1 → DirichletCharacter.IsPrimitive ψ →
      |∑ p∈allPrimes n,(ψ p).re * Real.log p| ≤ D*EulerCutoff.size m 0*tauBound n := by
  have np : 0<n := by omega
  have n1 : (1:ℝ)≤n := by exact_mod_cast np
  have tz : 0≤tauBound n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have tb1 : 1≤tauBound n := Real.one_le_rpow n1 (by norm_num)
  obtain ⟨jz,kz,az,limit⟩ := budgets
  have cap : 2*K+J+3+A≤D := limit
  have tex : (n:ℝ)^EulerCutoff.tau≤tauBound n := Real.rpow_le_rpow_of_exponent_le n1
    (by norm_num [EulerCutoff.tau,EulerCutoff.delta,SmoothPrefixTransfer.sigma,SmoothPrefixTransfer.eta])
  have err : powerError n≤J*tauBound n := (SmoothFromStrip.primeError np).trans
    (mul_le_mul_of_nonneg_left tex jz)
  constructor
  · have mainStrip := PrincipalStrip.weak DiscStripSource.scaleNonneg
      (ArithmeticStripSource.principalStrip rh) 0 np
    have vmain : PrimeLogTransform.main 0 n=(n:ℂ) := by
      simp [PrimeLogTransform.main,PrimeLogTransform.phase,PrimeLogTransform.slope,wave]
    simp only [vmain,neg_zero] at mainStrip
    have ord' : ‖partialSum (mangoldt 0) n-(n:ℂ)‖≤
        K*((n+1:ℕ):ℝ)^(MangoldtStrip.left+2*MangoldtStrip.d)+3 := by
      convert mainStrip using 1
      dsimp only [K,E,k]
      ring
    have ord'' := ord'.trans (add_le_add_left (mul_le_mul_of_nonneg_left (scalar n np) kz) 3)
    have powers := (PrimePowerRemoval.error 0 np).trans err
    have raw := norm_add_le (partialSum (ordinary 0) n-partialSum (mangoldt 0) n)
        (partialSum (mangoldt 0) n-(n:ℂ))
    rw [sub_add_sub_cancel,norm_sub_rev (partialSum (ordinary 0) n) (partialSum (mangoldt 0) n)] at raw
    have re := Complex.abs_re_le_norm (partialSum (ordinary 0) n-(n:ℂ))
    rw [Complex.sub_re,Complex.natCast_re,ordinaryZero] at re
    have top : (2*K+J+3)*tauBound n≤D*tauBound n := mul_le_mul_of_nonneg_right
      (by linarith only [cap,az]) tz
    nlinarith only [re,raw,powers,ord'',tb1,top]
  · intro m mp ψ non prim
    let S := EulerCutoff.size m 0
    have S1 : 1≤S := MangoldtStrip.sizeOne mp _
    have sz : 0≤S := zero_le_one.trans S1
    have r := (removePowers ψ 0 np).trans
      (add_le_add (coefficient_complete grh mp np ψ non prim) err)
    rw [←atZero]
    have r' := (Complex.abs_re_le_norm (primePrefix ψ 0 n)).trans r
    have j := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right jz S1) tz
    have top : (A+J)*S*tauBound n≤D*S*tauBound n := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [cap,kz]) sz) tz
    change _≤D*S*tauBound n
    change _≤A*S*tauBound n+J*tauBound n at r'
    linarith only [r',j,top,show (A+J)*S*tauBound n=A*S*tauBound n+J*S*tauBound n by ring]

end NativePrimeNumericalSums
