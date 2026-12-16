module

public import PrivateSplitSupply
public import SmoothFromStrip
public import TiltedLimits

@[expose] public section

/-! Astra 6.2. An explicit flexible-conductor character prime prefix at
the small logarithmic scale used by the deterministic Euler--Jacobi test. -/
noncomputable section
namespace NativePrimeCharacterBound

open Finset Real Filter CharacterPhases PrivateSplitSupply ImprimitiveEuler DirichletCharacter
open PrimePowerRemoval EulerPrimeShells RoundedPrimePhases
open scoped BigOperators Classical Topology

set_option maxHeartbeats 1200000

def tauBound (n : ℕ) : ℝ := (n:ℝ)^(3/5:ℝ)

theorem interference {m x : ℕ} (mp : 0<m) (χ : Character m) (non : χ≠1)
    (onec : ∀ p∈allPrimes x, ¬p∣m → χ p=1) :
    (logMass (allPrimes x))-2*Real.log m ≤
      ∑p∈allPrimes x,(χ.primitiveCharacter p).re * Real.log p := by
  let ψ := χ.primitiveCharacter
  have eq := (primitiveLift χ mp non).2.2.2.2
  have each (p : ℕ) (hp:p∈allPrimes x) :
      (1-(if p∣m then 2 else 0:ℝ))*Real.log p ≤ (ψ p).re*Real.log p := by
    apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg _)
    by_cases dvd : p∣m
    · simp only [dvd,if_true]
      have re := Complex.abs_re_le_norm (ψ p)
      have nz := (re.trans (ψ.norm_le_one _))
      linarith only [(abs_le.mp nz).1]
    · have pu := (ZMod.isUnit_iff_coprime p m).mpr
          (((mem_filter.mp hp).2.coprime_iff_not_dvd).mpr dvd)
      have pair := changeLevel_eq_cast_of_dvd ψ (conductor_dvd_level χ) pu.unit
      rw [pu.unit_spec,ZMod.cast_natCast (conductor_dvd_level χ),←eq] at pair
      have val : ψ p = 1 := pair.symm.trans (onec p hp dvd)
      simp [dvd,val]
  have sm := sum_le_sum (s:=allPrimes x) each
  have rewrite :
      (∑ p∈allPrimes x, (1-(if p∣m then 2 else 0:ℝ))*Real.log p) =
        logMass (allPrimes x)-2*logMass ((allPrimes x).filter (·∣m)) := by
    simp only [logMass,sub_mul,one_mul,sum_sub_distrib,mul_sum,sum_filter]
    congr 1
    apply sum_congr rfl
    intro p _
    by_cases dv : p∣m <;> simp [dv]
  rw [rewrite] at sm
  have r := ramified mp (allPrimes x) (fun p hp => (mem_filter.mp hp).2)
  exact (by linarith only [r] : logMass (allPrimes x)-2 * Real.log m ≤
    logMass (allPrimes x)-2*logMass ((allPrimes x).filter (·∣m))).trans sm

theorem primeSums (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∃ C : ℝ,0≤C ∧ ∀ x : ℕ,2≤x →
      |logMass (allPrimes x)-(x:ℝ)| ≤ C*tauBound x ∧
      ∀ m,0<m → ∀ ψ : Character m,ψ≠1 → DirichletCharacter.IsPrimitive ψ →
        |∑ p∈allPrimes x,(ψ p).re * Real.log p| ≤ C*EulerCutoff.size m 0*tauBound x := by
  let K := ((4*(8:ℝ)^(2*MangoldtStrip.d))*(2/MangoldtStrip.d))*
    (DiscStripSource.scale*(MangoldtStrip.growthConst*EulerCutoff.size 1 0))
  have kz : 0≤K := by
    dsimp only [K]
    have := MangoldtStrip.dpos
    have := DiscStripSource.scaleNonneg
    have := MangoldtStrip.growthPos
    have := MangoldtStrip.sizeOne Nat.zero_lt_one (0:ℝ)
    positivity
  have src : MangoldtStrip.Source DiscStripSource.scale := by
    apply DiscStripSource.characters
    intro m mp χ non prim
    exact ⟨_,ArithmeticStripSource.characters grh mp χ non prim,
      fun z zr => CharacterAbel.logAtRight mp χ (by rw [zr];norm_num)⟩
  obtain ⟨A,az,twist⟩ := MangoldtStrip.weak DiscStripSource.scaleNonneg src
  let J := 1/(SmoothFromMangoldt.theta^2*Real.log 2)
  have jz : 0≤J := by dsimp only [J];positivity
  refine ⟨2*K+J+3+A, by positivity,?_⟩
  intro n n₂
  have np : 0<n := by omega
  have n1 : (1:ℝ)≤n := by exact_mod_cast np
  have npos : 0<(n:ℝ) := Nat.cast_pos.mpr np
  have tz : 0≤tauBound n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have tb1 : 1≤tauBound n := Real.one_le_rpow n1 (by norm_num)
  have tex : (n:ℝ)^EulerCutoff.tau≤tauBound n := Real.rpow_le_rpow_of_exponent_le n1
    (by norm_num [EulerCutoff.tau,EulerCutoff.delta,SmoothPrefixTransfer.sigma,SmoothPrefixTransfer.eta])
  have err : powerError n≤J*tauBound n := (SmoothFromStrip.primeError np).trans
    (mul_le_mul_of_nonneg_left tex jz)
  constructor
  · have next : (1:ℝ)≤((n+1:ℕ):ℝ) := by exact_mod_cast (show 1≤n+1 by omega)
    have exp1 : ((n+1:ℕ):ℝ)^(MangoldtStrip.left+2*MangoldtStrip.d)≤
        ((n+1:ℕ):ℝ)^(3/5:ℝ) := Real.rpow_le_rpow_of_exponent_le next
      (by norm_num [MangoldtStrip.left,MangoldtStrip.d,SmoothPrefixTransfer.eta])
    have two : ((n+1:ℕ):ℝ)^(3/5:ℝ)≤2*tauBound n := by
      have castBound : ((n+1:ℕ):ℝ)≤2*(n:ℝ) := by push_cast;linarith only [n1]
      apply (Real.rpow_le_rpow (Nat.cast_nonneg _) castBound (by norm_num : 0≤(3/5:ℝ))).trans
      rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) npos.le]
      apply mul_le_mul_of_nonneg_right _ tz
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by norm_num : (3/5:ℝ)≤1)
    have a := PrincipalStrip.weak DiscStripSource.scaleNonneg (ArithmeticStripSource.principalStrip rh) 0 np
    have vmain : PrimeLogTransform.main 0 n=(n:ℂ) := by
      simp [PrimeLogTransform.main,PrimeLogTransform.phase,PrimeLogTransform.slope,wave]
    simp only [vmain,neg_zero] at a
    change ‖partialSum (mangoldt 0) n-(n:ℂ)‖≤K*((n+1:ℕ):ℝ)^(MangoldtStrip.left+2*MangoldtStrip.d)+3 at a
    have a' := a.trans (add_le_add_left (mul_le_mul_of_nonneg_left (exp1.trans two) kz) 3)
    have powers := (PrimePowerRemoval.error 0 np).trans err
    have raw := norm_add_le (partialSum (ordinary 0) n-partialSum (mangoldt 0) n)
      (partialSum (mangoldt 0) n-(n:ℂ))
    rw [sub_add_sub_cancel,norm_sub_rev (partialSum (ordinary 0) n) (partialSum (mangoldt 0) n)] at raw
    have re := Complex.abs_re_le_norm (partialSum (ordinary 0) n-(n:ℂ))
    rw [Complex.sub_re,Complex.natCast_re,ordinaryZero] at re
    nlinarith only [re,raw,powers,a',tb1,mul_nonneg az tz]
  · intro m mp ψ non prim
    let S := EulerCutoff.size m 0
    have S1 : 1≤S := MangoldtStrip.sizeOne mp _
    have sz : 0≤S := zero_le_one.trans S1
    have r := (removePowers ψ 0 np).trans (add_le_add (twist m mp ψ non prim _ _ n₂) err)
    rw [←atZero]
    have r' := (Complex.abs_re_le_norm (primePrefix ψ 0 n)).trans r
    have t := mul_le_mul_of_nonneg_left tex (mul_nonneg az sz)
    have j := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right jz S1) tz
    have nz := mul_nonneg (show 0≤2*K+3 by positivity) (mul_nonneg sz tz)
    change _≤(2*K+J+3+A)*S*tauBound n
    change _≤A*S*(n:ℝ)^EulerCutoff.tau+J*tauBound n at r'
    calc
      _ ≤ A*S*tauBound n+(J*S)*tauBound n := by linarith only [r',t,j]
      _ ≤ _ := by nlinarith only [nz]

end NativePrimeCharacterBound
