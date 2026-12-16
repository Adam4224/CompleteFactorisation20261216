-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0315
public import Mathlib
public import DZ436.P0228
public import DZ436.P0270
public import DZ436.P0287
public import DZ436.P0302
public import DZ436.P0318
public import DZ436.P0327
public import DZ436.P0292
public import DZ436.P0247
public import DZ436.P0254
public import DZ436.P0317
public import DZ436.P0268
public import DZ436.P0316
public import DZ436.P0279

@[expose] public section

-- Begin source: DedekindZetaZeroFree.CharacterSums.Gauss.TameIntertwiningResidueCharacters
section






noncomputable section
namespace DedekindZetaZeroFree.KPLocalTameIntertwiningBlock
open scoped NumberField Classical
open NumberField IsDedekindDomain ValuativeRel
open KPLocalExceptionalConstruction KPTameJacquetTestDuality KPLocalPrincipalSeries
open KPTameTransposeLiteralCoefficients

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))

theorem actual_conductor_one_residue
    [Fintype (Residue F q)]
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (ψ : Multiplicative (LocalField F q) →* ℂˣ) (hψ : Continuous ψ)
    (hconductor : HasConductorIntegers F q ψ) :
    ∃! ψbar : AddChar (Residue F q) ℂ,
      HasConductorOneResidue F q π ψ ψbar := by
  obtain ⟨p, hp, he⟩ := KPTameTransposeLiteral.uniformizer_integer_irreducible F q π hπ
  let Ψ : AddChar (LocalField F q) ℂ :=
    { toFun := fun x => (ψ (Multiplicative.ofAdd x) : ℂ)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := by intro x y; exact congrArg Units.val (ψ.map_mul _ _) }
  have hΨ : Continuous Ψ := Units.continuous_val.comp hψ
  have hO : ∀ u : 𝒪[LocalField F q], Ψ (u : LocalField F q) = 1 := by
    intro u
    have h := (hconductor 1).mpr (by simp)
    simpa [Ψ] using congrArg Units.val (h u)
  have hexact : ∃ u : 𝒪[LocalField F q], Ψ ((u : LocalField F q) / (p : LocalField F q)) ≠ 1 := by
    have hnot : (π : LocalField F q)⁻¹ ∉ (valuation (LocalField F q)).integer := by
      intro H
      change valuation (LocalField F q) ((π : LocalField F q)⁻¹) ≤ 1 at H
      have hh := (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt
        (LocalField F q)).toOrderIso.monotone H
      change IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
        (valuation (LocalField F q) ((π : LocalField F q)⁻¹)) ≤
        IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q) 1 at hh
      rw [map_inv₀, map_inv₀, hπ, map_one, ← WithZero.exp_neg, ← WithZero.exp_zero,
        WithZero.exp_le_exp] at hh
      omega
    have hn := (hconductor (π : LocalField F q)⁻¹).not.mpr hnot
    push Not at hn
    obtain ⟨u, hu⟩ := hn
    refine ⟨u, ?_⟩
    intro H
    apply hu
    apply Units.ext
    simpa [Ψ, he, div_eq_mul_inv] using H
  obtain ⟨ψbar, hbar, huniq⟩ := KPTameGauss.exists_residue_addChar p hp Ψ hΨ hO hexact
  refine ⟨ψbar, ?_, ?_⟩
  · exact ⟨hbar.1, fun u => by simpa [Ψ, he] using hbar.2 u⟩
  · intro ψbar' hbar'
    apply huniq ψbar'
    exact ⟨hbar'.1, fun u => by simpa [Ψ, he] using hbar'.2 u⟩

theorem actual_pi_first_residue
    (htame : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (π : (LocalField F q)ˣ) :
    ∃! κ : MulChar (Residue F q) ℂ, HasPiFirstOrientation F ζ hζ q π κ := by
  let r := Units.map (IsLocalRing.residue (KPTameCompact.O F q)).toMonoidHom
  have hr : Function.Surjective r :=
    IsLocalRing.surjective_units_map_of_local_ringHom _ IsLocalRing.residue_surjective inferInstance
  let c : (KPTameCompact.O F q)ˣ → ℂˣ := fun u =>
    ordinaryIota F ζ hζ (KPHilbert.B3 F ζ hζ (Sum.inr q) π (KPTameCompact.unitInclusion F q u))
  have hfiber : ∀ u v, r u = r v → c u = c v := by
    intro u v huv
    apply congrArg (ordinaryIota F ζ hζ)
    apply KPTameCompact.B3_congruent_right F q ζ hζ htame π u v
    exact congrArg Units.val huv
  let s : (Residue F q)ˣ → (KPTameCompact.O F q)ˣ := fun x => (hr x).choose
  have hs : ∀ x, r (s x) = x := fun x => (hr x).choose_spec
  have hc : ∀ u v, c (u * v) = c u * c v := by
    intro u v
    simp only [c, map_mul]
    rw [(KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.1, map_mul]
  have hc1 : c 1 = 1 := by
    simp only [c, map_one]
    have H := (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.1 π 1 1
    simp only [one_mul] at H
    have H1 : KPHilbert.B3 F ζ hζ (Sum.inr q) π 1 = 1 := by
      exact (mul_left_cancel (H.symm.trans (mul_one _).symm))
    rw [H1, map_one]
  let d : (Residue F q)ˣ →* ℂˣ :=
    { toFun := fun x => c (s x)
      map_one' := by rw [hfiber (s 1) 1 (by simpa using hs 1), hc1]
      map_mul' := by
        intro x y
        rw [hfiber (s (x * y)) (s x * s y) (by simp [hs]), hc] }
  have hd : ∀ u, d (r u) = c u := fun u => hfiber _ _ (hs _)
  refine ⟨MulChar.ofUnitHom d, ?_, ?_⟩
  · intro u
    change MulChar.ofUnitHom d ((r u : (Residue F q)ˣ) : Residue F q) = _
    rw [MulChar.ofUnitHom_coe, hd]
  · intro κ hκ
    apply MulChar.ext
    intro x
    obtain ⟨u, rfl⟩ := hr x
    rw [MulChar.ofUnitHom_coe, hd]
    exact hκ u

end DedekindZetaZeroFree.KPLocalTameIntertwiningBlock

end

end

-- Begin source: DedekindZetaZeroFree.CharacterSums.Gauss.SexticFourierMasks
section






namespace DedekindZetaZeroFree

noncomputable section
open scoped BigOperators
open Classical

def sexticMaskGaussSum {k : Type*} [Field k] [Fintype k]
    (χ : MulChar k ℂ) (ψ : AddChar k ℂ) (j : Fin 6) : ℂ :=
  gaussSum (χ⁻¹ ^ j.val) ψ

def sexticFourierMask {k : Type*} [Field k] [Fintype k]
    (χ : MulChar k ℂ) (ψ : AddChar k ℂ) (j : Fin 6) (v : k) : ℂ :=
  if j.val = 0 then
    if v = 0 then 1 - (Fintype.card k : ℂ)⁻¹ else -(Fintype.card k : ℂ)⁻¹
  else if v = 0 then 0
  else (χ⁻¹ ^ j.val) v / sexticMaskGaussSum χ ψ j

def sexticUnitPower {k : Type*} [Field k] (χ : MulChar k ℂ)
    (j : Fin 6) (t : k) : ℂ :=
  if IsUnit t then χ t ^ j.val else 0

private theorem mask_power_ne_one {k : Type*} [Field k] [Fintype k]
    (χ : MulChar k ℂ) (hχ : orderOf χ = 6) (j : Fin 6) (hj : j.val ≠ 0) :
    χ⁻¹ ^ j.val ≠ 1 := by
  apply pow_ne_one_of_lt_orderOf hj
  simpa [orderOf_inv, hχ] using j.isLt

theorem sexticMaskGaussSum_norm {k : Type*} [Field k] [Fintype k]
    (χ : MulChar k ℂ) (ψ : AddChar k ℂ)
    (hχ : orderOf χ = 6) (hψ : ψ.IsPrimitive)
    (hQ : Nat.Coprime (Fintype.card k) 6)
    (j : Fin 6) (hj : j.val ≠ 0) :
    ‖sexticMaskGaussSum χ ψ j‖ = Real.sqrt (Fintype.card k : ℝ) := by
  have h := gaussSum_mul_gaussSum_eq_card (mask_power_ne_one χ hχ j hj) hψ
  rw [← star_gaussSum_eq, Complex.star_def, Complex.mul_conj'] at h
  have hs : ‖sexticMaskGaussSum χ ψ j‖ ^ 2 = (Fintype.card k : ℝ) := by
    exact_mod_cast h
  exact ((Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _)).mpr hs.symm).symm

theorem sexticMaskGaussSum_ne_zero {k : Type*} [Field k] [Fintype k]
    (χ : MulChar k ℂ) (ψ : AddChar k ℂ)
    (hχ : orderOf χ = 6) (hψ : ψ.IsPrimitive)
    (hQ : Nat.Coprime (Fintype.card k) 6)
    (j : Fin 6) (hj : j.val ≠ 0) :
    sexticMaskGaussSum χ ψ j ≠ 0 := by
  exact gaussSum_ne_zero_of_nontrivial (by exact_mod_cast Fintype.card_ne_zero)
    (mask_power_ne_one χ hχ j hj) hψ

theorem sexticFourierMask_sum {k : Type*} [Field k] [Fintype k]
    (χ : MulChar k ℂ) (ψ : AddChar k ℂ)
    (hχ : orderOf χ = 6) (hψ : ψ.IsPrimitive)
    (hQ : Nat.Coprime (Fintype.card k) 6)
    (j : Fin 6) (t : k) :
    (∑ v : k, sexticFourierMask χ ψ j v * ψ (t * v)) =
      sexticUnitPower χ j t := by
  by_cases hj : j.val = 0
  · have hm (v : k) : sexticFourierMask χ ψ j v =
        (if v = 0 then 1 else 0) - (Fintype.card k : ℂ)⁻¹ := by
      by_cases hv : v = 0 <;> simp [sexticFourierMask, hj, hv]
    simp_rw [hm, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hs : (∑ v : k, ψ (t * v)) =
        if t = 0 then (Fintype.card k : ℂ) else 0 := by
      simpa [mul_comm] using AddChar.sum_mulShift t hψ
    rw [hs]
    by_cases ht : t = 0
    · simp [ht, sexticUnitPower, hj, Fintype.card_ne_zero]
    · simp [ht, sexticUnitPower, hj, isUnit_iff_ne_zero]
  · have hm (v : k) : sexticFourierMask χ ψ j v =
        (χ⁻¹ ^ j.val) v / sexticMaskGaussSum χ ψ j := by
      by_cases hv : v = 0
      · subst v
        simp only [sexticFourierMask, if_neg hj, if_pos rfl, MulChar.map_zero, zero_div, ite_true]
      · simp only [sexticFourierMask, if_neg hj, if_neg hv]
    simp_rw [hm, div_mul_eq_mul_div, ← Finset.sum_div]
    by_cases ht : t = 0
    · subst t
      simp only [zero_mul, AddChar.map_zero_eq_one, mul_one]
      rw [MulChar.sum_eq_zero_of_ne_one (mask_power_ne_one χ hχ j hj)]
      simp [sexticUnitPower]
    · let u := (isUnit_iff_ne_zero.mpr ht).unit
      have hs : (∑ v : k, (χ⁻¹ ^ j.val) v * ψ (t * v)) =
          (χ ^ j.val) t * sexticMaskGaussSum χ ψ j := by
        have h := gaussSum_mulShift_eq (χ⁻¹ ^ j.val) ψ u
        simpa [gaussSum, AddChar.mulShift_apply, u, inv_pow, sexticMaskGaussSum] using h
      rw [hs, mul_div_cancel_right₀ _ (sexticMaskGaussSum_ne_zero χ ψ hχ hψ hQ j hj)]
      simp [sexticUnitPower, isUnit_iff_ne_zero, ht, MulChar.pow_apply' χ hj]

end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Theta.Digits.SexticReflectedLocalModel
section






namespace DedekindZetaZeroFree
noncomputable section
open scoped BigOperators
open Classical

def sexticSphericalCoefficient {k : Type*} [Field k] [Fintype k]
    (χ : MulChar k ℂ) (ψ : AddChar k ℂ) (e : ℤ) : ℂ :=
  if e < 0 then 0 else
    if e % 3 = 0 then (Fintype.card k : ℂ) ^ (-(e / 3))
    else if e % 3 = 1 then
      (Fintype.card k : ℂ) ^ (-(e / 3)) *
        (Real.sqrt (Fintype.card k : ℝ) : ℂ)⁻¹ *
        ((Real.sqrt (Fintype.card k : ℝ) : ℂ)⁻¹ * gaussSum (χ ^ 2) ψ)
    else 0

def sexticReflectedNonzeroDigits {k : Type*} [Field k] [Fintype k]
    (χ : MulChar k ℂ) (ψ : AddChar k ℂ) (j : Fin 6) (e : ℤ) (t : k) : ℂ :=
  sexticSphericalCoefficient χ ψ e * (χ t) ^ (4 + 2 * e) *
    ∑ v ∈ (Finset.univ.erase (0 : k)),
      sexticFourierMask χ ψ j v * χ v ^ 4 *
        (if e = 0 then ψ (t / v) else 1)

def sexticReflectedDepthZeroScalar {k : Type*} [Field k] [Fintype k]
    (χ : MulChar k ℂ) (ψ : AddChar k ℂ) (j : Fin 6) : ℂ :=
  if j.val = 0 then
    -(Fintype.card k : ℂ)⁻¹ * gaussSum (χ ^ 2) ψ
  else gaussSum (χ ^ ((j.val + 2) % 6)) ψ / sexticMaskGaussSum χ ψ j

def sexticReflectedDigitModel {k : Type*} [Field k] [Fintype k]
    (χ : MulChar k ℂ) (ψ : AddChar k ℂ) (j : Fin 6) (e : ℤ) (t : k) : ℂ :=
  sexticReflectedNonzeroDigits χ ψ j e t +
    sexticFourierMask χ ψ j 0 *
      (sexticSphericalCoefficient χ ψ (e - 2) * (χ t) ^ (2 * (e - 2)))

private lemma reflected_pow_six {k : Type*} [Field k] (χ : MulChar k ℂ)
    (hχ : orderOf χ = 6) (v : k) (hv : v ≠ 0) : χ v ^ 6 = 1 := by
  have h := congrArg (fun c : MulChar k ℂ => c v) (pow_orderOf_eq_one χ)
  simpa [hχ, MulChar.pow_apply' χ (by norm_num : (6 : ℕ) ≠ 0),
    MulChar.one_apply (isUnit_iff_ne_zero.mpr hv)] using h

private lemma reflected_pow_ne_one {k : Type*} [Field k] (χ : MulChar k ℂ)
    (hχ : orderOf χ = 6) (n : ℕ) (hn : ¬6 ∣ n) : χ ^ n ≠ 1 := by
  intro hp
  have hd := orderOf_dvd_iff_pow_eq_one.mpr hp
  exact hn (by simpa [hχ] using hd)

private lemma reflected_twist {k : Type*} [Field k] (χ : MulChar k ℂ)
    (hχ : orderOf χ = 6) (j : Fin 6) (v : k) (hv : v ≠ 0) :
    (χ⁻¹ ^ j.val) v * χ v ^ 4 = (χ ^ (10 - j.val)) v := by
  have h6 := reflected_pow_six χ hχ v hv
  have hc : χ v ≠ 0 := MulChar.apply_ne_zero_iff.mpr (isUnit_iff_ne_zero.mpr hv)
  have hp (n : ℕ) : (χ ^ n) v = χ v ^ n :=
    χ.pow_apply_coe n (Units.mk0 v hv)
  have hi (n : ℕ) : (χ⁻¹ ^ n) v = (χ v)⁻¹ ^ n := by
    simpa [MulChar.inv_apply_eq_inv'] using
      (χ⁻¹).pow_apply_coe n (Units.mk0 v hv)
  rw [hi, hp]
  fin_cases j <;> norm_num <;> field_simp <;>
    linear_combination -h6

private lemma reflected_positive_sum {k : Type*} [Field k] [Fintype k]
    (χ : MulChar k ℂ) (ψ : AddChar k ℂ) (hχ : orderOf χ = 6)
    (j : Fin 6) :
    (∑ v ∈ Finset.univ.erase (0 : k),
      sexticFourierMask χ ψ j v * χ v ^ 4) =
      if j.val = 4 then ((Fintype.card k : ℂ) - 1) / sexticMaskGaussSum χ ψ j
      else 0 := by
  classical
  by_cases hj0 : j.val = 0
  · have hj4 : j.val ≠ 4 := by omega
    simp only [if_neg hj4]
    have hsum : (∑ v ∈ Finset.univ.erase (0 : k), χ v ^ 4) = 0 := by
      have hzero : (χ ^ 4) (0 : k) = 0 := MulChar.map_zero _
      have h := MulChar.sum_eq_zero_of_ne_one (reflected_pow_ne_one χ hχ 4 (by norm_num))
      rw [← Finset.sum_erase Finset.univ hzero] at h
      simpa [MulChar.pow_apply' χ (by norm_num : (4 : ℕ) ≠ 0)] using h
    have hm (v : k) (hv : v ∈ Finset.univ.erase (0 : k)) :
        sexticFourierMask χ ψ j v * χ v ^ 4 =
          -(Fintype.card k : ℂ)⁻¹ * χ v ^ 4 := by
      simp [sexticFourierMask, hj0, Finset.ne_of_mem_erase hv]
    rw [Finset.sum_congr rfl hm]
    rw [← Finset.mul_sum, hsum, mul_zero]
  · have hrewrite (v : k) (hv : v ≠ 0) :
        sexticFourierMask χ ψ j v * χ v ^ 4 =
          (χ ^ (10 - j.val)) v / sexticMaskGaussSum χ ψ j := by
      simp only [sexticFourierMask, if_neg hj0, if_neg hv]
      rw [div_mul_eq_mul_div, reflected_twist χ hχ j v hv]
    rw [Finset.sum_congr rfl (fun v hv => hrewrite v (Finset.ne_of_mem_erase hv)),
      ← Finset.sum_div]
    by_cases hj4 : j.val = 4
    · simp only [if_pos hj4]
      have hn : 10 - j.val = 6 := by omega
      simp only [hn]
      have hchi6 : χ ^ 6 = 1 := by simpa [hχ] using pow_orderOf_eq_one χ
      simp only [hchi6]
      have hunit (v : k) (hv : v ≠ 0) : (1 : MulChar k ℂ) v = 1 :=
        MulChar.one_apply (isUnit_iff_ne_zero.mpr hv)
      simp_rw [Finset.sum_congr rfl (fun v hv => hunit v (Finset.ne_of_mem_erase hv))]
      simp [Nat.cast_sub (show 1 ≤ Fintype.card k by
        exact Fintype.card_pos), Finset.card_erase_of_mem]
    · simp only [if_neg hj4]
      have hn : ¬6 ∣ (10 - j.val) := by
        have hbound := j.isLt
        interval_cases j.val <;> norm_num at *
      have hzero : (χ ^ (10 - j.val)) (0 : k) = 0 := MulChar.map_zero _
      rw [Finset.sum_erase Finset.univ hzero,
        MulChar.sum_eq_zero_of_ne_one (reflected_pow_ne_one χ hχ _ hn)]
      simp

private lemma reflected_gauss_norm {k : Type*} [Field k] [Fintype k]
    (φ : MulChar k ℂ) (ψ : AddChar k ℂ) (hφ : φ ≠ 1)
    (hψ : ψ.IsPrimitive) :
    ‖gaussSum φ ψ‖ = Real.sqrt (Fintype.card k : ℝ) := by
  have h := gaussSum_mul_gaussSum_eq_card hφ hψ
  rw [← star_gaussSum_eq] at h
  have hnorm := congrArg norm h
  rw [norm_mul, norm_star, Complex.norm_natCast] at hnorm
  have hsqrt := Real.sq_sqrt (show 0 ≤ (Fintype.card k : ℝ) by positivity)
  nlinarith [norm_nonneg (gaussSum φ ψ), Real.sqrt_nonneg (Fintype.card k : ℝ)]

private lemma reflected_inverse_gauss {k : Type*} [Field k] [Fintype k]
    (φ : MulChar k ℂ) (ψ : AddChar k ℂ) (t : k) (ht : t ≠ 0) :
    (∑ v ∈ Finset.univ.erase (0 : k), φ v * ψ (t / v)) =
      φ t * gaussSum φ⁻¹ ψ := by
  classical
  have hz : (fun v : k => φ v * ψ (t / v)) 0 = 0 := by simp [MulChar.map_zero]
  rw [Finset.sum_erase (ι := k) (f := fun v : k => φ v * ψ (t / v)) Finset.univ hz]
  calc
    _ = ∑ v : k, φ⁻¹ v * ψ (t * v) := by
      refine Fintype.sum_bijective Inv.inv inv_involutive.bijective _ _ (fun v => ?_)
      simp [div_eq_mul_inv, MulChar.inv_apply']
    _ = gaussSum φ⁻¹ (ψ.mulShift t) := by simp [gaussSum, AddChar.mulShift_apply, mul_comm]
    _ = φ t * gaussSum φ⁻¹ ψ := by
      simpa using gaussSum_mulShift_eq φ⁻¹ ψ (Units.mk0 t ht)

private lemma reflected_inv_pow {k : Type*} [Field k] (χ : MulChar k ℂ)
    (hχ : orderOf χ = 6) (j : Fin 6) :
    (χ ^ (10 - j.val))⁻¹ = χ ^ ((j.val + 2) % 6) := by
  have h6 : χ ^ 6 = 1 := by simpa [hχ] using pow_orderOf_eq_one χ
  apply inv_eq_of_mul_eq_one_left
  rw [← pow_add]
  have hn : (j.val + 2) % 6 + (10 - j.val) = 6 ∨
      (j.val + 2) % 6 + (10 - j.val) = 12 := by
    have := j.isLt
    interval_cases j.val <;> norm_num
  rcases hn with hn | hn
  · rw [hn, h6]
  · rw [hn, show 12 = 6 * 2 by omega, pow_mul, h6, one_pow]

private lemma reflected_phase {k : Type*} [Field k] (χ : MulChar k ℂ)
    (hχ : orderOf χ = 6) (j : Fin 6) (t : k) (ht : t ≠ 0) :
    χ t ^ 4 * (χ ^ (10 - j.val)) t = χ t ^ (8 - j.val) := by
  have hp : (χ ^ (10 - j.val)) t = χ t ^ (10 - j.val) :=
    χ.pow_apply_coe _ (Units.mk0 t ht)
  rw [hp, ← pow_add]
  have he : 4 + (10 - j.val) = (8 - j.val) + 6 := by have := j.isLt; omega
  rw [he, pow_add, reflected_pow_six χ hχ t ht, mul_one]

theorem sexticReflectedNonzeroDigits_depth_zero {k : Type*} [Field k] [Fintype k]
    (χ : MulChar k ℂ) (ψ : AddChar k ℂ)
    (hχ : orderOf χ = 6) (hψ : ψ.IsPrimitive)
    (hQ : Nat.Coprime (Fintype.card k) 6)
    (j : Fin 6) (t : k) (ht : t ≠ 0) :
    sexticReflectedNonzeroDigits χ ψ j 0 t =
      sexticReflectedDepthZeroScalar χ ψ j * (χ t) ^ (8 - j.val) := by
  have hs : sexticSphericalCoefficient χ ψ 0 = 1 := by
    norm_num [sexticSphericalCoefficient]
  simp only [sexticReflectedNonzeroDigits, hs, one_mul, mul_zero, add_zero,
    zpow_ofNat, if_pos rfl, ite_true]
  by_cases hj0 : j.val = 0
  · have hm (v : k) (hv : v ∈ Finset.univ.erase (0 : k)) :
        sexticFourierMask χ ψ j v * χ v ^ 4 * ψ (t / v) =
          -(Fintype.card k : ℂ)⁻¹ * ((χ ^ 4) v * ψ (t / v)) := by
      simp [sexticFourierMask, hj0, Finset.ne_of_mem_erase hv,
        MulChar.pow_apply' χ (by norm_num : (4 : ℕ) ≠ 0), mul_assoc]
    rw [Finset.sum_congr rfl hm, ← Finset.mul_sum, reflected_inverse_gauss _ ψ t ht]
    have h4inv : (χ ^ 4)⁻¹ = χ ^ 2 := by
      have h6 : χ ^ 6 = 1 := by simpa [hχ] using pow_orderOf_eq_one χ
      apply inv_eq_of_mul_eq_one_left
      rw [← pow_add]
      exact h6
    simp only [sexticReflectedDepthZeroScalar, if_pos hj0, h4inv, hj0, ite_true]
    rw [MulChar.pow_apply' χ (by norm_num : (4 : ℕ) ≠ 0)]
    ring
  · have hm (v : k) (hv : v ∈ Finset.univ.erase (0 : k)) :
        sexticFourierMask χ ψ j v * χ v ^ 4 * ψ (t / v) =
          ((χ ^ (10 - j.val)) v * ψ (t / v)) / sexticMaskGaussSum χ ψ j := by
      simp only [sexticFourierMask, if_neg hj0, if_neg (Finset.ne_of_mem_erase hv)]
      rw [div_mul_eq_mul_div, reflected_twist χ hχ j v (Finset.ne_of_mem_erase hv),
        div_mul_eq_mul_div]
    rw [Finset.sum_congr rfl hm, ← Finset.sum_div,
      reflected_inverse_gauss _ ψ t ht, reflected_inv_pow χ hχ j]
    simp only [sexticReflectedDepthZeroScalar, if_neg hj0]
    have hp := reflected_phase χ hχ j t ht
    calc
      _ = (χ t ^ 4 * (χ ^ (10 - j.val)) t) *
          (gaussSum (χ ^ ((j.val + 2) % 6)) ψ / sexticMaskGaussSum χ ψ j) := by ring
      _ = _ := by rw [hp]; ring

theorem sexticReflectedNonzeroDigits_eq_zero {k : Type*} [Field k] [Fintype k]
    (χ : MulChar k ℂ) (ψ : AddChar k ℂ)
    (hχ : orderOf χ = 6) (hψ : ψ.IsPrimitive)
    (hQ : Nat.Coprime (Fintype.card k) 6)
    (j : Fin 6) (e : ℤ) (t : k) (ht : t ≠ 0)
    (he : e < 0 ∨ e % 3 = 2 ∨ (0 < e ∧ j.val ≠ 4)) :
    sexticReflectedNonzeroDigits χ ψ j e t = 0 := by
  rcases he with he | he | ⟨he, hj⟩
  · simp [sexticReflectedNonzeroDigits, sexticSphericalCoefficient, he]
  · simp [sexticReflectedNonzeroDigits, sexticSphericalCoefficient,
      he, show ¬e % 3 = 0 by omega, show ¬e % 3 = 1 by omega]
  · simp only [sexticReflectedNonzeroDigits, if_neg (show e ≠ 0 by omega), mul_one]
    rw [reflected_positive_sum χ ψ hχ j, if_neg hj, mul_zero]

theorem sexticReflectedNonzeroDigits_positive {k : Type*} [Field k] [Fintype k]
    (χ : MulChar k ℂ) (ψ : AddChar k ℂ)
    (hχ : orderOf χ = 6) (hψ : ψ.IsPrimitive)
    (hQ : Nat.Coprime (Fintype.card k) 6)
    (e : ℤ) (he : 0 < e) (t : k) (ht : t ≠ 0) :
    sexticReflectedNonzeroDigits χ ψ 4 e t =
      sexticSphericalCoefficient χ ψ e * (χ t) ^ (4 + 2 * e) *
        ((Fintype.card k : ℂ) - 1) / sexticMaskGaussSum χ ψ 4 := by
  simp only [sexticReflectedNonzeroDigits, if_neg (show e ≠ 0 by omega), mul_one]
  rw [reflected_positive_sum χ ψ hχ 4]
  norm_num [mul_div_assoc]

theorem sexticReflectedDepthZeroScalar_norm_le {k : Type*} [Field k] [Fintype k]
    (χ : MulChar k ℂ) (ψ : AddChar k ℂ)
    (hχ : orderOf χ = 6) (hψ : ψ.IsPrimitive)
    (hQ : Nat.Coprime (Fintype.card k) 6) (j : Fin 6) :
    ‖sexticReflectedDepthZeroScalar χ ψ j‖ ≤ 1 := by
  have hcard : (1 : ℝ) ≤ Fintype.card k := by exact_mod_cast Fintype.card_pos
  have hpos : 0 < Real.sqrt (Fintype.card k : ℝ) := Real.sqrt_pos.mpr (by positivity)
  by_cases hj : j.val = 0
  · have hn := reflected_gauss_norm (χ ^ 2) ψ
      (reflected_pow_ne_one χ hχ 2 (by norm_num)) hψ
    simp only [sexticReflectedDepthZeroScalar, if_pos hj, norm_mul, norm_neg,
      norm_inv, Complex.norm_natCast, hn]
    rw [← div_eq_inv_mul, div_le_one (by positivity)]
    have hs := Real.sq_sqrt (show 0 ≤ (Fintype.card k : ℝ) by positivity)
    nlinarith [Real.sqrt_nonneg (Fintype.card k : ℝ)]
  · have hd := sexticMaskGaussSum_norm χ ψ hχ hψ hQ j hj
    simp only [sexticReflectedDepthZeroScalar, if_neg hj, norm_div, hd]
    by_cases hj4 : j.val = 4
    · have hψne : ψ ≠ 1 := by simpa using hψ (one_ne_zero : (1 : k) ≠ 0)
      have hn : (j.val + 2) % 6 = 0 := by omega
      rw [hn, pow_zero, gaussSum_one_left hψne]
      simp only [norm_neg, norm_one]
      rw [div_le_one hpos]
      have hs := Real.sq_sqrt (show 0 ≤ (Fintype.card k : ℝ) by positivity)
      nlinarith [Real.sqrt_nonneg (Fintype.card k : ℝ)]
    · have hn : ¬6 ∣ ((j.val + 2) % 6) := by
        have hbound := j.isLt
        interval_cases j.val <;> norm_num at *
      rw [reflected_gauss_norm (χ ^ _) ψ (reflected_pow_ne_one χ hχ _ hn) hψ,
        div_self (ne_of_gt hpos)]

theorem sexticReflectedDigitModel_nonzero_mask {k : Type*} [Field k] [Fintype k]
    (χ : MulChar k ℂ) (ψ : AddChar k ℂ) (j : Fin 6) (hj : j.val ≠ 0)
    (e : ℤ) (t : k) :
    sexticReflectedDigitModel χ ψ j e t =
      sexticReflectedNonzeroDigits χ ψ j e t := by
  simp [sexticReflectedDigitModel, sexticFourierMask, hj]

end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Theta.Digits.ResidueAverages
section








namespace DedekindZetaZeroFree
namespace ThetaDigitAverage

noncomputable section
open NumberField IsDedekindDomain
open scoped NumberField BigOperators Classical

variable {F : Type} [Field F] [NumberField F]

def RowPrimes (A : SArithmeticData F) (m : A.R) : Set (KPFinitePlace F) :=
  {p | p ∉ A.Sf ∧ p.valuation F (m : F) < 1}

theorem rowPrimes_finite (A : SArithmeticData F) (m : A.R) (hm : m ≠ 0) :
    (RowPrimes A m).Finite := by
  have hmF : (m : F) ≠ 0 := by
    intro h
    apply hm
    exact Subtype.ext h

  refine (HeightOneSpectrum.Support.finite (𝓞 F) ((m : F)⁻¹)).subset ?_
  intro p hp
  change 1 < p.valuation F ((m : F)⁻¹)
  rw [map_inv₀]
  exact (one_lt_inv₀ ((p.valuation F).pos_iff.mpr hmF)).2 hp.2

def rowPrimes (A : SArithmeticData F) (m : A.R) (hm : m ≠ 0) :
    Finset (KPFinitePlace F) := (rowPrimes_finite A m hm).toFinset

def rowExponent (A : SArithmeticData F) (m : A.R) (p : KPFinitePlace F) : Fin 6 :=
  ⟨Int.toNat (-WithZero.log (p.valuation F (m : F))) % 6, Nat.mod_lt _ (by decide)⟩

abbrev Residue (p : KPFinitePlace F) := (𝓞 F) ⧸ p.asIdeal

instance residueField (p : KPFinitePlace F) : Field (Residue p) := by
  letI : p.asIdeal.IsMaximal := p.isMaximal
  exact Ideal.Quotient.field p.asIdeal

instance residueFintype (p : KPFinitePlace F) : Fintype (Residue p) := Fintype.ofFinite _

abbrev Dig (P : Finset (KPFinitePlace F)) := (p : P) → Residue p.val

theorem residue_SInteger_comparison (A : SArithmeticData F)
    (p : KPFinitePlace F) (hp : p ∉ A.Sf) :
    ∃ e : Residue p ≃+* (A.R ⧸ Ideal.map (algebraMap (𝓞 F) A.R) p.asIdeal),
      ∀ r : 𝓞 F, e (Ideal.Quotient.mk p.asIdeal r) =
        Ideal.Quotient.mk _ (algebraMap (𝓞 F) A.R r) := by
  letI := SIntegerLocalization.isLocalization_away A.Sf
  let M := Submonoid.powers (SIntegerLocalization.denominator A.Sf)

  have hM : Algebra.algebraMapSubmonoid (Residue p) M ≤
      IsUnit.submonoid (Residue p) := by
    rintro x ⟨r, hr, rfl⟩
    obtain ⟨n, rfl⟩ := hr
    change IsUnit (Ideal.Quotient.mk p.asIdeal
      (SIntegerLocalization.denominator A.Sf ^ n))
    rw [map_pow]
    apply IsUnit.pow
    apply isUnit_iff_ne_zero.mpr
    intro h
    exact hp ((SIntegerLocalization.denominator_mem_iff A.Sf p).mp
      (Ideal.Quotient.eq_zero_iff_mem.mp h))

  let e := (IsLocalization.atUnits (Residue p)
    (Algebra.algebraMapSubmonoid (Residue p) M)
    (S := A.R ⧸ Ideal.map (algebraMap (𝓞 F) A.R) p.asIdeal) hM).toRingEquiv
  exact ⟨e, fun r => rfl⟩

structure ResidueLifts (P : Finset (KPFinitePlace F)) where
  lift : ∀ p : P, Residue p.val → 𝓞 F
  residue_lift : ∀ p v, Ideal.Quotient.mk p.val.asIdeal (lift p v) = v

theorem residueLifts_nonempty (P : Finset (KPFinitePlace F)) :
    Nonempty (ResidueLifts P) := by
  classical
  exact ⟨⟨fun p => Function.surjInv Ideal.Quotient.mk_surjective,
    fun p => Function.surjInv_eq Ideal.Quotient.mk_surjective⟩⟩

def residueLifts (P : Finset (KPFinitePlace F)) : ResidueLifts P :=
  Classical.choice (residueLifts_nonempty P)

end
end ThetaDigitAverage
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Theta.Digits.Exterior.ResiduePhasePowers
section






noncomputable section
namespace DedekindZetaZeroFree.OrbitExpansion.ExteriorDigits
open scoped Classical

theorem digit_powers {k : Type*} [Field k] (χ : MulChar k ℂ)
    (hχ : orderOf χ = 6) (t v : k) (ht : t ≠ 0) (hv : v ≠ 0) (e : ℤ) :
    χ t ^ (4 : ℤ) * χ (-(v⁻¹ ^ 2)) ^ (-2 * (e - 2)) *
      χ (-(t * v⁻¹ ^ 2)) ^ (2 * e) = χ t ^ (4 + 2 * e) * χ v ^ (4 : ℕ) := by
  have hn : χ (-1 : k) ^ (2 : ℤ) = 1 := by
    rw [zpow_ofNat, pow_two, ← map_mul]
    simp
  have hi : χ (v⁻¹) = (χ v)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, inv_mul_cancel₀ hv, MulChar.map_one]
  have ht0 : χ t ≠ 0 := MulChar.apply_ne_zero_iff.mpr (isUnit_iff_ne_zero.mpr ht)
  have hv0 : χ v ≠ 0 := MulChar.apply_ne_zero_iff.mpr (isUnit_iff_ne_zero.mpr hv)
  have h6 : χ v ^ (6 : ℕ) = 1 := by
    have h := congrArg (fun c : MulChar k ℂ => c v) (pow_orderOf_eq_one χ)
    simpa [hχ, MulChar.pow_apply' _ (by norm_num : (6 : ℕ) ≠ 0),
      MulChar.one_apply (isUnit_iff_ne_zero.mpr hv)] using h
  have hn' (n : ℤ) : χ (-1 : k) ^ (2 * n) = 1 := by rw [zpow_mul, hn, one_zpow]
  rw [show -(v⁻¹ ^ 2) = (-1) * v⁻¹ ^ 2 by ring,
    show -(t * v⁻¹ ^ 2) = (-1) * (t * v⁻¹ ^ 2) by ring]
  simp only [map_mul, map_pow, hi, mul_zpow]
  rw [show -2 * (e - 2) = 2 * (-(e - 2)) by ring, hn', hn', one_mul, one_mul]
  simp only [← zpow_natCast, ← zpow_mul, inv_zpow, ← zpow_neg]
  norm_num only [Nat.cast_ofNat] at ⊢
  rw [show χ t ^ (4 : ℤ) * χ v ^ (-2 * (2 * -(e - 2))) *
      (χ t ^ (2 * e) * χ v ^ (-2 * (2 * e))) =
      (χ t ^ (4 : ℤ) * χ t ^ (2 * e)) *
      (χ v ^ (-2 * (2 * -(e - 2))) * χ v ^ (-2 * (2 * e))) by ring]
  rw [← zpow_add₀ hv0, ← zpow_add₀ ht0,
    show -2 * (2 * -(e - 2)) + -2 * (2 * e) = -8 by ring]
  have hv4 : χ v ^ (-8 : ℤ) = χ v ^ (4 : ℕ) := by
    rw [show (-8 : ℤ) = 4 - 12 by norm_num, zpow_sub₀ hv0]
    norm_num only [zpow_ofNat]
    rw [show (12 : ℕ) = 6 * 2 by norm_num, pow_mul, h6, one_pow, div_one]
  rw [hv4]
  rfl

end DedekindZetaZeroFree.OrbitExpansion.ExteriorDigits

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.ReverseFiniteMinor.FrequencyTransport
section







noncomputable section
namespace DedekindZetaZeroFree.ActualReverseMinorFrequency
open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation KPRankOneShellRepair
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

 def conjugate_root_map
    {G N V : Type*} [Group G] [Group N] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (n : N →* G) (e : N ≃* N) (g : G)
    (hconj : ∀ x, g * n x = n (e x) * g)
    (ψ χ : N →* ℂˣ) (hchar : ∀ x, χ (e x) = ψ x) :
    RootCoinvariants ρ n ψ →ₗ[ℂ] RootCoinvariants ρ n χ :=
  rootCoinvariantsLift ρ n ψ ⟨(rootCoinvariantsMk ρ n χ).comp (ρ g), by
    intro x v
    change rootCoinvariantsMk ρ n χ (ρ g (ρ (n x) v)) =
      (ψ x : ℂ) • rootCoinvariantsMk ρ n χ (ρ g v)
    rw [← Module.End.mul_apply, ← map_mul, hconj x, map_mul, Module.End.mul_apply,
      rootCoinvariantsMk_equivariant, hchar]⟩

 def conjugate_root_equiv
    {G N V : Type*} [Group G] [Group N] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (n : N →* G) (e : N ≃* N) (g : G)
    (hconj : ∀ x, g * n x = n (e x) * g)
    (ψ χ : N →* ℂˣ) (hchar : ∀ x, χ (e x) = ψ x) :
    RootCoinvariants ρ n ψ ≃ₗ[ℂ] RootCoinvariants ρ n χ := by
  have hinv : ∀ x, g⁻¹ * n x = n (e.symm x) * g⁻¹ := by
    intro x
    have H := congrArg (fun z => g⁻¹ * z * g⁻¹) (hconj (e.symm x))
    simpa [mul_assoc] using H.symm
  have hc : ∀ x, ψ (e.symm x) = χ x := by
    intro x
    simpa using (hchar (e.symm x)).symm
  exact
    { toLinearMap := conjugate_root_map ρ n e g hconj ψ χ hchar
      invFun := conjugate_root_map ρ n e.symm g⁻¹ hinv χ ψ hc
      left_inv := by
        intro x
        obtain ⟨v, rfl⟩ := rootCoinvariantsMk_surjective ρ n ψ x
        change rootCoinvariantsMk ρ n ψ (ρ g⁻¹ (ρ g v)) = _
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
          Module.End.one_apply]
      right_inv := by
        intro x
        obtain ⟨v, rfl⟩ := rootCoinvariantsMk_surjective ρ n χ x
        change rootCoinvariantsMk ρ n χ (ρ g (ρ g⁻¹ v)) = _
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
          Module.End.one_apply] }

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)

 def scale_root (y : (LocalField F q)ˣ) :
    Multiplicative (LocalField F q) ≃* Multiplicative (LocalField F q) where
  toFun x := Multiplicative.ofAdd ((y : LocalField F q) * Multiplicative.toAdd x)
  invFun x := Multiplicative.ofAdd (((y⁻¹ : (LocalField F q)ˣ) : LocalField F q) * Multiplicative.toAdd x)
  left_inv := by intro x; simp [← mul_assoc]
  right_inv := by intro x; simp [← mul_assoc]
  map_mul' := by intro x z; simp [mul_add]

 local instance sectionAdd (ε : Sign) : AddCommGroup (sectionSpace S.borel P ε 0) :=
  inferInstance

 def frequency_quotient_equiv
    (ε : Sign) (t : actualTorus F ζ hζ q) (a b : LocalField F q)
    (hab : b * (S.borel.coordinate t : LocalField F q) = a) :
    RootCoinvariants (principalSeries S.borel P ε 0) (S.borel.B.subtype.comp S.borel.upperRoot)
      (KPKirillovProjectorGerms.frequencyCharacter F q a) ≃ₗ[ℂ]
    RootCoinvariants (principalSeries S.borel P ε 0) (S.borel.B.subtype.comp S.borel.upperRoot)
      (KPKirillovProjectorGerms.frequencyCharacter F q b) := by
  apply conjugate_root_equiv _ _ (scale_root F q (S.borel.coordinate t))
    (S.borel.torus t : ActualCover F ζ hζ q)
  · intro x
    have H := CompactBorel.torus_root F ζ hζ q S P t (Multiplicative.toAdd x)
    have H' := congrArg (fun z => z * (S.borel.torus t : ActualCover F ζ hζ q)) H
    simpa [scale_root, mul_assoc] using H'
  · intro x
    apply Units.ext
    change (KPKirillovProjectorGerms.frequencyCharacter F q b
      (Multiplicative.ofAdd ((S.borel.coordinate t : LocalField F q) * Multiplicative.toAdd x)) : ℂ) =
      (KPKirillovProjectorGerms.frequencyCharacter F q a x : ℂ)
    change (Circle.toUnits ((localFiniteCharacter F q)
      (b * ((S.borel.coordinate t : LocalField F q) * Multiplicative.toAdd x))) : ℂ) =
      (Circle.toUnits ((localFiniteCharacter F q) (a * Multiplicative.toAdd x)) : ℂ)
    rw [← mul_assoc, hab]

private theorem actual_reverse_frequency_square
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
    (t : actualTorus F ζ hζ q) (a b : LocalField F q)
    (hab : b * (S.borel.coordinate t : LocalField F q) = a)
    (v : sectionSpace S.borel P .minus 0) :
    frequency_quotient_equiv F ζ hζ q S P .plus t a b hab
      (rootCoinvariantsMk (IPlus S.borel P) (S.borel.B.subtype.comp S.borel.upperRoot)
        (KPKirillovProjectorGerms.frequencyCharacter F q a)
        (actualCanonicalReverseMap F ζ hζ q S P μ hμ v)) =
    rootCoinvariantsMk (IPlus S.borel P) (S.borel.B.subtype.comp S.borel.upperRoot)
      (KPKirillovProjectorGerms.frequencyCharacter F q b)
      (actualCanonicalReverseMap F ζ hζ q S P μ hμ
        (IMinus S.borel P (S.borel.torus t : ActualCover F ζ hζ q) v)) := by
  change rootCoinvariantsMk (IPlus S.borel P) _ _
    (IPlus S.borel P (S.borel.torus t : ActualCover F ζ hζ q)
      (actualCanonicalReverseMap F ζ hζ q S P μ hμ v)) = _
  congr 1
  exact (actualCanonicalReverseLinear_intertwines F ζ hζ q S P μ hμ _ v).symm

theorem actual_reverse_frequency_pair_transport
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
    (t : actualTorus F ζ hζ q) (a b : LocalField F q)
    (hab : b * (S.borel.coordinate t : LocalField F q) = a)
    (v₁ v₂ : sectionSpace S.borel P .minus 0)
    (h : LinearIndependent ℂ ![
      rootCoinvariantsMk (IPlus S.borel P) (S.borel.B.subtype.comp S.borel.upperRoot)
        (KPKirillovProjectorGerms.frequencyCharacter F q a)
        (actualCanonicalReverseMap F ζ hζ q S P μ hμ v₁),
      rootCoinvariantsMk (IPlus S.borel P) (S.borel.B.subtype.comp S.borel.upperRoot)
        (KPKirillovProjectorGerms.frequencyCharacter F q a)
        (actualCanonicalReverseMap F ζ hζ q S P μ hμ v₂)]) :
    LinearIndependent ℂ ![
      rootCoinvariantsMk (IPlus S.borel P) (S.borel.B.subtype.comp S.borel.upperRoot)
        (KPKirillovProjectorGerms.frequencyCharacter F q b)
        (actualCanonicalReverseMap F ζ hζ q S P μ hμ
          (IMinus S.borel P (S.borel.torus t : ActualCover F ζ hζ q) v₁)),
      rootCoinvariantsMk (IPlus S.borel P) (S.borel.B.subtype.comp S.borel.upperRoot)
        (KPKirillovProjectorGerms.frequencyCharacter F q b)
        (actualCanonicalReverseMap F ζ hζ q S P μ hμ
          (IMinus S.borel P (S.borel.torus t : ActualCover F ζ hζ q) v₂))] := by
  let E := frequency_quotient_equiv F ζ hζ q S P .plus t a b hab
  have H := h.map' E.toLinearMap (LinearMap.ker_eq_bot.mpr E.injective)
  convert H using 1
  funext i
  fin_cases i <;>
    exact (actual_reverse_frequency_square F ζ hζ q S P μ hμ t a b hab _).symm

end DedekindZetaZeroFree.ActualReverseMinorFrequency

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Weil.ReverseIntertwiningPolarizationNaturality
section






section

noncomputable section
namespace DedekindZetaZeroFree.ActualReverseMinorSvN
open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation KPRankOneShellRepair
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

private theorem finite_evaluation_coordinates
    {H D : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CommGroup D] [Fintype D] (T : LocalHeisenbergData H D)
    (P : Polarization T) (l : InducedModule P →ₗ[ℂ] ℂ) :
    ∃ (r : D → H) (c : D → ℂ), ∀ v : InducedModule P,
      l v = ∑ d : D, c d * v.val (r d) := by
  classical
  let r : D → H := Function.surjInv T.quotient_surjective
  have hr : ∀ d, T.π (r d) = d := Function.surjInv_eq T.quotient_surjective
  let ev : InducedModule P →ₗ[ℂ] (D → ℂ) :=
    { toFun := fun v d => v.val (r d)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hev : Function.Injective ev := by
    intro v w he
    apply Subtype.ext
    funext x
    let y := r (T.π x)
    have ha : x * y⁻¹ ∈ P.L.comap T.π := by
      change T.π (x * y⁻¹) ∈ P.L
      rw [map_mul, map_inv, hr]
      simp
    let a : P.L.comap T.π := ⟨x * y⁻¹, ha⟩
    have hxy : (a : H) * y = x := by dsimp [a]; simp
    rw [← hxy, v.property a y, w.property a y]
    congr 1
    exact congrFun he (T.π x)
  obtain ⟨b, hb⟩ := ev.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hev)
  let L := l.comp b
  refine ⟨r, fun d => L (Pi.single d 1), ?_⟩
  intro v
  have hv : ev v = ∑ d : D, (v.val (r d)) • Pi.single d (1 : ℂ) := by
    ext d
    simp [ev, Pi.single_apply]
  calc
    l v = L (ev v) := by
      change l v = l ((b.comp ev) v)
      rw [hb]; rfl
    _ = ∑ d : D, L ((v.val (r d)) • Pi.single d (1 : ℂ)) := by rw [hv, map_sum]
    _ = _ := by simp [map_smul, smul_eq_mul, mul_comm]

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q)
  (P Q : Polarization S.heisenberg) (e : (tau P).Equiv (tau Q))

theorem inducing_action_naturality (ε : Sign) (s : ℂ)
    (b : S.borel.B) (v : InducedModule P) :
    e (inducingAction S.borel P ε s b v) =
      inducingAction S.borel Q ε s b (e v) := by
  change e (inducingScalar S.borel s b • borelAction S.borel P ε b v) = _
  rw [map_smul]
  congr 1
  cases ε <;> exact Representation.IntertwiningMap.isIntertwining (tau P) (tau Q) e.toIntertwiningMap _ v

 def compact_svn_map (ε : Sign) :
    compactPicture S.borel P S.iwasawa ε →ₗ[ℂ]
      compactPicture S.borel Q S.iwasawa ε where
  toFun φ := ⟨fun k => e (φ.val k), by
    constructor
    · intro b k k' hk
      change e (φ.val k') = _
      rw [φ.property.1 b k k' hk]
      exact inducing_action_naturality F ζ hζ q S P Q e ε 0 b (φ.val k)
    · obtain ⟨U, hU⟩ := φ.property.2
      refine ⟨U, ?_⟩
      intro u hu
      funext k
      exact congrArg e (congrFun (hU u hu) k)⟩
  map_add' := by intros; ext k; simp
  map_smul' := by intros; ext k; simp

private theorem compact_extension_naturality (ε : Sign) (s : ℂ)
    (φ : compactPicture S.borel P S.iwasawa ε) (g : ActualCover F ζ hζ q) :
    e ((compactTrivialization S.borel P S.iwasawa ε s φ).val g) =
      (compactTrivialization S.borel Q S.iwasawa ε s
        (compact_svn_map F ζ hζ q S P Q e ε φ)).val g :=
  inducing_action_naturality F ζ hζ q S P Q e ε s
    (S.iwasawa.borelPart g) (φ.val (S.iwasawa.compactPart g))

open _root_.DedekindZetaZeroFree.KPRankOneTranslatedMeromorphy renaming actual_coordinate_regular → actual_coordinate_regular

variable (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
  (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)

private theorem canonical_compact_regular (ε : Sign)
    (φ : compactPicture S.borel P S.iwasawa (sourceSign ε))
    (k : S.iwasawa.compact.toOpenSubgroup) (h : actualTorus F ζ hζ q) :
    Meromorphic (fun s : ℂ => ((actualCanonicalContinued F q ζ hζ S P μ hμ ε s φ).val k).val h) ∧
    (∀ s, denominator (LocalField F q) ε s ≠ 0 →
      DifferentiableAt ℂ (fun t : ℂ =>
        ((actualCanonicalContinued F q ζ hζ S P μ hμ ε t φ).val k).val h) s) :=
  actual_coordinate_regular F ζ hζ q S P μ hμ (actualFamilyUniformizer F q)
    (actualFamilyUniformizer_spec F q) ε φ k h

private theorem canonical_compact_chamber (ε : Sign) (s : ℂ)
    (hs : convergenceHalfPlane ε s)
    (φ : compactPicture S.borel P S.iwasawa (sourceSign ε))
    (k : S.iwasawa.compact.toOpenSubgroup) (h : actualTorus F ζ hζ q) :
    ((actualCanonicalContinued F q ζ hζ S P μ hμ ε s φ).val k).val h =
      standardIntegralCoordinate (LocalField F q) S.borel P S.iwasawa μ ε s φ k h := by
  have he := actualCanonicalContinued_chamber F q ζ hζ S P μ hμ ε s hs φ k h
  change ((compactTrivialization S.borel P S.iwasawa (targetSign ε) (targetParameter ε s)
    (actualCanonicalContinued F q ζ hζ S P μ hμ ε s
      ((compactTrivialization S.borel P S.iwasawa (sourceSign ε) (sourceParameter ε s)).symm
        (compactTrivialization S.borel P S.iwasawa (sourceSign ε) (sourceParameter ε s) φ)))).val k).val h = _ at he
  rw [LinearEquiv.symm_apply_apply] at he
  change (inducingAction S.borel P (targetSign ε) (targetParameter ε s)
    (S.iwasawa.borelPart k)
      ((actualCanonicalContinued F q ζ hζ S P μ hμ ε s φ).val (S.iwasawa.compactPart k))).val h = _ at he
  simpa only [S.iwasawa.borelPart_compact, S.iwasawa.compactPart_compact,
    map_one, Module.End.one_apply] using he

private theorem actual_compact_svn_naturality (ε : Sign) (s₀ : ℂ)
    (hs₀ : denominator (LocalField F q) ε s₀ ≠ 0)
    (φ : compactPicture S.borel P S.iwasawa (sourceSign ε))
    (k : S.iwasawa.compact.toOpenSubgroup) :
    e ((actualCanonicalContinued F q ζ hζ S P μ hμ ε s₀ φ).val k) =
      (actualCanonicalContinued F q ζ hζ S Q μ hμ ε s₀
        (compact_svn_map F ζ hζ q S P Q e (sourceSign ε) φ)).val k := by
  classical
  let : Fintype S.D := Fintype.ofFinite S.D
  apply Subtype.ext
  funext h
  let l : InducedModule P →ₗ[ℂ] ℂ :=
    { toFun := fun v => (e v).val h
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  obtain ⟨r, c, hc⟩ := finite_evaluation_coordinates S.heisenberg P l
  let φQ := compact_svn_map F ζ hζ q S P Q e (sourceSign ε) φ
  let f := fun s : ℂ => ∑ d : S.D, c d *
    ((actualCanonicalContinued F q ζ hζ S P μ hμ ε s φ).val k).val (r d)
  let g := fun s : ℂ =>
    ((actualCanonicalContinued F q ζ hζ S Q μ hμ ε s φQ).val k).val h
  have hf : Meromorphic f := by
    intro s
    apply MeromorphicAt.fun_sum
    intro d hd
    exact (MeromorphicAt.const _ _).mul
      ((canonical_compact_regular F ζ hζ q S P μ hμ ε φ k (r d)).1 s)
  have hg : Meromorphic g := (canonical_compact_regular F ζ hζ q S Q μ hμ ε φQ k h).1
  have hfc : ContinuousAt f s₀ := by
    apply DifferentiableAt.continuousAt (𝕜 := ℂ)
    apply DifferentiableAt.fun_sum
    intro d hd
    exact (differentiableAt_const (𝕜 := ℂ) (c d)).mul
      ((canonical_compact_regular F ζ hζ q S P μ hμ ε φ k (r d)).2 s₀ hs₀)
  have hgc : ContinuousAt g s₀ :=
    ((canonical_compact_regular F ζ hζ q S Q μ hμ ε φQ k h).2 s₀ hs₀).continuousAt
  have he : ∀ s, convergenceHalfPlane ε s → f s = g s := by
    intro s hs
    dsimp only [f, g]
    simp_rw [canonical_compact_chamber F ζ hζ q S P μ hμ ε s hs φ k]
    rw [canonical_compact_chamber F ζ hζ q S Q μ hμ ε s hs φQ k h]
    let v := fun x : LocalField F q =>
      (compactTrivialization S.borel P S.iwasawa (sourceSign ε) (sourceParameter ε s) φ).val
        (kernelW (LocalField F q) S.borel ε *
          S.borel.upperRoot (Multiplicative.ofAdd x) * (k : ActualCover F ζ hζ q))
    have hi (d : S.D) : Integrable (fun x => (v x).val (r d)) μ :=
      actualCanonicalContinued_integrable F q ζ hζ S P μ hμ ε s hs
        (compactTrivialization S.borel P S.iwasawa (sourceSign ε) (sourceParameter ε s) φ) k (r d)
    have hv (x : LocalField F q) :
        ((compactTrivialization S.borel Q S.iwasawa (sourceSign ε) (sourceParameter ε s) φQ).val
          (kernelW (LocalField F q) S.borel ε *
            S.borel.upperRoot (Multiplicative.ofAdd x) * (k : ActualCover F ζ hζ q))).val h =
        ∑ d : S.D, c d * (v x).val (r d) := by
      rw [← compact_extension_naturality F ζ hζ q S P Q e]
      exact hc (v x)
    unfold standardIntegralCoordinate
    simp_rw [hv]
    rw [integral_finsetSum _ (fun d _ => (hi d).const_mul (c d))]
    simp_rw [integral_const_mul]
    rfl
  have H := KPRankOneChamberUniqueness.chamber_identity_value ε hf hg he s₀ hfc hgc
  change l ((actualCanonicalContinued F q ζ hζ S P μ hμ ε s₀ φ).val k) = g s₀
  rw [hc]
  exact H

theorem actual_reverse_svn_naturality
    (fP : sectionSpace S.borel P .minus 0)
    (fQ : sectionSpace S.borel Q .minus 0)
    (hf : ∀ g, e (fP.val g) = fQ.val g) :
    ∀ g, e ((actualCanonicalReverseMap F ζ hζ q S P μ hμ fP).val g) =
      (actualCanonicalReverseMap F ζ hζ q S Q μ hμ fQ).val g := by
  let φ := (compactTrivialization S.borel P S.iwasawa .minus 0).symm fP
  have hφ : compact_svn_map F ζ hζ q S P Q e .minus φ =
      (compactTrivialization S.borel Q S.iwasawa .minus 0).symm fQ := by
    apply Subtype.ext
    funext k
    exact hf k
  intro g
  change e (inducingAction S.borel P .plus 0 (S.iwasawa.borelPart g)
    ((actualCanonicalContinued F q ζ hζ S P μ hμ .minus 0 φ).val
      (S.iwasawa.compactPart g))) =
    inducingAction S.borel Q .plus 0 (S.iwasawa.borelPart g)
      ((actualCanonicalContinued F q ζ hζ S Q μ hμ .minus 0
        ((compactTrivialization S.borel Q S.iwasawa .minus 0).symm fQ)).val
        (S.iwasawa.compactPart g))
  rw [inducing_action_naturality F ζ hζ q S P Q e]
  congr 1
  have H := actual_compact_svn_naturality F ζ hζ q S P Q e μ hμ .minus 0
    (denominator_ne_zero_at_zero (LocalField F q) .minus) φ (S.iwasawa.compactPart g)
  change e ((actualCanonicalContinued F q ζ hζ S P μ hμ .minus 0 φ).val
    (S.iwasawa.compactPart g)) =
    (actualCanonicalContinued F q ζ hζ S Q μ hμ .minus 0
      (compact_svn_map F ζ hζ q S P Q e .minus φ)).val (S.iwasawa.compactPart g) at H
  rw [hφ] at H
  exact H

end DedekindZetaZeroFree.ActualReverseMinorSvN

end

end

section

noncomputable section
open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.ActualReverseMinorPolarization
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation KPRankOneShellRepair
open _root_.DedekindZetaZeroFree.ActualReverseMinorSvN renaming inducing_action_naturality → inducing_action_naturality
open _root_.DedekindZetaZeroFree.ActualReverseMinorSvN renaming actual_reverse_svn_naturality → actual_reverse_svn_naturality
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q)
  (P Q : Polarization S.heisenberg) (e : (tau P).Equiv (tau Q))

 def section_svn_map (ε : Sign) (s : ℂ) :
    sectionSpace S.borel P ε s →ₗ[ℂ] sectionSpace S.borel Q ε s where
  toFun f := ⟨fun g => e (f.val g), by
    constructor
    · intro b g
      change e (f.val (b.val * g)) = inducingAction S.borel Q ε s b (e (f.val g))
      rw [f.property.1 b g]
      exact inducing_action_naturality F ζ hζ q S P Q e ε s b (f.val g)
    · obtain ⟨J, hJ⟩ := f.property.2
      refine ⟨J, ?_⟩
      intro j hj
      funext g
      exact congrArg e (congrFun (hJ j hj) g)⟩
  map_add' := by intros; ext g; simp
  map_smul' := by intros; ext g; simp

def section_svn_equiv (ε : Sign) (s : ℂ) :
    sectionSpace S.borel P ε s ≃ₗ[ℂ] sectionSpace S.borel Q ε s where
  toLinearMap := section_svn_map F ζ hζ q S P Q e ε s
  invFun := section_svn_map F ζ hζ q S Q P e.symm ε s
  left_inv := by intro f; apply Subtype.ext; funext g; exact e.symm_apply_apply (f.val g)
  right_inv := by intro f; apply Subtype.ext; funext g; exact e.apply_symm_apply (f.val g)

 def principal_svn_equiv (ε : Sign) (s : ℂ) :
    (principalSeries S.borel P ε s).Equiv (principalSeries S.borel Q ε s) where
  toLinearEquiv := section_svn_equiv F ζ hζ q S P Q e ε s
  isIntertwining' g := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    rfl

private theorem actual_reverse_square
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1) :
    (section_svn_equiv F ζ hζ q S P Q e .plus 0).toLinearMap.comp
        (actualCanonicalReverseMap F ζ hζ q S P μ hμ).toLinearMap =
      (actualCanonicalReverseMap F ζ hζ q S Q μ hμ).toLinearMap.comp
        (section_svn_equiv F ζ hζ q S P Q e .minus 0).toLinearMap := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext g
  exact actual_reverse_svn_naturality F ζ hζ q S P Q e μ hμ f
    (section_svn_equiv F ζ hζ q S P Q e .minus 0 f) (fun _ => rfl) g

 local instance sectionAddCommGroup
    (R : Polarization S.heisenberg) (ε : Sign) (s : ℂ) :
    AddCommGroup (sectionSpace S.borel R ε s) := inferInstance

 def twisted_root_equiv
    {G N V W : Type*} [Group G] [Group N]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (n : N →* G) (ψ : N →* ℂˣ) (u : ρ.Equiv σ) :
    RootCoinvariants ρ n ψ ≃ₗ[ℂ] RootCoinvariants σ n ψ where
  toLinearMap := rootCoinvariantsMap ρ σ n ψ u.toIntertwiningMap
  invFun := rootCoinvariantsMap σ ρ n ψ u.symm.toIntertwiningMap
  left_inv := by
    intro x
    obtain ⟨v, rfl⟩ := rootCoinvariantsMk_surjective ρ n ψ x
    change rootCoinvariantsMk ρ n ψ (u.symm (u v)) = _
    rw [u.symm_apply_apply]
  right_inv := by
    intro x
    obtain ⟨v, rfl⟩ := rootCoinvariantsMk_surjective σ n ψ x
    change rootCoinvariantsMk σ n ψ (u (u.symm v)) = _
    rw [u.apply_symm_apply]

 def section_root_equiv (ε : Sign) (s : ℂ)
    {N : Type*} [Group N] (n : N →* ActualCover F ζ hζ q) (ψ : N →* ℂˣ) :
    RootCoinvariants (principalSeries S.borel P ε s) n ψ ≃ₗ[ℂ]
      RootCoinvariants (principalSeries S.borel Q ε s) n ψ :=
  twisted_root_equiv _ _ n ψ (principal_svn_equiv F ζ hζ q S P Q e ε s)

theorem actual_reverse_pair_transport
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
    {N : Type*} [Group N] (n : N →* ActualCover F ζ hζ q) (ψ : N →* ℂˣ)
    (v₁ v₂ : sectionSpace S.borel P .minus 0)
    (h : LinearIndependent ℂ ![
      rootCoinvariantsMk (IPlus S.borel P) n ψ
        (actualCanonicalReverseMap F ζ hζ q S P μ hμ v₁),
      rootCoinvariantsMk (IPlus S.borel P) n ψ
        (actualCanonicalReverseMap F ζ hζ q S P μ hμ v₂)]) :
    LinearIndependent ℂ ![
      rootCoinvariantsMk (IPlus S.borel Q) n ψ
        (actualCanonicalReverseMap F ζ hζ q S Q μ hμ
          (section_svn_equiv F ζ hζ q S P Q e .minus 0 v₁)),
      rootCoinvariantsMk (IPlus S.borel Q) n ψ
        (actualCanonicalReverseMap F ζ hζ q S Q μ hμ
          (section_svn_equiv F ζ hζ q S P Q e .minus 0 v₂))] := by
  let E := section_root_equiv F ζ hζ q S P Q e .plus 0 n ψ
  have H := h.map' E.toLinearMap (LinearMap.ker_eq_bot.mpr E.injective)
  have he (v : sectionSpace S.borel P .minus 0) :
      E (rootCoinvariantsMk (IPlus S.borel P) n ψ
        (actualCanonicalReverseMap F ζ hζ q S P μ hμ v)) =
      rootCoinvariantsMk (IPlus S.borel Q) n ψ
        (actualCanonicalReverseMap F ζ hζ q S Q μ hμ
          (section_svn_equiv F ζ hζ q S P Q e .minus 0 v)) := by
    change rootCoinvariantsMk (IPlus S.borel Q) n ψ
      (section_svn_equiv F ζ hζ q S P Q e .plus 0
        (actualCanonicalReverseMap F ζ hζ q S P μ hμ v)) = _
    exact congrArg (rootCoinvariantsMk (IPlus S.borel Q) n ψ)
      (LinearMap.congr_fun (actual_reverse_square F ζ hζ q S P Q e μ hμ) v)
  have hv : E.toLinearMap ∘ ![
      rootCoinvariantsMk (IPlus S.borel P) n ψ
        (actualCanonicalReverseMap F ζ hζ q S P μ hμ v₁),
      rootCoinvariantsMk (IPlus S.borel P) n ψ
        (actualCanonicalReverseMap F ζ hζ q S P μ hμ v₂)] = ![
      rootCoinvariantsMk (IPlus S.borel Q) n ψ
        (actualCanonicalReverseMap F ζ hζ q S Q μ hμ
          (section_svn_equiv F ζ hζ q S P Q e .minus 0 v₁)),
      rootCoinvariantsMk (IPlus S.borel Q) n ψ
        (actualCanonicalReverseMap F ζ hζ q S Q μ hμ
          (section_svn_equiv F ζ hζ q S P Q e .minus 0 v₂))] := by
    funext i
    fin_cases i <;> exact he _
  exact hv ▸ H

end DedekindZetaZeroFree.ActualReverseMinorPolarization

end

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Jacquet.IndependentReverseImages
section









noncomputable section
namespace DedekindZetaZeroFree.ExteriorWhittakerValues.ActualWhittaker
open scoped NumberField Classical Topology
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation KPRankOneShellRepair KPTameJacquetTestDuality
open KPTameTransposeKernelUnfolding KPTameTransposeLiteralCoefficients KPTameTransposeLiteral
open KPTameValuationCoordinates
open _root_.DedekindZetaZeroFree.ActualReverseMinorFrequencyNormalization renaming exists_actual_conductor_frequency → exists_actual_conductor_frequency
open _root_.DedekindZetaZeroFree.ActualReverseMinorTwoColumns renaming exists_actual_tame_two_columns → exists_actual_tame_two_columns
open _root_.DedekindZetaZeroFree.ActualReverseMinorFrequency renaming actual_reverse_frequency_pair_transport → actual_reverse_frequency_pair_transport
open _root_.DedekindZetaZeroFree.ActualReverseMinorPolarization renaming actual_reverse_pair_transport → actual_reverse_pair_transport
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
  (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
  (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)

 local instance independentReverseImagesPlusSectionAddCommGroup : AddCommGroup (sectionSpace S.borel P .plus 0) := inferInstance

local instance independentReverseImagesMinusSectionAddCommGroup : AddCommGroup (sectionSpace S.borel P .minus 0) := inferInstance

private theorem pair_of_arithmetic_inputs
    (htame : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (a : (LocalField F q)ˣ)
    (hconductor : HasConductorIntegers F q (KPKirillovProjectorGerms.frequencyCharacter F q a))
    [Fintype (Residue F q)]
    (κ : MulChar (Residue F q) ℂ) (hκ : HasPiFirstOrientation F ζ hζ q π κ)
    (ψbar : AddChar (Residue F q) ℂ)
    (hbar : HasConductorOneResidue F q π (KPKirillovProjectorGerms.frequencyCharacter F q a) ψbar) :
    ∃ v₀ v₂ : sectionSpace S.borel P .minus 0,
      LinearIndependent ℂ ![
        rootCoinvariantsMk (IPlus S.borel P) (KPLocalJacquetImage.root S.borel)
          (KPKirillovProjectorGerms.frequencyCharacter F q 1)
          (actualCanonicalReverseMap F ζ hζ q S P μ hμ v₀),
        rootCoinvariantsMk (IPlus S.borel P) (KPLocalJacquetImage.root S.borel)
          (KPKirillovProjectorGerms.frequencyCharacter F q 1)
          (actualCanonicalReverseMap F ζ hζ q S P μ hμ v₂)] := by
  obtain ⟨P₀, hP₀, hn₀⟩ := normalized_tame_extension_exists F ζ hζ q S htame
  have hcircle : Continuous (Circle.toUnits : Circle → ℂˣ) := by
    rw [Units.continuous_iff]
    constructor
    · exact continuous_subtype_val
    · have he : (fun z : Circle => (((Circle.toUnits z)⁻¹ : ℂˣ) : ℂ)) =
          fun z : Circle => ((z : ℂ))⁻¹ := by
        funext z
        rw [Units.val_inv_eq_inv_val]
        rfl
      rw [he]
      exact continuous_subtype_val.inv₀ (fun z => Circle.coe_ne_zero z)
  have hψ : Continuous (KPKirillovProjectorGerms.frequencyCharacter F q a) :=
    hcircle.comp ((continuous_localFiniteCharacter F q).comp
      (continuous_const.mul continuous_toAdd))
  have hunitary : ∀ x, ‖(KPKirillovProjectorGerms.frequencyCharacter F q a x : ℂ)‖ = 1 := by
    intro x
    exact Circle.norm_coe _
  obtain ⟨v₀, v₂, hi⟩ := exists_actual_tame_two_columns F ζ hζ q S P₀ hP₀
    μ hμ htame hn₀ π hπ
    (KPKirillovProjectorGerms.frequencyCharacter F q a) hψ hunitary hconductor κ hκ ψbar hbar
  let t : actualTorus F ζ hζ q := ActualFiniteTorus.torusLift F ζ hζ q a
  have ht : S.borel.coordinate t = a := S.coordinate_lift t a (by
    simp [t, ActualFiniteTorus.torusLift, ActualFiniteTorus.normalWord, ActualFiniteTorus.central])
  have hfreq := actual_reverse_frequency_pair_transport F ζ hζ q S P₀
    μ hμ t a 1 (by rw [ht]; simp) v₀ v₂ hi
  obtain ⟨e⟩ := independence_of_polarization S.heisenberg P₀ P
  have hfinal := actual_reverse_pair_transport F ζ hζ q S P₀ P e μ hμ
    (KPLocalJacquetImage.root S.borel) (KPKirillovProjectorGerms.frequencyCharacter F q 1)
    (IMinus S.borel P₀ (S.borel.torus t : ActualCover F ζ hζ q) v₀)
    (IMinus S.borel P₀ (S.borel.torus t : ActualCover F ζ hζ q) v₂) hfreq
  exact ⟨_, _, hfinal⟩

theorem exists_reverse_independent_columns
    (htame : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3) :
    ∃ v₀ v₂ : sectionSpace S.borel P .minus 0,
      LinearIndependent ℂ ![
        rootCoinvariantsMk (IPlus S.borel P) (KPLocalJacquetImage.root S.borel)
          (KPKirillovProjectorGerms.frequencyCharacter F q 1)
          (actualCanonicalReverseMap F ζ hζ q S P μ hμ v₀),
        rootCoinvariantsMk (IPlus S.borel P) (KPLocalJacquetImage.root S.borel)
          (KPKirillovProjectorGerms.frequencyCharacter F q 1)
          (actualCanonicalReverseMap F ζ hζ q S P μ hμ v₂)] := by
  letI : Fintype (Residue F q) := Fintype.ofFinite _
  let π := actualFamilyUniformizer F q
  have hπ := actualFamilyUniformizer_spec F q
  obtain ⟨a, hconductor⟩ := exists_actual_conductor_frequency F q
  have hcircle : Continuous (Circle.toUnits : Circle → ℂˣ) := by
    rw [Units.continuous_iff]
    constructor
    · exact continuous_subtype_val
    · have he : (fun z : Circle => (((Circle.toUnits z)⁻¹ : ℂˣ) : ℂ)) =
          fun z : Circle => ((z : ℂ))⁻¹ := by
        funext z
        rw [Units.val_inv_eq_inv_val]
        rfl
      rw [he]
      exact continuous_subtype_val.inv₀ (fun z => Circle.coe_ne_zero z)
  have hψ : Continuous (KPKirillovProjectorGerms.frequencyCharacter F q a) :=
    hcircle.comp ((continuous_localFiniteCharacter F q).comp
      (continuous_const.mul continuous_toAdd))
  obtain ⟨κ, hκ, _⟩ := KPLocalTameIntertwiningBlock.actual_pi_first_residue F ζ hζ q htame π
  obtain ⟨ψbar, hbar, _⟩ := KPLocalTameIntertwiningBlock.actual_conductor_one_residue
    F q π hπ (KPKirillovProjectorGerms.frequencyCharacter F q a) hψ hconductor
  exact pair_of_arithmetic_inputs F ζ hζ q S P μ hμ htame π hπ a hconductor κ hκ ψbar hbar

end DedekindZetaZeroFree.ExteriorWhittakerValues.ActualWhittaker

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Jacquet.WhittakerCoinvariantRankOne
section













noncomputable section
namespace DedekindZetaZeroFree.ExteriorWhittakerValues.ActualWhittaker
open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellRepair
open KPExceptionalRaw.FiniteSource.TameWhittakerSteps
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
  (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
  (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)

 local instance whittakerCoinvariantRankOnePlusSectionAddCommGroup : AddCommGroup (sectionSpace S.borel P .plus 0) := inferInstance
 local instance whittakerCoinvariantRankOneMinusSectionAddCommGroup : AddCommGroup (sectionSpace S.borel P .minus 0) := inferInstance

theorem residue_char_ne_three
    (ht : (3 : (valuation (LocalField F q)).integer) ∉
      IsLocalRing.maximalIdeal (valuation (LocalField F q)).integer) :
    ringChar (IsLocalRing.ResidueField (valuation (LocalField F q)).integer) ≠ 3 := by
  intro h
  apply ht
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change (3 : IsLocalRing.ResidueField (valuation (LocalField F q)).integer) = 0
  simpa only [h, Nat.cast_ofNat] using
    (ringChar.Nat.cast_ringChar (R := IsLocalRing.ResidueField (valuation (LocalField F q)).integer))

private theorem range_coinvariants_map
    {G N V W : Type*} [Group G] [Group N]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (n : N →* G) (ψ : N →* ℂˣ) (f : ρ.IntertwiningMap σ) :
    LinearMap.range (rootCoinvariantsMap ρ σ n ψ f) =
      (LinearMap.range f.toLinearMap).map (rootCoinvariantsMk σ n ψ) := by
  have h := rootCoinvariantsMap_comp_mk ρ σ n ψ f
  calc LinearMap.range (rootCoinvariantsMap ρ σ n ψ f)
      = LinearMap.range
          ((rootCoinvariantsMap ρ σ n ψ f).comp (rootCoinvariantsMk ρ n ψ)) := by
        rw [LinearMap.range_comp,
          LinearMap.range_eq_top.mpr (rootCoinvariantsMk_surjective ρ n ψ), Submodule.map_top]
    _ = LinearMap.range ((rootCoinvariantsMk σ n ψ).comp f.toLinearMap) := by rw [h]
    _ = (LinearMap.range f.toLinearMap).map (rootCoinvariantsMk σ n ψ) :=
      LinearMap.range_comp f.toLinearMap (rootCoinvariantsMk σ n ψ)

theorem standard_coinvariant_rank_le_one
    (ht : (3 : (valuation (LocalField F q)).integer) ∉
      IsLocalRing.maximalIdeal (valuation (LocalField F q)).integer) :
    Module.rank ℂ (RootCoinvariants
      (actualCanonicalImageRepresentation F ζ hζ q S P μ hμ)
      (KPLocalJacquetImage.root S.borel)
      (KPKirillovProjectorGerms.frequencyCharacter F q 1)) ≤ 1 := by
  have htchar := residue_char_ne_three F q ht
  have hroot : ∃ ξ : LocalField F q, IsPrimitiveRoot ξ 12 :=
    ⟨algebraMap F (LocalField F q) ζ,
      hζ.map_of_injective (FaithfulSMul.algebraMap_injective F (LocalField F q))⟩
  let ρ := actualCanonicalImageRepresentation F ζ hζ q S P μ hμ
  let χ := KPKirillovProjectorGerms.frequencyCharacter F q 1
  let n := KPLocalJacquetImage.root S.borel
  let A := actualCanonicalForwardMap F ζ hζ q S P μ hμ
  let Q := ActualImageAlgebra.quotientMap A
  let R := actualCanonicalReverseMap F ζ hζ q S P μ hμ
  let p := rootCoinvariantsMap (IPlus S.borel P) ρ n χ Q
  let i := rootCoinvariantsMap (IMinus S.borel P) (IPlus S.borel P) n χ R
  have hp : Function.Surjective p := by
    intro w
    obtain ⟨v, rfl⟩ := rootCoinvariantsMk_surjective ρ n χ w
    obtain ⟨f, hf⟩ := ActualImageAlgebra.quotientMap_surjective A v
    rw [← hf]
    exact ⟨rootCoinvariantsMk (IPlus S.borel P) n χ f, rfl⟩
  have hz : p.comp i = 0 := by
    apply Representation.Coinvariants.hom_ext
    ext v
    change rootCoinvariantsMk ρ n χ (Q (R v)) = 0
    have hQR : Q (R v) = 0 := by
      apply Subtype.ext
      exact LinearMap.congr_fun (actual_zero_opposite_compositions F ζ hζ q S P μ hμ).1 v
    exact congrArg (rootCoinvariantsMk ρ n χ) hQR |>.trans (map_zero _)
  have hi : 2 ≤ Module.rank ℂ (LinearMap.range i) := by
    obtain ⟨v₀, v₂, h⟩ := exists_reverse_independent_columns F ζ hζ q S P μ hμ htchar
    obtain ⟨ell₀, ell₂, h00, h02, h20, h22⟩ :=
      Uniqueness.ReverseMinor.exists_dual_diagonal_pairings_of_independent _ _ h (1 : ℂ) 1
    dsimp only [i]
    rw [range_coinvariants_map]
    exact Uniqueness.ReverseMinor.rank_map_range_ge_two_of_diagonal_pairings
      R.toLinearMap (rootCoinvariantsMk (IPlus S.borel P) n χ)
      v₀ v₂ ell₀ ell₂ 1 1 one_ne_zero one_ne_zero h00 h02 h20 h22
  apply Uniqueness.rank_le_of_surjective_zero_composition i p hp hz 1 2 _ hi
  exact Uniqueness.standard_plus_coinvariant_rank_le_three F ζ hζ q
    (actualRawInducing F ζ hζ q S) P hroot htchar

theorem coinvariant_rank_le_one
    (ht : (3 : (valuation (LocalField F q)).integer) ∉
      IsLocalRing.maximalIdeal (valuation (LocalField F q)).integer)
    (ψ : Multiplicative (LocalField F q) →ₜ* ℂˣ) (hne : ψ.toMonoidHom ≠ 1) :
    Module.rank ℂ (RootCoinvariants
      (actualCanonicalImageRepresentation F ζ hζ q S P μ hμ)
      (KPLocalJacquetImage.root S.borel) ψ.toMonoidHom) ≤ 1 := by
  let χ : AddChar (LocalField F q) ℂˣ := AddChar.toMonoidHomEquiv.symm ψ.toMonoidHom
  have hχ : Continuous χ := ψ.continuous.comp continuous_ofAdd
  have hnχ : χ ≠ 1 := by
    intro he
    apply hne
    exact congrArg AddChar.toMonoidHom he
  have hn : KPLocalJacquetImage.root S.borel =
      KPLocalSmoothRepresentation.upperRoot F ζ hζ q := by
    ext x
    exact (S.openCell P).upper_eq (Multiplicative.toAdd x)
  obtain ⟨e⟩ := RawTransport.actual_character_quotient F ζ hζ q
    (actualCanonicalImageRepresentation F ζ hζ q S P μ hμ) χ hχ hnχ
  change Module.rank ℂ (RootCoinvariants
    (actualCanonicalImageRepresentation F ζ hζ q S P μ hμ)
    (KPLocalJacquetImage.root S.borel) χ.toMonoidHom) ≤ 1
  rw [hn, e.rank_eq, ← hn]
  exact standard_coinvariant_rank_le_one F ζ hζ q S P μ hμ ht

end DedekindZetaZeroFree.ExteriorWhittakerValues.ActualWhittaker

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.ImageRepresentationUniqueness
section






noncomputable section
namespace DedekindZetaZeroFree.ExteriorWhittakerValues.ActualWhittaker
open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellRepair
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

theorem equivariant_rank_le_one_of_coinvariant_rank_le_one
    {G N V : Type*} [Group G] [Group N] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (n : N →* G) (ψ : N →* ℂˣ)
    (hJ : Module.rank ℂ (RootCoinvariants ρ n ψ) ≤ 1) :
    Module.rank ℂ (RootEquivariantMaps ρ n ψ ℂ) ≤ 1 := by
  letI : Module.Finite ℂ (RootCoinvariants ρ n ψ) :=
    Module.rank_lt_aleph0_iff.mp (hJ.trans_lt Cardinal.one_lt_aleph0)
  let e := rootCoinvariantsUniversalEquiv ρ n ψ ℂ
  letI : Module.Finite ℂ (RootEquivariantMaps ρ n ψ ℂ) := e.finiteDimensional
  rw [← e.rank_eq, ← Module.finrank_eq_rank]
  have hfin : Module.finrank ℂ (Module.Dual ℂ (RootCoinvariants ρ n ψ)) ≤ 1 := by
    rw [Subspace.dual_finrank_eq]
    exact Module.finrank_le_of_rank_le (by simpa using hJ :
      Module.rank ℂ (RootCoinvariants ρ n ψ) ≤ (1 : ℕ))
  exact_mod_cast hfin

theorem rank_le_one
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
    (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
    (ht : (3 : (valuation (LocalField F q)).integer) ∉
      IsLocalRing.maximalIdeal (valuation (LocalField F q)).integer)
    (ψ : Multiplicative (LocalField F q) →ₜ* ℂˣ) (hne : ψ.toMonoidHom ≠ 1) :
    Module.rank ℂ (RootEquivariantMaps
      (actualCanonicalImageRepresentation F ζ hζ q S P μ hμ)
      (KPLocalJacquetImage.root S.borel) ψ.toMonoidHom ℂ) ≤ 1 := by
  exact equivariant_rank_le_one_of_coinvariant_rank_le_one _ _ _
    (coinvariant_rank_le_one F ζ hζ q S P μ hμ ht ψ hne)

end DedekindZetaZeroFree.ExteriorWhittakerValues.ActualWhittaker

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.FiniteIntersectionCharacterAdjustment
section






open scoped NumberField Classical BigOperators NNReal
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.ProductPolarization
noncomputable section
set_option autoImplicit false
variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
attribute [local instance] KPAdelicCoverRestrictedProduct.localTopology localCoverTopology

namespace FiniteAdjustmentSupport

private theorem single_cont (v : KPHilbert.Place F) : Continuous (RestrictedProduct.mulSingle (KPGlobalCubicIdelePairing.U F) v) := by
  let S : Set (KPHilbert.Place F) := {v}ᶜ
  let t : LocalD F v → RestrictedProduct (LocalD F) (fun w => (KPGlobalCubicIdelePairing.U F w : Set (LocalD F w))) (Filter.principal S) :=
    fun l => ⟨Pi.mulSingle v l, by intro w hw; simp only [S, Set.mem_compl_iff, Set.mem_singleton_iff] at hw; simp [Pi.mulSingle_eq_of_ne hw, Subgroup.one_mem]⟩
  have ht : Continuous t := by
    apply RestrictedProduct.continuous_rng_of_principal.mpr
    apply continuous_pi
    intro w
    change Continuous (fun l : LocalD F v => Pi.mulSingle v l w)
    by_cases hw : w = v
    · subst w
      simp only [Pi.mulSingle_eq_same]
      exact continuous_id
    · simpa only [Pi.mulSingle_eq_of_ne hw] using (continuous_const : Continuous (fun _ : LocalD F v => (1 : LocalD F w)))
  have hS : Filter.cofinite ≤ Filter.principal S := by simp [S]
  exact (RestrictedProduct.continuous_inclusion hS).comp ht
theorem local_finite (v : KPHilbert.Place F) : Finite (LocalD F v) := by
  cases v with
  | inl w => letI := KPGlobalCubicIdelePairing.local_complex_trivial F w; infer_instance
  | inr q =>
    letI : ValuativeRel (q.adicCompletion F) := ClassFieldTheory.finitePlaceCompletionValuativeRel F q
    letI : IsNonarchimedeanLocalField (q.adicCompletion F) := ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField F q
    exact ClassFieldTheory.powerClassGroup_finite _ 3 (by norm_num)
theorem local_discrete (v : KPHilbert.Place F) : DiscreteTopology (LocalD F v) := by
  obtain ⟨e, he⟩ := KPGlobalCubicIdelePairing.restricted_cube_quotient F
  letI := KPGlobalCubicIdelePairing.hausdorff F
  letI : T2Space (KPGlobalCubicIdelePairing.RestrictedClasses F) := e.toHomeomorph.symm.isEmbedding.t2Space
  letI : T2Space (LocalD F v) := T2Space.of_injective_continuous
    (RestrictedProduct.mulSingle_injective (KPGlobalCubicIdelePairing.U F) v) (single_cont F v)
  letI := local_finite F v
  infer_instance
private theorem eventually_eq (P : CompatibleLocalData F ζ hζ) :
    ∀ᶠ v in Filter.cofinite, (P.localData v).L = KPGlobalCubicIdelePairing.U F v := by
  have hf := Filter.eventually_cofinite.mp P.unramified_almost_everywhere
  filter_upwards [(hf.image (Sum.inr : HeightOneSpectrum (𝓞 F) → KPHilbert.Place F)).compl_mem_cofinite] with v hv
  cases v with
  | inl w => exact P.complex_full w
  | inr q =>
    have hu : IsUnramified F ζ hζ q (P.localData (Sum.inr q)) := by
      by_contra h
      exact hv ⟨q, h, rfl⟩
    exact hu.2.1
private theorem restrictedM_compact_open (P : CompatibleLocalData F ζ hζ) :
    IsCompact (restrictedM F ζ hζ P : Set (KPGlobalCubicIdelePairing.RestrictedClasses F)) ∧
    IsOpen (restrictedM F ζ hζ P : Set (KPGlobalCubicIdelePairing.RestrictedClasses F)) := by
  letI : ∀ v, Finite (LocalD F v) := local_finite F
  letI : ∀ v, DiscreteTopology (LocalD F v) := local_discrete F
  let L := fun v => ((P.localData v).L : Set (LocalD F v))
  let U := fun v => (KPGlobalCubicIdelePairing.U F v : Set (LocalD F v))
  have hLU : ∀ᶠ v in Filter.cofinite, L v ⊆ U v := by
    filter_upwards [eventually_eq F ζ hζ P] with v hv
    change ((P.localData v).L : Set (LocalD F v)) ⊆ (KPGlobalCubicIdelePairing.U F v : Set (LocalD F v))
    rw [hv]
  have hUL : ∀ᶠ v in Filter.cofinite, U v ⊆ L v := by
    filter_upwards [eventually_eq F ζ hζ P] with v hv
    change (KPGlobalCubicIdelePairing.U F v : Set (LocalD F v)) ⊆ ((P.localData v).L : Set (LocalD F v))
    rw [hv]
  let f : RestrictedProduct (LocalD F) L Filter.cofinite → KPGlobalCubicIdelePairing.RestrictedClasses F :=
    RestrictedProduct.mapAlong (LocalD F) (LocalD F) id Filter.tendsto_id (fun _ => id) hLU
  let g : KPGlobalCubicIdelePairing.RestrictedClasses F → RestrictedProduct (LocalD F) L Filter.cofinite :=
    RestrictedProduct.mapAlong (LocalD F) (LocalD F) id Filter.tendsto_id (fun _ => id) hUL
  have hf : Continuous f := RestrictedProduct.mapAlong_continuous _ _ _ _ _ _ (fun _ => continuous_id)
  have hg : Continuous g := RestrictedProduct.mapAlong_continuous _ _ _ _ _ _ (fun _ => continuous_id)
  let t : (∀ v, (P.localData v).L) → RestrictedProduct (LocalD F) L Filter.cofinite :=
    RestrictedProduct.structureMap _ L Filter.cofinite
  have ht : Continuous t :=
    (RestrictedProduct.isOpenEmbedding_structureMap (fun v => isOpen_discrete (L v))).continuous
  have hrange : Set.range (f ∘ t) = (restrictedM F ζ hζ P : Set (KPGlobalCubicIdelePairing.RestrictedClasses F)) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact fun v => (y v).property
    · intro hx
      exact ⟨fun v => ⟨x v, hx v⟩, by ext v; rfl⟩
  have hcomp : IsCompact (restrictedM F ζ hζ P : Set (KPGlobalCubicIdelePairing.RestrictedClasses F)) := by
    rw [← hrange]
    exact isCompact_range (hf.comp ht)
  refine ⟨hcomp, ?_⟩
  exact (RestrictedProduct.isOpen_forall_mem (fun v => isOpen_discrete (L v))).preimage hg

theorem M_compact_open (P : CompatibleLocalData F ζ hζ) :
    IsCompact (M F ζ hζ P : Set (D F)) ∧ IsOpen (M F ζ hζ P : Set (D F)) := by
  obtain ⟨e, he⟩ := KPGlobalCubicIdelePairing.restricted_cube_quotient F
  have hset : (M F ζ hζ P : Set (D F)) =
      e ⁻¹' (restrictedM F ζ hζ P : Set (KPGlobalCubicIdelePairing.RestrictedClasses F)) := by
    ext x
    change KPGlobalCubicIdelePairing.classComparison F x ∈ restrictedM F ζ hζ P ↔
      e x ∈ restrictedM F ζ hζ P
    rw [he]
  rw [hset]
  exact ⟨e.toHomeomorph.isCompact_preimage.mpr (restrictedM_compact_open F ζ hζ P).1,
    (restrictedM_compact_open F ζ hζ P).2.preimage e.continuous⟩

theorem J_finite (P : CompatibleLocalData F ζ hζ) : Finite (J F ζ hζ P) := by
  letI := KPGlobalCubicIdelePairing.hausdorff F
  letI := KPGlobalPrincipalCubicLagrangian.principal_discrete F ζ hζ
  have hA : IsClosed (KPGlobalPrincipalCubicLagrangian.A F : Set (D F)) :=
    Subgroup.isClosed_of_discreteTopology
  have hJ : IsCompact (J F ζ hζ P : Set (D F)) :=
    ((M_compact_open F ζ hζ P).1.inter_left hA)
  have hd : IsDiscrete (J F ζ hζ P : Set (D F)) :=
    (show IsDiscrete (KPGlobalPrincipalCubicLagrangian.A F : Set (D F)) from
      isDiscrete_iff_discreteTopology.mpr inferInstance).mono inf_le_left
  exact (hJ.finite hd).to_subtype

theorem exists_finite_coordinate_injection (P : CompatibleLocalData F ζ hζ) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 F)),
      Function.Injective (fun j : J F ζ hζ P =>
        fun q : S => KPGlobalCubicIdelePairing.classComparison F j.val (Sum.inr q.val)) := by
  classical
  letI := J_finite F ζ hζ P
  obtain ⟨e, he⟩ := KPGlobalCubicIdelePairing.restricted_cube_quotient F
  have hsep (x y : J F ζ hζ P) (hne : x ≠ y) :
      ∃ q : HeightOneSpectrum (𝓞 F),
        KPGlobalCubicIdelePairing.classComparison F x.val (Sum.inr q) ≠
          KPGlobalCubicIdelePairing.classComparison F y.val (Sum.inr q) := by
    by_contra! h
    apply hne
    apply Subtype.ext
    apply e.injective
    rw [he, he]
    ext v
    cases v with
    | inl w =>
      letI := KPGlobalCubicIdelePairing.local_complex_trivial F w
      exact Subsingleton.elim _ _
    | inr q => exact h q
  let T := {p : J F ζ hζ P × J F ζ hζ P // p.1 ≠ p.2}
  let f : T → HeightOneSpectrum (𝓞 F) := fun p => Classical.choose (hsep p.val.1 p.val.2 p.property)
  have hf (p : T) := Classical.choose_spec (hsep p.val.1 p.val.2 p.property)
  let S := (Set.finite_range f).toFinset
  refine ⟨S, ?_⟩
  intro x y hxy
  by_contra hne
  let p : T := ⟨(x, y), hne⟩
  have hmem : f p ∈ S := by simp only [S, Set.Finite.mem_toFinset]; exact ⟨p, rfl⟩
  exact hf p (congrFun hxy ⟨f p, hmem⟩)

theorem adjustedLocalValue_outside (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) (q : HeightOneSpectrum (𝓞 F)) (hq : q ∉ T.S)
    (b : localPreimage F ζ hζ (Sum.inr q) (P.localData (Sum.inr q)).L) :
    adjustedLocalValue F ζ hζ P T (Sum.inr q) b = (P.localData (Sum.inr q)).lambda b := by
  simp [adjustedLocalValue, T.outside_unchanged q hq]

private theorem rawCoordinate_val (P : CompatibleLocalData F ζ hζ)
    (x : rawB F ζ hζ P) (v : KPHilbert.Place F) :
    (rawCoordinate F ζ hζ P x v).val.val =
      KPPGLLocalCover.coverQuotient F ζ hζ v (x.val v) :=
  Classical.choose_spec (raw_coordinate_mem F ζ hζ P x v)

private theorem rawCoordinate_one (P : CompatibleLocalData F ζ hζ)
    (v : KPHilbert.Place F) : rawCoordinate F ζ hζ P 1 v = 1 := by
  apply Subtype.ext
  apply Subtype.ext
  simpa using rawCoordinate_val F ζ hζ P 1 v

private theorem rawCoordinate_mul (P : CompatibleLocalData F ζ hζ)
    (x y : rawB F ζ hζ P) (v : KPHilbert.Place F) :
    rawCoordinate F ζ hζ P (x * y) v =
      rawCoordinate F ζ hζ P x v * rawCoordinate F ζ hζ P y v := by
  apply Subtype.ext
  apply Subtype.ext
  change (rawCoordinate F ζ hζ P (x * y) v).val.val =
    (rawCoordinate F ζ hζ P x v).val.val * (rawCoordinate F ζ hζ P y v).val.val
  rw [rawCoordinate_val, rawCoordinate_val, rawCoordinate_val]
  exact map_mul _ _ _

private theorem adjustedLocalValue_one (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) (v : KPHilbert.Place F) :
    adjustedLocalValue F ζ hζ P T v 1 = 1 := by
  have h : (⟨localProjection F ζ hζ v (1 : localPreimage F ζ hζ v (P.localData v).L).val,
      (1 : localPreimage F ζ hζ v (P.localData v).L).property⟩ : (P.localData v).L) = 1 := by
    apply Subtype.ext
    exact map_one _
  simp only [adjustedLocalValue, map_one, one_mul, h]

private theorem adjustedLocalValue_mul (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) (v : KPHilbert.Place F)
    (b c : localPreimage F ζ hζ v (P.localData v).L) :
    adjustedLocalValue F ζ hζ P T v (b * c) =
      adjustedLocalValue F ζ hζ P T v b * adjustedLocalValue F ζ hζ P T v c := by
  unfold adjustedLocalValue
  rw [map_mul]
  have h : (⟨localProjection F ζ hζ v (b * c).val, (b * c).property⟩ :
      (P.localData v).L) =
      ⟨localProjection F ζ hζ v b.val, b.property⟩ *
        ⟨localProjection F ζ hζ v c.val, c.property⟩ := by
    apply Subtype.ext
    exact map_mul _ _ _
  rw [h, map_mul]
  ac_rfl

theorem rawProduct_finiteSupport (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) (x : rawB F ζ hζ P) :
    Function.HasFiniteMulSupport
      (fun v => adjustedLocalValue F ζ hζ P T v (rawCoordinate F ζ hζ P x v)) := by
  have hx : ∀ᶠ q in Filter.cofinite,
      x.val (Sum.inr q) ∈ KPAdelicCoverRestrictedProduct.compact F ζ hζ (Sum.inr q) :=
    Filter.eventually_cofinite.mpr
      ((Filter.eventually_cofinite.mp x.val.property).preimage Sum.inr_injective.injOn)
  have hS : ∀ᶠ q in Filter.cofinite, q ∉ T.S := by
    apply Filter.eventually_cofinite.mpr
    simpa using T.S.finite_toSet
  have hg : ∀ᶠ q in Filter.cofinite,
      adjustedLocalValue F ζ hζ P T (Sum.inr q) (rawCoordinate F ζ hζ P x (Sum.inr q)) = 1 := by
    filter_upwards [hx, P.unramified_almost_everywhere, hS] with q hq hu hS
    rw [adjustedLocalValue_outside F ζ hζ P T q hS]
    apply hu.2.2
    rw [rawCoordinate_val]
    exact Subgroup.mem_map.mpr ⟨x.val (Sum.inr q), hq, rfl⟩
  have hf := Filter.eventually_cofinite.mp hg
  apply Set.Finite.subset ((Set.finite_range (Sum.inl : InfinitePlace F → KPHilbert.Place F)).union
    (hf.image (Sum.inr : HeightOneSpectrum (𝓞 F) → KPHilbert.Place F)))
  intro v hv
  cases v with
  | inl w => exact Or.inl ⟨w, rfl⟩
  | inr q => exact Or.inr ⟨q, hv, rfl⟩

 theorem rawProduct_one (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) : rawProduct F ζ hζ P T 1 = 1 := by
  simp only [rawProduct, rawCoordinate_one, adjustedLocalValue_one, finprod_one]

 theorem rawProduct_mul (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) (x y : rawB F ζ hζ P) :
    rawProduct F ζ hζ P T (x * y) =
      rawProduct F ζ hζ P T x * rawProduct F ζ hζ P T y := by
  unfold rawProduct
  simp only [rawCoordinate_mul, adjustedLocalValue_mul]
  exact finprod_mul_distrib (rawProduct_finiteSupport F ζ hζ P T x)
    (rawProduct_finiteSupport F ζ hζ P T y)

 def rawProductHom (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) : rawB F ζ hζ P →* ℂˣ where
  toFun := rawProduct F ζ hζ P T
  map_one' := rawProduct_one F ζ hζ P T
  map_mul' := rawProduct_mul F ζ hζ P T

theorem rawProduct_continuous (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) : Continuous (rawProduct F ζ hζ P T) := by
  exact (product_topology F ζ hζ P T).1

private theorem localValue_central (v : KPHilbert.Place F) (e : rootsOfUnity 3 F) :
    KPGlobalCenterRationalCharacter.localValue F ζ hζ v
      (KPLocalCover.centralInjection F ζ hζ v e) =
        KPGlobalTorusFunctionData.iota F ζ hζ e := by
  have hu : IsUnit ((KPLocalCover.centralInjection F ζ hζ v e).g 0 0) ∧
      IsUnit ((KPLocalCover.centralInjection F ζ hζ v e).g 1 1) := by
    constructor <;> exact isUnit_one
  rw [KPGlobalCenterRationalCharacter.localValue, dif_pos hu]
  have h1 : hu.1.unit = 1 := Units.ext hu.1.unit_spec
  have h2 : hu.2.unit = 1 := Units.ext hu.2.unit_spec
  simp only [h1, h2, inv_one, mul_one]
  have ha : KPGlobalCenterRationalCharacter.localAbs F v 1 = 1 := by
    cases v <;> simp [KPGlobalCenterRationalCharacter.localAbs]
  have hm : Units.mk0 (KPGlobalCenterRationalCharacter.localAbs F v 1)
    (ne_of_gt (KPGlobalCenterRationalCharacter.localAbs_pos F v 1)) = 1 := Units.ext ha
  simp only [hm, map_one, mul_one]
  rfl

private theorem rawCoordinate_central_projection (P : CompatibleLocalData F ζ hζ)
    (x : rawB F ζ hζ P) (v : KPHilbert.Place F) (e : rootsOfUnity 3 F)
    (hx : x.val v = KPLocalCover.centralInjection F ζ hζ v e) :
    localProjection F ζ hζ v (rawCoordinate F ζ hζ P x v).val = 1 := by
  have hq : KPPGLLocalCover.projection F ζ hζ v
      (rawCoordinate F ζ hζ P x v).val.val = 1 := by
    rw [rawCoordinate_val, hx, KPPGLLocalCover.projection_coverQuotient]
    simp
  have hr : localRatioValue F ζ hζ v (rawCoordinate F ζ hζ P x v).val = 1 := by
    symm
    apply localRatioValue_eq F ζ hζ v
    simpa using hq.symm
  change KPGlobalCubicIdelePairing.localClass F v
    (localRatioValue F ζ hζ v (rawCoordinate F ζ hζ P x v).val) = 1
  rw [hr, map_one]

theorem rawProduct_productOne (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) (x : rawB F ζ hζ P)
    (hx : x.val ∈ KPAdelicCoverRestrictedProduct.M F ζ hζ) :
    rawProduct F ζ hζ P T x = 1 := by
  obtain ⟨e, he, hex⟩ := Subgroup.mem_map.mp hx
  have he1 : KPAdelicCoverRestrictedProduct.centralProduct F e = 1 := he
  have hval : ∀ v, adjustedLocalValue F ζ hζ P T v (rawCoordinate F ζ hζ P x v) =
      KPGlobalTorusFunctionData.iota F ζ hζ (e v) := by
    intro v
    have hxv : x.val v = KPLocalCover.centralInjection F ζ hζ v (e v) :=
      congrArg (fun a : KPGlobalCenterRationalCharacter.Raw F ζ hζ => a v) hex.symm
    have hp := rawCoordinate_central_projection F ζ hζ P x v (e v) hxv
    let z : localCenter F ζ hζ v := ⟨(rawCoordinate F ζ hζ P x v).val, hp⟩
    have hz : (rawCoordinate F ζ hζ P x v).val = z.val := rfl
    have hchi : (⟨localProjection F ζ hζ v (rawCoordinate F ζ hζ P x v).val,
        (rawCoordinate F ζ hζ P x v).property⟩ : (P.localData v).L) = 1 :=
      Subtype.ext hp
    unfold adjustedLocalValue
    rw [hchi, map_one, mul_one, (P.localData v).extends_center _ z hz]
    rw [localOmega_raw_formula F ζ hζ v z
      (KPLocalCover.centralInjection F ζ hζ v (e v))
      (by exact hxv ▸ (rawCoordinate_val F ζ hζ P x v).symm)]
    exact localValue_central F ζ hζ v (e v)
  unfold rawProduct
  simp only [hval]
  rw [← (KPGlobalTorusFunctionData.iota F ζ hζ).map_finprod
    (KPAdelicCoverRestrictedProduct.centralTuples_finiteSupport F e)]
  change KPGlobalTorusFunctionData.iota F ζ hζ
    (KPAdelicCoverRestrictedProduct.centralProduct F e) = 1
  rw [he1, map_one]

theorem rawProduct_splitScalar (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) (u : KPGlobalCenterRationalCharacter.Ideles F)
    (x : rawB F ζ hζ P) (hx : x.val = KPAdelicCoverRestrictedProduct.scalarTuple F ζ hζ u) :
    rawProduct F ζ hζ P T x = 1 := by
  unfold rawProduct
  have hval : ∀ v, adjustedLocalValue F ζ hζ P T v (rawCoordinate F ζ hζ P x v) = 1 := by
    intro v
    have hq : KPPGLLocalCover.coverQuotient F ζ hζ v (x.val v) = 1 := by
      rw [hx]
      apply (QuotientGroup.eq_one_iff _).mpr
      exact ⟨Units.map (KPAdelicCoverRestrictedProduct.adeleEval F v) u, rfl⟩
    have hc : rawCoordinate F ζ hζ P x v = 1 := by
      apply Subtype.ext
      apply Subtype.ext
      exact (rawCoordinate_val F ζ hζ P x v).trans hq
    rw [hc]
    exact adjustedLocalValue_one F ζ hζ P T v
  simp only [hval, finprod_one]

private theorem scalarTuple_mem_rawB (P : CompatibleLocalData F ζ hζ)
    (u : KPGlobalCenterRationalCharacter.Ideles F) :
    KPAdelicCoverRestrictedProduct.scalarTuple F ζ hζ u ∈ rawB F ζ hζ P := by
  change KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
    (KPAdelicCoverRestrictedProduct.scalarHom F ζ hζ u) ∈
      (B F ζ hζ P).map (E F ζ hζ).subtype
  have h : KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.scalarHom F ζ hζ u) = 1 := by
    apply (QuotientGroup.eq_one_iff _).mpr
    exact ⟨u, rfl⟩
  rw [h]
  exact Subgroup.one_mem _

private theorem rawProduct_kernel (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) (x : rawB F ζ hζ P)
    (hx : KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ x.val) = 1) :
    rawProduct F ζ hζ P T x = 1 := by
  obtain ⟨u, hu⟩ := (QuotientGroup.eq_one_iff _).mp hx
  let s : rawB F ζ hζ P := ⟨KPAdelicCoverRestrictedProduct.scalarTuple F ζ hζ u,
    scalarTuple_mem_rawB F ζ hζ P u⟩
  have hs : rawProduct F ζ hζ P T s = 1 :=
    rawProduct_splitScalar F ζ hζ P T u s rfl
  have hm : (x * s⁻¹).val ∈ KPAdelicCoverRestrictedProduct.M F ζ hζ := by
    apply (QuotientGroup.eq_one_iff _).mp
    change KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ (x.val * s.val⁻¹) = 1
    rw [map_mul, map_inv]
    change KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ x.val *
      (KPAdelicCoverRestrictedProduct.scalarHom F ζ hζ u)⁻¹ = 1
    rw [hu, mul_inv_cancel]
  have hprod := rawProduct_productOne F ζ hζ P T (x * s⁻¹) hm
  change rawProductHom F ζ hζ P T (x * s⁻¹) = 1 at hprod
  rw [map_mul, map_inv] at hprod
  change rawProductHom F ζ hζ P T s = 1 at hs
  change rawProductHom F ζ hζ P T x = 1
  simpa only [hs, inv_one, mul_one] using hprod

private theorem rawProduct_independent (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) (x y : rawB F ζ hζ P)
    (hxy : KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ x.val) =
      KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ y.val)) :
    rawProduct F ζ hζ P T x = rawProduct F ζ hζ P T y := by
  have hk : KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ (x * y⁻¹).val) = 1 := by
    change KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ (x.val * y.val⁻¹)) = 1
    rw [map_mul, map_inv, map_mul, map_inv, hxy, mul_inv_cancel]
  have h := rawProduct_kernel F ζ hζ P T (x * y⁻¹) hk
  change rawProductHom F ζ hζ P T (x * y⁻¹) = 1 at h
  rw [map_mul, map_inv, mul_inv_eq_one] at h
  exact h

theorem B_has_raw_lift (P : CompatibleLocalData F ζ hζ) (b : B F ζ hζ P) :
    ∃ x : rawB F ζ hζ P,
      KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ x.val) = b.val.val := by
  obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective
    (KPAdelicCoverRestrictedProduct.splitScalarSubgroup F ζ hζ) b.val.val
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective
    (KPAdelicCoverRestrictedProduct.M F ζ hζ) y
  have h : KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ x) = b.val.val :=
    (congrArg (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ) hx).trans hy
  refine ⟨⟨x, ?_⟩, h⟩
  change KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
    (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ x) ∈
      (B F ζ hζ P).map (E F ζ hζ).subtype
  rw [h]
  exact Subgroup.mem_map.mpr ⟨b.val, b.property, rfl⟩

def lambdaValue (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) (b : B F ζ hζ P) : ℂˣ :=
  rawProduct F ζ hζ P T (Classical.choose (B_has_raw_lift F ζ hζ P b))

theorem lambdaValue_raw_formula (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) (b : B F ζ hζ P) (x : rawB F ζ hζ P)
    (hx : KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ x.val) = b.val.val) :
    lambdaValue F ζ hζ P T b = rawProduct F ζ hζ P T x := by
  apply rawProduct_independent F ζ hζ P T
  exact (Classical.choose_spec (B_has_raw_lift F ζ hζ P b)).trans hx.symm

theorem lambdaValue_one (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) : lambdaValue F ζ hζ P T 1 = 1 := by
  rw [lambdaValue_raw_formula F ζ hζ P T 1 1 (by simp)]
  exact rawProduct_one F ζ hζ P T

theorem lambdaValue_mul (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) (b c : B F ζ hζ P) :
    lambdaValue F ζ hζ P T (b * c) =
      lambdaValue F ζ hζ P T b * lambdaValue F ζ hζ P T c := by
  obtain ⟨x, hx⟩ := B_has_raw_lift F ζ hζ P b
  obtain ⟨y, hy⟩ := B_has_raw_lift F ζ hζ P c
  have hxy : KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ (x * y).val) = (b * c).val.val := by
    change KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
      (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ (x.val * y.val)) = b.val.val * c.val.val
    rw [map_mul, map_mul, hx, hy]
  rw [lambdaValue_raw_formula F ζ hζ P T (b * c) (x * y) hxy,
    lambdaValue_raw_formula F ζ hζ P T b x hx,
    lambdaValue_raw_formula F ζ hζ P T c y hy]
  exact rawProduct_mul F ζ hζ P T x y

theorem lambdaValue_continuous (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) : Continuous (lambdaValue F ζ hζ P T) := by
  have hq := (product_topology F ζ hζ P T).2
  apply hq.continuous_iff.mpr
  have heq : (lambdaValue F ζ hζ P T) ∘ rawProjection F ζ hζ P =
      rawProduct F ζ hζ P T := by
    funext x
    exact lambdaValue_raw_formula F ζ hζ P T _ x rfl
  exact heq.symm ▸ rawProduct_continuous F ζ hζ P T

def lambdaB (P : CompatibleLocalData F ζ hζ)
    (T : FiniteAdjustment F ζ hζ P) : B F ζ hζ P →ₜ* ℂˣ where
  toFun := lambdaValue F ζ hζ P T
  map_one' := lambdaValue_one F ζ hζ P T
  map_mul' := lambdaValue_mul F ζ hζ P T
  continuous_toFun := lambdaValue_continuous F ζ hζ P T

end FiniteAdjustmentSupport

namespace FiniteAdjustmentSupport

theorem diagonal_formula (t : KPGlobalTorusFunctionData.ordinaryTorus F) :
    KPGlobalCubicIdelePairing.diagonalPGL F (KPGlobalTorusFunctionData.torusRatio F t) = t.val := by
  let A := Classical.choose t.property
  have hA : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F) A = t.val ∧
      A 1 0 = 0 ∧ A 0 1 = 0 := Classical.choose_spec t.property
  let u := (KPGlobalTorusFunctionData.diagonal_entries_units F A hA.2.1 hA.2.2).1.unit
  let w := (KPGlobalTorusFunctionData.diagonal_entries_units F A hA.2.1 hA.2.2).2.unit
  have hu : (u : KPAdelicCoverRestrictedProduct.Adeles F) = A 0 0 := IsUnit.unit_spec _
  have hw : (w : KPAdelicCoverRestrictedProduct.Adeles F) = A 1 1 := IsUnit.unit_spec _
  have heq : A = KPGlobalCubicIdelePairing.diagonalHom F (u * w⁻¹) *
      Matrix.GeneralLinearGroup.scalar (Fin 2) w := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [KPGlobalCubicIdelePairing.diagonalHom, KPGlobalCubicIdelePairing.diagonalMatrix,
        Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar, hu, hA.2.1, hA.2.2]
    exact hw.symm
  change QuotientGroup.mk' _ (KPGlobalCubicIdelePairing.diagonalHom F (u * w⁻¹)) = t.val
  rw [← hA.1, heq]
  have hs : QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F)
      (Matrix.GeneralLinearGroup.scalar (Fin 2) w) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨w, rfl⟩
  rw [(QuotientGroup.mk' (KPAdelicCoverRestrictedProduct.scalarSubgroup F)).map_mul, hs, mul_one]
 def torusPullbackBridge : E F ζ hζ →* KPGlobalCubicIdelePairing.E F ζ hζ where
  toFun e := ⟨(e.val, KPGlobalTorusFunctionData.p F ζ hζ e),
    (diagonal_formula F ⟨_, e.property⟩).symm⟩
  map_one' := by apply Subtype.ext; exact Prod.ext rfl (map_one _)
  map_mul' x y := by apply Subtype.ext; exact Prod.ext rfl (map_mul _ _ _)

private theorem torusPullbackBridge_injective :
    Function.Injective (torusPullbackBridge F ζ hζ) := by
  intro x y h
  exact Subtype.ext (congrArg (fun t : KPGlobalCubicIdelePairing.E F ζ hζ => t.val.1) h)

private theorem commute_iff_beta (x y : E F ζ hζ) :
    Commute x y ↔ KPGlobalCubicIdelePairing.beta3 F ζ hζ
      (pD F ζ hζ x) (pD F ζ hζ y) = 1 := by
  have h := KPGlobalCubicIdelePairing.commutator_annihilators F ζ hζ
    (torusPullbackBridge F ζ hζ x) (torusPullbackBridge F ζ hζ y)
  constructor
  · intro hc
    exact h.mp (hc.map (torusPullbackBridge F ζ hζ))
  · intro hb
    apply torusPullbackBridge_injective F ζ hζ
    simpa only [map_mul] using (h.mpr hb).eq

def baseEval (v : KPHilbert.Place F) :
    KPAdelicCoverRestrictedProduct.AdelicPGL2 F →* KPPGLLocalCover.LocalPGL2 F v :=
  QuotientGroup.lift _ ((KPPGLLocalCover.baseQuotient F v).comp
    (KPAdelicCoverRestrictedProduct.matrixEval F v)) (by
      rintro a ⟨w, rfl⟩
      change KPPGLLocalCover.baseQuotient F v
        (KPAdelicCoverRestrictedProduct.matrixEval F v (Matrix.GeneralLinearGroup.scalar (Fin 2) w)) = 1
      apply (QuotientGroup.eq_one_iff _).mpr
      refine ⟨KPGlobalCubicIdelePairing.ideleEval F v w, ?_⟩
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [KPScalarSplitCentral.scalarMatrix, KPAdelicCoverRestrictedProduct.matrixEval,
          Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar, KPGlobalCubicIdelePairing.ideleEval])
theorem eval_diagonal (v : KPHilbert.Place F) (y : KPGlobalCubicIdelePairing.Ideles F) :
    baseEval F v (KPGlobalCubicIdelePairing.diagonalPGL F y) =
      KPPGLLocalCover.baseQuotient F v (diagonalHom F v (KPGlobalCubicIdelePairing.ideleEval F v y)) := by
  change KPPGLLocalCover.baseQuotient F v
    (KPAdelicCoverRestrictedProduct.matrixEval F v (KPGlobalCubicIdelePairing.diagonalHom F y)) = _
  apply congrArg (KPPGLLocalCover.baseQuotient F v)
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [KPAdelicCoverRestrictedProduct.matrixEval, KPGlobalCubicIdelePairing.diagonalHom,
      KPGlobalCubicIdelePairing.diagonalMatrix, diagonalHom, KubotaRankTwo.coe_d,
      KPGlobalCubicIdelePairing.ideleEval]

def trivialAdjustment (P : CompatibleLocalData F ζ hζ) :
    FiniteAdjustment F ζ hζ P where
  S := ∅
  chi := fun _ => 1
  unitary := by intros; simp
  complex_unchanged := by intros; rfl
  outside_unchanged := by intros; rfl

theorem rawProjection_coord (P : CompatibleLocalData F ζ hζ)
    (x : rawB F ζ hζ P) (v : KPHilbert.Place F) :
    localProjection F ζ hζ v (rawCoordinate F ζ hζ P x v).val =
      KPGlobalCubicIdelePairing.classComparison F
        (pD F ζ hζ (rawProjection F ζ hζ P x).val) v := by
  let e : E F ζ hζ := (rawProjection F ζ hζ P x).val
  have hproj : KPAdelicCoverRestrictedProduct.pglProjection F ζ hζ e.val =
      KPGlobalCubicIdelePairing.diagonalPGL F (KPGlobalTorusFunctionData.p F ζ hζ e) :=
    (diagonal_formula F ⟨_, e.property⟩).symm
  have hlocal : KPPGLLocalCover.projection F ζ hζ v
      (rawCoordinate F ζ hζ P x v).val.val =
      KPPGLLocalCover.baseQuotient F v (diagonalHom F v
        (KPGlobalCubicIdelePairing.ideleEval F v (KPGlobalTorusFunctionData.p F ζ hζ e))) := by
    have h := congrArg (baseEval F v) hproj
    rw [eval_diagonal] at h
    change KPPGLLocalCover.baseQuotient F v
      (KPAdelicCoverRestrictedProduct.matrixEval F v
        (KPAdelicCoverRestrictedProduct.restrictedProjection F ζ hζ x.val)) = _ at h
    rw [KPAdelicCoverRestrictedProduct.restrictedProjection_eval] at h
    rw [rawCoordinate_val]
    exact h
  have hr := (localRatioValue_eq F ζ hζ v hlocal.symm).symm
  change KPGlobalCubicIdelePairing.localClass F v
    (localRatioValue F ζ hζ v (rawCoordinate F ζ hζ P x v).val) = _
  rw [hr]
  rfl

theorem pD_one_center (e : E F ζ hζ) (he : pD F ζ hζ e = 1) :
    e ∈ KPGlobalCenterRationalCharacter.Z F ζ hζ := by
  apply Subgroup.mem_center_iff.mpr
  intro y
  apply (commute_iff_beta F ζ hζ y e).mpr
  rw [he]
  have h := (KPGlobalCubicIdelePairing.beta3_bilinear F ζ hζ).2.1 (pD F ζ hζ y) 1 1
  simpa only [one_mul, mul_eq_left] using h.symm

private theorem adjustment_product (P : CompatibleLocalData F ζ hζ)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (ψ : ((q : S) → (P.localData (Sum.inr q.val)).L) →* ℂˣ) :
    ∃ T : FiniteAdjustment F ζ hζ P,
      ∀ x : rawB F ζ hζ P,
        rawProduct F ζ hζ P T x =
          rawProduct F ζ hζ P (trivialAdjustment F ζ hζ P) x *
            ψ (fun q => ⟨localProjection F ζ hζ (Sum.inr q.val)
              (rawCoordinate F ζ hζ P x (Sum.inr q.val)).val,
                (rawCoordinate F ζ hζ P x (Sum.inr q.val)).property⟩) := by
  classical
  let chi (v : KPHilbert.Place F) : (P.localData v).L →* ℂˣ :=
    match v with
    | Sum.inl _ => 1
    | Sum.inr q => if h : q ∈ S then
        ψ.comp (MonoidHom.mulSingle (fun q : S => (P.localData (Sum.inr q.val)).L) ⟨q, h⟩)
      else 1
  letI : ∀ v, DiscreteTopology (LocalD F v) := local_discrete F
  let T : FiniteAdjustment F ζ hζ P := {
    S := S
    chi := fun v => { toMonoidHom := chi v, continuous_toFun := continuous_of_discreteTopology }
    unitary := by
      intro v x
      letI : Finite (LocalD F v) := local_finite F v
      exact ((Units.coeHom ℂ).comp (chi v) |>.isOfFinOrder
        (isOfFinOrder_of_finite x)).norm_eq_one
    complex_unchanged := by intro w; rfl
    outside_unchanged := by intro q hq; ext x; change (chi (Sum.inr q) x : ℂ) = 1; simp [chi, hq] }
  refine ⟨T, ?_⟩
  intro x
  let c (v : KPHilbert.Place F) := T.chi v
    ⟨localProjection F ζ hζ v (rawCoordinate F ζ hζ P x v).val,
      (rawCoordinate F ζ hζ P x v).property⟩
  have hc : Function.mulSupport c ⊆ (S.image Sum.inr : Finset (KPHilbert.Place F)) := by
    intro v hv
    cases v with
    | inl w => exact (hv rfl).elim
    | inr q =>
      have hq : q ∈ S := by
        by_contra hq
        exact hv (by change chi (Sum.inr q) _ = 1; simp [chi, hq])
      exact Finset.mem_image.mpr ⟨q, hq, rfl⟩
  have hcf : Function.HasFiniteMulSupport c := (S.image Sum.inr).finite_toSet.subset hc
  have hprod : (∏ᶠ v, c v) = ψ (fun q =>
      ⟨localProjection F ζ hζ (Sum.inr q.val)
        (rawCoordinate F ζ hζ P x (Sum.inr q.val)).val,
          (rawCoordinate F ζ hζ P x (Sum.inr q.val)).property⟩) := by
    rw [finprod_eq_prod_of_mulSupport_subset c hc,
      Finset.prod_image (by intro a ha b hb h; exact Sum.inr_injective h)]
    rw [← Finset.prod_coe_sort]
    simp only [c, T, chi, dif_pos (Subtype.property _)]
    change (∏ q : S, ψ (Pi.mulSingle q
      (⟨localProjection F ζ hζ (Sum.inr q.val)
        (rawCoordinate F ζ hζ P x (Sum.inr q.val)).val,
          (rawCoordinate F ζ hζ P x (Sum.inr q.val)).property⟩ :
            (P.localData (Sum.inr q.val)).L))) = _
    rw [← map_prod, Finset.univ_prod_mulSingle]
  have hi := rawProduct_finiteSupport F ζ hζ P (trivialAdjustment F ζ hζ P) x
  change (∏ᶠ v, (P.localData v).lambda (rawCoordinate F ζ hζ P x v) * c v) = _
  have hi' : Function.HasFiniteMulSupport
      (fun v => (P.localData v).lambda (rawCoordinate F ζ hζ P x v)) := by
    simpa [adjustedLocalValue, trivialAdjustment] using hi
  rw [finprod_mul_distrib hi' hcf, hprod]
  congr 1
  simp [rawProduct, adjustedLocalValue, trivialAdjustment]

end FiniteAdjustmentSupport

theorem finite_intersection_adjustment (P : CompatibleLocalData F ζ hζ) :
    ∃ T : FiniteAdjustment F ζ hζ P,
      ∀ (x : rawB F ζ hζ P) (r : KPGlobalCenterRationalCharacter.R F ζ hζ),
        KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
          (KPAdelicCoverRestrictedProduct.amalgamation F ζ hζ x.val) = r.val.val →
        rawProduct F ζ hζ P T x = KPGlobalCenterRationalCharacter.lambdaR F ζ hζ r := by
  classical
  let T₀ := FiniteAdjustmentSupport.trivialAdjustment F ζ hζ P
  let H := KPGlobalCenterRationalCharacter.R F ζ hζ ⊓ B F ζ hζ P
  let b : H →* B F ζ hζ P := (Subgroup.inclusion inf_le_right)
  let r : H →* KPGlobalCenterRationalCharacter.R F ζ hζ := (Subgroup.inclusion inf_le_left)
  let δ : H →* ℂˣ :=
    (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ).toMonoidHom.comp r /
      (FiniteAdjustmentSupport.lambdaB F ζ hζ P T₀).toMonoidHom.comp b
  obtain ⟨S, hS⟩ := FiniteAdjustmentSupport.exists_finite_coordinate_injection F ζ hζ P
  let V := (q : S) → (P.localData (Sum.inr q.val)).L
  let f : H →* V := MonoidHom.pi (fun q =>
    { toFun := fun h => ⟨KPGlobalCubicIdelePairing.classComparison F
        (pD F ζ hζ h.val) (Sum.inr q.val), h.property.2 (Sum.inr q.val)⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := by intro x y; apply Subtype.ext; simp })
  have hk : f.ker ≤ δ.ker := by
    intro h hh
    have hj : pD F ζ hζ h.val ∈ J F ζ hζ P := by
      refine ⟨?_, h.property.2⟩
      have hr := h.property.1
      rw [KPGlobalCenterRationalCharacter.R_eq_principal_preimage F ζ hζ] at hr
      exact hr
    have hd : pD F ζ hζ h.val = 1 := by
      have hj1 : (⟨_, hj⟩ : J F ζ hζ P) = 1 := hS (by
        funext q
        have hq := congrArg Subtype.val (congrFun (show f h = 1 from hh) q)
        change KPGlobalCubicIdelePairing.classComparison F (pD F ζ hζ h.val)
          (Sum.inr q.val) = 1 at hq
        simpa using hq)
      exact congrArg Subtype.val hj1
    have hz := FiniteAdjustmentSupport.pD_one_center F ζ hζ h.val hd
    let z : KPGlobalCenterRationalCharacter.Z F ζ hζ := ⟨h.val, hz⟩
    have hb : FiniteAdjustmentSupport.lambdaB F ζ hζ P T₀ (b h) =
        KPGlobalCenterRationalCharacter.omegaA F ζ hζ z := by
      apply (product_character_values F ζ hζ P T₀
        (FiniteAdjustmentSupport.lambdaValue F ζ hζ P T₀)
        (FiniteAdjustmentSupport.lambdaValue_raw_formula F ζ hζ P T₀)).1 (b h) z rfl
    have hr : KPGlobalCenterRationalCharacter.lambdaR F ζ hζ (r h) =
        KPGlobalCenterRationalCharacter.omegaA F ζ hζ z := by
      exact KPGlobalCenterRationalCharacter.lambdaR_formula F ζ hζ (r h) 1 z (by simp [z, r])
    change KPGlobalCenterRationalCharacter.lambdaR F ζ hζ (r h) /
      FiniteAdjustmentSupport.lambdaB F ζ hζ P T₀ (b h) = 1
    rw [hr, hb, div_self']
  let d : f.range →* ℂˣ := f.rangeRestrict.liftOfSurjective
    f.rangeRestrict_surjective ⟨δ, by simpa using hk⟩
  letI : ∀ v, Finite (LocalD F v) := FiniteAdjustmentSupport.local_finite F
  obtain ⟨ψ, hψ⟩ := MonoidHom.domRestrict_surjective ℂ f.range d
  have hψf (h : H) : ψ (f h) = δ h := by
    change ψ (f.rangeRestrict h).val = δ h
    have hh := DFunLike.congr_fun hψ (f.rangeRestrict h)
    change ψ (f.rangeRestrict h).val = d (f.rangeRestrict h) at hh
    rw [hh]
    exact MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  obtain ⟨T, hT⟩ := FiniteAdjustmentSupport.adjustment_product F ζ hζ P S ψ
  refine ⟨T, ?_⟩
  intro x rr hx
  let bb := rawProjection F ζ hζ P x
  have he : bb.val = rr.val := Subtype.ext hx
  let h : H := ⟨rr.val, rr.property, he ▸ bb.property⟩
  have hc : (fun q : S =>
      (⟨localProjection F ζ hζ (Sum.inr q.val)
        (rawCoordinate F ζ hζ P x (Sum.inr q.val)).val,
          (rawCoordinate F ζ hζ P x (Sum.inr q.val)).property⟩ :
            (P.localData (Sum.inr q.val)).L)) = f h := by
    funext q
    apply Subtype.ext
    change localProjection F ζ hζ (Sum.inr q.val)
      (rawCoordinate F ζ hζ P x (Sum.inr q.val)).val =
        KPGlobalCubicIdelePairing.classComparison F (pD F ζ hζ h.val) (Sum.inr q.val)
    rw [FiniteAdjustmentSupport.rawProjection_coord]
    change KPGlobalCubicIdelePairing.classComparison F (pD F ζ hζ bb.val) _ = _
    rw [he]
  rw [hT x, hc, hψf]
  have hi : rawProduct F ζ hζ P T₀ x =
      FiniteAdjustmentSupport.lambdaB F ζ hζ P T₀ (b h) := by
    symm
    apply FiniteAdjustmentSupport.lambdaValue_raw_formula
    exact hx
  change rawProduct F ζ hζ P T₀ x = _ at hi
  rw [hi]
  change FiniteAdjustmentSupport.lambdaB F ζ hζ P T₀ (b h) *
    (KPGlobalCenterRationalCharacter.lambdaR F ζ hζ (r h) /
      FiniteAdjustmentSupport.lambdaB F ζ hζ P T₀ (b h)) = _
  rw [mul_comm, div_mul_cancel]
  rfl

end
end DedekindZetaZeroFree.ProductPolarization

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Weil.Complex.QuadraticUnitaryCoordinates
section






namespace DedekindZetaZeroFree.ComplexWeil

noncomputable section
open MeasureTheory

def unitMulCLE (u : ℂ) (hu : ‖u‖ = 1) : ℂ ≃L[ℝ] ℂ :=
  ContinuousLinearEquiv.smulLeft
    (Units.mk0 u (norm_ne_zero_iff.mp (by rw [hu]; norm_num)))

theorem unitMulCLE_apply (u : ℂ) (hu : ‖u‖ = 1) (z : ℂ) :
    unitMulCLE u hu z = u * z := rfl

theorem quadratic_radius_pos (β a : ℂ) (hβ : β ≠ 0) (ha : a ≠ 0) :
    0 < ‖β * a‖ := by
  exact norm_pos_iff.mpr (mul_ne_zero hβ ha)

theorem exists_quadratic_unit (β a : ℂ) (hβ : β ≠ 0) (ha : a ≠ 0) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ β * a * u ^ 2 = (‖β * a‖ : ℂ) := by
  have hba : β * a ≠ 0 := mul_ne_zero hβ ha
  have hr : 0 < ‖β * a‖ := norm_pos_iff.mpr hba

  set d := (‖β * a‖ : ℂ) / (β * a) with hdd
  have hdnorm : ‖d‖ = 1 := by
    rw [hdd, norm_div]
    have h1 : ‖((‖β * a‖ : ℝ) : ℂ)‖ = ‖β * a‖ := by simp
    rw [h1, div_self (norm_ne_zero_iff.mpr hba)]
  have hdexp : Complex.exp (d.arg * Complex.I) = d := by
    simpa [hdnorm] using Complex.norm_mul_exp_arg_mul_I d
  refine ⟨Complex.exp ((d.arg / 2 : ℝ) * Complex.I), ?_, ?_⟩
  · exact Complex.norm_exp_ofReal_mul_I _
  · have hsq : Complex.exp ((d.arg / 2 : ℝ) * Complex.I) ^ 2 = d := by
      rw [sq, ← Complex.exp_add]
      have : (↑(d.arg / 2) : ℂ) * Complex.I + (↑(d.arg / 2) : ℂ) * Complex.I
          = d.arg * Complex.I := by push_cast; ring
      rw [this, hdexp]
    rw [hsq, hdd]
    field_simp

theorem unitMulCLE_measurePreserving (u : ℂ) (hu : ‖u‖ = 1) :
    MeasurePreserving (unitMulCLE u hu) (volume : Measure ℂ) volume := by

  have hfun : (unitMulCLE u hu : ℂ → ℂ) = fun z : ℂ => u * z := by
    funext z; rw [unitMulCLE_apply]
  rw [hfun]
  let c : Circle := ⟨u, by
    show u ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm]
    exact hu⟩
  have hrot : (fun z : ℂ => u * z) = (rotation c : ℂ → ℂ) := by
    funext z
    rw [rotation_apply]
  rw [hrot]
  exact LinearIsometryEquiv.measurePreserving _

theorem quadratic_re_unit_coordinates (β a u : ℂ)
    (hrotate : β * a * u ^ 2 = (‖β * a‖ : ℂ)) (s t : ℝ) :
    (β * a * (u * ((s : ℂ) + (t : ℂ) * Complex.I)) ^ 2).re =
      ‖β * a‖ * (s ^ 2 - t ^ 2) := by
  have key : β * a * (u * ((s : ℂ) + (t : ℂ) * Complex.I)) ^ 2
      = (‖β * a‖ : ℂ) * ((s : ℂ) + (t : ℂ) * Complex.I) ^ 2 := by
    rw [mul_pow]
    linear_combination ((s : ℂ) + (t : ℂ) * Complex.I) ^ 2 * hrotate
  rw [key, Complex.re_ofReal_mul, sq, Complex.mul_re]
  have hXre : ((s : ℂ) + (t : ℂ) * Complex.I).re = s := by simp
  have hXim : ((s : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
  rw [hXre, hXim]
  ring

theorem linear_re_unit_coordinates (β u ξ : ℂ) (s t : ℝ) :
    (β * u * ((s : ℂ) + (t : ℂ) * Complex.I) * ξ).re =
      (β * u * ξ).re * s - (β * u * ξ).im * t := by
  have : β * u * ((s : ℂ) + (t : ℂ) * Complex.I) * ξ
      = (β * u * ξ) * ((s : ℂ) + (t : ℂ) * Complex.I) := by ring
  rw [this, Complex.mul_re]
  have hXre : ((s : ℂ) + (t : ℂ) * Complex.I).re = s := by simp
  have hXim : ((s : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
  rw [hXre, hXim]

theorem norm_sq_unit_coordinates (u : ℂ) (hu : ‖u‖ = 1) (s t : ℝ) :
    ‖u * ((s : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 = s ^ 2 + t ^ 2 := by
  rw [norm_mul, mul_pow, hu, one_pow, one_mul]
  simp [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

theorem frequency_square_difference (β a u ξ : ℂ) (hβ : β ≠ 0) (ha : a ≠ 0)
    (hrotate : β * a * u ^ 2 = (‖β * a‖ : ℂ)) :
    ((β * u * ξ).re ^ 2 - (β * u * ξ).im ^ 2) / ‖β * a‖ =
      (β * ξ ^ 2 / a).re := by
  have hba : β * a ≠ 0 := mul_ne_zero hβ ha
  have hrne : (‖β * a‖) ≠ 0 := norm_ne_zero_iff.mpr hba

  have key : (β * u * ξ) ^ 2 = (‖β * a‖ : ℂ) * (β * ξ ^ 2 / a) := by
    have h : (β * u * ξ) ^ 2 * a = (‖β * a‖ : ℂ) * (β * ξ ^ 2) := by
      rw [mul_pow]
      linear_combination (β * ξ ^ 2) * hrotate
    field_simp at h ⊢
    linear_combination h
  have hre := congrArg Complex.re key
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
  rw [sq, Complex.mul_re] at hre
  have hsq2 : (β * u * ξ).re ^ 2 - (β * u * ξ).im ^ 2
      = ‖β * a‖ * (β * ξ ^ 2 / a).re := by
    rw [sq, sq]; exact hre
  rw [hsq2]
  field_simp

end
end DedekindZetaZeroFree.ComplexWeil

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Weil.PhaseSigns
section






namespace DedekindZetaZeroFree

theorem weil_zeta12_cube_sq (F : Type) [Field F] [NumberField F]
    (A : SArithmeticData F) : (A.zeta12 ^ 3) ^ 2 = (-1 : F) := by
  simpa only [← pow_mul] using A.zeta12_pow_six

theorem weil_finite_minus_one_square (F : Type) [Field F] [NumberField F]
    (A : SArithmeticData F)
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) :
    (algebraMap F (v.adicCompletion F) (A.zeta12 ^ 3)) ^ 2 =
      (-1 : v.adicCompletion F) := by
  simpa only [map_pow, map_neg, map_one] using
    congrArg (algebraMap F (v.adicCompletion F)) (weil_zeta12_cube_sq F A)

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Weil.CubicCorrection.PhaseCharacters
section








open scoped NumberField Classical
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.SArithmeticData.CubicWeilCorrection
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {F : Type} [Field F] [NumberField F]

def fourS : Fˣ := Units.mk0 4 (by norm_num)

 def twoS : Fˣ := Units.mk0 2 (by norm_num)

private lemma fourS_eq_square : fourS (F := F) = twoS ^ 2 := by
  apply Units.ext
  norm_num [fourS, twoS]

def rawFourS (A : SArithmeticData F) : A.V →* rootsOfUnity 6 F :=
  A.H_S6 (QuotientGroup.mk' A.sixthPowers (A.diagonal fourS))

def cubicUnits (A : SArithmeticData F) (σ : F →+* ℂ) : A.V →* ℂˣ :=
  ((Units.map σ.toMonoidHom).comp
    ((rootsOfUnity 6 F).subtype.comp (rawFourS A)))⁻¹

lemma cubicUnits_cube (A : SArithmeticData F) (σ : F →+* ℂ) (x : A.V) :
    cubicUnits A σ x ^ 3 = 1 := by
  have hf : rawFourS A x ^ 3 = 1 := by
    have hx : (A.H_S6 (QuotientGroup.mk' A.sixthPowers (A.diagonal twoS)) x : Fˣ) ^ 6 = 1 :=
      (mem_rootsOfUnity 6 _).mp (A.H_S6 _ x).property
    apply Subtype.ext
    change (rawFourS A x : Fˣ) ^ 3 = 1
    unfold rawFourS
    rw [fourS_eq_square, map_pow, map_pow, map_pow, MonoidHom.pow_apply]
    simpa only [SubmonoidClass.coe_pow, ← pow_mul] using hx
  change ((Units.map σ.toMonoidHom) (rawFourS A x : Fˣ))⁻¹ ^ 3 = 1
  rw [inv_pow, ← map_pow]
  have he := congrArg (fun z : rootsOfUnity 6 F => (z : Fˣ)) hf
  simp only [SubmonoidClass.coe_pow, OneMemClass.coe_one] at he
  rw [he, map_one, inv_one]

 lemma cubicUnits_norm (A : SArithmeticData F) (σ : F →+* ℂ) (x : A.V) :
    ‖(cubicUnits A σ x : ℂ)‖ = 1 := by
  apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide : (3 : ℕ) ≠ 0)).mp
  rw [← Complex.norm_pow]
  have h := congrArg (fun u : ℂˣ => (u : ℂ)) (cubicUnits_cube A σ x)
  simpa using congrArg (fun z : ℂ => ‖z‖) h

def cubicClass (A : SArithmeticData F) (σ : F →+* ℂ) : A.V →* Circle where
  toFun x := ⟨cubicUnits A σ x, mem_sphere_zero_iff_norm.mpr (cubicUnits_norm A σ x)⟩
  map_one' := by apply Circle.ext; exact congrArg Units.val (map_one (cubicUnits A σ))
  map_mul' x y := by apply Circle.ext; exact congrArg Units.val (map_mul (cubicUnits A σ) x y)

def cubicS (A : SArithmeticData F) (σ : F →+* ℂ) : A.G →* Circle :=
  (cubicClass A σ).comp (QuotientGroup.mk' A.sixthPowers)

lemma cubicS_coe (A : SArithmeticData F) (σ : F →+* ℂ) (y : A.G) :
    (cubicS A σ y : ℂ) =
      (σ (((A.H_S (A.diagonal fourS) y : Fˣ) : F)))⁻¹ := by
  change (cubicUnits A σ (QuotientGroup.mk' A.sixthPowers y) : ℂ) = _
  simp only [cubicUnits, MonoidHom.inv_apply, MonoidHom.comp_apply,
    Units.val_inv_eq_inv_val, Units.coe_map]
  change (σ (((rawFourS A (QuotientGroup.mk' A.sixthPowers y) : Fˣ) : F)))⁻¹ = _
  rw [rawFourS, A.H_S6_on_representatives]

theorem phaseClassExtension (A : SArithmeticData F)
    (hCl : Subsingleton (ClassGroup A.R)) (σ : F →+* ℂ)
    (H : A.V → A.V → Fˣ) (B : Subgroup A.V)
    (hB : A.IsSUnitIsotropicComplement H B)
    (wInf : (v : InfinitePlace F) → v.Completionˣ → ℂ)
    (wFin : (v : {v // v ∈ A.Sf}) → (v.val.adicCompletion F)ˣ → ℂ)
    (h : A.WeilSStructuralLaws H σ wInf wFin) :
    ∃ (φ : B →* ℂˣ) (D : A.ClassCharacterExtension B φ),
      (∀ b : B, φ b ^ 6 = 1) ∧
      (∀ (y : A.G) (hy : QuotientGroup.mk' A.sixthPowers y ∈ B),
        (A.ideleSInverseProduct D.ideleCharacter y : ℂ) =
          (cubicS A σ y : ℂ) * A.weilSCorrection wInf wFin y) := by
  obtain ⟨c, hc, hrecipe⟩ := A.exists_weilBCharacter_of_structural_laws H σ B hB wInf wFin h
  let φ : B →* ℂˣ := ((cubicUnits A σ).comp B.subtype) * c.toHomUnits
  have hφ : (Set.range φ).Finite := by
    apply (Set.finite_range ((rootsOfUnity 6 ℂ).subtype)).subset
    rintro z ⟨b, rfl⟩
    exact ⟨⟨φ b, (mem_rootsOfUnity 6 _).mpr
      (ClassCharacterGluing.character_sixth A B φ b)⟩, rfl⟩
  obtain ⟨D⟩ := A.exists_class_character_extension hCl B hB.1 hB.2.2 φ hφ
  refine ⟨φ, D, ClassCharacterGluing.character_sixth A B φ, ?_⟩
  intro y hy
  have hs := D.local_split_value y (1, ⟨QuotientGroup.mk' A.sixthPowers y, hy⟩) (by simp)
  have hs' := congrArg (fun z : ℂˣ => (z : ℂ)) hs
  change (A.ideleSInverseProduct D.ideleCharacter y : ℂ) =
    (cubicUnits A σ (QuotientGroup.mk' A.sixthPowers y) : ℂ) *
      c ⟨QuotientGroup.mk' A.sixthPowers y, hy⟩ at hs'
  rw [hrecipe y hy] at hs'
  exact hs'
end
end DedekindZetaZeroFree.SArithmeticData.CubicWeilCorrection

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.Spherical.MeromorphicContinuation
section







set_option autoImplicit false
noncomputable section
namespace DedekindZetaZeroFree.KPLocalTameIntertwiningBlock
open scoped NumberField Valued Classical
open NumberField IsDedekindDomain KPLocalExceptionalConstruction
open MeasureTheory ValuativeRel KPLocalPrincipalSeries KPLocalStoneVonNeumann
open KPRankOneRootParameter KPRankOneShellContinuation KPRankOneTameSphericalFactor
open KPRankOneShellRepair

variable (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
  [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K]
  {G H D : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CommGroup D] [Finite D]
  {T : LocalHeisenbergData H D}

 theorem compact_extension_value
    (A : LocalBorelData (K := K) (G := G) T) (P : Polarization T)
    (I : IwasawaData A) (ε : Sign) (s : ℂ)
    (φ : compactPicture A P I ε) (k : I.compact.toOpenSubgroup) :
    (compactTrivialization A P I ε s φ).val (k : G) = φ.val k := by
  change inducingAction A P ε s (I.borelPart (k : G))
    (φ.val (I.compactPart (k : G))) = _
  rw [I.borelPart_compact, I.compactPart_compact]
  simp

theorem spherical_vector_mem_level
    (A : LocalBorelData (K := K) (G := G) T) (P : Polarization T)
    (I : IwasawaData A) (ε : Sign) (φ : compactPicture A P I ε)
    (hφ : IsSphericalVector K A P I ε φ) :
    φ ∈ compactLevel A P I ε I.compact := by
  apply (compact_level_identification A P I ε I.compact le_rfl 0 φ).mpr
  intro k
  exact hφ.2 0 k

theorem is_spherical_vector_iff
    (A : LocalBorelData (K := K) (G := G) T) (P : Polarization T)
    (I : IwasawaData A) (ε : Sign) (φ : compactPicture A P I ε) :
    IsSphericalVector K A P I ε φ ↔
      φ ∈ compactLevel A P I ε I.compact ∧ (φ.val 1).val 1 = 1 := by
  constructor
  · intro hφ
    refine ⟨spherical_vector_mem_level K A P I ε φ hφ, ?_⟩
    have hh := hφ.1 0
    have hv := compact_extension_value K A P I ε 0 φ 1
    have hv' := congrArg (fun v : InducedModule P => v.val 1) hv
    exact hv'.symm.trans hh
  · rintro ⟨hlevel, hnorm⟩
    constructor
    · intro s
      have hv := compact_extension_value K A P I ε s φ 1
      exact (congrArg (fun v : InducedModule P => v.val 1) hv).trans hnorm
    · intro s k
      exact (compact_level_identification A P I ε I.compact le_rfl s φ).mp hlevel k

end DedekindZetaZeroFree.KPLocalTameIntertwiningBlock

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.Spherical.ScalarChamberReduction
section






section

set_option autoImplicit false
noncomputable section
namespace DedekindZetaZeroFree.KPLocalTameIntertwiningBlock
open scoped Valued Classical
open ValuativeRel KPLocalPrincipalSeries KPLocalStoneVonNeumann
open KPLocalGoodSphericalImage KPRankOneTameSphericalFactor

variable (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
  [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K]
  {G H D : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CommGroup D] [Finite D]
  {T : LocalHeisenbergData H D}

private theorem compact_action
    (A : LocalBorelData (K := K) (G := G) T) (P : Polarization T)
    (I : IwasawaData A) (ε : Sign) (b : A.B)
    (hb : (b : G) ∈ I.compact.toOpenSubgroup) (v : InducedModule P) :
    inducingAction A P ε 0 b v = borelAction A P ε b v := by
  have hs : inducingScalar A 0 b = 1 := by
    simp [inducingScalar, deltaHalf, normPower, I.intersection_norm b hb]
  change (inducingScalar A 0 b • borelAction A P ε b) v = _
  rw [hs, one_smul]

theorem compact_level_constant
    (A : LocalBorelData (K := K) (G := G) T) (P : Polarization T)
    (I : IwasawaData A) (ε : Sign) (φ : compactPicture A P I ε)
    (hφ : φ ∈ compactLevel A P I ε I.compact)
    (k : I.compact.toOpenSubgroup) : φ.val k = φ.val 1 :=
  hφ k 1 k (by simp)

theorem fixed_inducing_vector_formula
    (A : LocalBorelData (K := K) (G := G) T) (P : Polarization T)
    (I : IwasawaData A) (hu : UnramifiedCompactInducingData A P I)
    (v0 v : InducedModule P)
    (h0 : v0 ∈ fixedSubmodule (tau P) (compactTorus A I) ∧ v0.val 1 = 1)
    (hv : v ∈ fixedSubmodule (tau P) (compactTorus A I)) :
    v = v.val 1 • v0 := by
  obtain ⟨u, hu', huniq⟩ := normalized_inducing_vector A P I hu
  have hnorm : v + (1 - v.val 1) • v0 ∈ fixedSubmodule (tau P) (compactTorus A I) ∧
      (v + (1 - v.val 1) • v0).val 1 = 1 := by
    refine ⟨(fixedSubmodule _ _).add_mem hv ((fixedSubmodule _ _).smul_mem _ h0.1), ?_⟩
    change v.val 1 + (1 - v.val 1) * v0.val 1 = 1
    rw [h0.2]; ring
  have he : v + (1 - v.val 1) • v0 = v0 := (huniq _ hnorm).trans (huniq _ h0).symm
  apply Subtype.ext
  funext x
  change v.val x = v.val 1 * v0.val x
  have hx := congrArg (fun w : InducedModule P => w.val x) he
  change v.val x + (1 - v.val 1) * v0.val x = v0.val x at hx
  linear_combination hx

 theorem minus_fiber_fixed
    (A : LocalBorelData (K := K) (G := G) T) (P : Polarization T)
    (I : IwasawaData A)
    (hW : (compactTorus A I).map A.weyl.toMulEquiv.toMonoidHom = compactTorus A I)
    (φ : compactPicture A P I .minus)
    (hφ : φ ∈ compactLevel A P I .minus I.compact) :
    φ.val 1 ∈ fixedSubmodule (tau P) (compactTorus A I) := by
  intro j
  have hj : (j : H) ∈ (compactTorus A I).map A.weyl.toMulEquiv.toMonoidHom := by
    rw [hW]; exact j.property
  obtain ⟨a, ha, he⟩ := hj
  have ht : (A.torus a : G) ∈ I.compact.toOpenSubgroup := ha
  let k : I.compact.toOpenSubgroup := ⟨A.torus a, ht⟩
  have hc := φ.property.1 (A.torus a) 1 k (by simp [k])
  rw [compact_level_constant K A P I .minus φ hφ k,
    compact_action K A P I .minus _ ht] at hc
  change φ.val 1 = tau P (A.weyl (A.retract (A.torus a))) (φ.val 1) at hc
  change A.weyl a = (j : H) at he
  rw [A.retract_torus, he] at hc
  exact hc.symm

theorem exists_minus_spherical_vector
    (A : LocalBorelData (K := K) (G := G) T) (P : Polarization T)
    (I : IwasawaData A) (hu : UnramifiedCompactInducingData A P I)
    (hW : (compactTorus A I).map A.weyl.toMulEquiv.toMonoidHom = compactTorus A I) :
    ∃ φ : compactPicture A P I .minus, IsSphericalVector K A P I .minus φ := by
  obtain ⟨v, hv, _⟩ := normalized_inducing_vector A P I hu
  let φ : compactPicture A P I .minus := ⟨fun _ => v, by
    constructor
    · intro b k k' he
      have hb : (b : G) ∈ I.compact.toOpenSubgroup := by
        have hb' : (b : G) = (k' : G) * (k : G)⁻¹ := by rw [he]; simp [mul_assoc]
        rw [hb']; exact I.compact.toOpenSubgroup.mul_mem k'.property
          (I.compact.toOpenSubgroup.inv_mem k.property)
      rw [compact_action K A P I .minus b hb]
      have hw : A.weyl (A.retract b) ∈ compactTorus A I := by
        rw [← hW]
        exact ⟨A.retract b, hu.compact_borel_retract b hb, rfl⟩
      exact (hv.1 ⟨A.weyl (A.retract b), hw⟩).symm
    · refine ⟨⊤, ?_⟩
      intro j hj
      rfl⟩
  refine ⟨φ, (is_spherical_vector_iff K A P I .minus φ).mpr ⟨?_, hv.2⟩⟩
  intro j k k' he
  rfl

theorem minus_compact_level_formula
    (A : LocalBorelData (K := K) (G := G) T) (P : Polarization T)
    (I : IwasawaData A) (hu : UnramifiedCompactInducingData A P I)
    (hW : (compactTorus A I).map A.weyl.toMulEquiv.toMonoidHom = compactTorus A I)
    (φ0 φ : compactPicture A P I .minus)
    (h0 : IsSphericalVector K A P I .minus φ0)
    (hφ : φ ∈ compactLevel A P I .minus I.compact) :
    φ = (φ.val 1).val 1 • φ0 := by
  have h0' := (is_spherical_vector_iff K A P I .minus φ0).mp h0
  have hf := fixed_inducing_vector_formula K A P I hu (φ0.val 1) (φ.val 1)
    ⟨minus_fiber_fixed K A P I hW φ0 h0'.1, h0'.2⟩
    (minus_fiber_fixed K A P I hW φ hφ)
  apply Subtype.ext
  funext k
  change φ.val k = (φ.val 1).val 1 • φ0.val k
  rw [compact_level_constant K A P I .minus φ hφ k,
    compact_level_constant K A P I .minus φ0 h0'.1 k]
  exact hf

end DedekindZetaZeroFree.KPLocalTameIntertwiningBlock

end

end

section

set_option autoImplicit false
noncomputable section
namespace DedekindZetaZeroFree.KPLocalTameIntertwiningBlock
open scoped Valued Classical
open MeasureTheory ValuativeRel KPLocalPrincipalSeries KPLocalStoneVonNeumann
open KPLocalGoodSphericalImage KPRankOneTameSphericalFactor
open KPRankOneRootParameter KPRankOneShellContinuation

variable (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
  [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K]
  {G H D : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CommGroup D] [Finite D]
  {T : LocalHeisenbergData H D}

 theorem compact_extension_one
    (A : LocalBorelData (K := K) (G := G) T) (P : Polarization T)
    (I : IwasawaData A) (ε : Sign) (s : ℂ) (φ : compactPicture A P I ε) :
    (compactTrivialization A P I ε s φ).val 1 = φ.val 1 := by
  change inducingAction A P ε s (I.borelPart (1 : I.compact.toOpenSubgroup))
    (φ.val (I.compactPart (1 : I.compact.toOpenSubgroup))) = _
  rw [I.borelPart_compact, I.compactPart_compact]
  simp

theorem compact_torus_weyl_stable
    (A : LocalBorelData (K := K) (G := G) T) (I : IwasawaData A)
    (hw : A.liftedW ∈ I.compact.toOpenSubgroup) :
    (compactTorus A I).map A.weyl.toMulEquiv.toMonoidHom = compactTorus A I := by
  ext h
  constructor
  · rintro ⟨a, ha, rfl⟩
    change (A.torus (A.weyl a) : G) ∈ I.compact.toOpenSubgroup
    rw [A.weyl_from_lift]
    exact I.compact.toOpenSubgroup.mul_mem
      (I.compact.toOpenSubgroup.mul_mem (I.compact.toOpenSubgroup.inv_mem hw) ha) hw
  · intro hh
    refine ⟨A.weyl.symm h, ?_, ?_⟩
    swap
    · change A.weyl (A.weyl.symm h) = h
      exact A.weyl.apply_symm_apply h
    change (A.torus (A.weyl.symm h) : G) ∈ I.compact.toOpenSubgroup
    have he : (A.torus (A.weyl.symm h) : G) =
        A.liftedW * (A.torus h : G) * A.liftedW⁻¹ := by
      have he' := A.weyl_from_lift (A.weyl.symm h)
      simp only [A.weyl.apply_symm_apply] at he'
      rw [he']; simp [mul_assoc]
    rw [he]
    exact I.compact.toOpenSubgroup.mul_mem
      (I.compact.toOpenSubgroup.mul_mem hw hh) (I.compact.toOpenSubgroup.inv_mem hw)

end DedekindZetaZeroFree.KPLocalTameIntertwiningBlock

end

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Kirillov.OrbitMapInjectivity
section








noncomputable section

set_option maxHeartbeats 4000000

namespace DedekindZetaZeroFree.KPKirillovOrbitMapFaithful

open scoped NumberField Classical

open NumberField IsDedekindDomain

open KPKirillovGenuineSectionCharts KPKirillovProjectorGerms

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
  (w : HeightOneSpectrum (𝓞 F))

abbrev ψ := frequencyCharacter F w 1

end DedekindZetaZeroFree.KPKirillovOrbitMapFaithful

end

section

noncomputable section

set_option maxHeartbeats 4000000

namespace DedekindZetaZeroFree.KPKirillovOrbitMapFaithful

open scoped NumberField Classical
open NumberField IsDedekindDomain
open KPKirillovGenuineSectionCharts KPKirillovProjectorGerms
open KPKirillovFiniteBallProjectors

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
  (w : HeightOneSpectrum (𝓞 F))

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (KPLocalSmoothRepresentation.FiniteCover F ζ hζ w) V)

abbrev J := Fiber F ζ hζ w ρ 1

def rawOrbitMap : V →ₗ[ℂ] (P F ζ hζ w → J F ζ hζ w ρ) where
  toFun v p := quotientMap F ζ hζ w ρ 1 (ρ p.val v)
  map_add' := by intros; ext p; simp
  map_smul' := by intros; ext p; simp

@[simp] theorem rawOrbitMap_apply (v : V) (p : P F ζ hζ w) :
    rawOrbitMap F ζ hζ w ρ v p = quotientMap F ζ hζ w ρ 1 (ρ p.val v) := rfl

def ordinaryKernelRepresentation :
    Representation ℂ (P F ζ hζ w) (ordinaryKernel F ζ hζ w ρ) :=
  Representation.subrepresentation (ρ.comp (P F ζ hζ w).subtype)
    (ordinaryKernel F ζ hζ w ρ) (by
      intro p v hv
      exact ordinaryKernel_borel_stable F ζ hζ w ρ p v hv)

variable (m : ℕ) (hm : KPLocalChartTopology.MatrixChartDepth F w m)
  (hρ : IsSmooth F ζ hζ w m ρ)
  (hgen : KPLocalSmoothRepresentation.genuine F ζ hζ w ρ)

private theorem borel_conjugates_root (m : ℕ)
    (hm : KPLocalChartTopology.MatrixChartDepth F w m) (p : P F ζ hζ w) (x : K F w) :
    p.val * KPLocalSmoothRepresentation.upperRoot F ζ hζ w (Multiplicative.ofAdd x) *
      p.val⁻¹ = KPLocalSmoothRepresentation.upperRoot F ζ hζ w
        (Multiplicative.ofAdd ((slope F ζ hζ w p : K F w) * x)) := by
  obtain ⟨⟨a, b⟩, hp, _⟩ := KPLocalInductionJacquetReciprocity.borel_factorization F ζ hζ w p
  let aa : P F ζ hζ w := KPJacquetClosedCellBump.torusInBorel F ζ hζ w m hm a
  have hps : p = aa * n F ζ hζ w b.toAdd := Subtype.ext hp
  have hs : slope F ζ hζ w p = KPJacquetOpenCell.r F ζ hζ w m hm a := by
    rw [hps, map_mul]
    have hn := n_mem_H F ζ hζ w b.toAdd
    change slope F ζ hζ w (n F ζ hζ w b.toAdd) = 1 at hn
    rw [hn, mul_one]
    rfl
  rw [hs, hp]
  have hc := (KPLocalSmoothRepresentation.upperRoot F ζ hζ w).map_mul b
    (Multiplicative.ofAdd x)
  have hc' := (KPLocalSmoothRepresentation.upperRoot F ζ hζ w).map_mul
    (Multiplicative.ofAdd x) b
  have hcomm : KPLocalSmoothRepresentation.upperRoot F ζ hζ w b *
      KPLocalSmoothRepresentation.upperRoot F ζ hζ w (Multiplicative.ofAdd x) =
      KPLocalSmoothRepresentation.upperRoot F ζ hζ w (Multiplicative.ofAdd x) *
        KPLocalSmoothRepresentation.upperRoot F ζ hζ w b := by
    rw [← hc, ← hc', mul_comm]
  calc
    _ = a.val * KPLocalSmoothRepresentation.upperRoot F ζ hζ w (Multiplicative.ofAdd x) *
        a.val⁻¹ := by
      dsimp only [Prod.fst, Prod.snd]
      rw [mul_inv_rev, ← mul_assoc, mul_assoc a.val
        (KPLocalSmoothRepresentation.upperRoot F ζ hζ w b), hcomm]
      group
    _ = _ := KPJacquetOpenCell.torus_conjugates_root F ζ hζ w m hm a x

private def quotientTransport (m : ℕ)
    (hm : KPLocalChartTopology.MatrixChartDepth F w m) (p : P F ζ hζ w)
    (t s : K F w) (h : t * (slope F ζ hζ w p : K F w) = s) :
    Fiber F ζ hζ w ρ s →ₗ[ℂ] Fiber F ζ hζ w ρ t :=
  rootCoinvariantsLift ρ (KPLocalSmoothRepresentation.upperRoot F ζ hζ w)
    (frequencyCharacter F w s) ⟨(quotientMap F ζ hζ w ρ t).comp (ρ p.val), by
      intro x v
      change quotientMap F ζ hζ w ρ t (ρ p.val
        (ρ (KPLocalSmoothRepresentation.upperRoot F ζ hζ w x) v)) = _
      have hc := borel_conjugates_root F ζ hζ w m hm p x.toAdd
      have hc' : p.val * KPLocalSmoothRepresentation.upperRoot F ζ hζ w x =
          KPLocalSmoothRepresentation.upperRoot F ζ hζ w
            (Multiplicative.ofAdd ((slope F ζ hζ w p : K F w) * x.toAdd)) * p.val := by
        rw [← hc, mul_assoc, inv_mul_cancel, mul_one]
        rfl
      rw [← Module.End.mul_apply, ← map_mul, hc', map_mul, Module.End.mul_apply]
      change rootCoinvariantsMk ρ (KPLocalSmoothRepresentation.upperRoot F ζ hζ w)
        (frequencyCharacter F w t) (ρ (KPLocalSmoothRepresentation.upperRoot F ζ hζ w
          (Multiplicative.ofAdd ((slope F ζ hζ w p : K F w) * x.toAdd))) (ρ p.val v)) = _
      rw [rootCoinvariantsMk_equivariant]
      have he : frequencyCharacter F w t
          (Multiplicative.ofAdd ((slope F ζ hζ w p : K F w) * x.toAdd)) =
          frequencyCharacter F w s x := by
        change Circle.toUnits (localFiniteCharacter F w
          (t * ((slope F ζ hζ w p : K F w) * x.toAdd))) =
          Circle.toUnits (localFiniteCharacter F w (s * x.toAdd))
        rw [← mul_assoc, h]
      rw [he]
      rfl⟩

private theorem quotient_orbit_zero_iff (m : ℕ)
    (hm : KPLocalChartTopology.MatrixChartDepth F w m) (p : P F ζ hζ w) (v : V) :
    quotientMap F ζ hζ w ρ 1 (ρ p.val v) = 0 ↔
      quotientMap F ζ hζ w ρ (slope F ζ hζ w p : K F w) v = 0 := by
  constructor
  · intro hv
    have h : (slope F ζ hζ w p : K F w) *
        (slope F ζ hζ w p⁻¹ : K F w) = 1 := by
      rw [map_inv]
      have hh := congrArg (fun a : (K F w)ˣ => (a : K F w))
        (mul_inv_cancel (slope F ζ hζ w p))
      exact hh
    let L := quotientTransport F ζ hζ w ρ m hm p⁻¹
      (slope F ζ hζ w p : K F w) 1 h
    have hh := congrArg L hv
    change quotientMap F ζ hζ w ρ (slope F ζ hζ w p : K F w)
      (ρ p⁻¹.val (ρ p.val v)) = L 0 at hh
    simpa only [Subgroup.coe_inv, ← Module.End.mul_apply, ← map_mul,
      inv_mul_cancel, map_one, Module.End.one_apply, map_zero] using hh
  · intro hv
    let L := quotientTransport F ζ hζ w ρ m hm p 1
      (slope F ζ hζ w p : K F w) (one_mul _)
    have hh := congrArg L hv
    change quotientMap F ζ hζ w ρ 1 (ρ p.val v) = L 0 at hh
    simpa only [map_zero] using hh

include hgen in

theorem rawOrbitMap_covariance (v : V) (b : K F w) (e : rootsOfUnity 3 F)
    (p : P F ζ hζ w) :
    rawOrbitMap F ζ hζ w ρ v ((n F ζ hζ w b * z F ζ hζ w e) * p) =
      (((ψ F w (Multiplicative.ofAdd b) * iota F ζ hζ e : ℂˣ) : ℂ)) •
        rawOrbitMap F ζ hζ w ρ v p := by
  have hn : (n F ζ hζ w b).val =
      KPLocalSmoothRepresentation.upperRoot F ζ hζ w (Multiplicative.ofAdd b) := rfl
  have hz : (z F ζ hζ w e).val =
      KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr w) e := rfl
  simp only [rawOrbitMap_apply, Subgroup.coe_mul, map_mul, Module.End.mul_apply]
  rw [hz, hgen e, map_smul, hn]
  change (iota F ζ hζ e : ℂ) •
      rootCoinvariantsMk ρ (KPLocalSmoothRepresentation.upperRoot F ζ hζ w) (ψ F w)
        (ρ (KPLocalSmoothRepresentation.upperRoot F ζ hζ w (Multiplicative.ofAdd b))
          (ρ p.val v)) = _
  rw [rootCoinvariantsMk_equivariant]
  simp only [Units.val_mul, mul_smul]
  exact smul_comm _ _ _

def orbitSectionMap (hm : KPLocalChartTopology.MatrixChartDepth F w m)
    (hρ : IsSmooth F ζ hζ w m ρ)
    (hgen : KPLocalSmoothRepresentation.genuine F ζ hζ w ρ) :
    (ordinaryKernel F ζ hζ w ρ) →ₗ[ℂ]
    Sections F ζ hζ w m (ψ F w) (J F ζ hζ w ρ) := by
  letI := KPLocalSmoothRepresentation.finiteCoverTopology F ζ hζ w m
  letI := (KPPGLLocalCover.finite_topological_cover F ζ hζ w m hm).2.2.1
  exact {
    toFun := fun v => ⟨⟨⟨rawOrbitMap F ζ hζ w ρ v.val, by
      intro h p
      obtain ⟨⟨b, e⟩, he, _⟩ := H_decomposition F ζ hζ w h
      change rawOrbitMap F ζ hζ w ρ v.val (h.val * p) = _
      have hc := rawOrbitMap_covariance F ζ hζ w ρ hgen v.val b e p
      rw [← he] at hc
      rw [hc]
      have hf := inducingCharacter_formula F ζ hζ w (ψ F w) b e h he
      change _ = (((1 : H F ζ hζ w →* (NNReal)ˣ) h : NNReal) : ℂ) •
        ((inducingCharacter F ζ hζ w (ψ F w) h : ℂ) •
          rawOrbitMap F ζ hζ w ρ v.val p)
      rw [hf]
      change _ = (1 : ℂ) • _
      rw [one_smul]⟩, by
      apply (mem_smoothSubmodule _ _).mpr
      obtain ⟨U, hU⟩ := hρ v.val
      refine ⟨U.comap (P F ζ hζ w).subtype continuous_subtype_val, ?_⟩
      intro j hj
      apply Subtype.ext
      funext p
      change rawOrbitMap F ζ hζ w ρ v.val (p * j) = rawOrbitMap F ζ hζ w ρ v.val p
      simp only [rawOrbitMap_apply, Subgroup.coe_mul, map_mul, Module.End.mul_apply]
      rw [hU j.val hj]⟩, by
      obtain ⟨C, hC, hs⟩ := ordinaryKernel_support_compact_away_zero
        F ζ hζ w ρ m hm hρ v.val v.property
      let e := quotientHomeomorph F ζ hζ w m hm
      change IsCompact (closure ((Quotient.mk (QuotientGroup.rightRel (H F ζ hζ w))) ''
        Function.support (rawOrbitMap F ζ hζ w ρ v.val)))
      apply (e.isCompact_preimage.mpr hC).of_isClosed_subset isClosed_closure
      apply closure_minimal _ (hC.isClosed.preimage e.continuous)
      rintro q ⟨p, hp, rfl⟩
      change e (Quotient.mk (QuotientGroup.rightRel (H F ζ hζ w)) p) ∈ C
      rw [quotientHomeomorph_mk]
      have hp' : quotientMap F ζ hζ w ρ 1 (ρ p.val v.val) ≠ 0 := hp
      have ht : quotientMap F ζ hζ w ρ (slope F ζ hζ w p : K F w) v.val ≠ 0 := by
        intro hz
        exact hp' ((quotient_orbit_zero_iff F ζ hζ w ρ m hm p v.val).mpr hz)
      obtain ⟨a, ha, he⟩ := hs
        ((mem_characterProjectorSupport_iff F ζ hζ w ρ m hm hρ _ v.val).mpr ht)
      have hea : a = slope F ζ hζ w p := Units.ext he
      exact hea ▸ ha⟩
    map_add' := by
      intro a b
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      funext p
      change rawOrbitMap F ζ hζ w ρ (a.val + b.val) p = _
      exact congrFun ((rawOrbitMap F ζ hζ w ρ).map_add a.val b.val) p
    map_smul' := by
      intro c a
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      funext p
      change rawOrbitMap F ζ hζ w ρ (c • a.val) p = _
      exact congrFun ((rawOrbitMap F ζ hζ w ρ).map_smul c a.val) p }

@[simp] theorem orbitSectionMap_value (v : ordinaryKernel F ζ hζ w ρ)
    (p : P F ζ hζ w) :
    sectionValue F ζ hζ w m (ψ F w)
        (orbitSectionMap F ζ hζ w ρ m hm hρ hgen v) p =
      quotientMap F ζ hζ w ρ 1 (ρ p.val v.val) := rfl

theorem orbitSectionMap_intertwines (p : P F ζ hζ w)
    (v : ordinaryKernel F ζ hζ w ρ) :
    orbitSectionMap F ζ hζ w ρ m hm hρ hgen
        (ordinaryKernelRepresentation F ζ hζ w ρ p v) =
      rightAction F ζ hζ w m hm (ψ F w) (J F ζ hζ w ρ) p
        (orbitSectionMap F ζ hζ w ρ m hm hρ hgen v) := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  funext a
  change quotientMap F ζ hζ w ρ 1 (ρ a.val (ρ p.val v.val)) =
    sectionValue F ζ hζ w m (ψ F w)
      (rightAction F ζ hζ w m hm (ψ F w) (J F ζ hζ w ρ) p
        (orbitSectionMap F ζ hζ w ρ m hm hρ hgen v)) a
  rw [rightAction_apply, orbitSectionMap_value]
  simp only [Subgroup.coe_mul, map_mul, Module.End.mul_apply]

set_option maxHeartbeats 1500000 in

theorem orbitSectionMap_injective :
    Function.Injective (orbitSectionMap F ζ hζ w ρ m hm hρ hgen) := by
  letI := KPLocalSmoothRepresentation.finiteCoverTopology F ζ hζ w m
  letI := (KPPGLLocalCover.finite_topological_cover F ζ hζ w m hm).2.2.1
  intro a b hab
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply eq_zero_of_all_quotientMap_eq_zero F ζ hζ w ρ m hm hρ
  intro t
  by_cases ht : t = 0
  · subst t
    rw [map_sub, (quotientMap_zero_eq_zero_iff F ζ hζ w ρ a.val).mpr a.property,
      (quotientMap_zero_eq_zero_iff F ζ hζ w ρ b.val).mpr b.property, sub_self]
  · let c : (K F w)ˣ := Units.mk0 t ht
    obtain ⟨q, hq⟩ := (quotientHomeomorph F ζ hζ w m hm).surjective c
    obtain ⟨p, rfl⟩ := Quotient.exists_rep q
    have hp : slope F ζ hζ w p = c := by
      rw [← quotientHomeomorph_mk F ζ hζ w m hm p]
      exact hq
    have hh := congrArg (fun f => sectionValue F ζ hζ w m (ψ F w) f p) hab
    simp only [orbitSectionMap_value] at hh
    have hz : quotientMap F ζ hζ w ρ 1 (ρ p.val (a.val - b.val)) = 0 := by
      rw [map_sub, map_sub, hh]
      exact sub_self _
    have hz := (quotient_orbit_zero_iff F ζ hζ w ρ m hm p (a.val - b.val)).mp hz
    rw [hp] at hz
    exact hz

@[simp] theorem orbitSectionMap_at_one (v : ordinaryKernel F ζ hζ w ρ) :
    sectionValue F ζ hζ w m (ψ F w)
        (orbitSectionMap F ζ hζ w ρ m hm hρ hgen v) 1 =
      quotientMap F ζ hζ w ρ 1 v.val := by
  rw [orbitSectionMap_value]
  simp only [Subgroup.coe_one, map_one, Module.End.one_apply]

def frequencyCoset (u : ℤ) (t₀ : (K F w)ˣ) : Set (K F w) :=
  {t | t - (t₀ : K F w) ∈ localFiniteAnnihilator F w (finiteCompletionBall F w u)}

private theorem quotientMap_projector_indicator (u : ℤ) (t s : K F w) (v : V) :
    quotientMap F ζ hζ w ρ t (projector F ζ hζ w ρ m hm hρ u s v) =
      if t - s ∈ localFiniteAnnihilator F w (finiteCompletionBall F w u) then
        quotientMap F ζ hζ w ρ t v else 0 := by
  classical
  by_cases h : t - s ∈ localFiniteAnnihilator F w (finiteCompletionBall F w u)
  · rw [if_pos h, ← projector_eq_of_sub_mem_annihilator F ζ hζ w ρ m hm hρ u t s h]
    exact quotientMap_projector F ζ hζ w ρ m hm hρ u t v
  · rw [if_neg h, ← quotientMap_projector F ζ hζ w ρ m hm hρ u t]
    have hh := LinearMap.congr_fun
      (projector_orthogonal F ζ hζ w ρ m hm hρ u t s h) v
    change projector F ζ hζ w ρ m hm hρ u t
      (projector F ζ hζ w ρ m hm hρ u s v) = 0 at hh
    rw [hh, map_zero]

theorem rawOrbitMap_projector_chart (u : ℤ) (t₀ : (K F w)ˣ)
    (v : V) (c : LocalChart F ζ hζ w m) (t : c.ball.domain) :
    rawOrbitMap F ζ hζ w ρ (projector F ζ hζ w ρ m hm hρ u (t₀ : K F w) v)
        (c.lift t) =
      if (t.val : K F w) ∈ frequencyCoset F w u t₀ then
        rawOrbitMap F ζ hζ w ρ v (c.lift t) else 0 := by
  classical
  let p := c.lift t
  have hp : (slope F ζ hζ w p : K F w) = (t.val : K F w) :=
    congrArg (fun a : (K F w)ˣ => (a : K F w)) (c.slope_lift t)
  let L := quotientTransport F ζ hζ w ρ m hm p 1 (t.val : K F w)
    (by rw [one_mul, hp])
  have hh := congrArg L
    (quotientMap_projector_indicator F ζ hζ w ρ m hm hρ u
      (t.val : K F w) (t₀ : K F w) v)
  change rawOrbitMap F ζ hζ w ρ
    (projector F ζ hζ w ρ m hm hρ u (t₀ : K F w) v) p = _ at hh
  change _ = if (t.val : K F w) - (t₀ : K F w) ∈
      localFiniteAnnihilator F w (finiteCompletionBall F w u) then _ else _
  split_ifs with h
  · rw [if_pos h] at hh
    exact hh
  · rw [if_neg h, map_zero] at hh
    exact hh

theorem projector_mem_ordinaryKernel (u : ℤ) (t₀ : (K F w)ˣ)
    (hzero : (0 : K F w) ∉ frequencyCoset F w u t₀) (v : V) :
    projector F ζ hζ w ρ m hm hρ u (t₀ : K F w) v ∈
      ordinaryKernel F ζ hζ w ρ := by
  apply (quotientMap_zero_eq_zero_iff F ζ hζ w ρ _).mp
  have ht : -(t₀ : K F w) ∉
      localFiniteAnnihilator F w (finiteCompletionBall F w u) := by
    simpa only [frequencyCoset, Set.mem_setOf_eq, zero_sub] using hzero
  have hx : ∃ x ∈ finiteCompletionBall F w u,
      localFiniteCharacter F w (x * -(t₀ : K F w)) ≠ 1 := by
    classical
    simpa only [mem_localFiniteAnnihilator, not_forall, exists_prop] using ht
  obtain ⟨x, hx, hχ⟩ := hx
  have hχ' : (localFiniteCharacter F w ((t₀ : K F w) * x) : ℂ) ≠ 1 := by
    intro he
    apply hχ
    have he' : localFiniteCharacter F w ((t₀ : K F w) * x) = 1 := Subtype.ext he
    rw [mul_neg, mul_comm x, AddChar.map_neg_eq_inv, he', inv_one]
  have he := congrArg (quotientMap F ζ hζ w ρ 0)
    (projector_eigen F ζ hζ w ρ m hm hρ u (t₀ : K F w) x hx v)
  change quotientMap F ζ hζ w ρ 0
      (ρ (KPLocalSmoothRepresentation.upperRoot F ζ hζ w (Multiplicative.ofAdd x))
        (projector F ζ hζ w ρ m hm hρ u (t₀ : K F w) v)) = _ at he
  have hq := rootCoinvariantsMk_equivariant ρ
    (KPLocalSmoothRepresentation.upperRoot F ζ hζ w) (frequencyCharacter F w 0)
    (Multiplicative.ofAdd x) (projector F ζ hζ w ρ m hm hρ u (t₀ : K F w) v)
  change quotientMap F ζ hζ w ρ 0 _ = _ at hq
  rw [hq, map_smul] at he
  have hphase : (frequencyCharacter F w 0 (Multiplicative.ofAdd x) : ℂ) = 1 := by
    change (localFiniteCharacter F w (0 * x) : ℂ) = 1
    rw [zero_mul, AddChar.map_zero_eq_one]
    rfl
  rw [hphase, one_smul] at he
  have hz : ((localFiniteCharacter F w ((t₀ : K F w) * x) : ℂ) - 1) •
      quotientMap F ζ hζ w ρ 0
        (projector F ζ hζ w ρ m hm hρ u (t₀ : K F w) v) = 0 := by
    rw [sub_smul, one_smul, ← he]
    exact sub_self _
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hχ')

theorem projector_preserves_ordinaryKernel (u : ℤ) (t₀ : (K F w)ˣ)
    (v : ordinaryKernel F ζ hζ w ρ) :
    projector F ζ hζ w ρ m hm hρ u (t₀ : K F w) v.val ∈
      ordinaryKernel F ζ hζ w ρ := by
  apply (quotientMap_zero_eq_zero_iff F ζ hζ w ρ _).mp
  rw [quotientMap_projector_indicator F ζ hζ w ρ m hm hρ]
  have hv := (quotientMap_zero_eq_zero_iff F ζ hζ w ρ v.val).mpr v.property
  rw [hv]
  split_ifs <;> rfl

theorem orbitSectionMap_projector_chart (u : ℤ) (t₀ : (K F w)ˣ)
    (v : ordinaryKernel F ζ hζ w ρ) (c : LocalChart F ζ hζ w m)
    (t : c.ball.domain) :
    chartValue F ζ hζ w m (ψ F w) c
        (orbitSectionMap F ζ hζ w ρ m hm hρ hgen
          ⟨projector F ζ hζ w ρ m hm hρ u (t₀ : K F w) v.val,
            projector_preserves_ordinaryKernel F ζ hζ w ρ m hm hρ u t₀ v⟩) t =
      if (t.val : K F w) ∈ frequencyCoset F w u t₀ then
        chartValue F ζ hζ w m (ψ F w) c
          (orbitSectionMap F ζ hζ w ρ m hm hρ hgen v) t else 0 := by
  change rawOrbitMap F ζ hζ w ρ
    (projector F ζ hζ w ρ m hm hρ u (t₀ : K F w) v.val) (c.lift t) =
    if (t.val : K F w) ∈ frequencyCoset F w u t₀ then
      rawOrbitMap F ζ hζ w ρ v.val (c.lift t) else 0
  exact rawOrbitMap_projector_chart F ζ hζ w ρ m hm hρ u t₀ v.val c t

end DedekindZetaZeroFree.KPKirillovOrbitMapFaithful

end
end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.FiniteExceptionalRepresentationData
section

















open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel

namespace DedekindZetaZeroFree.KPLocalExceptionalConstruction

open KPLocalPrincipalSeries KPLocalStoneVonNeumann
open KPRankOneShellContinuation KPRankOneForwardTestVector

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (q : HeightOneSpectrum (𝓞 F))

variable (S : CanonicalFiniteInducingData F ζ hζ q)

def actualGoodCompactSplit
    (ht : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3) :
    KPTameCompact.K0 F q →* ActualCover F ζ hζ q :=
  (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)).comp
    (KPGoodCompactSplitting.kStar F ζ hζ q ht)

end
end DedekindZetaZeroFree.KPLocalExceptionalConstruction

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Kirillov.OrbitSectionIsomorphism
section






noncomputable section

set_option maxHeartbeats 1200000

namespace DedekindZetaZeroFree.KPKirillovOrbitMapSurjective

open scoped NumberField Classical TensorProduct
open NumberField IsDedekindDomain
open KPKirillovGenuineSectionCharts KPKirillovProjectorGerms
open KPKirillovFiniteBallProjectors KPKirillovOrbitMapFaithful

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
  (w : HeightOneSpectrum (𝓞 F))
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (KPLocalSmoothRepresentation.FiniteCover F ζ hζ w) V)
  (m : ℕ) (hm : KPLocalChartTopology.MatrixChartDepth F w m)
  (hρ : IsSmooth F ζ hζ w m ρ)
  (hgen : KPLocalSmoothRepresentation.genuine F ζ hζ w ρ)

def spectralPatch (u : ℤ) (t₀ : (K F w)ˣ) : Set (K F w)ˣ :=
  {t | (t : K F w) ∈ frequencyCoset F w u t₀}

private theorem values_eq_of_chart_eq
    (f g : Sections F ζ hζ w m (ψ F w) (J F ζ hζ w ρ))
    (c : LocalChart F ζ hζ w m) (t : c.ball.domain)
    (p : P F ζ hζ w) (hp : slope F ζ hζ w p = t.val)
    (heq : chartValue F ζ hζ w m (ψ F w) c f t =
      chartValue F ζ hζ w m (ψ F w) c g t) :
    sectionValue F ζ hζ w m (ψ F w) f p =
      sectionValue F ζ hζ w m (ψ F w) g p := by
  have hH : p * (c.lift t)⁻¹ ∈ H F ζ hζ w := by
    change slope F ζ hζ w (p * (c.lift t)⁻¹) = 1
    rw [map_mul, map_inv, c.slope_lift, hp, mul_inv_cancel]
  obtain ⟨⟨b, e⟩, hbe, _⟩ := H_decomposition F ζ hζ w
    ⟨p * (c.lift t)⁻¹, hH⟩
  have hpe : p = (n F ζ hζ w b * z F ζ hζ w e) * c.lift t := by
    rw [← hbe]
    exact (inv_mul_cancel_right p (c.lift t)).symm
  rw [hpe, sections_covariance, sections_covariance]
  exact congrArg (fun v =>
    (((ψ F w (Multiplicative.ofAdd b) * iota F ζ hζ e : ℂˣ) : ℂ)) • v) heq

private theorem spectralPatch_open (u : ℤ) (t₀ : (K F w)ˣ) :
    IsOpen (spectralPatch F w u t₀) := by
  unfold spectralPatch frequencyCoset
  rw [localFiniteAnnihilator_finiteCompletionBall]
  exact (isOpen_finiteCompletionBall_coset F w t₀ _).preimage Units.continuous_val

private theorem spectralPatch_self (u : ℤ) (t₀ : (K F w)ˣ) :
    t₀ ∈ spectralPatch F w u t₀ := by
  change (t₀ : K F w) - t₀ ∈ localFiniteAnnihilator F w (finiteCompletionBall F w u)
  simp

private theorem exists_small_spectralPatch (t₀ : (K F w)ˣ)
    (W : Set (K F w)ˣ) (hW : IsOpen W) (htW : t₀ ∈ W) :
    ∃ u : ℤ, spectralPatch F w u t₀ ⊆ W ∧
      (0 : K F w) ∉ frequencyCoset F w u t₀ := by
  have hopen : IsOpen ((Units.val : (K F w)ˣ → K F w) '' W) :=
    IsOpenUnits.isOpenEmbedding_unitsVal.isOpenMap _ hW
  obtain ⟨n, _, hn⟩ := (finiteCompletionBall_hasBasis_nhds F w (t₀ : K F w)).mem_iff.mp
    (hopen.mem_nhds ⟨t₀, htW, rfl⟩)
  refine ⟨-n - (localDifferentExponent F w : ℤ), ?_, ?_⟩
  · intro t ht
    have hx := hn (show (t : K F w) - t₀ ∈ finiteCompletionBall F w n by
      simpa [spectralPatch, frequencyCoset, localFiniteAnnihilator_finiteCompletionBall] using ht)
    obtain ⟨s, hs, heq⟩ := hx
    exact (Units.val_injective heq) ▸ hs
  · intro hz
    have hx := hn (show (0 : K F w) - t₀ ∈ finiteCompletionBall F w n by
      simpa [frequencyCoset, localFiniteAnnihilator_finiteCompletionBall] using hz)
    obtain ⟨s, _, hs⟩ := hx
    exact s.ne_zero hs

include hm hρ in
private theorem raw_chart_locallyConstant (v : V) (c : LocalChart F ζ hζ w m) :
    IsLocallyConstant (fun t : c.ball.domain => rawOrbitMap F ζ hζ w ρ v (c.lift t)) := by
  letI := KPLocalSmoothRepresentation.finiteCoverTopology F ζ hζ w m
  letI := (KPPGLLocalCover.finite_topological_cover F ζ hζ w m hm).2.2.1
  exact ((smoothRepresentation_orbit_isLocallyConstant ρ hρ v).comp
    (quotientMap F ζ hζ w ρ 1)).comp_continuous
      (continuous_subtype_val.comp c.continuous_lift)

theorem exists_spectral_patch_lift (t₀ : (K F w)ˣ)
    (c : LocalChart F ζ hζ w m) (ht₀ : t₀ ∈ c.ball.domain)
    (W : Set (K F w)ˣ) (hW : IsOpen W) (htW : t₀ ∈ W)
    (e : J F ζ hζ w ρ) :
    ∃ (u : ℤ) (v : V),
      quotientMap F ζ hζ w ρ 1 (ρ (c.lift ⟨t₀, ht₀⟩).val v) = e ∧
      spectralPatch F w u t₀ ⊆ c.ball.domain ∩ W ∧
      ∃ hzero : (0 : K F w) ∉ frequencyCoset F w u t₀,
      ∃ f : Sections F ζ hζ w m (ψ F w) (J F ζ hζ w ρ),
        (∀ t : c.ball.domain, t.val ∈ spectralPatch F w u t₀ →
          rawOrbitMap F ζ hζ w ρ v (c.lift t) = e) ∧
        (∀ p : P F ζ hζ w, slope F ζ hζ w p ∉ spectralPatch F w u t₀ →
          sectionValue F ζ hζ w m (ψ F w) f p = 0) ∧
        (∀ t : c.ball.domain, chartValue F ζ hζ w m (ψ F w) c f t =
          if t.val ∈ spectralPatch F w u t₀ then e else 0) ∧
        orbitSectionMap F ζ hζ w ρ m hm hρ hgen
          ⟨projector F ζ hζ w ρ m hm hρ u (t₀ : K F w) v,
            projector_mem_ordinaryKernel F ζ hζ w ρ m hm hρ u t₀ hzero v⟩ = f := by
  obtain ⟨v₀, hv₀⟩ := rootCoinvariantsMk_surjective ρ
    (KPLocalSmoothRepresentation.upperRoot F ζ hζ w) (ψ F w) e
  let p₀ := c.lift ⟨t₀, ht₀⟩
  let v := ρ p₀.val⁻¹ v₀
  have hv : rawOrbitMap F ζ hζ w ρ v p₀ = e := by
    change quotientMap F ζ hζ w ρ 1 (ρ p₀.val (ρ p₀.val⁻¹ v₀)) = e
    simpa only [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply, quotientMap] using hv₀
  let L := {t : c.ball.domain | rawOrbitMap F ζ hζ w ρ v (c.lift t) = e}
  have hL : IsOpen L := (raw_chart_locallyConstant F ζ hζ w ρ m hm hρ v c).isOpen_fiber e
  let W' := Subtype.val '' L ∩ W
  have hW' : IsOpen W' :=
    ((c.ball.open_domain.isOpenEmbedding_subtypeVal).isOpenMap _ hL).inter hW
  obtain ⟨u, hu, hzero⟩ := exists_small_spectralPatch F w t₀ W' hW'
    ⟨⟨⟨t₀, ht₀⟩, hv, rfl⟩, htW⟩
  have hD : spectralPatch F w u t₀ ⊆ c.ball.domain ∩ W := by
    intro t ht
    obtain ⟨⟨s, _, rfl⟩, hW⟩ := hu ht
    exact ⟨s.property, hW⟩
  have hconst : ∀ t : c.ball.domain, t.val ∈ spectralPatch F w u t₀ →
      rawOrbitMap F ζ hζ w ρ v (c.lift t) = e := by
    intro t ht
    obtain ⟨s, hs, heq⟩ := (hu ht).1
    have heq' : s = t := Subtype.ext heq
    exact heq' ▸ hs
  let f := orbitSectionMap F ζ hζ w ρ m hm hρ hgen
    ⟨projector F ζ hζ w ρ m hm hρ u (t₀ : K F w) v,
      projector_mem_ordinaryKernel F ζ hζ w ρ m hm hρ u t₀ hzero v⟩
  refine ⟨u, v, hv, hD, hzero, f, hconst, ?_, ?_, rfl⟩
  · intro p hp
    obtain ⟨d, ht, _⟩ := exists_localChart F ζ hζ w m hm
      (slope F ζ hζ w p) Set.univ isOpen_univ (Set.mem_univ _)
    let t : d.ball.domain := ⟨slope F ζ hζ w p, ht⟩
    have heq := values_eq_of_chart_eq F ζ hζ w ρ m f 0 d t p rfl
    apply heq
    change rawOrbitMap F ζ hζ w ρ
      (projector F ζ hζ w ρ m hm hρ u (t₀ : K F w) v) (d.lift t) = 0
    rw [rawOrbitMap_projector_chart F ζ hζ w ρ m hm hρ]
    exact if_neg hp
  · intro t
    change rawOrbitMap F ζ hζ w ρ
      (projector F ζ hζ w ρ m hm hρ u (t₀ : K F w) v) (c.lift t) = _
    rw [rawOrbitMap_projector_chart F ζ hζ w ρ m hm hρ]
    by_cases ht : t.val ∈ spectralPatch F w u t₀
    · simp only [show (t.val : K F w) ∈ frequencyCoset F w u t₀ from ht,
        ht, if_true, hconst t ht]
    · exact (if_neg ht).trans (if_neg ht).symm

private theorem finite_cutoff_mem {X E I : Type*} [AddCommGroup E] [Module ℂ E]
    (M : Submodule ℂ (X → E)) (D : I → Set X) (T : Finset I) (f : X → E)
    (hstab : ∀ i ∈ T, ∀ g ∈ M, (D i).indicator g ∈ M)
    (hloc : ∀ i ∈ T, (D i).indicator f ∈ M)
    (hs : ∀ x, (∀ i ∈ T, x ∉ D i) → f x = 0) : f ∈ M := by
  classical
  induction T using Finset.induction_on generalizing f with
  | empty =>
    have hf : f = 0 := funext fun x => hs x (by simp)
    rw [hf]
    exact M.zero_mem
  | @insert i T hi ih =>
    have hfi : (D i).indicator f ∈ M := hloc i (by simp)
    let f' := f - (D i).indicator f
    have hf' : f' ∈ M := by
      apply ih f'
      · intro j hj
        exact hstab j (Finset.mem_insert_of_mem hj)
      · intro j hj
        have heq : (D j).indicator f' =
            (D j).indicator f - (D i).indicator ((D j).indicator f) := by
          funext x
          by_cases hxi : x ∈ D i <;> by_cases hxj : x ∈ D j <;>
            simp [f', hxi, hxj]
        rw [heq]
        exact M.sub_mem (hloc j (Finset.mem_insert_of_mem hj))
          (hstab i (by simp) _ (hloc j (Finset.mem_insert_of_mem hj)))
      · intro x hx
        by_cases hxi : x ∈ D i
        · simp [f', hxi]
        · have hf := hs x (by
            intro j hj
            rcases Finset.mem_insert.mp hj with rfl | hj
            · exact hxi
            · exact hx j hj)
          simp [f', hxi, hf]
    have heq : f = f' + (D i).indicator f := by dsimp [f']; abel
    rw [heq]
    exact M.add_mem hf' hfi

private theorem projector_value (u : ℤ) (t₀ : (K F w)ˣ)
    (v : ordinaryKernel F ζ hζ w ρ) (p : P F ζ hζ w) :
    sectionValue F ζ hζ w m (ψ F w)
      (orbitSectionMap F ζ hζ w ρ m hm hρ hgen
        ⟨projector F ζ hζ w ρ m hm hρ u (t₀ : K F w) v.val,
          projector_preserves_ordinaryKernel F ζ hζ w ρ m hm hρ u t₀ v⟩) p =
      if slope F ζ hζ w p ∈ spectralPatch F w u t₀ then
        sectionValue F ζ hζ w m (ψ F w)
          (orbitSectionMap F ζ hζ w ρ m hm hρ hgen v) p else 0 := by
  obtain ⟨c, ht, _⟩ := exists_localChart F ζ hζ w m hm
    (slope F ζ hζ w p) Set.univ isOpen_univ (Set.mem_univ _)
  let t : c.ball.domain := ⟨slope F ζ hζ w p, ht⟩
  have hp := orbitSectionMap_projector_chart F ζ hζ w ρ m hm hρ hgen u t₀ v c t
  by_cases h : slope F ζ hζ w p ∈ spectralPatch F w u t₀
  · rw [if_pos h]
    apply values_eq_of_chart_eq F ζ hζ w ρ m _ _ c t p rfl
    simpa only [show (t.val : K F w) ∈ frequencyCoset F w u t₀ from h, if_true] using hp
  · rw [if_neg h]
    apply values_eq_of_chart_eq F ζ hζ w ρ m _ 0 c t p rfl
    change chartValue F ζ hζ w m (ψ F w) c
      (orbitSectionMap F ζ hζ w ρ m hm hρ hgen _) t = 0
    simpa only [show (t.val : K F w) ∉ frequencyCoset F w u t₀ from h, if_false] using hp

private theorem standardCharacter_locallyConstant : IsLocallyConstant (ψ F w) := by
  change IsLocallyConstant (fun x : Multiplicative (K F w) =>
    Circle.toUnits (localFiniteCharacter F w (1 * Multiplicative.toAdd x)))
  simpa only [one_mul, Function.comp_def] using
    ((isLocallyConstant_localFiniteCharacter F w).comp_continuous
      (show Continuous (Multiplicative.toAdd : Multiplicative (K F w) → K F w)
        from continuous_id)).comp Circle.toUnits

private theorem patch_surjective (c : LocalChart F ζ hζ w m)
    (f : PatchSections F ζ hζ w m (ψ F w) c (J F ζ hζ w ρ)) :
    ∃ v, orbitSectionMap F ζ hζ w ρ m hm hρ hgen v = f.val := by
  let M := (rawOrbitMap F ζ hζ w ρ |>.comp (ordinaryKernel F ζ hζ w ρ).subtype).range
  let g := chartValue F ζ hζ w m (ψ F w) c f.val
  have hg : IsLocallyConstant g := by
    have h := (patchEquiv F ζ hζ w m hm (ψ F w)
      (standardCharacter_locallyConstant F w) c (J F ζ hζ w ρ) f).property.1
    convert h using 1
    funext t
    exact (patchEquiv_value F ζ hζ w m hm (ψ F w)
      (standardCharacter_locallyConstant F w) c f t).symm
  have hl (x : c.ball.domain) :
      ∃ u : ℤ, x.val ∈ spectralPatch F w u x.val ∧
        ∃ v : ordinaryKernel F ζ hζ w ρ,
          ∀ p : P F ζ hζ w, rawOrbitMap F ζ hζ w ρ v.val p =
            if slope F ζ hζ w p ∈ spectralPatch F w u x.val then
              sectionValue F ζ hζ w m (ψ F w) f.val p else 0 := by
    let W := Subtype.val '' {t : c.ball.domain | g t = g x}
    have hW : IsOpen W := c.ball.open_domain.isOpenEmbedding_subtypeVal.isOpenMap _
      (hg.isOpen_fiber (g x))
    obtain ⟨u, v, hv, hD, hzero, f₀, hc, hs, hf, hT⟩ :=
      exists_spectral_patch_lift F ζ hζ w ρ m hm hρ hgen x.val c x.property W hW
        ⟨x, rfl, rfl⟩ (g x)
    let v' : ordinaryKernel F ζ hζ w ρ :=
      ⟨projector F ζ hζ w ρ m hm hρ u (x.val : K F w) v,
        projector_mem_ordinaryKernel F ζ hζ w ρ m hm hρ u x.val hzero v⟩
    refine ⟨u, spectralPatch_self F w u x.val, v', ?_⟩
    intro p
    change sectionValue F ζ hζ w m (ψ F w)
      (orbitSectionMap F ζ hζ w ρ m hm hρ hgen v') p = _
    rw [show orbitSectionMap F ζ hζ w ρ m hm hρ hgen v' = f₀ from hT]
    by_cases hp : slope F ζ hζ w p ∈ spectralPatch F w u x.val
    · rw [if_pos hp]
      let t : c.ball.domain := ⟨slope F ζ hζ w p, (hD hp).1⟩
      apply values_eq_of_chart_eq F ζ hζ w ρ m f₀ f.val c t p rfl
      rw [hf, if_pos hp]
      obtain ⟨s, hs, heq⟩ := (hD hp).2
      have heq' : s = t := Subtype.ext heq
      exact (heq' ▸ hs).symm
    · rw [if_neg hp]
      exact hs p hp
  choose u hu v hv using hl
  obtain ⟨T, hT⟩ := c.ball.compact_domain.elim_finite_subcover
    (fun x : c.ball.domain => spectralPatch F w (u x) x.val)
    (fun x => spectralPatch_open F w (u x) x.val)
    (by intro x hx; exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hu ⟨x, hx⟩⟩)
  have hmem : sectionValue F ζ hζ w m (ψ F w) f.val ∈ M := by
    apply finite_cutoff_mem M
      (fun x : c.ball.domain => (slope F ζ hζ w) ⁻¹' spectralPatch F w (u x) x.val) T
    · intro x hx g hg
      obtain ⟨v₀, rfl⟩ := hg
      refine ⟨⟨projector F ζ hζ w ρ m hm hρ (u x) (x.val : K F w) v₀.val,
        projector_preserves_ordinaryKernel F ζ hζ w ρ m hm hρ (u x) x.val v₀⟩, ?_⟩
      funext p
      change sectionValue F ζ hζ w m (ψ F w)
        (orbitSectionMap F ζ hζ w ρ m hm hρ hgen
          ⟨projector F ζ hζ w ρ m hm hρ (u x) (x.val : K F w) v₀.val,
            projector_preserves_ordinaryKernel F ζ hζ w ρ m hm hρ (u x) x.val v₀⟩) p = _
      rw [projector_value F ζ hζ w ρ m hm hρ hgen]
      by_cases hp : slope F ζ hζ w p ∈ spectralPatch F w (u x) x.val <;>
        simp [hp, Set.indicator, Set.mem_preimage, orbitSectionMap_value]
    · intro x hx
      refine ⟨v x, ?_⟩
      funext p
      exact (hv x p).trans (by
        by_cases hp : slope F ζ hζ w p ∈ spectralPatch F w (u x) x.val <;>
          simp [hp, Set.indicator, Set.mem_preimage])
    · intro p hp
      apply f.property p
      intro hpc
      obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hT hpc)
      obtain ⟨hx, hpx⟩ := Set.mem_iUnion.mp hx
      exact hp x hx hpx
  obtain ⟨v₀, hv₀⟩ := hmem
  refine ⟨v₀, ?_⟩
  apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
  exact hv₀

theorem orbitSectionMap_surjective :
    Function.Surjective (orbitSectionMap F ζ hζ w ρ m hm hρ hgen) := by
  intro f
  obtain ⟨r, c, v, hf⟩ := finite_patch_decomposition F ζ hζ w m hm (ψ F w)
    (standardCharacter_locallyConstant F w) f
  choose x hx using fun i => patch_surjective F ζ hζ w ρ m hm hρ hgen (c i) (v i)
  refine ⟨∑ i, x i, ?_⟩
  rw [map_sum]
  exact (Finset.sum_congr rfl (fun i _ => hx i)).trans hf.symm

def orbitEquiv : (ordinaryKernel F ζ hζ w ρ) ≃ₗ[ℂ]
    Sections F ζ hζ w m (ψ F w) (J F ζ hζ w ρ) :=
  LinearEquiv.ofBijective (orbitSectionMap F ζ hζ w ρ m hm hρ hgen)
    ⟨orbitSectionMap_injective F ζ hζ w ρ m hm hρ hgen,
      orbitSectionMap_surjective F ζ hζ w ρ m hm hρ hgen⟩

@[simp] theorem orbitEquiv_apply (v : ordinaryKernel F ζ hζ w ρ) :
    orbitEquiv F ζ hζ w ρ m hm hρ hgen v =
      orbitSectionMap F ζ hζ w ρ m hm hρ hgen v := by
  rfl

theorem orbitEquiv_symm_intertwines (p : P F ζ hζ w)
    (f : Sections F ζ hζ w m (ψ F w) (J F ζ hζ w ρ)) :
    (orbitEquiv F ζ hζ w ρ m hm hρ hgen).symm
      (rightAction F ζ hζ w m hm (ψ F w) (J F ζ hζ w ρ) p f) =
    ordinaryKernelRepresentation F ζ hζ w ρ p
      ((orbitEquiv F ζ hζ w ρ m hm hρ hgen).symm f) := by
  apply (orbitEquiv F ζ hζ w ρ m hm hρ hgen).injective
  let E := orbitEquiv F ζ hζ w ρ m hm hρ hgen
  exact (E.apply_symm_apply _).trans (((orbitSectionMap_intertwines
    F ζ hζ w ρ m hm hρ hgen p (E.symm f)).trans
    (congrArg (rightAction F ζ hζ w m hm (ψ F w) (J F ζ hζ w ρ) p)
      (E.apply_symm_apply f))).symm)

@[simp] theorem orbitEquiv_symm_quotient
    (f : Sections F ζ hζ w m (ψ F w) (J F ζ hζ w ρ)) :
    quotientMap F ζ hζ w ρ 1
      ((orbitEquiv F ζ hζ w ρ m hm hρ hgen).symm f).val =
        sectionValue F ζ hζ w m (ψ F w) f 1 := by
  rw [← orbitSectionMap_at_one F ζ hζ w ρ m hm hρ hgen]
  change sectionValue F ζ hζ w m (ψ F w)
    ((orbitEquiv F ζ hζ w ρ m hm hρ hgen)
      ((orbitEquiv F ζ hζ w ρ m hm hρ hgen).symm f)) 1 = _
  rw [LinearEquiv.apply_symm_apply]

end DedekindZetaZeroFree.KPKirillovOrbitMapSurjective

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Periods.WildPartialPeriodFactorization
section







noncomputable section

open scoped NumberField

open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPWildPartialPeriodFactorization

open KPLocalExceptionalConstruction

variable (F : Type) [Field F] [NumberField F]

variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def wildPlaces : Set (HeightOneSpectrum (𝓞 F)) :=
  {q | (3 : 𝓞 F) ∈ q.asIdeal}

theorem wildPlaces_finite : (wildPlaces F).Finite := by
  have h3 : (3 : 𝓞 F) ≠ 0 := by norm_num
  simpa only [wildPlaces, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] using
    (Ideal.finite_factors (I := Ideal.span {(3 : 𝓞 F)})
      (by
        intro h
        apply h3
        exact Ideal.span_singleton_eq_bot.mp h))

abbrev WildPlace := ↥(wildPlaces F)

instance wildPlaceFintype : Fintype (WildPlace F) :=
  (wildPlaces_finite F).fintype

end DedekindZetaZeroFree.KPWildPartialPeriodFactorization

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RootIndependenceAndExactness
section






set_option autoImplicit false
noncomputable section
namespace DedekindZetaZeroFree.KPLocalTameIntertwiningBlock
open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation KPRankOneForwardTestVector KPRankOneOppositeZero

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))

section LegacyRootCompatibility
variable (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
  (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
  (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
  (ξ ξ' : (valuation (LocalField F q)).integer)
  (hξ : IsPrimitiveRoot ξ 3) (hξ' : IsPrimitiveRoot ξ' 3)

end LegacyRootCompatibility

def rawInducingAlias (S : CanonicalFiniteInducingData F ζ hζ q) :
    KPExceptionalRaw.RawFiniteInducingData F ζ hζ q where
  D := S.D
  groupD := S.groupD
  finiteD := S.finiteD
  cubeClassEquiv := S.cubeClassEquiv
  heisenberg := S.heisenberg
  borel := S.borel
  borel_eq := S.borel_eq
  torus_full := S.torus_full
  coordinate_lift := S.coordinate_lift
  cube_class := S.cube_class
  center_exact := S.center_exact
  cube_actual := S.cube_actual
  central := S.central
  central_actual := S.central_actual
  central_character := S.central_character
  center_parameterization := S.center_parameterization
  prescribed_center := S.prescribed_center
  split_scalars := S.split_scalars
  polarization := S.polarization
  iwasawa := S.iwasawa
  openCell := S.openCell
  openCell_ordinary := S.openCell_ordinary

end DedekindZetaZeroFree.KPLocalTameIntertwiningBlock

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Complex.CompactCasimirTransfer
section






section

namespace DedekindZetaZeroFree.KPCplxHarmonicExtraction.CasimirTransfer.Transfer

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts MeasureTheory
open scoped Matrix

noncomputable def compactBasis : Fin 1 → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun _ j => Complex.I • ((1 / (Real.sqrt 2 : ℂ)) •
    (![!![1, 0; 0, -1], !![0, 1; 1, 0], !![0, Complex.I; -Complex.I, 0]] j))

theorem compactBasis_skew (i : Fin 1) (j : Fin 3) :
    star (compactBasis i j) = -compactBasis i j := by
  fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [compactBasis, Matrix.star_apply, Matrix.conjTranspose_apply]

noncomputable def compactCharacterSecondDerivative (ℓ : ℕ) (j : Fin 3)
    (k : ComplexSU2) : ℂ :=
  RepresentationTheory.KPCompactHarmonicTruncation.Casimir.rankOneSecondDerivative
    compactBasis compactBasis_skew ℓ (0, j)
    ⟨(k : Matrix (Fin 2) (Fin 2) ℂ),
      (Matrix.mem_specialUnitaryGroup_iff.mp k.property).1⟩

open scoped Matrix.Norms.Elementwise in

noncomputable def compactRawDerivative (j : Fin 3) (f : ComplexGL2 → ℂ)
    (g : ComplexGL2) : ℂ :=
  fderiv ℝ (matrixFunction f) (g : Matrix (Fin 2) (Fin 2) ℂ)
    ((g : Matrix (Fin 2) (Fin 2) ℂ) * compactBasis 0 j)

end DedekindZetaZeroFree.KPCplxHarmonicExtraction.CasimirTransfer.Transfer

end

section

namespace DedekindZetaZeroFree.KPCplxHarmonicExtraction.CasimirTransfer.Transfer

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts MeasureTheory
open scoped Matrix.Norms.Elementwise

private theorem su2HarmonicCharacter_continuous_aux (ℓ : ℕ) :
    Continuous (su2HarmonicCharacter ℓ) := by
  have htrace : ∀ n : ℕ, Continuous (fun k : ComplexSU2 =>
      KPCompactHarmonic.symmetricPowerTrace n
        ⟨(k : Matrix (Fin 2) (Fin 2) ℂ),
          (Matrix.mem_specialUnitaryGroup_iff.mp k.property).1⟩) := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => simpa [KPCompactHarmonic.symmetricPowerTrace] using
        (continuous_const : Continuous (fun _ : ComplexSU2 => (1 : ℂ)))
    | one => simp only [KPCompactHarmonic.symmetricPowerTrace]; fun_prop
    | more n hn hn1 =>
        simp only [KPCompactHarmonic.symmetricPowerTrace]
        exact ((by fun_prop : Continuous (fun k : ComplexSU2 =>
            Matrix.trace (k : Matrix (Fin 2) (Fin 2) ℂ))).mul hn1).sub
          ((by fun_prop : Continuous (fun k : ComplexSU2 =>
            Matrix.det (k : Matrix (Fin 2) (Fin 2) ℂ))).mul hn)
  unfold su2HarmonicCharacter KPCompactHarmonic.rankOneCharacter
  simp only [(Matrix.mem_specialUnitaryGroup_iff.mp (Subtype.prop _)).2, one_pow, div_one]
  exact htrace (2 * ℓ)

private theorem orbit_continuous (s : ℝ) (f : PrincipalSeries s) (g : ComplexGL2) :
    Continuous (fun k : ComplexSU2 => f (g * complexSU2Embedding k)) := by
  have hfd : ContDiffOn ℝ (⊤ : ℕ∞) (matrixFunction (f : ComplexGL2 → ℂ))
      {A : Matrix (Fin 2) (Fin 2) ℂ | A.det ≠ 0} :=
    ((principalSeries_mem_iff s (f : ComplexGL2 → ℂ)).mp f.property).2
  have hφ : Continuous (fun k : ComplexSU2 =>
      (g : Matrix (Fin 2) (Fin 2) ℂ) * (k : Matrix (Fin 2) (Fin 2) ℂ)) :=
    continuous_const.mul continuous_subtype_val
  have hmaps : ∀ k : ComplexSU2,
      ((g : Matrix (Fin 2) (Fin 2) ℂ) * (k : Matrix (Fin 2) (Fin 2) ℂ)).det ≠ 0 := by
    intro k
    rw [Matrix.det_mul, (Matrix.mem_specialUnitaryGroup_iff.mp k.property).2, mul_one]
    exact Matrix.GeneralLinearGroup.det_ne_zero g
  refine (hfd.continuousOn.comp_continuous hφ hmaps).congr (fun k => ?_)
  simp only [Function.comp_apply]
  have hd : ((g : Matrix (Fin 2) (Fin 2) ℂ) * (k : Matrix (Fin 2) (Fin 2) ℂ)).det ≠ 0 :=
    hmaps k
  rw [matrixFunction, dif_pos hd]
  have harg : Matrix.GeneralLinearGroup.mkOfDetNeZero
      ((g : Matrix (Fin 2) (Fin 2) ℂ) * (k : Matrix (Fin 2) (Fin 2) ℂ)) hd =
      g * complexSU2Embedding k := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    rfl
  rw [harg]

private theorem characterAverage_integrable_finite (s : ℝ) (μ : Measure ComplexSU2)
    [IsFiniteMeasure μ] (ℓ : ℕ) (f : PrincipalSeries s) (g : ComplexGL2) :
    Integrable (fun k : ComplexSU2 =>
      star (su2HarmonicCharacter ℓ k) * f (g * complexSU2Embedding k)) μ := by
  letI : CompactSpace ComplexSU2 := isCompact_iff_compactSpace.mp (by
    convert complexSU2_isCompact using 1
    exact Subtype.range_coe.symm)
  exact (((su2HarmonicCharacter_continuous_aux ℓ).star.mul
    (orbit_continuous s f g)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

theorem characterAverage_linear_exists (s : ℝ) (μ : Measure ComplexSU2)
    [IsFiniteMeasure μ] (ℓ : ℕ) (g : ComplexGL2) :
    ∃ A : PrincipalSeries s →ₗ[ℂ] ℂ,
      ∀ f : PrincipalSeries s, A f = characterAverage s μ ℓ f g := by
  have hInt := fun f : PrincipalSeries s => characterAverage_integrable_finite s μ ℓ f g
  have hpt_add : ∀ f₁ f₂ : PrincipalSeries s,
      (fun k : ComplexSU2 =>
        star (su2HarmonicCharacter ℓ k) * (f₁ + f₂) (g * complexSU2Embedding k)) =
      fun k : ComplexSU2 => star (su2HarmonicCharacter ℓ k) * f₁ (g * complexSU2Embedding k) +
        star (su2HarmonicCharacter ℓ k) * f₂ (g * complexSU2Embedding k) := by
    intro f₁ f₂
    funext k
    have hco : (f₁ + f₂) (g * complexSU2Embedding k) =
        f₁ (g * complexSU2Embedding k) + f₂ (g * complexSU2Embedding k) := rfl
    rw [hco, mul_add]
  have hpt_smul : ∀ (c : ℂ) (f : PrincipalSeries s),
      (fun k : ComplexSU2 =>
        star (su2HarmonicCharacter ℓ k) * (c • f) (g * complexSU2Embedding k)) =
      fun k : ComplexSU2 => c * (star (su2HarmonicCharacter ℓ k) *
        f (g * complexSU2Embedding k)) := by
    intro c f
    funext k
    have hco : (c • f) (g * complexSU2Embedding k) = c * f (g * complexSU2Embedding k) := rfl
    rw [hco, mul_left_comm]
  refine ⟨{ toFun := fun f => characterAverage s μ ℓ f g
            map_add' := fun f₁ f₂ => ?_
            map_smul' := fun c f => ?_ }, fun f => rfl⟩
  · rw [characterAverage_formula, characterAverage_formula, characterAverage_formula,
      hpt_add f₁ f₂, integral_add (hInt f₁) (hInt f₂)]
    ring
  · rw [characterAverage_formula, characterAverage_formula, hpt_smul c f, integral_const_mul]
    simp only [smul_eq_mul, RingHom.id_apply]
    ring

end DedekindZetaZeroFree.KPCplxHarmonicExtraction.CasimirTransfer.Transfer

end

section

namespace DedekindZetaZeroFree.KPCplxHarmonicExtraction.CasimirTransfer.Transfer
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts MeasureTheory
open RepresentationTheory.KPCompactHarmonicTruncation.Casimir
open scoped Matrix.Norms.L2Operator Topology
theorem basis_trace (i : Fin 1) (j : Fin 3) : (compactBasis i j).trace = 0 := by
  fin_cases j <;> simp [compactBasis, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
noncomputable def compactCurve (j : Fin 3) (t : ℝ) : ComplexSU2 :=
  ⟨(basisExp compactBasis compactBasis_skew (0,j) t).val,
    Matrix.mem_specialUnitaryGroup_iff.mpr ⟨(basisExp compactBasis compactBasis_skew (0,j) t).property,
      basisExp_det_eq_one compactBasis compactBasis_skew basis_trace (0,j) t⟩⟩
private theorem cheb_smooth (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (chebR n) ∧ ContDiff ℝ (⊤ : ℕ∞) (chebR' n) := by
  induction n with
  | zero => exact ⟨contDiff_const, contDiff_const⟩
  | succ n ih =>
    simp only [chebR_succ, chebR'_succ]
    exact ⟨(contDiff_id.mul ih.2).sub ih.1, ((contDiff_id.mul ih.2).sub ih.1).sub ih.2⟩
private theorem raw_sym (n : ℕ) (u : RepresentationTheory.KPCompactHarmonicTruncation.RawU2) :
    RepresentationTheory.KPCompactHarmonicTruncation.rawSymmetricPowerTrace n u =
      KPCompactHarmonic.symmetricPowerTrace n u := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h h' => simp only [RepresentationTheory.KPCompactHarmonicTruncation.rawSymmetricPowerTrace,
      KPCompactHarmonic.symmetricPowerTrace, h, h']
private theorem char_eq (n : ℕ) (k : ComplexSU2) :
    su2HarmonicCharacter n k = chebR n ((k.val.trace)^2) := by
  have h := rawRankOneCharacter_eq_chebR n
    (⟨k.val, (Matrix.mem_specialUnitaryGroup_iff.mp k.property).1⟩ :
      RepresentationTheory.KPCompactHarmonicTruncation.RawU2)
  simpa [su2HarmonicCharacter, RepresentationTheory.KPCompactHarmonicTruncation.rawRankOneCharacter,
    KPCompactHarmonic.rankOneCharacter, raw_sym,
    (Matrix.mem_specialUnitaryGroup_iff.mp k.property).2] using h
open scoped Matrix.Norms.Elementwise in
private theorem section_eval (f : ComplexGL2 → ℂ) (g : ComplexGL2) :
    matrixFunction f g.val = f g := by
  unfold matrixFunction
  rw [dif_pos (Matrix.GeneralLinearGroup.det_ne_zero g)]
  congr 1
  exact Units.ext rfl
open scoped Matrix.Norms.Elementwise in
private theorem section_path (j : Fin 3) (s : ℝ) (f v : PrincipalSeries s) (hv : ∀ g, v g = compactRawDerivative j f g)
    (g : ComplexGL2) (k : ComplexSU2) (t : ℝ) :
    HasDerivAt (fun r => f (g * complexSU2Embedding (k * compactCurve j r)))
      (v (g * complexSU2Embedding (k * compactCurve j t))) t := by
  let q := g * complexSU2Embedding (k * compactCurve j t)
  have hf := ((principalSeries_mem_iff s f).mp f.property).2
  have hdiff := (hf.differentiableOn (by simp)).differentiableAt
    ((isOpen_ne.preimage (by fun_prop : Continuous (fun m : Matrix (Fin 2) (Fin 2) ℂ => m.det))).mem_nhds
      (Matrix.GeneralLinearGroup.det_ne_zero q))
  have he (r : ℝ) : ((g * complexSU2Embedding (k * compactCurve j r) : ComplexGL2) :
      Matrix (Fin 2) (Fin 2) ℂ) = g.val * k.val * (basisExp compactBasis compactBasis_skew (0,j) r).val := by
    simp [compactCurve, Matrix.GeneralLinearGroup.coe_mul, complexSU2Embedding, Matrix.mul_assoc]
  have hmat : HasDerivAt (fun r : ℝ => g.val * k.val * (basisExp compactBasis compactBasis_skew (0,j) r).val)
      (q.val * compactBasis 0 j) t := by
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro z
    convert HasDerivAt.fun_sum (u := Finset.univ) (fun a _ =>
      (basisExp_hasDerivAt_entry compactBasis compactBasis_skew (0,j) t a z).const_mul ((g.val * k.val) i a)) using 1
    · rfl
    · change (q.val * compactBasis 0 j) i z =
        ((g.val * k.val) * ((basisExp compactBasis compactBasis_skew (0,j) t).val * compactBasis 0 j)) i z
      rw [← Matrix.mul_assoc, ← he]
  have hh := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq t hmat (he t)
  simp only [← he] at hh
  rw [hv]
  change HasDerivAt _ ((fderiv ℝ (matrixFunction f) q.val) (q.val * compactBasis 0 j)) t
  convert hh using 1
  · funext r
    exact (section_eval f _).symm
  · rfl
noncomputable def charP (n : ℕ) (m : Matrix (Fin 2) (Fin 2) ℂ) : ℂ := star (chebR n (m.trace ^ 2))
open scoped Matrix.Norms.Elementwise in
private theorem charP_smooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (charP n) := by
  apply (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).contDiff.comp
  have ht : ContDiff ℝ (⊤ : ℕ∞) (fun m : Matrix (Fin 2) (Fin 2) ℂ => m.trace) := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    fun_prop
  exact (cheb_smooth n).1.comp (ht.pow 2)
open scoped Matrix.Norms.Elementwise in
noncomputable def weightD (j : Fin 3) (P : Matrix (Fin 2) (Fin 2) ℂ → ℂ)
    (m : Matrix (Fin 2) (Fin 2) ℂ) : ℂ := fderiv ℝ P m (m * compactBasis 0 j)
open scoped Matrix.Norms.Elementwise in
private theorem weightD_smooth (j : Fin 3) (P : Matrix (Fin 2) (Fin 2) ℂ → ℂ)
    (hP : ContDiff ℝ (⊤ : ℕ∞) P) : ContDiff ℝ (⊤ : ℕ∞) (weightD j P) := by
  apply (hP.fderiv_right (by simp)).clm_apply
  change ContDiff ℝ (⊤ : ℕ∞) (fun m : Matrix (Fin 2) (Fin 2) ℂ => fun i k => ∑ a, m i a * compactBasis 0 j a k)
  fun_prop
open scoped Matrix.Norms.Elementwise in
private theorem weight_path (j : Fin 3) (P : Matrix (Fin 2) (Fin 2) ℂ → ℂ)
    (hP : ContDiff ℝ (⊤ : ℕ∞) P) (k : ComplexSU2) (t : ℝ) :
    HasDerivAt (fun r => P (k * compactCurve j r).val) (weightD j P (k * compactCurve j t).val) t := by
  have hmat : HasDerivAt (fun r : ℝ => (k * compactCurve j r).val)
      ((k * compactCurve j t).val * compactBasis 0 j) t := by
    apply hasDerivAt_pi.mpr
    intro a
    apply hasDerivAt_pi.mpr
    intro b
    convert HasDerivAt.fun_sum (u := Finset.univ) (fun c _ =>
      (basisExp_hasDerivAt_entry compactBasis compactBasis_skew (0,j) t c b).const_mul (k.val a c)) using 1
    · rfl
    · change ((k.val * (basisExp compactBasis compactBasis_skew (0,j) t).val) * compactBasis 0 j) a b =
        (k.val * ((basisExp compactBasis compactBasis_skew (0,j) t).val * compactBasis 0 j)) a b
      rw [Matrix.mul_assoc]
  convert (hP.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt t hmat using 1 <;> rfl
private theorem compactCurve_unitary (j : Fin 3) (t : ℝ) :
    (⟨(compactCurve j t).val, (Matrix.mem_specialUnitaryGroup_iff.mp (compactCurve j t).property).1⟩ :
      RepresentationTheory.KPCompactHarmonicTruncation.RawU2) = basisExp compactBasis compactBasis_skew (0,j) t := rfl
private theorem char_raw (n : ℕ) (k : ComplexSU2) :
    RepresentationTheory.KPCompactHarmonicTruncation.rawRankOneCharacter n
      ⟨k.val, (Matrix.mem_specialUnitaryGroup_iff.mp k.property).1⟩ = su2HarmonicCharacter n k := by
  simp only [RepresentationTheory.KPCompactHarmonicTruncation.rawRankOneCharacter, KPCompactHarmonic.rankOneCharacter,
    su2HarmonicCharacter, raw_sym]
open scoped Matrix.Norms.Elementwise in
private theorem second_weight (n : ℕ) (j : Fin 3) (k : ComplexSU2) :
    compactCharacterSecondDerivative n j k = weightD j (weightD j (charP n)) k.val := by
  have he (t r : ℝ) :
      star (RepresentationTheory.KPCompactHarmonicTruncation.rawRankOneCharacter n
        (⟨k.val, (Matrix.mem_specialUnitaryGroup_iff.mp k.property).1⟩ *
          basisExp compactBasis compactBasis_skew (0,j) t *
          basisExp compactBasis compactBasis_skew (0,j) r)) =
        charP n ((k * compactCurve j t) * compactCurve j r).val := by
    rw [← compactCurve_unitary j t, ← compactCurve_unitary j r]
    rw [show (⟨k.val, (Matrix.mem_specialUnitaryGroup_iff.mp k.property).1⟩ *
        ⟨(compactCurve j t).val, (Matrix.mem_specialUnitaryGroup_iff.mp (compactCurve j t).property).1⟩ *
        ⟨(compactCurve j r).val, (Matrix.mem_specialUnitaryGroup_iff.mp (compactCurve j r).property).1⟩ :
          RepresentationTheory.KPCompactHarmonicTruncation.RawU2) =
        ⟨((k * compactCurve j t) * compactCurve j r).val,
          (Matrix.mem_specialUnitaryGroup_iff.mp (((k * compactCurve j t) * compactCurve j r).property)).1⟩ from rfl]
    rw [char_raw, char_eq]
    rfl
  unfold compactCharacterSecondDerivative rankOneSecondDerivative
  simp_rw [he, (weight_path j (charP n) (charP_smooth n) (k * compactCurve j _) 0).deriv]
  have hz : compactCurve j 0 = 1 := by
    apply Subtype.ext
    change (basisExp compactBasis compactBasis_skew (0,j) 0).val = (1 : Matrix (Fin 2) (Fin 2) ℂ)
    simpa using congrArg (fun u : RepresentationTheory.KPCompactHarmonicTruncation.RawU2 => u.val)
      (basisExp_zero compactBasis compactBasis_skew (0,j))
  simp only [hz, mul_one]
  exact (weight_path j (weightD j (charP n)) (weightD_smooth j _ (charP_smooth n)) k 0).deriv.trans (by rw [hz, mul_one])
private theorem curve_zero (j : Fin 3) : compactCurve j 0 = 1 := by
  apply Subtype.ext
  change (basisExp compactBasis compactBasis_skew (0,j) 0).val = (1 : Matrix (Fin 2) (Fin 2) ℂ)
  simpa using congrArg (fun u : RepresentationTheory.KPCompactHarmonicTruncation.RawU2 => u.val)
    (basisExp_zero compactBasis compactBasis_skew (0,j))
private theorem curve_neg (j : Fin 3) (t : ℝ) : compactCurve j (-t) = (compactCurve j t)⁻¹ := by
  rw [← Matrix.star_eq_inv]
  apply Subtype.ext
  change NormedSpace.exp (((-t : ℝ) : ℂ) • compactBasis 0 j) =
    star (NormedSpace.exp ((t : ℂ) • compactBasis 0 j))
  rw [NormedSpace.star_exp]
  simp [compactBasis_skew]
private theorem first_transfer
    {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
    (μ : Measure K) [IsFiniteMeasure μ] [μ.IsMulRightInvariant]
    (c : ℝ → K) (hc : Continuous c) (hc0 : c 0 = 1)
    (hcneg : ∀ t, c (-t) = (c t)⁻¹)
    (a da b db : K → ℂ) (ha : Continuous a) (hda : Continuous da)
    (hb : Continuous b) (hdb : Continuous db)
    (hda' : ∀ t k, HasDerivAt (fun r => a (k * c r)) (da (k * c t)) t)
    (hdb' : ∀ t k, HasDerivAt (fun r => b (k * c r)) (db (k * c t)) t) :
    (∫ k, a k * db k ∂μ) = -(∫ k, da k * b k ∂μ) := by
  have hleft := compact_parameter_integral_hasDerivAt μ
    (fun t k => a (k * c t) * b k) (fun t k => da (k * c t) * b k)
    ((ha.comp (continuous_snd.mul (hc.comp continuous_fst))).mul (hb.comp continuous_snd))
    ((hda.comp (continuous_snd.mul (hc.comp continuous_fst))).mul (hb.comp continuous_snd))
    (fun t k => (hda' t k).mul_const (b k)) 0
  have hright := compact_parameter_integral_hasDerivAt μ
    (fun t k => a k * b (k * c t)) (fun t k => a k * db (k * c t))
    ((ha.comp continuous_snd).mul (hb.comp (continuous_snd.mul (hc.comp continuous_fst))))
    ((ha.comp continuous_snd).mul (hdb.comp (continuous_snd.mul (hc.comp continuous_fst))))
    (fun t k => (hdb' t k).const_mul (a k)) 0
  have hn := hright.2.scomp_of_eq 0 (hasDerivAt_neg (0 : ℝ)) (neg_zero.symm)
  have heq : (fun t => ∫ k, a (k * c t) * b k ∂μ) =
      (fun t => ∫ k, a k * b (k * c (-t)) ∂μ) := by
    funext t
    have h := integral_mul_right_eq_self (μ := μ)
      (fun k => a k * b (k * c (-t))) (c t)
    simpa only [hcneg, mul_inv_cancel_right] using h
  rw [heq] at hleft
  have h := hleft.2.unique hn
  simp only [hc0, mul_one, neg_smul, one_smul, neg_zero] at h
  calc
    _ = - (-(∫ k, a k * db k ∂μ)) := (neg_neg _).symm
    _ = _ := congrArg Neg.neg h.symm
open scoped Matrix.Norms.Elementwise in
private theorem section_cont (s : ℝ) (f : PrincipalSeries s) (g : ComplexGL2) :
    Continuous (fun k : ComplexSU2 => f (g * complexSU2Embedding k)) := by
  have hf := ((principalSeries_mem_iff s f).mp f.property).2.continuousOn
  have hm : Continuous (fun k : ComplexSU2 => ((g * complexSU2Embedding k : ComplexGL2) : Matrix (Fin 2) (Fin 2) ℂ)) := by
    simp only [Matrix.GeneralLinearGroup.coe_mul]
    change Continuous (fun k : ComplexSU2 => g.val * k.val)
    fun_prop
  have hc := hf.comp_continuous hm (fun k => Matrix.GeneralLinearGroup.det_ne_zero (g * complexSU2Embedding k))
  simpa only [Function.comp_def, section_eval] using hc
open scoped Matrix.Norms.Elementwise in

theorem characterAverage_compact_second_derivative_transfer
    (s : ℝ) (μ : Measure ComplexSU2)
    (hhaar : μ.IsHaarMeasure) (hprob : IsProbabilityMeasure μ)
    (ℓ : ℕ) (j : Fin 3) (f v w : PrincipalSeries s)
    (hv : ∀ g, v g = compactRawDerivative j f g)
    (hw : ∀ g, w g = compactRawDerivative j v g) (g : ComplexGL2) :
    characterAverage s μ ℓ w g =
      ((2 * ℓ + 1 : ℕ) : ℂ) * ∫ k : ComplexSU2,
        compactCharacterSecondDerivative ℓ j k * f (g * complexSU2Embedding k) ∂μ := by
  letI : CompactSpace ComplexSU2 := isCompact_iff_compactSpace.mp (by
    convert complexSU2_isCompact using 1
    exact Subtype.range_coe.symm)
  letI : ContinuousInv ComplexSU2 := ⟨by
    apply continuous_induced_rng.mpr
    change Continuous (fun k : ComplexSU2 => star k.val)
    exact continuous_star.comp continuous_subtype_val⟩
  letI : IsTopologicalGroup ComplexSU2 := {}
  letI : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  letI : SecondCountableTopology ComplexSU2 := Topology.IsInducing.subtypeVal.secondCountableTopology
  letI : μ.IsHaarMeasure := hhaar
  letI : IsProbabilityMeasure μ := hprob
  letI : μ.IsMulRightInvariant := ⟨fun k =>
    Measure.isHaarMeasure_eq_of_isProbabilityMeasure (μ.map (· * k)) μ⟩
  have hc : Continuous (compactCurve j) := by
    apply Continuous.subtype_mk
    change Continuous (fun t : ℝ => NormedSpace.exp ((t : ℂ) • compactBasis 0 j))
    exact (differentiable_exp_smul_const ℂ _).continuous.comp Complex.continuous_ofReal
  let a := fun k : ComplexSU2 => charP ℓ k.val
  let da := fun k : ComplexSU2 => weightD j (charP ℓ) k.val
  let dda := fun k : ComplexSU2 => weightD j (weightD j (charP ℓ)) k.val
  have ha : Continuous a := (charP_smooth ℓ).continuous.comp continuous_subtype_val
  have hda : Continuous da := (weightD_smooth j _ (charP_smooth ℓ)).continuous.comp continuous_subtype_val
  have hdda : Continuous dda := (weightD_smooth j _ (weightD_smooth j _ (charP_smooth ℓ))).continuous.comp continuous_subtype_val
  have h₁ := first_transfer μ (compactCurve j) hc (curve_zero j) (curve_neg j)
    a da (fun k => v (g * complexSU2Embedding k)) (fun k => w (g * complexSU2Embedding k))
    ha hda (section_cont s v g) (section_cont s w g)
    (fun t k => weight_path j _ (charP_smooth ℓ) k t)
    (fun t k => section_path j s v w hw g k t)
  have h₂ := first_transfer μ (compactCurve j) hc (curve_zero j) (curve_neg j)
    da dda (fun k => f (g * complexSU2Embedding k)) (fun k => v (g * complexSU2Embedding k))
    hda hdda (section_cont s f g) (section_cont s v g)
    (fun t k => weight_path j _ (weightD_smooth j _ (charP_smooth ℓ)) k t)
    (fun t k => section_path j s f v hv g k t)
  rw [characterAverage_formula]
  congr 1
  have hechar (k : ComplexSU2) : star (su2HarmonicCharacter ℓ k) = a k := by
    rw [char_eq]; rfl
  simp_rw [hechar]
  rw [h₁, h₂, neg_neg]
  apply integral_congr_ae
  filter_upwards with k
  rw [second_weight]

end DedekindZetaZeroFree.KPCplxHarmonicExtraction.CasimirTransfer.Transfer

end

section

namespace DedekindZetaZeroFree.KPCplxHarmonicExtraction.CasimirTransfer.Transfer

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts MeasureTheory
open scoped BigOperators Matrix.Norms.Elementwise

private theorem rawSymmetricPowerTrace_eq_sym (n : ℕ)
    (u : RepresentationTheory.KPCompactHarmonicTruncation.RawU2) :
    RepresentationTheory.KPCompactHarmonicTruncation.rawSymmetricPowerTrace n u =
      KPCompactHarmonic.symmetricPowerTrace n u := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h0 h1 => simp only [RepresentationTheory.KPCompactHarmonicTruncation.rawSymmetricPowerTrace,
      KPCompactHarmonic.symmetricPowerTrace, h0, h1]

private theorem rawRankOneCharacter_eq_sym (ℓ : ℕ)
    (u : RepresentationTheory.KPCompactHarmonicTruncation.RawU2) :
    RepresentationTheory.KPCompactHarmonicTruncation.rawRankOneCharacter ℓ u =
      KPCompactHarmonic.rankOneCharacter ℓ u := by
  rw [RepresentationTheory.KPCompactHarmonicTruncation.rawRankOneCharacter, KPCompactHarmonic.rankOneCharacter,
    rawSymmetricPowerTrace_eq_sym]

private theorem compactBasis_trace (j : Fin 1) (a : Fin 3) :
    Matrix.trace (compactBasis j a) = 0 := by
  fin_cases a <;> simp [compactBasis, Matrix.trace, Fin.sum_univ_two]

private theorem compactBasis_orth (j : Fin 1) (a b : Fin 3) :
    -(Matrix.trace (compactBasis j a * compactBasis j b)).re = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [compactBasis, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.mul_re, Complex.I_mul_I]
  all_goals nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

private theorem matrixFunction_eval_here (f : ComplexGL2 → ℂ) (g : ComplexGL2) :
    matrixFunction f (g : Matrix (Fin 2) (Fin 2) ℂ) = f g := by
  rw [matrixFunction, dif_pos (Matrix.GeneralLinearGroup.det_ne_zero g)]
  congr 1
  apply Units.ext
  rfl

private theorem orbit_continuous_here (s : ℝ) (f : PrincipalSeries s) (g : ComplexGL2) :
    Continuous (fun k : ComplexSU2 => f (g * complexSU2Embedding k)) := by
  have hf := ((principalSeries_mem_iff s f).mp f.property).2.continuousOn
  have hm : Continuous (fun k : ComplexSU2 =>
      ((g * complexSU2Embedding k : ComplexGL2) : Matrix (Fin 2) (Fin 2) ℂ)) := by
    simp only [Matrix.GeneralLinearGroup.coe_mul]
    change Continuous (fun k : ComplexSU2 =>
      (g : Matrix (Fin 2) (Fin 2) ℂ) * (k : Matrix (Fin 2) (Fin 2) ℂ))
    fun_prop
  have hc := hf.comp_continuous hm (fun k =>
    Matrix.GeneralLinearGroup.det_ne_zero (g * complexSU2Embedding k))
  simpa only [Function.comp_def, matrixFunction_eval_here] using hc

private theorem characterSecondDerivative_one_eq (ℓ : ℕ) (j : Fin 3) (k : ComplexSU2) :
    RepresentationTheory.KPCompactHarmonicTruncation.Casimir.characterSecondDerivative
        compactBasis compactBasis_skew (fun _ : Fin 1 => ℓ) (0, j)
        (fun _ => (⟨(k : Matrix (Fin 2) (Fin 2) ℂ),
          (Matrix.mem_specialUnitaryGroup_iff.mp k.property).1⟩ :
            RepresentationTheory.KPCompactHarmonicTruncation.RawU2)) =
      compactCharacterSecondDerivative ℓ j k := by
  rw [RepresentationTheory.KPCompactHarmonicTruncation.Casimir.characterSecondDerivative_factor]
  simp [compactCharacterSecondDerivative]

private theorem su2HarmonicCharacter_eq_raw (ℓ : ℕ) (k : ComplexSU2) :
    RepresentationTheory.KPCompactHarmonicTruncation.rawRankOneCharacter ℓ
        (⟨(k : Matrix (Fin 2) (Fin 2) ℂ),
          (Matrix.mem_specialUnitaryGroup_iff.mp k.property).1⟩ :
            RepresentationTheory.KPCompactHarmonicTruncation.RawU2) =
      su2HarmonicCharacter ℓ k := by
  rw [su2HarmonicCharacter]
  exact rawRankOneCharacter_eq_sym ℓ _

theorem compactCharacter_integrated_laplacian (s : ℝ) (μ : Measure ComplexSU2)
    [IsFiniteMeasure μ] (ℓ : ℕ) (f : PrincipalSeries s) (g : ComplexGL2) :
    (∑ j : Fin 3, ((2 * ℓ + 1 : ℕ) : ℂ) * ∫ k : ComplexSU2,
      compactCharacterSecondDerivative ℓ j k * f (g * complexSU2Embedding k) ∂μ) =
      -(2 * (ℓ : ℂ) * ((ℓ : ℂ) + 1)) * characterAverage s μ ℓ f g := by
  have hcompact : IsCompact (ComplexSU2 : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
    have heq : Set.range (fun k : ComplexSU2 => (k : Matrix (Fin 2) (Fin 2) ℂ)) =
        (ComplexSU2 : Set (Matrix (Fin 2) (Fin 2) ℂ)) := Subtype.range_coe
    rw [← heq]
    exact complexSU2_isCompact
  letI : CompactSpace ComplexSU2 := isCompact_iff_compactSpace.mp hcompact
  have horbit : Continuous (fun k : ComplexSU2 => f (g * complexSU2Embedding k)) :=
    orbit_continuous_here s f g
  have hchar : Continuous (fun k : ComplexSU2 => su2HarmonicCharacter ℓ k) :=
    (ChartDerivativeBounds.su2_character_continuous_norm_bound ℓ).1
  have hD : ∀ j : Fin 3,
      Continuous (fun k : ComplexSU2 => compactCharacterSecondDerivative ℓ j k) := by
    intro j
    have hu : Continuous (fun k : ComplexSU2 =>
        (⟨(k : Matrix (Fin 2) (Fin 2) ℂ),
          (Matrix.mem_specialUnitaryGroup_iff.mp k.property).1⟩ :
            RepresentationTheory.KPCompactHarmonicTruncation.RawU2)) :=
      Continuous.subtype_mk continuous_subtype_val _
    have h := (RepresentationTheory.KPCompactHarmonicTruncation.Casimir.characterSecondDerivative_continuous
      compactBasis compactBasis_skew (fun _ : Fin 1 => ℓ) (0, j)).comp
        (continuous_pi (fun _ => hu))
    exact h.congr (fun k => characterSecondDerivative_one_eq ℓ j k)
  have hIntD : ∀ j : Fin 3, Integrable (fun k : ComplexSU2 =>
      compactCharacterSecondDerivative ℓ j k * f (g * complexSU2Embedding k)) μ := fun j =>
    ((hD j).mul horbit).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hIntχ : Integrable (fun k : ComplexSU2 =>
      star (su2HarmonicCharacter ℓ k) * f (g * complexSU2Embedding k)) μ :=
    ((hchar.star).mul horbit).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ k : ComplexSU2, (∑ j : Fin 3, compactCharacterSecondDerivative ℓ j k) =
      -(2 * (ℓ : ℂ) * ((ℓ : ℂ) + 1)) * star (su2HarmonicCharacter ℓ k) := by
    intro k
    have h := RepresentationTheory.KPCompactHarmonicTruncation.Casimir.rankOneSecondDerivative_sum
      compactBasis compactBasis_skew compactBasis_trace compactBasis_orth ℓ (0 : Fin 1)
      (⟨(k : Matrix (Fin 2) (Fin 2) ℂ),
        (Matrix.mem_specialUnitaryGroup_iff.mp k.property).1⟩ :
          RepresentationTheory.KPCompactHarmonicTruncation.RawU2)
    have h' : (∑ j : Fin 3, compactCharacterSecondDerivative ℓ j k) =
        -(2 * (ℓ : ℂ) * ((ℓ : ℂ) + 1)) *
          star (RepresentationTheory.KPCompactHarmonicTruncation.rawRankOneCharacter ℓ
            (⟨(k : Matrix (Fin 2) (Fin 2) ℂ),
              (Matrix.mem_specialUnitaryGroup_iff.mp k.property).1⟩ :
                RepresentationTheory.KPCompactHarmonicTruncation.RawU2)) := h
    rw [h', su2HarmonicCharacter_eq_raw]
  rw [characterAverage_formula]
  calc
    (∑ j : Fin 3, ((2 * ℓ + 1 : ℕ) : ℂ) * ∫ k : ComplexSU2,
        compactCharacterSecondDerivative ℓ j k * f (g * complexSU2Embedding k) ∂μ)
        = ((2 * ℓ + 1 : ℕ) : ℂ) * ∑ j : Fin 3, ∫ k : ComplexSU2,
            compactCharacterSecondDerivative ℓ j k * f (g * complexSU2Embedding k) ∂μ := by
          rw [Finset.mul_sum]
    _ = ((2 * ℓ + 1 : ℕ) : ℂ) * ∫ k : ComplexSU2,
          ∑ j : Fin 3, compactCharacterSecondDerivative ℓ j k *
            f (g * complexSU2Embedding k) ∂μ := by
          congr 1
          exact (integral_finsetSum Finset.univ (fun j _ => hIntD j)).symm
    _ = ((2 * ℓ + 1 : ℕ) : ℂ) * ∫ k : ComplexSU2,
          (∑ j : Fin 3, compactCharacterSecondDerivative ℓ j k) *
            f (g * complexSU2Embedding k) ∂μ := by
          congr 1
          apply integral_congr_ae
          filter_upwards with k
          rw [Finset.sum_mul]
    _ = ((2 * ℓ + 1 : ℕ) : ℂ) * ∫ k : ComplexSU2,
          (-(2 * (ℓ : ℂ) * ((ℓ : ℂ) + 1)) * star (su2HarmonicCharacter ℓ k)) *
            f (g * complexSU2Embedding k) ∂μ := by
          congr 1
          apply integral_congr_ae
          filter_upwards with k
          rw [hpt k]
    _ = ((2 * ℓ + 1 : ℕ) : ℂ) *
          (-(2 * (ℓ : ℂ) * ((ℓ : ℂ) + 1)) * ∫ k : ComplexSU2,
            star (su2HarmonicCharacter ℓ k) * f (g * complexSU2Embedding k) ∂μ) := by
          congr 1
          rw [show (fun k : ComplexSU2 =>
                (-(2 * (ℓ : ℂ) * ((ℓ : ℂ) + 1)) * star (su2HarmonicCharacter ℓ k)) *
                  f (g * complexSU2Embedding k))
              = (fun k : ComplexSU2 => -(2 * (ℓ : ℂ) * ((ℓ : ℂ) + 1)) *
                  (star (su2HarmonicCharacter ℓ k) * f (g * complexSU2Embedding k))) from by
                funext k; ring]
          rw [integral_const_mul]
    _ = -(2 * (ℓ : ℂ) * ((ℓ : ℂ) + 1)) *
          (((2 * ℓ + 1 : ℕ) : ℂ) * ∫ k : ComplexSU2,
            star (su2HarmonicCharacter ℓ k) * f (g * complexSU2Embedding k) ∂μ) := by ring

end DedekindZetaZeroFree.KPCplxHarmonicExtraction.CasimirTransfer.Transfer

end

section

namespace DedekindZetaZeroFree.KPCplxHarmonicExtraction.CasimirTransfer.Transfer

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts
open scoped Matrix.Norms.Elementwise

open scoped Matrix.Norms.Operator in

noncomputable def matExp (M : Matrix (Fin 2) (Fin 2) ℂ) : ComplexGL2 :=
  (NormedSpace.isUnit_exp M).unit

private theorem matExp_coe (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ((matExp M : ComplexGL2) : Matrix (Fin 2) (Fin 2) ℂ) = NormedSpace.exp M :=
  IsUnit.unit_spec _

open scoped Matrix.Norms.Operator in
private theorem matrix_path_diff (g : ComplexGL2)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ i j, DifferentiableAt ℝ
      (fun t : ℝ => ((g : Matrix (Fin 2) (Fin 2) ℂ) *
        NormedSpace.exp ((t : ℂ) • M)) i j) 0 := by
  have hmat : DifferentiableAt ℝ
      (fun t : ℝ => (g : Matrix (Fin 2) (Fin 2) ℂ) *
        NormedSpace.exp ((t : ℂ) • M)) 0 := by
    exact (differentiableAt_const _).mul
      ((differentiable_exp_smul_const ℂ M).differentiableAt.restrictScalars ℝ |>.comp 0
        Complex.ofRealCLM.differentiableAt)
  intro i j
  exact (ContinuousLinearMap.proj j).differentiableAt.comp 0
    ((ContinuousLinearMap.proj i).differentiableAt.comp 0 hmat)

open scoped Matrix.Norms.Operator in
private theorem matrix_path_hasDeriv_components (g : ComplexGL2)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ i j, HasDerivAt
      (fun t : ℝ => ((g : Matrix (Fin 2) (Fin 2) ℂ) *
        NormedSpace.exp ((t : ℂ) • M)) i j)
      (((g : Matrix (Fin 2) (Fin 2) ℂ) * M) i j) 0 := by
  have h := ((hasDerivAt_exp_smul_const (𝕂 := ℂ) M ((0 : ℝ) : ℂ)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
    (f := fun t : ℝ => (t : ℂ)) 0 Complex.ofRealCLM.hasDerivAt
  have hmat := h.const_mul (g : Matrix (Fin 2) (Fin 2) ℂ)
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_one,
    ContinuousLinearMap.coe_restrictScalars,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul, zero_smul,
    NormedSpace.exp_zero, mul_one, one_mul] at hmat
  intro i j
  have hi := (ContinuousLinearMap.proj i :
    Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Fin 2 → ℂ).hasFDerivAt.comp_hasDerivAt 0 hmat
  have hj := (ContinuousLinearMap.proj j : (Fin 2 → ℂ) →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt 0 hi
  change HasDerivAt
    (fun t : ℝ => ((g : Matrix (Fin 2) (Fin 2) ℂ) *
      NormedSpace.exp ((t : ℂ) • M)) i j)
    (((g : Matrix (Fin 2) (Fin 2) ℂ) *
      (ContinuousLinearMap.restrictScalars ℝ
        (ContinuousLinearMap.toSpanSingleton ℂ
          (NormedSpace.exp (((0 : ℝ) : ℂ) • M) * M))) 1) i j) 0 at hj
  simpa using hj

private theorem path_eq (s : ℝ) (f : PrincipalSeries s) (g : ComplexGL2)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (fun t : ℝ => f (g * matExp ((t : ℂ) • M))) =
      matrixFunction f.val ∘
        (fun t : ℝ => (g : Matrix (Fin 2) (Fin 2) ℂ) *
          NormedSpace.exp ((t : ℂ) • M)) := by
  funext t
  have hu := Matrix.GeneralLinearGroup.det_ne_zero (g * matExp ((t : ℂ) • M))
  have he : ((g * matExp ((t : ℂ) • M)) : Matrix (Fin 2) (Fin 2) ℂ) =
      (g : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.exp ((t : ℂ) • M) := by
    rw [matExp_coe]
  dsimp only [Function.comp_def]
  rw [← he]
  unfold KPCplxPrincipalSeriesCharts.matrixFunction
  rw [dif_pos (show ((g : Matrix (Fin 2) (Fin 2) ℂ) *
    (matExp ((t : ℂ) • M) : Matrix (Fin 2) (Fin 2) ℂ)).det ≠ 0 from by
      simpa only [Units.val_mul] using hu)]
  apply congrArg f.val
  apply Units.ext
  rfl

private theorem path_differentiable (s : ℝ) (f : PrincipalSeries s)
    (g : ComplexGL2) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    DifferentiableAt ℝ (fun t : ℝ => f (g * matExp ((t : ℂ) • M))) 0 := by
  have hf := ((principalSeries_mem_iff s f.val).mp f.property).2
  have hmat : DifferentiableAt ℝ
      (fun t : ℝ => (g : Matrix (Fin 2) (Fin 2) ℂ) *
        NormedSpace.exp ((t : ℂ) • M)) 0 :=
    differentiableAt_pi.mpr (fun i => differentiableAt_pi.mpr (matrix_path_diff g M i))
  have hdet : ((g : Matrix (Fin 2) (Fin 2) ℂ) *
      NormedSpace.exp (((0 : ℝ) : ℂ) • M)).det ≠ 0 := by
    simpa using Matrix.GeneralLinearGroup.det_ne_zero g
  have hcont : Continuous (fun m : Matrix (Fin 2) (Fin 2) ℂ => m.det) := by fun_prop
  have hh := (hf.differentiableOn (by simp)).differentiableAt
    ((isOpen_ne.preimage hcont).mem_nhds hdet)
  have hc := hh.comp 0 hmat
  convert hc using 1
  exact path_eq s f g M

private theorem raw_derivative_eq (s : ℝ) (f : PrincipalSeries s)
    (g : ComplexGL2) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    deriv (fun t : ℝ => f (g * matExp ((t : ℂ) • M))) 0 =
      fderiv ℝ (matrixFunction f.val) (g : Matrix (Fin 2) (Fin 2) ℂ)
        ((g : Matrix (Fin 2) (Fin 2) ℂ) * M) := by
  have hf := ((principalSeries_mem_iff s f.val).mp f.property).2
  have hmat : HasDerivAt
      (fun t : ℝ => (g : Matrix (Fin 2) (Fin 2) ℂ) *
        NormedSpace.exp ((t : ℂ) • M))
      ((g : Matrix (Fin 2) (Fin 2) ℂ) * M) 0 :=
    hasDerivAt_pi.mpr (fun i => hasDerivAt_pi.mpr (matrix_path_hasDeriv_components g M i))
  have hcont : Continuous (fun m : Matrix (Fin 2) (Fin 2) ℂ => m.det) := by fun_prop
  have hh := (hf.differentiableOn (by simp)).differentiableAt
    ((isOpen_ne.preimage hcont).mem_nhds (Matrix.GeneralLinearGroup.det_ne_zero g))
  have hc := hh.hasFDerivAt.comp_hasDerivAt_of_eq 0 hmat (by simp)
  rw [path_eq s f g M]
  exact hc.deriv

private theorem local_derivative_mem (s : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (f : PrincipalSeries s) :
    (fun g => deriv (fun t : ℝ => f (g * matExp ((t : ℂ) • M))) 0) ∈
      principalSeriesSubmodule s := by
  apply (principalSeries_mem_iff s _).mpr
  constructor
  · intro a d b g
    have he : (fun t : ℝ => f (upperTriangular a d b * g * matExp ((t : ℂ) • M))) =
        (fun t : ℝ => (inductionWeight s a d : ℂ) •
          f (g * matExp ((t : ℂ) • M))) := by
      funext t
      rw [mul_assoc]
      exact f.property.1 a d b _
    dsimp only
    rw [he]
    exact deriv_const_smul (inductionWeight s a d : ℂ)
      (path_differentiable s f g M)
  · have hf := ((principalSeries_mem_iff s f.val).mp f.property).2
    have hcont : Continuous (fun m : Matrix (Fin 2) (Fin 2) ℂ => m.det) := by fun_prop
    have hs : IsOpen {m : Matrix (Fin 2) (Fin 2) ℂ | m.det ≠ 0} :=
      isOpen_ne.preimage hcont
    have hd := hf.fderiv_of_isOpen hs (m := (⊤ : ℕ∞)) (by simp)
    have hm : ContDiff ℝ (⊤ : ℕ∞)
        (fun m : Matrix (Fin 2) (Fin 2) ℂ => m * M) := by
      change ContDiff ℝ (⊤ : ℕ∞)
        (fun m : Matrix (Fin 2) (Fin 2) ℂ => fun i j => ∑ k, m i k * M k j)
      fun_prop
    apply (hd.clm_apply hm.contDiffOn).congr
    intro m hm
    unfold KPCplxPrincipalSeriesCharts.matrixFunction
    rw [dif_pos (show m.det ≠ 0 from hm)]
    exact raw_derivative_eq s f (Matrix.GeneralLinearGroup.mkOfDetNeZero m hm) M

theorem compactRawDerivative_section_exists (s : ℝ) (j : Fin 3)
    (f : PrincipalSeries s) :
    ∃ v : PrincipalSeries s, ∀ g, v g = compactRawDerivative j f g := by
  refine ⟨⟨fun g => deriv (fun t : ℝ => f (g * matExp ((t : ℂ) • compactBasis 0 j))) 0,
    local_derivative_mem s (compactBasis 0 j) f⟩, ?_⟩
  intro g
  show deriv (fun t : ℝ => f (g * matExp ((t : ℂ) • compactBasis 0 j))) 0 =
    compactRawDerivative j f g
  unfold compactRawDerivative
  exact raw_derivative_eq s f g (compactBasis 0 j)

end DedekindZetaZeroFree.KPCplxHarmonicExtraction.CasimirTransfer.Transfer

end

section

namespace DedekindZetaZeroFree.KPCplxHarmonicExtraction.CasimirTransfer

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts MeasureTheory

theorem exists_shiftedCasimir_transfer_section (s : ℝ) (f : PrincipalSeries s) :
    ∃ w : PrincipalSeries s, ∀ (μ : Measure ComplexSU2),
      μ.IsHaarMeasure → IsProbabilityMeasure μ → ∀ (ℓ : ℕ) (g : ComplexGL2),
        characterAverage s μ ℓ w g =
          (((1 + (ℓ : ℝ) * (ℓ + 1) : ℝ) : ℂ) * characterAverage s μ ℓ f g) := by
  classical
  let v : Fin 3 → PrincipalSeries s := fun j =>
    (Transfer.compactRawDerivative_section_exists s j f).choose
  have hv (j : Fin 3) (g : ComplexGL2) :
      v j g = Transfer.compactRawDerivative j f g :=
    (Transfer.compactRawDerivative_section_exists s j f).choose_spec g
  let u : Fin 3 → PrincipalSeries s := fun j =>
    (Transfer.compactRawDerivative_section_exists s j (v j)).choose
  have hu (j : Fin 3) (g : ComplexGL2) :
      u j g = Transfer.compactRawDerivative j (v j) g :=
    (Transfer.compactRawDerivative_section_exists s j (v j)).choose_spec g
  refine ⟨f - (1 / 2 : ℂ) • ∑ j : Fin 3, u j, ?_⟩
  intro μ hhaar hprob ℓ g
  letI : IsProbabilityMeasure μ := hprob
  obtain ⟨A, hA⟩ := Transfer.characterAverage_linear_exists s μ ℓ g
  have hsum : A (∑ j : Fin 3, u j) =
      -(2 * (ℓ : ℂ) * ((ℓ : ℂ) + 1)) * A f := by
    rw [map_sum]
    simp only [hA]
    simp_rw [Transfer.characterAverage_compact_second_derivative_transfer
      s μ hhaar hprob ℓ _ f _ _ (hv _) (hu _) g]
    exact Transfer.compactCharacter_integrated_laplacian s μ ℓ f g
  rw [← hA, map_sub, map_smul, hsum, hA]
  push_cast
  ring

end DedekindZetaZeroFree.KPCplxHarmonicExtraction.CasimirTransfer

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Complex.CharacterAverageJetBounds
section






section

namespace DedekindZetaZeroFree.KPCplxHarmonicExtraction.ChartDerivativeBounds

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts
open scoped Matrix.Norms.Elementwise Pointwise ContDiff

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

private lemma matrixFunction_coe (f : ComplexGL2 → ℂ) (g : ComplexGL2) :
    matrixFunction f (g : Mat) = f g := by
  unfold matrixFunction
  have hd : (g : Mat).det ≠ 0 := (Matrix.GeneralLinearGroup.det g).ne_zero
  rw [dif_pos hd]
  congr 1
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rfl

private lemma slice_iteratedFDeriv_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : E × F → ℂ) (U : Set (E × F)) (hU : IsOpen U) (hΦ : ContDiffOn ℝ ∞ Φ U)
    (n : ℕ) (p : E × F) (hp : p ∈ U) :
    iteratedFDeriv ℝ n (fun z => Φ (z, p.2)) p.1 =
      (iteratedFDeriv ℝ n Φ p).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inl ℝ E F) := by
  let c : E × F := (0, p.2)
  let s : Set (E × F) := {q | q + c ∈ U}
  let t : Set E := (ContinuousLinearMap.inl ℝ E F) ⁻¹' s
  have hs : IsOpen s := hU.preimage (continuous_id.add continuous_const)
  have ht : IsOpen t := hs.preimage (ContinuousLinearMap.inl ℝ E F).continuous
  have hc : c +ᵥ s = U := by
    ext u
    rw [Set.mem_vadd_set]
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hq' : q + c ∈ U := hq
      simpa [vadd_eq_add, add_comm] using hq'
    · intro hu
      refine ⟨u - c, ?_, ?_⟩
      · simp only [s, Set.mem_setOf_eq]; simpa using hu
      · simp [vadd_eq_add]
  have hψ : ContDiffOn ℝ ∞ (fun q : E × F => Φ (q + c)) s := by
    refine hΦ.comp ((contDiff_id.add contDiff_const).contDiffOn) ?_
    intro q hq
    exact hq
  have hcomp : (fun z : E => Φ (z, p.2)) =
      (fun q : E × F => Φ (q + c)) ∘ (ContinuousLinearMap.inl ℝ E F) := by
    funext z
    simp [c, ContinuousLinearMap.inl]
  have hx : (ContinuousLinearMap.inl ℝ E F) p.1 ∈ s := by
    simp only [s, Set.mem_setOf_eq, ContinuousLinearMap.inl, c]
    simpa using hp
  have hkey := ContinuousLinearMap.iteratedFDerivWithin_comp_right
    (𝕜 := ℝ) (f := fun q : E × F => Φ (q + c)) (s := s) (i := n)
    (ContinuousLinearMap.inl ℝ E F) hψ hs.uniqueDiffOn ht.uniqueDiffOn hx
    (by simp : (n : ℕ∞ω) ≤ ∞)
  have hleft : iteratedFDerivWithin ℝ n ((fun q : E × F => Φ (q + c)) ∘
      (ContinuousLinearMap.inl ℝ E F)) t p.1 =
      iteratedFDeriv ℝ n (fun z => Φ (z, p.2)) p.1 := by
    rw [← hcomp]
    exact (iteratedFDerivWithin_of_isOpen n ht)
      (by simp only [t, Set.mem_preimage]; simpa using hx)
  have hright : iteratedFDerivWithin ℝ n (fun q : E × F => Φ (q + c)) s
      ((ContinuousLinearMap.inl ℝ E F) p.1) = iteratedFDeriv ℝ n Φ p := by
    rw [iteratedFDerivWithin_comp_add_right]
    rw [hc]
    have hp' : (ContinuousLinearMap.inl ℝ E F) p.1 + c = p := by
      simp [c, ContinuousLinearMap.inl]
    rw [hp']
    exact (iteratedFDerivWithin_of_isOpen n hU) hp
  rw [← hleft, hkey, hright]

private lemma continuousOn_slice_iteratedFDeriv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : E × F → ℂ) (U : Set (E × F)) (hU : IsOpen U) (hΦ : ContDiffOn ℝ ∞ Φ U) (n : ℕ) :
    ContinuousOn (fun p : E × F => iteratedFDeriv ℝ n (fun z => Φ (z, p.2)) p.1) U := by
  have hcont : ContinuousOn (fun p : E × F => iteratedFDeriv ℝ n Φ p) U :=
    (hΦ.continuousOn_iteratedFDerivWithin (by simp) hU.uniqueDiffOn).congr
      (fun p hp => (iteratedFDerivWithin_of_isOpen n hU hp).symm)
  have hcont2 : ContinuousOn (fun p : E × F =>
      (iteratedFDeriv ℝ n Φ p).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inl ℝ E F)) U :=
    (ContinuousMultilinearMap.continuous_precomp
      (fun _ : Fin n => ContinuousLinearMap.inl ℝ E F)).comp_continuousOn hcont
  exact hcont2.congr (fun p hp => slice_iteratedFDeriv_eq Φ U hU hΦ n p hp)

theorem translated_chart_smooth_jets (s : ℝ) (f : PrincipalSeries s)
    (g : ℂ → ComplexGL2)
    (hg : ContDiff ℝ (⊤ : ℕ∞)
      (fun z => (g z : Matrix (Fin 2) (Fin 2) ℂ))) :
    (∀ k : ComplexSU2, ContDiff ℝ (⊤ : ℕ∞)
      (fun z => f (g z * complexSU2Embedding k))) ∧
    (∀ n : ℕ, Continuous (fun p : ComplexSU2 × ℂ =>
      iteratedFDeriv ℝ n (fun z => f (g z * complexSU2Embedding p.1)) p.2)) := by
  have hf := ((principalSeries_mem_iff s (f : ComplexGL2 → ℂ)).mp f.property).2
  have hgm : ContDiff ℝ ∞ (fun p : ℂ × Mat => (g p.1 : Mat)) := hg.comp contDiff_fst
  have hmul : ContDiff ℝ ∞ (fun p : ℂ × Mat => (g p.1 : Mat) * p.2) := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    simp only [Matrix.mul_apply]
    apply ContDiff.sum
    intro l hl
    exact (contDiff_pi.mp (contDiff_pi.mp hgm i) l).mul
      (contDiff_pi.mp (contDiff_pi.mp contDiff_snd l) j)
  refine ⟨?_, ?_⟩
  · intro k
    have hk : ContDiff ℝ ∞ (fun z : ℂ =>
        (g z : Mat) * ((complexSU2Embedding k : ComplexGL2) : Mat)) :=
      hmul.comp (contDiff_id.prodMk contDiff_const)
    have hmap : ∀ z : ℂ,
        ((g z : Mat) * ((complexSU2Embedding k : ComplexGL2) : Mat)).det ≠ 0 := by
      intro z
      rw [Matrix.det_mul]
      exact mul_ne_zero (Matrix.GeneralLinearGroup.det (g z)).ne_zero
        (Matrix.GeneralLinearGroup.det (complexSU2Embedding k)).ne_zero
    have h := hf.comp_contDiff hk hmap
    have he : (fun z : ℂ => matrixFunction (f : ComplexGL2 → ℂ)
        ((g z : Mat) * ((complexSU2Embedding k : ComplexGL2) : Mat))) =
        (fun z : ℂ => f (g z * complexSU2Embedding k)) := by
      funext z
      rw [← Matrix.GeneralLinearGroup.coe_mul]
      exact matrixFunction_coe (f : ComplexGL2 → ℂ) (g z * complexSU2Embedding k)
    rw [← he]
    exact h
  · intro n
    let Φ : ℂ × Mat → ℂ := fun p => matrixFunction (f : ComplexGL2 → ℂ) ((g p.1 : Mat) * p.2)
    let U : Set (ℂ × Mat) := {p | p.2.det ≠ 0}
    have hU : IsOpen U := isOpen_ne.preimage (by
      simp_rw [Matrix.det_fin_two]; fun_prop)
    have hΦ : ContDiffOn ℝ ∞ Φ U := by
      refine hf.comp hmul.contDiffOn ?_
      intro p hp
      change ((g p.1 : Mat) * p.2).det ≠ 0
      rw [Matrix.det_mul]
      exact mul_ne_zero (Matrix.GeneralLinearGroup.det (g p.1)).ne_zero hp
    have hcont := continuousOn_slice_iteratedFDeriv Φ U hU hΦ n
    have hψ : Continuous (fun p : ComplexSU2 × ℂ => (p.2, (p.1 : Mat))) :=
      continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst)
    have hmaps : ∀ p : ComplexSU2 × ℂ, (p.2, (p.1 : Mat)) ∈ U := by
      intro p
      simp only [U, Set.mem_setOf_eq]
      rw [(Matrix.mem_specialUnitaryGroup_iff.mp p.1.property).2]
      exact one_ne_zero
    have hcont2 := hcont.comp_continuous hψ hmaps
    have he : (fun p : ComplexSU2 × ℂ =>
        iteratedFDeriv ℝ n (fun z => Φ (z, (p.1 : Mat))) p.2) =
        (fun p : ComplexSU2 × ℂ =>
        iteratedFDeriv ℝ n (fun z => f (g z * complexSU2Embedding p.1)) p.2) := by
      funext p
      congr 1
      funext z
      simp only [Φ]
      change matrixFunction (f : ComplexGL2 → ℂ)
        ((g z * complexSU2Embedding p.1 : ComplexGL2) : Mat) =
        f (g z * complexSU2Embedding p.1)
      exact matrixFunction_coe (f : ComplexGL2 → ℂ) (g z * complexSU2Embedding p.1)
    rw [← he]
    exact hcont2

end DedekindZetaZeroFree.KPCplxHarmonicExtraction.ChartDerivativeBounds

end

section

namespace DedekindZetaZeroFree.KPCplxHarmonicExtraction.ChartDerivativeBounds

open MeasureTheory

theorem compact_weighted_integral_jet_bound
    {Q : Type*} [TopologicalSpace Q] [CompactSpace Q]
    [MeasurableSpace Q] [BorelSpace Q]
    (μ : Measure Q) (hprob : IsProbabilityMeasure μ)
    (F : ℂ → Q → ℂ)
    (hsmooth : ∀ q, ContDiff ℝ (⊤ : ℕ∞) (fun z => F z q))
    (hjets : ∀ j : ℕ, Continuous (fun p : Q × ℂ =>
      iteratedFDeriv ℝ j (fun z => F z p.1) p.2))
    (S : Set ℂ) (hS : IsCompact S) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Q → ℂ) (A : ℝ),
      Continuous a → 0 ≤ A → (∀ q, ‖a q‖ ≤ A) →
      ContDiff ℝ (⊤ : ℕ∞) (fun w => ∫ q, a q * F w q ∂μ) ∧
      ∀ z ∈ S, ‖iteratedFDeriv ℝ n
        (fun w => ∫ q, a q * F w q ∂μ) z‖ ≤ C * A := by
  obtain ⟨K, hK⟩ := (isCompact_univ.prod hS).exists_bound_of_continuousOn
    ((hjets n).continuousOn.mono (Set.subset_univ _))
  refine ⟨max K 0, le_max_right _ _, ?_⟩
  intro a A ha hA hAa

  have hsmul : ∀ (m : ℕ) (q : Q) (u : ℂ),
      iteratedFDeriv ℝ m (fun v => a q * F v q) u =
        a q • iteratedFDeriv ℝ m (fun v => F v q) u := by
    intro m q u
    have h := iteratedFDeriv_const_smul_apply' (𝕜 := ℝ) (i := m)
      (a := a q) (f := fun v => F v q) (x := u) ((hsmooth q).contDiffAt.of_le (by simp))
    simpa only [smul_eq_mul] using h
  have hsmooth' : ∀ q : Q, ContDiff ℝ (⊤ : ℕ∞) (fun u => a q * F u q) :=
    fun q => contDiff_const.mul (hsmooth q)

  have hmeas : ∀ m : ℕ, ∀ u : ℂ,
      AEStronglyMeasurable (fun q => iteratedFDeriv ℝ m (fun v => a q * F v q) u) μ := by
    intro m u
    apply Continuous.aestronglyMeasurable_of_compactSpace
    have hcont : Continuous (fun q => iteratedFDeriv ℝ m (fun v => F v q) u) :=
      (hjets m).comp (continuous_id.prodMk continuous_const)
    convert (ha.smul hcont) using 1
    funext q
    exact hsmul m q u

  have hbound : ∀ m : ℕ, ∀ u : ℂ, ∃ (s : Set ℂ) (b : Q → ℝ),
      s ∈ nhds u ∧ Integrable b μ ∧
        ∀ᵐ q ∂μ, ∀ v ∈ s, ‖iteratedFDeriv ℝ m (fun w => a q * F w q) v‖ ≤ b q := by
    intro m u
    obtain ⟨K', hK'⟩ := (isCompact_univ.prod (isCompact_closedBall u 1)).exists_bound_of_continuousOn
      ((hjets m).continuousOn.mono (Set.subset_univ _))
    refine ⟨Metric.ball u 1, fun _ => A * max K' 0, Metric.ball_mem_nhds u zero_lt_one,
      integrable_const _, ?_⟩
    filter_upwards with q v hv
    rw [hsmul m q v, norm_smul]
    calc ‖a q‖ * ‖iteratedFDeriv ℝ m (fun v => F v q) v‖
        ≤ A * K' := by
          apply mul_le_mul (hAa q) _ (norm_nonneg _) hA
          exact hK' (q, v) ⟨Set.mem_univ _, Metric.ball_subset_closedBall hv⟩
      _ ≤ A * max K' 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hA
  obtain ⟨hcd, hformula⟩ :=
    KPCplxHarmonicIntertwinerSpectrum.integral_contDiff_of_locally_dominated_jets
      μ (fun u q => a q * F u q) hsmooth' hmeas hbound
  refine ⟨hcd, ?_⟩
  intro z hz
  rw [hformula n z]
  calc ‖∫ q, iteratedFDeriv ℝ n (fun v => a q * F v q) z ∂μ‖
      ≤ (max K 0) * A * μ.real Set.univ := by
        apply norm_integral_le_of_norm_le_const
        filter_upwards with q
        rw [hsmul n q z, norm_smul]
        calc ‖a q‖ * ‖iteratedFDeriv ℝ n (fun v => F v q) z‖
            ≤ A * K := by
              apply mul_le_mul (hAa q) _ (norm_nonneg _) hA
              exact hK (q, z) ⟨Set.mem_univ _, hz⟩
          _ ≤ (max K 0) * A := by
              rw [mul_comm (max K 0) A]
              exact mul_le_mul_of_nonneg_left (le_max_left _ _) hA
    _ = (max K 0) * A := by simp

end DedekindZetaZeroFree.KPCplxHarmonicExtraction.ChartDerivativeBounds

end

section

namespace DedekindZetaZeroFree.KPCplxHarmonicExtraction.CasimirTransfer

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts MeasureTheory
open ChartDerivativeBounds
open scoped Matrix.Norms.Elementwise

private theorem chart_average_bound (s : ℝ) (μ : Measure ComplexSU2)
    (hprob : IsProbabilityMeasure μ) (f : PrincipalSeries s) (n : ℕ)
    (g : ℂ → ComplexGL2)
    (hg : ContDiff ℝ (⊤ : ℕ∞) (fun z => (g z : Matrix (Fin 2) (Fin 2) ℂ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ : ℕ, ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      ‖iteratedFDeriv ℝ n (fun w => characterAverage s μ ℓ f (g w)) z‖ ≤
        C * ((2 * ℓ + 1 : ℕ) : ℝ) ^ 2 := by
  letI : CompactSpace ComplexSU2 := isCompact_iff_compactSpace.mp (by
    convert complexSU2_isCompact using 1
    exact Subtype.range_coe.symm)
  obtain ⟨hsmooth, hjets⟩ := translated_chart_smooth_jets s f g hg
  obtain ⟨C, hC, hbound⟩ := compact_weighted_integral_jet_bound μ hprob
    (fun z k => f (g z * complexSU2Embedding k)) hsmooth hjets
    (Metric.closedBall (0 : ℂ) 1) (isCompact_closedBall 0 1) n
  refine ⟨C, hC, ?_⟩
  intro ℓ z hz
  obtain ⟨hc, hn⟩ := su2_character_continuous_norm_bound ℓ
  obtain ⟨hI, hIb⟩ := hbound (fun k => star (su2HarmonicCharacter ℓ k))
    ((2 * ℓ + 1 : ℕ) : ℝ) hc.star (by positivity)
    (fun k => by simpa only [norm_star] using hn k)
  have heq : (fun w => characterAverage s μ ℓ f (g w)) =
      (((2 * ℓ + 1 : ℕ) : ℂ) • (fun w => ∫ k : ComplexSU2,
        star (su2HarmonicCharacter ℓ k) * f (g w * complexSU2Embedding k) ∂μ)) := by
    funext w
    exact characterAverage_formula s μ ℓ f (g w)
  rw [heq, iteratedFDeriv_const_smul_apply (hI.contDiffAt.of_le (by simp)), norm_smul]
  have hdim : ‖((2 * ℓ + 1 : ℕ) : ℂ)‖ = ((2 * ℓ + 1 : ℕ) : ℝ) := by
    rw [← Complex.norm_natCast]
  rw [hdim]
  calc
    _ ≤ ((2 * ℓ + 1 : ℕ) : ℝ) * (C * ((2 * ℓ + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (hIb z hz) (by positivity)
    _ = _ := by ring

theorem characterAverage_disc_derivative_quadratic_bound
    (s : ℝ) (μ : Measure ComplexSU2) (hprob : IsProbabilityMeasure μ)
    (f : PrincipalSeries s) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ℓ : ℕ,
      (∀ x ∈ Metric.closedBall (0 : ℂ) 1,
        ‖iteratedFDeriv ℝ n (openCoordinate (characterAverage s μ ℓ f)) x‖ ≤
          C * (ℓ + 1 : ℝ) ^ 2) ∧
      (∀ u ∈ Metric.closedBall (0 : ℂ) 1,
        ‖iteratedFDeriv ℝ n (infinityCoordinate (characterAverage s μ ℓ f)) u‖ ≤
          C * (ℓ + 1 : ℝ) ^ 2) := by
  have hgo : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ =>
      (weyl * upperUnipotent z : Matrix (Fin 2) (Fin 2) ℂ)) := by
    unfold upperUnipotent
    change ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ =>
      (weyl : Matrix (Fin 2) (Fin 2) ℂ) * !![1, z; 0, 1])
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> fun_prop
  have hgi : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ =>
      (lowerUnipotent z : Matrix (Fin 2) (Fin 2) ℂ)) := by
    unfold lowerUnipotent
    change ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ => !![1, 0; z, 1])
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  obtain ⟨A, hA, ho⟩ := chart_average_bound s μ hprob f n
    (fun z => weyl * upperUnipotent z) hgo
  obtain ⟨B, hB, hi⟩ := chart_average_bound s μ hprob f n lowerUnipotent hgi
  refine ⟨4 * max A B, by positivity, ?_⟩
  intro ℓ
  have hd : ((2 * ℓ + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (ℓ + 1 : ℝ) ^ 2 := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) ℓ]
  have hb (D : ℝ) (hD : 0 ≤ D) (hDM : D ≤ max A B) :
      D * ((2 * ℓ + 1 : ℕ) : ℝ) ^ 2 ≤ (4 * max A B) * (ℓ + 1 : ℝ) ^ 2 := by
    calc
      _ ≤ D * (4 * (ℓ + 1 : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hd hD
      _ ≤ max A B * (4 * (ℓ + 1 : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hDM (by positivity)
      _ = _ := by ring
  constructor
  · intro x hx
    exact (ho ℓ x hx).trans (hb A hA (le_max_left A B))
  · intro u hu
    exact (hi ℓ u hu).trans (hb B hB (le_max_right A B))

end DedekindZetaZeroFree.KPCplxHarmonicExtraction.CasimirTransfer

end

section

namespace DedekindZetaZeroFree.KPCplxHarmonicExtraction.ChartRemainder

open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts MeasureTheory

theorem chartSeminorm_le_of_disc_derivative_bound (s : ℝ) (n : ℕ)
    (f : PrincipalSeries s) (B : ℝ)
    (hopen : ∀ x ∈ Metric.closedBall (0 : ℂ) 1,
      ‖iteratedFDeriv ℝ n (openCoordinate f) x‖ ≤ B)
    (hinfty : ∀ u ∈ Metric.closedBall (0 : ℂ) 1,
      ‖iteratedFDeriv ℝ n (infinityCoordinate f) u‖ ≤ B) :
    chartSeminorm s n f ≤ B := by
  change max _ _ ≤ B
  apply max_le
  · apply csSup_le
    · exact ⟨_, ⟨0, by simp, rfl⟩⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact hopen x hx
  · apply csSup_le
    · exact ⟨_, ⟨0, by simp, rfl⟩⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact hinfty u hu

theorem chartSeminorm_summable_of_inverseSquare_bound (s : ℝ) (n : ℕ)
    (a : ℕ → PrincipalSeries s) (C : ℝ)
    (hbound : ∀ ℓ, chartSeminorm s n (a ℓ) ≤ C / (ℓ + 1 : ℝ) ^ 2) :
    Summable (fun ℓ => chartSeminorm s n (a ℓ)) := by
  have hp : Summable (fun ℓ : ℕ => 1 / (ℓ : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hs : Summable (fun ℓ : ℕ => 1 / (ℓ + 1 : ℝ) ^ 2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr hp
  have hC : Summable (fun ℓ : ℕ => C / (ℓ + 1 : ℝ) ^ 2) := by
    simpa only [mul_one_div] using hs.mul_left C
  exact hC.of_nonneg_of_le
    (fun ℓ => apply_nonneg (chartSeminorm s n) (a ℓ)) hbound

theorem chartSeminorm_summable_of_shiftedCasimirSquare (s : ℝ) (n : ℕ)
    (a b : ℕ → PrincipalSeries s) (C : ℝ)
    (hb : ∀ ℓ, chartSeminorm s n (b ℓ) ≤ C * (ℓ + 1 : ℝ) ^ 2)
    (he : ∀ ℓ, b ℓ = (((1 + (ℓ : ℝ) * (ℓ + 1)) ^ 2 : ℝ) : ℂ) • a ℓ) :
    Summable (fun ℓ => chartSeminorm s n (a ℓ)) := by
  have hC : 0 ≤ C := by
    simpa using (apply_nonneg (chartSeminorm s n) (b 0)).trans (hb 0)
  apply chartSeminorm_summable_of_inverseSquare_bound s n a (4 * C)
  intro ℓ
  let t : ℝ := ℓ + 1
  let q : ℝ := 1 + (ℓ : ℝ) * (ℓ + 1)
  have ht : 0 < t := by dsimp [t]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have htq : t ^ 2 ≤ 2 * q := by
    dsimp [t, q]
    nlinarith [sq_nonneg ((ℓ : ℝ) - 1)]
  have hsq : t ^ 2 * t ^ 2 ≤ 4 * q ^ 2 := by
    nlinarith [sq_nonneg (t ^ 2 - 2 * q)]
  have hb' : q ^ 2 * chartSeminorm s n (a ℓ) ≤ C * t ^ 2 := by
    have h := hb ℓ
    rw [he ℓ, map_smul_eq_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _)] at h
    exact h
  have hfirst : chartSeminorm s n (a ℓ) ≤ C * t ^ 2 / q ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hq)).mpr (by simpa [mul_comm] using hb')
  apply hfirst.trans
  change C * t ^ 2 / q ^ 2 ≤ 4 * C / t ^ 2
  apply (div_le_div_iff₀ (sq_pos_of_pos hq) (sq_pos_of_pos ht)).mpr
  calc
    C * t ^ 2 * t ^ 2 = C * (t ^ 2 * t ^ 2) := by ring
    _ ≤ C * (4 * q ^ 2) := mul_le_mul_of_nonneg_left hsq hC
    _ = 4 * C * q ^ 2 := by ring

theorem characterAverage_chartSeminorm_summable_of_shiftedCasimirSquare
    (s : ℝ) (μ : Measure ComplexSU2) (f w : PrincipalSeries s)
    (a b : ℕ → PrincipalSeries s)
    (ha : ∀ ℓ g, a ℓ g = characterAverage s μ ℓ f g)
    (hb : ∀ ℓ g, b ℓ g = characterAverage s μ ℓ w g)
    (htransfer : ∀ ℓ g, characterAverage s μ ℓ w g =
      ((((1 + (ℓ : ℝ) * (ℓ + 1)) ^ 2 : ℝ) : ℂ) * characterAverage s μ ℓ f g))
    (hbound : ∀ n : ℕ, ∃ C : ℝ, ∀ ℓ : ℕ,
      chartSeminorm s n (b ℓ) ≤ C * (ℓ + 1 : ℝ) ^ 2) :
    ∀ n : ℕ, Summable (fun ℓ => chartSeminorm s n (a ℓ)) := by
  intro n
  obtain ⟨C, hC⟩ := hbound n
  apply chartSeminorm_summable_of_shiftedCasimirSquare s n a b C hC
  intro ℓ
  apply Subtype.ext
  funext g
  change b ℓ g = _ * a ℓ g
  rw [hb ℓ g, ha ℓ g]
  exact htransfer ℓ g

theorem characterAverage_chartSeminorm_summable (s : ℝ) (μ : Measure ComplexSU2)
    (hhaar : μ.IsHaarMeasure) (hprob : IsProbabilityMeasure μ)
    (f : PrincipalSeries s) (a : ℕ → PrincipalSeries s)
    (ha : ∀ ℓ g, a ℓ g = characterAverage s μ ℓ f g) :
    ∀ n : ℕ, Summable (fun ℓ => chartSeminorm s n (a ℓ)) := by
  obtain ⟨v, hv⟩ := CasimirTransfer.exists_shiftedCasimir_transfer_section s f
  obtain ⟨w, hw⟩ := CasimirTransfer.exists_shiftedCasimir_transfer_section s v
  let b : ℕ → PrincipalSeries s := fun ℓ =>
    ((((1 + (ℓ : ℝ) * (ℓ + 1)) ^ 2 : ℝ) : ℂ) • a ℓ)
  have hb : ∀ ℓ g, b ℓ g = characterAverage s μ ℓ w g := by
    intro ℓ g
    change ((((1 + (ℓ : ℝ) * (ℓ + 1)) ^ 2 : ℝ) : ℂ) * a ℓ g) = _
    rw [ha ℓ g, hw μ hhaar hprob ℓ g, hv μ hhaar hprob ℓ g]
    push_cast
    ring
  apply characterAverage_chartSeminorm_summable_of_shiftedCasimirSquare
    s μ f w a b ha hb
  · intro ℓ g
    rw [hw μ hhaar hprob ℓ g, hv μ hhaar hprob ℓ g]
    push_cast
    ring
  · intro n
    obtain ⟨C, _, hC⟩ :=
      CasimirTransfer.characterAverage_disc_derivative_quadratic_bound
        s μ hprob w n
    refine ⟨C, fun ℓ => ?_⟩
    apply chartSeminorm_le_of_disc_derivative_bound
    · have he : openCoordinate (b ℓ) = openCoordinate (characterAverage s μ ℓ w) :=
        congrArg openCoordinate (funext (hb ℓ))
      rw [he]
      exact (hC ℓ).1
    · have he : infinityCoordinate (b ℓ) = infinityCoordinate (characterAverage s μ ℓ w) :=
        congrArg infinityCoordinate (funext (hb ℓ))
      rw [he]
      exact (hC ℓ).2

end DedekindZetaZeroFree.KPCplxHarmonicExtraction.ChartRemainder

end

end
