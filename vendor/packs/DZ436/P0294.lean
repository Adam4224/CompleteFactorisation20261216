-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Tactic
public import DZ436.P0278
public import DZ436.P0277
public import DZ436.P0290
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Group.Integral
public import DZ436.P0284
public import DZ436.P0249
public import DZ436.P0253
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import DZ436.P0274
public import DZ436.P0283
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

@[expose] public section

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.SphereProjectionRotationInvariance
section







namespace DedekindZetaZeroFree.ComplexFractionalInverse.KernelMass
open MeasureTheory Set
open scoped RealInnerProductSpace Pointwise

theorem normalized_area_projection_rotation (n : ℕ) (i : Fin n)
    (x : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :
    Measure.map
      (fun y : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) =>
        (1 - inner ℝ (x : EuclideanSpace ℝ (Fin n))
          (y : EuclideanSpace ℝ (Fin n))) / 2)
      (((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere Set.univ)⁻¹ •
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) =
    Measure.map
      (fun y : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) =>
        (1 - (y : EuclideanSpace ℝ (Fin n)) i) / 2)
      (((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere Set.univ)⁻¹ •
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) := by
  classical
  let μ : Measure ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  let z : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := ⟨EuclideanSpace.single i (1 : ℝ), by
    simpa only [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩
  let g : (EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin n)) := (ℝ ∙ ((z : (EuclideanSpace ℝ (Fin n))) - (x : (EuclideanSpace ℝ (Fin n)))))ᗮ.reflection
  have hg : g z = (x : (EuclideanSpace ℝ (Fin n))) := Submodule.reflection_sub (by
    rw [mem_sphere_zero_iff_norm.mp z.property,
      mem_sphere_zero_iff_norm.mp x.property])
  let R : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := g.toHomeomorph.subtype (fun y => by
    change ‖y - 0‖ = 1 ↔ ‖g y - 0‖ = 1
    simp only [sub_zero, g.norm_map])
  have hR : MeasurePreserving R μ μ := by
    refine ⟨R.measurable, Measure.ext fun s hs => ?_⟩
    rw [R.measurableEmbedding.map_apply,
      Measure.toSphere_apply' _ (R.measurable hs), Measure.toSphere_apply' _ hs]
    congr 1
    have hset : Ioo (0 : ℝ) 1 • (Subtype.val '' (R ⁻¹' s)) =
        g ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
      ext w
      constructor
      · rintro ⟨t, ht, _, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨t, ht, g y, ⟨R y, hy, rfl⟩, by simp⟩
      · rintro ⟨t, ht, _, ⟨y, hy, rfl⟩, heq⟩
        refine ⟨t, ht, g.symm y, ⟨R.symm y, ?_, rfl⟩, ?_⟩
        · simpa using hy
        · have := congrArg g.symm heq
          simpa using this
    rw [hset]
    exact g.measurePreserving.measure_preimage_emb g.toHomeomorph.measurableEmbedding _
  have hRN := hR.smul_measure (μ Set.univ)⁻¹
  have hp : Measurable (fun y : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) => (1 - inner ℝ (x : (EuclideanSpace ℝ (Fin n))) (y : (EuclideanSpace ℝ (Fin n)))) / 2) := by
    fun_prop
  change Measure.map (fun y : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) => (1 - inner ℝ (x : (EuclideanSpace ℝ (Fin n))) (y : (EuclideanSpace ℝ (Fin n)))) / 2)
      ((μ Set.univ)⁻¹ • μ) =
    Measure.map (fun y : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) => (1 - (y : (EuclideanSpace ℝ (Fin n))) i) / 2) ((μ Set.univ)⁻¹ • μ)
  conv_lhs => rw [← hRN.map_eq]
  rw [Measure.map_map hp R.measurable]
  congr 1
  ext y
  change (1 - inner ℝ (x : (EuclideanSpace ℝ (Fin n))) (g y)) / 2 = (1 - (y : (EuclideanSpace ℝ (Fin n))) i) / 2
  rw [← hg, g.inner_map_map]
  simp [z, EuclideanSpace.inner_single_left]

end DedekindZetaZeroFree.ComplexFractionalInverse.KernelMass

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.ValuationShellIntegration
section






namespace DedekindZetaZeroFree.KPRankOneMellinShellReassembly

open MeasureTheory
open scoped Topology

theorem shell_reassembly {X : Type*} [MeasurableSpace X]
    (ν : Measure X) (e : X → ℤ) (g : X → ℂ) (r : ℂ) (nmin : ℤ)
    (hlower : ∀ y, e y < nmin → g y = 0)
    (hmeas : ∀ k : ℕ, MeasurableSet {y | e y = nmin + (k : ℤ)})
    (hint : ∀ k : ℕ, IntegrableOn (fun y => g y * r ^ e y)
      {y | e y = nmin + (k : ℤ)} ν)
    (hsum : Summable (fun k : ℕ => ∫ y in {y | e y = nmin + (k : ℤ)},
      ‖g y * r ^ e y‖ ∂ν)) :
    Integrable (fun y => g y * r ^ e y) ν ∧
    HasSum (fun k : ℕ =>
      (∫ y in {y | e y = nmin + (k : ℤ)}, g y ∂ν) * r ^ (nmin + (k : ℤ)))
      (∫ y, g y * r ^ e y ∂ν) := by
  set s : ℕ → Set X := fun k => {y | e y = nmin + (k : ℤ)} with hs
  have hmeas' : ∀ k : ℕ, MeasurableSet (s k) := fun k => hmeas k

  have hdisj : Pairwise fun k k' => Disjoint (s k) (s k') := by
    intro k k' hkk'
    rw [Set.disjoint_left]
    intro y hk hk'
    simp only [s, Set.mem_setOf_eq] at hk hk'
    have hcast : (k : ℤ) = (k' : ℤ) := by omega
    exact hkk' (Nat.cast_injective hcast)

  have hIntOn : IntegrableOn (fun y => g y * r ^ e y) (⋃ k, s k) ν :=
    integrableOn_iUnion_of_summable_integral_norm (s := s) (fun k => hint k)
      (by simpa only [hs] using hsum)
  have hU : MeasurableSet (⋃ k, s k) := MeasurableSet.iUnion hmeas'

  have hzero : ∀ x, x ∉ ⋃ k, s k → g x * r ^ e x = 0 := by
    intro x hx
    have he : e x < nmin := by
      by_contra h
      push Not at h
      refine hx (Set.mem_iUnion.2 ⟨(e x - nmin).toNat, ?_⟩)
      simp only [s, Set.mem_setOf_eq]
      have : ((e x - nmin).toNat : ℤ) = e x - nmin := Int.toNat_of_nonneg (by omega)
      omega
    rw [hlower x he, zero_mul]
  have hInt : Integrable (fun y => g y * r ^ e y) ν := by
    have hind : Integrable ((⋃ k, s k).indicator (fun y => g y * r ^ e y)) ν :=
      (integrable_indicator_iff hU).2 hIntOn
    refine hind.congr (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ ⋃ k, s k
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, hzero x hx]
  refine ⟨hInt, ?_⟩
  have hHS := hasSum_integral_iUnion (μ := ν) (f := fun y => g y * r ^ e y) hmeas' hdisj hIntOn
  simp only [hs] at hHS

  have hterm : ∀ k : ℕ,
      (∫ x in {y | e y = nmin + (k : ℤ)}, g x * r ^ e x ∂ν) =
        (∫ x in {y | e y = nmin + (k : ℤ)}, g x ∂ν) * r ^ (nmin + (k : ℤ)) := by
    intro k
    rw [← integral_mul_const]
    refine setIntegral_congr_fun (hmeas k) ?_
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    show g x * r ^ e x = g x * r ^ (nmin + (k : ℤ))
    rw [hx]
  have hlim : (∫ x in ⋃ k : ℕ, {y | e y = nmin + (k : ℤ)}, g x * r ^ e x ∂ν) =
      ∫ x, g x * r ^ e x ∂ν :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      refine hzero x ?_
      simpa only [hs] using hx
  simpa only [hterm, hlim] using hHS

end DedekindZetaZeroFree.KPRankOneMellinShellReassembly

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Fourier.SphericalHarmonics.LegendreBeta
section










namespace DedekindZetaZeroFree.ComplexFractionalInverse.HarmonicIdentity
open MeasureTheory Polynomial
open scoped BigOperators

theorem powerWeight_integrable (α : ℝ) (hα : 0 < α) :
    Integrable (fun u : ℝ => α * u ^ (α - 1))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
    (r := α - 1) (by linarith)).const_mul α
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp h

private lemma coeff_relation (n k : ℕ) :
    (k : ℝ) * (((shiftedLegendre (n+1)).coeff k : ℝ) + (shiftedLegendre n).coeff k) =
      (n+1 : ℝ) * (((shiftedLegendre (n+1)).coeff k : ℝ) - (shiftedLegendre n).coeff k) := by
  simp only [coeff_shiftedLegendre, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast]
  by_cases hk : k ≤ n+1
  · have h1 : (n.choose k : ℝ) * (n+1) = ((n+1).choose k : ℝ) * (n+1-k) := by
      exact_mod_cast Nat.choose_mul_succ_eq n k
    have h2 : ((n+k).choose n : ℝ) * (n+k+1) =
        ((n+k+1).choose (n+1) : ℝ) * (n+1) := by
      have hh : ((n+k+1 : ℕ) : ℝ) * ((n+k).choose n : ℝ) =
          ((n+k+1).choose (n+1) : ℝ) * (n+1 : ℕ) := by
        exact_mod_cast Nat.add_one_mul_choose_eq (n+k) n
      push_cast at hh
      simpa [mul_comm] using hh
    have h3 : n + 1 + k = n + k + 1 := by omega
    rw [h3]
    linear_combination (-1 : ℝ)^k *
      (((n+k+1).choose (n+1) : ℝ) * h1 + (n.choose k : ℝ) * h2)
  · have hkn : n < k := by omega
    have hkn1 : n + 1 < k := by omega
    simp [Nat.choose_eq_zero_of_lt hkn1, Nat.choose_eq_zero_of_lt hkn]

private lemma poly_relation (n : ℕ) :
    X * derivative ((shiftedLegendre (n+1) + shiftedLegendre n).map (Int.castRingHom ℝ)) =
      C (n+1 : ℝ) * ((shiftedLegendre (n+1) - shiftedLegendre n).map (Int.castRingHom ℝ)) := by
  ext k
  cases k with
  | zero => simp [coeff_shiftedLegendre]
  | succ k =>
    simpa [coeff_derivative, coeff_shiftedLegendre, Nat.cast_add, Nat.cast_one,
      add_mul, mul_add, mul_comm, mul_left_comm, mul_assoc] using coeff_relation n (k+1)

noncomputable def leg (n : ℕ) : ℝ[X] := (shiftedLegendre n).map (Int.castRingHom ℝ)

private lemma leg_one (n : ℕ) : (leg n).eval 1 = (-1 : ℝ)^n := by
  have h := shiftedLegendre_eval_symm n (0 : ℝ)
  have h0 : aeval (0 : ℝ) (shiftedLegendre n) = 1 := by
    simp [aeval_def, ← coeff_zero_eq_eval_zero, coeff_shiftedLegendre]
  rw [h0] at h
  simp only [sub_zero] at h
  have hh := congrArg (fun x : ℝ => (-1)^n * x) h
  simpa [aeval_def, eval₂_eq_eval_map, leg, ← mul_assoc, ← pow_add, ← two_mul,
    pow_mul] using hh.symm

private lemma leg_relation (n : ℕ) (u : ℝ) :
    u * ((leg (n+1)).derivative.eval u + (leg n).derivative.eval u) =
      (n+1 : ℝ) * ((leg (n+1)).eval u - (leg n).eval u) := by
  have h := congrArg (fun p : ℝ[X] => p.eval u) (poly_relation n)
  simpa [leg, derivative_add] using h

private lemma weight_leg_integrable (n : ℕ) (α : ℝ) (hα : 0 < α) :
    IntervalIntegrable (fun u : ℝ => α * u^(α-1) * (leg n).eval u) volume 0 1 := by
  exact ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul α).mul_continuousOn
    (leg n).continuous.continuousOn

private lemma recurrence (n : ℕ) (α : ℝ) (hα : 0 < α) :
    (α + (n+1)) * (∫ u : ℝ in 0..1, α * u^(α-1) * (leg (n+1)).eval u) =
      ((n+1)-α) * (∫ u : ℝ in 0..1, α * u^(α-1) * (leg n).eval u) := by
  let F : ℝ → ℝ := fun u => α * u^α * ((leg (n+1)).eval u + (leg n).eval u)
  let f : ℝ → ℝ := fun u =>
    (α+(n+1)) * (α * u^(α-1) * (leg (n+1)).eval u) -
    ((n+1)-α) * (α * u^(α-1) * (leg n).eval u)
  have hf : IntervalIntegrable f volume 0 1 :=
    ((weight_leg_integrable (n+1) α hα).const_mul _).sub
      ((weight_leg_integrable n α hα).const_mul _)
  have hc : ContinuousOn F (Set.Icc 0 1) := by
    exact ((continuous_const.mul (Real.continuous_rpow_const hα.le)).mul
      ((leg (n+1)).continuous.add (leg n).continuous)).continuousOn
  have hd : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (f u) u := by
    intro u hu
    have hr := (Real.hasDerivAt_rpow_const (p := α) (Or.inl (ne_of_gt hu.1)))
    have h := (hr.const_mul α).mul
      (((leg (n+1)).hasDerivAt u).add ((leg n).hasDerivAt u))
    convert h using 1
    have hp : u^α = u^(α-1) * u := by
      calc
        u^α = u^((α-1)+1) := by congr 1; ring
        _ = u^(α-1) * u^((1 : ℝ)) := Real.rpow_add hu.1 _ _
        _ = u^(α-1) * u := by rw [Real.rpow_one]
    dsimp [f]
    rw [hp]
    linear_combination -α * u^(α-1) * leg_relation n u
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0:ℝ) ≤ 1) hc hd hf
  have he : F 1 - F 0 = 0 := by
    simp [F, leg_one, Real.zero_rpow (ne_of_gt hα), pow_succ]
  rw [he] at hi
  dsimp [f] at hi
  rw [intervalIntegral.integral_sub
    ((weight_leg_integrable (n+1) α hα).const_mul _)
    ((weight_leg_integrable n α hα).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hi
  linarith

private lemma integral_formula (n : ℕ) (α : ℝ) (hα : 0 < α) :
    (∫ u : ℝ in 0..1, α * u^(α-1) * (leg n).eval u) =
      ∏ j ∈ Finset.Icc 1 n, (((j : ℝ)-α)/((j : ℝ)+α)) := by
  induction n with
  | zero =>
    have hl : leg 0 = 1 := by simp [leg, shiftedLegendre]
    simp only [hl, eval_one, mul_one, intervalIntegral.integral_const_mul]
    rw [_root_.integral_rpow (Or.inl (by linarith))]
    simp [Real.zero_rpow (ne_of_gt hα), ne_of_gt hα]
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ← ih]
    have hr := recurrence n α hα
    have hn : (α+(n+1) : ℝ) ≠ 0 := by positivity
    apply (mul_left_cancel₀ hn)
    rw [hr]
    push_cast
    field_simp
    <;> ring

theorem shiftedLegendre_beta (ℓ : ℕ) (α : ℝ) (hα : 0 < α) (hα1 : α < 1) :
    (∫ u : ℝ in Set.Icc 0 1,
      (α * u ^ (α - 1)) *
        (Polynomial.shiftedLegendre ℓ).eval₂ (Int.castRingHom ℝ) u) =
      ∏ j ∈ Finset.Icc 1 ℓ, (((j : ℝ) - α) / ((j : ℝ) + α)) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  simpa only [leg, eval₂_eq_eval_map] using integral_formula ℓ α hα

end DedekindZetaZeroFree.ComplexFractionalInverse.HarmonicIdentity

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Fourier.SineOrthogonality
section






/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from https://github.com/TauCetiProject/TauCeti, commit
66f3330c1cbabafd0f5b3ea4a646c43e23105ee2; source `TauCeti/Analysis/SpecialFunctions/Trigonometric/Orthogonality.lean`.
Original Apache-2.0 copyright/author notice retained; see vendor LICENSE.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
Target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: module surface/import paths and TauCeti namespace adapted; root extensions
and mathematical proof bodies retained unless an API adaptation is noted below.
-/

namespace DedekindZetaZeroFree.TauCeti

theorem integral_cos_int_mul (k : ℤ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * θ) = if k = 0 then Real.pi else 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have h := intervalIntegral.mul_integral_comp_mul_left
      (f := Real.cos) (a := (0 : ℝ)) (b := Real.pi) (k : ℝ)
    rw [integral_cos, mul_zero, Real.sin_zero, sub_zero, Real.sin_int_mul_pi] at h
    rw [ite_eq_right hk]
    exact (mul_eq_zero.mp h).resolve_left hk'

theorem integral_sin_nat_mul_mul_sin_nat_mul (m n : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin ((m : ℝ) * θ) * Real.sin ((n : ℝ) * θ)
      = if m = n ∧ m ≠ 0 then Real.pi / 2 else 0 := by
  rcases eq_or_ne m 0 with rfl | hm
  ·
    simp
  rw [if_congr (and_iff_left hm) rfl rfl]

  have hprod : ∀ θ : ℝ, Real.sin ((m : ℝ) * θ) * Real.sin ((n : ℝ) * θ)
      = Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ) / 2
        - Real.cos ((((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * θ) / 2 := by
    intro θ
    have hsub : (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ = (m : ℝ) * θ - (n : ℝ) * θ := by
      push_cast; ring
    have hadd : (((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * θ = (m : ℝ) * θ + (n : ℝ) * θ := by
      push_cast; ring
    rw [hsub, hadd, Real.cos_sub, Real.cos_add]
    ring
  have hint : ∀ k : ℤ, IntervalIntegrable (fun θ : ℝ => Real.cos ((k : ℝ) * θ) / 2)
      MeasureTheory.volume 0 Real.pi := fun k =>
    (by fun_prop : Continuous fun θ : ℝ => Real.cos ((k : ℝ) * θ) / 2).intervalIntegrable _ _
  have hne : (m : ℤ) + (n : ℤ) ≠ 0 := by omega
  simp only [hprod]
  rw [intervalIntegral.integral_sub (hint _) (hint _), intervalIntegral.integral_div,
    intervalIntegral.integral_div, integral_cos_int_mul, integral_cos_int_mul, ite_eq_right hne]
  rcases eq_or_ne m n with rfl | hmn
  · rw [ite_eq_left (by omega : (m : ℤ) - (m : ℤ) = 0), ite_eq_left rfl]
    ring
  · rw [ite_eq_right (by omega : ¬((m : ℤ) - (n : ℤ) = 0)), ite_eq_right hmn]
    ring

theorem integral_sin_succ_mul_sin_succ (m n : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi,
        Real.sin (((m : ℝ) + 1) * θ) * Real.sin (((n : ℝ) + 1) * θ)
      = if m = n then Real.pi / 2 else 0 := by
  have hshift : ∀ θ : ℝ, Real.sin (((m : ℝ) + 1) * θ) * Real.sin (((n : ℝ) + 1) * θ)
      = Real.sin (((m + 1 : ℕ) : ℝ) * θ) * Real.sin (((n + 1 : ℕ) : ℝ) * θ) := by
    intro θ; push_cast; ring
  simp only [hshift]
  rw [integral_sin_nat_mul_mul_sin_nat_mul (m + 1) (n + 1),
    if_congr (by omega : (m + 1 = n + 1 ∧ m + 1 ≠ 0) ↔ m = n) rfl rfl]

theorem two_div_pi_mul_integral_sin_succ_mul_sin_succ (m n : ℕ) :
    2 / Real.pi * ∫ θ in (0 : ℝ)..Real.pi,
        Real.sin (((m : ℝ) + 1) * θ) * Real.sin (((n : ℝ) + 1) * θ)
      = if m = n then 1 else 0 := by
  rw [integral_sin_succ_mul_sin_succ]
  rcases eq_or_ne m n with rfl | hmn
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    field_simp
  · rw [ite_eq_right hmn, ite_eq_right hmn]
    ring

end DedekindZetaZeroFree.TauCeti

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.SU2.TorusCharacterOrthogonality
section







/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from https://github.com/TauCetiProject/TauCeti, commit
66f3330c1cbabafd0f5b3ea4a646c43e23105ee2; source `TauCeti/RepresentationTheory/SU2/Weyl/Orthogonality.lean`.
Original Apache-2.0 copyright/author notice retained; see vendor LICENSE.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
Target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: module surface/import paths and TauCeti namespace adapted; root extensions
and mathematical proof bodies retained unless an API adaptation is noted below.
-/

namespace DedekindZetaZeroFree.TauCeti

namespace SU2

theorem character_symPower_mul_conj_mul_four_mul_sin_sq (m n : ℕ) (θ : ℝ) :
    (symPower m).character (torusExp θ)
        * (starRingEnd ℂ) ((symPower n).character (torusExp θ))
        * ((4 * Real.sin θ ^ 2 : ℝ) : ℂ)
      = ((4 * (Real.sin (((m : ℝ) + 1) * θ) * Real.sin (((n : ℝ) + 1) * θ)) : ℝ) : ℂ) := by
  rw [conj_character_symPower_torusExp]
  have habsorb : (symPower m).character (torusExp θ) * (symPower n).character (torusExp θ)
      * (4 * (Real.sin θ : ℂ) ^ 2)
      = 4 * ((Real.sin θ : ℂ) * (symPower m).character (torusExp θ))
          * ((Real.sin θ : ℂ) * (symPower n).character (torusExp θ)) := by
    ring
  rw [show ((4 * Real.sin θ ^ 2 : ℝ) : ℂ) = 4 * (Real.sin θ : ℂ) ^ 2 by push_cast; ring, habsorb,
    sin_mul_character_symPower_torusExp, sin_mul_character_symPower_torusExp]
  push_cast
  ring

theorem character_symPower_orthonormal_torusExp (m n : ℕ) :
    (1 / (2 * Real.pi) : ℂ) * ∫ θ in (0 : ℝ)..Real.pi,
        (symPower m).character (torusExp θ)
          * (starRingEnd ℂ) ((symPower n).character (torusExp θ))
          * ((4 * Real.sin θ ^ 2 : ℝ) : ℂ)
      = if m = n then 1 else 0 := by

  simp only [character_symPower_mul_conj_mul_four_mul_sin_sq]
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]

  have hnorm : ∀ I : ℝ, 1 / (2 * Real.pi) * (4 * I) = 2 / Real.pi * I := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    intro I
    field_simp
    ring
  have hreal : 1 / (2 * Real.pi) * (4 * ∫ θ in (0 : ℝ)..Real.pi,
      Real.sin (((m : ℝ) + 1) * θ) * Real.sin (((n : ℝ) + 1) * θ))
      = if m = n then (1 : ℝ) else 0 := by
    rw [hnorm, two_div_pi_mul_integral_sin_succ_mul_sin_succ]
  rw [show (if m = n then (1 : ℂ) else 0) = ((if m = n then (1 : ℝ) else 0 : ℝ) : ℂ) by
    split <;> simp, ← hreal]
  push_cast
  ring

end SU2

end DedekindZetaZeroFree.TauCeti

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.SU2.WeylIntegration
section









/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-!
Vendored from https://github.com/TauCetiProject/TauCeti, commit
66f3330c1cbabafd0f5b3ea4a646c43e23105ee2; source `TauCeti/RepresentationTheory/SU2/Weyl/Integration.lean`.
Original Apache-2.0 copyright/author notice retained; see vendor LICENSE.
Source Lean v4.35.0-rc3 / Mathlib f6090c7095e1e56b3464c1daba5f24631f1290d2;
Target Lean v4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Port: module surface/import paths and TauCeti namespace adapted; root extensions
and mathematical proof bodies retained unless an API adaptation is noted below.
-/

open MeasureTheory

namespace DedekindZetaZeroFree.TauCeti

namespace SU2

@[simp]
theorem integral_character_symPower (d : ℕ) :
    ∫ g, (symPower d).character g ∂haarProb SU2 = if d = 0 then 1 else 0 := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · simp only [hd, ↓reduceIte]
    have hbot := Representation.IsIrreducible.invariants_eq_bot_of_finrank_ne_one
      (isIrreducible_symPowerModel d) (by rw [finrank_euclideanSpace_fin]; omega)

    rw [← (ContRepresentation.integral_character_eq_zero_iff (symPowerModel d)
      (continuous_symPowerModel d)).2 ((Submodule.eq_bot_iff _).2 fun v hv =>
        (Submodule.eq_bot_iff _).1 hbot v hv)]
    simp

theorem continuous_weylIntegrand (f : C(SU2, ℂ)) :
    Continuous fun θ : ℝ => f (torusExp θ) * ((4 * Real.sin θ ^ 2 : ℝ) : ℂ) :=
  (f.continuous.comp continuous_torusExp).mul
    (Complex.continuous_ofReal.comp (continuous_const.mul (Real.continuous_sin.pow 2)))

noncomputable def weylFunctional : C(SU2, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => (1 / (2 * Real.pi) : ℂ) *
        ∫ θ in (0 : ℝ)..Real.pi, f (torusExp θ) * ((4 * Real.sin θ ^ 2 : ℝ) : ℂ)
      map_add' := fun f g => by
        simp only [ContinuousMap.add_apply, add_mul]
        rw [intervalIntegral.integral_add ((continuous_weylIntegrand f).intervalIntegrable _ _)
          ((continuous_weylIntegrand g).intervalIntegrable _ _), mul_add]
      map_smul' := fun c f => by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
          intervalIntegral.integral_const_mul]
        ring }
    1 fun f => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      have hpi : 0 < Real.pi := Real.pi_pos
      have hbound : ‖∫ θ in (0 : ℝ)..Real.pi, f (torusExp θ) * ((4 * Real.sin θ ^ 2 : ℝ) : ℂ)‖
          ≤ ‖f‖ * (2 * Real.pi) := by
        refine (intervalIntegral.norm_integral_le_integral_norm hpi.le).trans ?_
        have hmass : ∫ θ in (0 : ℝ)..Real.pi, 4 * Real.sin θ ^ 2 = 2 * Real.pi := by
          rw [intervalIntegral.integral_const_mul, integral_sin_sq]
          simp only [Real.sin_zero, Real.sin_pi, zero_mul, sub_zero]
          ring
        rw [← hmass, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hpi.le
          ((continuous_weylIntegrand f).norm.intervalIntegrable _ _)
          ((continuous_const.mul
            (continuous_const.mul (Real.continuous_sin.pow 2))).intervalIntegrable _ _)
          fun θ _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (by positivity)
      rw [norm_mul, norm_div, norm_one, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg hpi.le]
      calc 1 / (2 * Real.pi) * ‖∫ θ in (0 : ℝ)..Real.pi,
              f (torusExp θ) * ((4 * Real.sin θ ^ 2 : ℝ) : ℂ)‖
          ≤ 1 / (2 * Real.pi) * (‖f‖ * (2 * Real.pi)) := by gcongr
        _ = ‖f‖ := by field_simp

private theorem weylFunctional_apply (f : C(SU2, ℂ)) :
    weylFunctional f = (1 / (2 * Real.pi) : ℂ) *
      ∫ θ in (0 : ℝ)..Real.pi, f (torusExp θ) * ((4 * Real.sin θ ^ 2 : ℝ) : ℂ) :=
  (rfl)

private theorem weylFunctional_symPowerCharacter (d : ℕ) :
    weylFunctional (symPowerCharacter d) = if d = 0 then 1 else 0 := by
  have h := character_symPower_orthonormal_torusExp d 0
  simp only [character_symPower_zero, map_one, mul_one] at h
  rw [weylFunctional_apply]
  simpa only [symPowerCharacter_apply] using h

theorem weyl_integration_formula {f : SU2 → ℂ} (hf : Continuous f)
    (hconj : ∀ u g : SU2, f (u * g * u⁻¹) = f g) :
    ∫ g, f g ∂haarProb SU2 = (1 / (2 * Real.pi) : ℂ) *
      ∫ θ in (0 : ℝ)..Real.pi, f (torusExp θ) * ((4 * Real.sin θ ^ 2 : ℝ) : ℂ) := by
  let F : C(SU2, ℂ) := ⟨f, hf⟩
  let D : C(SU2, ℂ) →L[ℂ] ℂ := haarAverage SU2 - weylFunctional
  have hspan : characterSpan ≤ LinearMap.ker (D : C(SU2, ℂ) →ₗ[ℂ] ℂ) :=
    characterSpan_le_iff.2 fun d => LinearMap.mem_ker.2 <| by
      simp only [D, ContinuousLinearMap.coe_coe, sub_apply,
        haarAverage_apply, weylFunctional_symPowerCharacter, symPowerCharacter_apply,
        integral_character_symPower, sub_self]
  have hF : F ∈ LinearMap.ker (D : C(SU2, ℂ) →ₗ[ℂ] ℂ) :=
    Submodule.topologicalClosure_minimal _ hspan D.isClosed_ker
      (mem_topologicalClosure_characterSpan_iff.2 hconj)
  have hD := LinearMap.mem_ker.1 hF
  simp only [D, ContinuousLinearMap.coe_coe, sub_apply,
    haarAverage_apply, sub_eq_zero] at hD
  exact hD.trans (weylFunctional_apply F)

@[simp]
theorem integral_character_symPower_mul_conj (m n : ℕ) :
    ∫ g, (symPower m).character g * (starRingEnd ℂ) ((symPower n).character g) ∂haarProb SU2
      = if m = n then 1 else 0 := by
  rw [weyl_integration_formula
    (f := fun g => (symPower m).character g * (starRingEnd ℂ) ((symPower n).character g))
    ((continuous_character_symPower m).mul
      (Complex.continuous_conj.comp (continuous_character_symPower n)))
    fun u g => by rw [Representation.char_conj, Representation.char_conj]]
  exact character_symPower_orthonormal_torusExp m n

end SU2

end DedekindZetaZeroFree.TauCeti

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.CompactSubgroupCharacterIntegral
section








noncomputable section

open scoped Classical

namespace DedekindZetaZeroFree

open MeasureTheory

theorem compactSubgroup_character_integral
    {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsAddHaarMeasure]
    (U : AddSubgroup G) (hU : IsCompact (U : Set G))
    (χ : AddChar G Circle) (hχ : Continuous χ) :
    IntegrableOn (fun x : G => (χ x : ℂ)) (U : Set G) μ ∧
      (∫ x in (U : Set G), (χ x : ℂ) ∂μ) =
        if (∀ u ∈ U, χ u = 1) then ((μ (U : Set G)).toReal : ℂ) else 0 := by
  have hf : Continuous (fun x : G => (χ x : ℂ)) := continuous_subtype_val.comp hχ
  refine ⟨hf.continuousOn.integrableOn_compact hU, ?_⟩
  by_cases ht : ∀ u ∈ U, χ u = 1
  · rw [if_pos ht]
    calc
      (∫ x in (U : Set G), (χ x : ℂ) ∂μ) = ∫ _ in (U : Set G), (1 : ℂ) ∂μ :=
        setIntegral_congr_fun hU.measurableSet (fun x hx => by simp [ht x hx])
      _ = ((μ (U : Set G)).toReal : ℂ) := by
        simp [setIntegral_const, Measure.real, Complex.real_smul]
  · rw [if_neg ht]
    obtain ⟨u, hu, hne⟩ : ∃ u ∈ U, χ u ≠ 1 := by simpa using ht
    have hmem (x : G) : u + x ∈ U ↔ x ∈ U :=
      ⟨fun hx => by simpa using U.sub_mem hx hu, fun hx => U.add_mem hu hx⟩
    have htranslate :
        (fun x : G => (U : Set G).indicator (fun y => (χ y : ℂ)) (u + x)) =
          (fun x : G => (χ u : ℂ) * (U : Set G).indicator (fun y => (χ y : ℂ)) x) := by
      funext x
      by_cases hx : x ∈ U
      · simp [Set.indicator_of_mem hx, Set.indicator_of_mem ((hmem x).mpr hx),
          AddChar.map_add_eq_mul]
      · simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt (hmem x).mp hx)]
    have heq : (χ u : ℂ) * (∫ x in (U : Set G), (χ x : ℂ) ∂μ) =
        ∫ x in (U : Set G), (χ x : ℂ) ∂μ := by
      have h := integral_add_left_eq_self (μ := μ)
        ((U : Set G).indicator (fun y => (χ y : ℂ))) u
      rw [htranslate, integral_const_mul, integral_indicator hU.measurableSet] at h
      exact h
    have hc : (χ u : ℂ) ≠ 1 := fun h => hne (Circle.coe_eq_one.mp h)
    by_contra hI
    exact hc ((mul_eq_right₀ hI).mp heq)

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Fourier.LocalCosetIndicators
section








noncomputable section

open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree

variable (F : Type) [Field F] [NumberField F]

 local instance cosetFourierCompletionMeasurable
    (v : HeightOneSpectrum (𝓞 F)) :
    MeasurableSpace (v.adicCompletion F) := borel _

 local instance cosetFourierCompletionBorel
    (v : HeightOneSpectrum (𝓞 F)) :
    BorelSpace (v.adicCompletion F) := ⟨rfl⟩

theorem localCosetIndicator_mem_localSchwartz
    (v : HeightOneSpectrum (𝓞 F)) (U : AddSubgroup (v.adicCompletion F))
    (hUcompact : IsCompact (U : Set (v.adicCompletion F)))
    (hUopen : IsOpen (U : Set (v.adicCompletion F)))
    (b : v.adicCompletion F) :
    localCosetIndicator F v b U ∈ localSchwartz F v := by
  let S : Set (v.adicCompletion F) := {x | x - b ∈ U}
  have heq : S = (fun x : v.adicCompletion F => b + x) '' (U : Set _) := by
    ext x
    constructor
    · intro h; exact ⟨x - b, h, by simp⟩
    · rintro ⟨z, hz, rfl⟩; simpa [S] using hz
  have hc : IsCompact S := by
    rw [heq]
    exact hUcompact.image (by fun_prop)
  have ho : IsOpen S := hUopen.preimage (by fun_prop)
  have hcl : IsClopen S := ⟨hc.isClosed, ho⟩
  refine ⟨?_, ?_⟩
  · exact (LocallyConstant.indicator (LocallyConstant.const _ (1 : ℂ)) hcl).isLocallyConstant
  · apply hc.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ hcl.isClosed
    intro x hx
    by_contra hn
    exact hx (by simp [localCosetIndicator, S] at hn ⊢; exact hn)

theorem localFourierIntegral_localCosetIndicator
    (v : HeightOneSpectrum (𝓞 F)) (U : AddSubgroup (v.adicCompletion F))
    (hUcompact : IsCompact (U : Set (v.adicCompletion F)))
    (hUopen : IsOpen (U : Set (v.adicCompletion F)))
    (b y : v.adicCompletion F) :
    localFourierIntegral F v (localCosetIndicator F v b U) y =
      (((localNormalizedHaar F v (U : Set (v.adicCompletion F))).toReal : ℝ) : ℂ) *
        (localFiniteCharacter F v (-b * y) : ℂ) *
        localCosetIndicator F v 0 (localFiniteAnnihilator F v U) y := by
  let χ : AddChar (v.adicCompletion F) Circle :=
    { toFun := fun u => localFiniteCharacter F v (-u * y)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := by
        intro u w
        simp only [neg_add, add_mul, AddChar.map_add_eq_mul] }
  have hχ : Continuous χ :=
    (continuous_localFiniteCharacter F v).comp ((continuous_id.neg).mul continuous_const)
  have horth := (compactSubgroup_character_integral
    (localNormalizedHaar F v) U hUcompact χ hχ).2
  have htrivial : (∀ u ∈ U, χ u = 1) ↔ y ∈ localFiniteAnnihilator F v U := by
    constructor
    · intro h u hu
      have ht := h (-u) (U.neg_mem hu)
      simpa [χ] using ht
    · intro h u hu
      have ht := h (-u) (U.neg_mem hu)
      simpa [χ] using ht
  have htranslate :
      (fun x : v.adicCompletion F =>
        localCosetIndicator F v b U (b + x) *
          (localFiniteCharacter F v (-(b + x) * y) : ℂ)) =
      (fun x => (localFiniteCharacter F v (-b * y) : ℂ) *
        (U : Set (v.adicCompletion F)).indicator (fun u => (χ u : ℂ)) x) := by
    funext x
    by_cases hx : x ∈ U
    · simp [localCosetIndicator_apply, hx, Set.indicator_of_mem, χ,
        neg_add, add_mul, AddChar.map_add_eq_mul]
      exact mul_comm _ _
    · simp [localCosetIndicator_apply, hx, Set.indicator_of_notMem]
  rw [localFourierIntegral_apply]
  rw [← integral_add_left_eq_self (μ := localNormalizedHaar F v)
    (fun x => localCosetIndicator F v b U x *
      (localFiniteCharacter F v (-x * y) : ℂ)) b]
  rw [htranslate, integral_const_mul, integral_indicator hUcompact.measurableSet, horth]
  by_cases hy : y ∈ localFiniteAnnihilator F v U
  · rw [if_pos (htrivial.mpr hy)]
    simp [localCosetIndicator_apply, hy, mul_comm]
  · rw [if_neg (mt htrivial.mp hy)]
    simp [localCosetIndicator_apply, hy]

theorem localFourierIntegral_localCosetIndicator_ball
    (v : HeightOneSpectrum (𝓞 F)) (n : ℤ) (b y : v.adicCompletion F) :
    localFourierIntegral F v
        (localCosetIndicator F v b (finiteCompletionBall F v n)) y =
      (localBallMass F v n : ℂ) * (localFiniteCharacter F v (-b * y) : ℂ) *
        localCosetIndicator F v 0
          (finiteCompletionBall F v (-n - (localDifferentExponent F v : ℤ))) y := by
  rw [localFourierIntegral_localCosetIndicator F v (finiteCompletionBall F v n)
    (isCompact_finiteCompletionBall F v n) (isOpen_finiteCompletionBall F v n),
    localNormalizedHaar_finiteCompletionBall_toReal,
    localFiniteAnnihilator_finiteCompletionBall]

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Tate.Local.AnnularFourierMellin
section









noncomputable section
open scoped NumberField Classical WithZero NNReal
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.TateFiniteShell

variable (F : Type) [Field F] [NumberField F]

local instance completionMeasurable (v : HeightOneSpectrum (𝓞 F)) :
    MeasurableSpace (v.adicCompletion F) := borel _
local instance completionBorel (v : HeightOneSpectrum (𝓞 F)) :
    BorelSpace (v.adicCompletion F) := ⟨rfl⟩

abbrev q (v : HeightOneSpectrum (𝓞 F)) : ℕ := Ideal.absNorm v.asIdeal

def unitShell (v : HeightOneSpectrum (𝓞 F)) : Set (v.adicCompletion F) :=
  (finiteCompletionBall F v 0 : Set _) \ (finiteCompletionBall F v 1 : Set _)

def annularTest (v : HeightOneSpectrum (𝓞 F)) : v.adicCompletion F → ℂ :=
  (unitShell F v).indicator (fun _ => 1)

def ballTest (v : HeightOneSpectrum (𝓞 F)) (n : ℤ) : v.adicCompletion F → ℂ :=
  (finiteCompletionBall F v n : Set _).indicator (fun _ => 1)

def HasConductor (v : HeightOneSpectrum (𝓞 F))
    (ψ : AddChar (v.adicCompletion F) Circle) (m : ℤ) : Prop :=
  ∀ y, (∀ x ∈ finiteCompletionBall F v 0, ψ (x * y) = 1) ↔
    y ∈ finiteCompletionBall F v m

def fourier (v : HeightOneSpectrum (𝓞 F))
    (ψ : AddChar (v.adicCompletion F) Circle) (μ : Measure (v.adicCompletion F))
    (f : v.adicCompletion F → ℂ) (y : v.adicCompletion F) : ℂ :=
  ∫ x, f x * (ψ (-x * y) : ℂ) ∂μ

def multiplicativeHaar (v : HeightOneSpectrum (𝓞 F))
    (μ : Measure (v.adicCompletion F)) : Measure (v.adicCompletion F) :=
  (μ.restrict {0}ᶜ).withDensity
    (fun x => ENNReal.ofReal (((1 - (q F v : ℝ)⁻¹) * ‖x‖)⁻¹))

def mellin (v : HeightOneSpectrum (𝓞 F)) (μ : Measure (v.adicCompletion F))
    (f : v.adicCompletion F → ℂ) (s : ℝ) : ℂ :=
  ∫ x, f x * (↑(‖x‖ ^ s) : ℂ) ∂multiplicativeHaar F v μ

def tateRatio (v : HeightOneSpectrum (𝓞 F)) (s : ℝ) : ℝ :=
  (1 - (q F v : ℝ) ^ (s - 1)) / (1 - (q F v : ℝ) ^ (-s))

def conductorHaar (v : HeightOneSpectrum (𝓞 F))
    (μ : Measure (v.adicCompletion F)) (m : ℤ) : Measure (v.adicCompletion F) :=
  ENNReal.ofReal ((q F v : ℝ) ^ ((m : ℝ) / 2)) • μ

def rescaledCharacter (v : HeightOneSpectrum (𝓞 F))
    (ψ : AddChar (v.adicCompletion F) Circle) (a : v.adicCompletion F) :
    AddChar (v.adicCompletion F) Circle :=
  ψ.mulShift a

theorem tateRatio_pos (v : HeightOneSpectrum (𝓞 F)) (s : ℝ)
    (hs : 0 < s) (hs1 : s < 1) : 0 < tateRatio F v s := by
  have hq : 1 < (q F v : ℝ) := by
    exact_mod_cast finiteCompletion_residueCard_gt_one F v
  have hn : (q F v : ℝ) ^ (s - 1) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  have hd : (q F v : ℝ) ^ (-s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hq (neg_neg_of_pos hs)
  exact div_pos (sub_pos.mpr hn) (sub_pos.mpr hd)

theorem mem_unitShell_iff (v : HeightOneSpectrum (𝓞 F)) (x : v.adicCompletion F) :
    x ∈ unitShell F v ↔ Valued.v x = 1 := by
  change (Valued.v x ≤ WithZero.exp (-(0 : ℤ)) ∧
    ¬ Valued.v x ≤ WithZero.exp (-(1 : ℤ))) ↔ _
  generalize Valued.v x = g
  induction g using WithZero.expRecOn with
  | zero => simp
  | exp i =>
    simp only [neg_zero, WithZero.exp_zero, ← WithZero.exp_zero,
      WithZero.exp_le_exp, WithZero.exp_inj]
    omega

theorem annularTest_mem_localSchwartz (v : HeightOneSpectrum (𝓞 F)) :
    annularTest F v ∈ localSchwartz F v := by
  have hU : IsClopen (unitShell F v) :=
    (show IsClopen (finiteCompletionBall F v 0 : Set _) from
      ⟨(isCompact_finiteCompletionBall F v 0).isClosed,
        isOpen_finiteCompletionBall F v 0⟩).diff
    ⟨(isCompact_finiteCompletionBall F v 1).isClosed,
      isOpen_finiteCompletionBall F v 1⟩
  constructor
  · exact (LocallyConstant.charFn ℂ hU).isLocallyConstant
  · apply HasCompactSupport.intro (isCompact_finiteCompletionBall F v 0)
    intro x hx
    exact Set.indicator_of_notMem (show x ∉ unitShell F v from fun h => hx h.1) _

theorem rescaledCharacter_continuous (v : HeightOneSpectrum (𝓞 F))
    (ψ : AddChar (v.adicCompletion F) Circle) (hψ : Continuous ψ)
    (a : v.adicCompletion F) : Continuous (rescaledCharacter F v ψ a) := by
  exact hψ.comp (continuous_const.mul continuous_id)

theorem rescaledCharacter_conductorZero (v : HeightOneSpectrum (𝓞 F))
    (ψ : AddChar (v.adicCompletion F) Circle) (m : ℤ)
    (hc : HasConductor F v ψ m) (a : v.adicCompletion F)
    (ha : Valued.v a = WithZero.exp (-m)) :
    HasConductor F v (rescaledCharacter F v ψ a) 0 := by
  intro y
  change (∀ x ∈ finiteCompletionBall F v 0, ψ (a * (x * y)) = 1) ↔ _
  simp_rw [show ∀ x, a * (x * y) = x * (a * y) from fun x => by ring]
  rw [hc]
  simp only [mem_finiteCompletionBall, map_mul, ha, neg_zero, WithZero.exp_zero]
  simpa only [mul_one] using
    (mul_le_mul_iff_right₀ (WithZero.exp_pos (a := -m)) :
      WithZero.exp (-m) * Valued.v y ≤ WithZero.exp (-m) * 1 ↔ Valued.v y ≤ 1)

theorem fourier_rescaledCharacter (v : HeightOneSpectrum (𝓞 F))
    (ψ : AddChar (v.adicCompletion F) Circle) (μ : Measure (v.adicCompletion F))
    (f : v.adicCompletion F → ℂ) (a : v.adicCompletion F) (ha : a ≠ 0) (y : v.adicCompletion F) :
    fourier F v (rescaledCharacter F v ψ a) μ f (y / a) = fourier F v ψ μ f y := by
  unfold fourier rescaledCharacter
  apply integral_congr_ae
  filter_upwards with x
  congr 2
  simp only [AddChar.mulShift_apply]
  congr 1
  field_simp

theorem fourier_conductorHaar (v : HeightOneSpectrum (𝓞 F))
    (ψ : AddChar (v.adicCompletion F) Circle) (μ : Measure (v.adicCompletion F))
    (f : v.adicCompletion F → ℂ) (m : ℤ) (y : v.adicCompletion F) :
    fourier F v ψ (conductorHaar F v μ m) f y =
      (↑((q F v : ℝ) ^ ((m : ℝ) / 2)) : ℂ) * fourier F v ψ μ f y := by
  have hq : 0 < (q F v : ℝ) := by
    exact_mod_cast Nat.zero_lt_one.trans (finiteCompletion_residueCard_gt_one F v)
  simp only [fourier, conductorHaar, integral_smul_measure,
    ENNReal.toReal_ofReal (Real.rpow_pos_of_pos hq _).le, Complex.real_smul]

theorem finiteCompletionBall_mass (v : HeightOneSpectrum (𝓞 F))
    (μ : Measure (v.adicCompletion F)) [μ.IsAddHaarMeasure]
    (hμ : μ (v.adicCompletionIntegers F : Set (v.adicCompletion F)) = 1) (n : ℤ) :
    μ.real (finiteCompletionBall F v n : Set _) = (q F v : ℝ) ^ (-n) := by
  have hq : (v.asIdeal.absNorm : ℝ≥0) ≠ 0 := HeightOneSpectrum.absNorm_ne_zero v
  have hpn : ‖finiteCompletionUniformizer F v ^ n‖ = (q F v : ℝ) ^ (-n) := by
    rw [norm_zpow, FinitePlace.norm_def, finiteCompletionUniformizer_valuation,
      WithZeroMulInt.toNNReal_neg_apply hq WithZero.exp_ne_zero, WithZero.log_exp,
      NNReal.coe_zpow, ← zpow_mul]
    simp
  have heq : (finiteCompletionBall F v n : Set (v.adicCompletion F)) =
      {x | ‖x‖ ≤ (q F v : ℝ) ^ (-n)} := by
    ext x
    change Valued.v x ≤ WithZero.exp (-n) ↔ ‖x‖ ≤ (q F v : ℝ) ^ (-n)
    rw [← hpn, Valued.toNormedField.norm_le_iff]
    simp [map_zpow₀, finiteCompletionUniformizer_valuation, ← WithZero.exp_zsmul]
  rw [heq, CompletionHaarModule.closedBall_measure]
  have hO : {x : v.adicCompletion F | ‖x‖ ≤ 1} = (v.adicCompletionIntegers F : Set _) := by
    ext x
    exact Valued.toNormedField.norm_le_one_iff
  rw [hO]
  simp only [Measure.real, hμ, ENNReal.toReal_one, mul_one]

theorem fourier_ballTest (v : HeightOneSpectrum (𝓞 F))
    (ψ : AddChar (v.adicCompletion F) Circle) (hψ : Continuous ψ)
    (hc : HasConductor F v ψ 0)
    (μ : Measure (v.adicCompletion F)) [μ.IsAddHaarMeasure]
    (hμ : μ (v.adicCompletionIntegers F : Set (v.adicCompletion F)) = 1)
    (n : ℤ) (y : v.adicCompletion F) :
    fourier F v ψ μ (ballTest F v n) y =
      (↑((q F v : ℝ) ^ (-n)) : ℂ) * ballTest F v (-n) y := by
  let χ : AddChar (v.adicCompletion F) Circle := ψ.mulShift (-y)
  have hχ : Continuous χ := hψ.comp (continuous_const.mul continuous_id)
  have ho := compactSubgroup_character_integral μ (finiteCompletionBall F v n)
    (isCompact_finiteCompletionBall F v n) χ hχ
  have ht : (∀ x ∈ finiteCompletionBall F v n, χ x = 1) ↔
      y ∈ finiteCompletionBall F v (-n) := by
    have hs : (∀ x ∈ finiteCompletionBall F v n, χ x = 1) ↔
        ∀ x ∈ finiteCompletionBall F v 0,
          ψ (x * (finiteCompletionUniformizer F v ^ n * (-y))) = 1 := by
      constructor
      · intro h x hx
        have hxO : x ∈ v.adicCompletionIntegers F := by
          rw [finiteCompletionBall_zero] at hx
          exact hx
        have hmem := finiteCompletionUniformizer_mul_mem_ball F v n ⟨x, hxO⟩
        simpa [χ, AddChar.mulShift_apply, mul_assoc, mul_comm, mul_left_comm] using h _ hmem
      · intro h u hu
        obtain ⟨x, hx, rfl⟩ := (Set.ext_iff.mp
          (finiteCompletionBall_eq_uniformizer_image F v _
            (finiteCompletionUniformizer_valuation F v) n) u).mp hu
        have hxB : x ∈ finiteCompletionBall F v 0 := by
          rw [finiteCompletionBall_zero]
          exact hx
        simpa [χ, AddChar.mulShift_apply, mul_assoc, mul_comm, mul_left_comm] using h x hxB
    rw [hs, hc]
    change Valued.v (finiteCompletionUniformizer F v ^ n * (-y)) ≤ WithZero.exp (-0) ↔ _
    rw [map_mul, map_zpow₀, finiteCompletionUniformizer_valuation,
      ← WithZero.exp_zsmul, Valuation.map_neg]
    simp only [zsmul_eq_mul, mul_neg, mul_one, neg_zero, WithZero.exp_zero]
    rw [← le_inv_mul_iff₀ WithZero.exp_pos, ← WithZero.exp_neg]
    simp [mem_finiteCompletionBall]
  have hint : fourier F v ψ μ (ballTest F v n) y =
      ∫ x in (finiteCompletionBall F v n : Set _), (χ x : ℂ) ∂μ := by
    unfold fourier ballTest
    rw [← integral_indicator (isCompact_finiteCompletionBall F v n).measurableSet]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ finiteCompletionBall F v n
    · simp [Set.indicator_of_mem hx, χ, mul_comm, neg_mul, mul_neg]
    · simp [Set.indicator_of_notMem hx]
  rw [hint, ho.2, ← Measure.real, finiteCompletionBall_mass F v μ hμ n]
  by_cases hy : y ∈ finiteCompletionBall F v (-n)
  · rw [if_pos (ht.mpr hy)]
    simp only [ballTest, Set.indicator_of_mem hy, mul_one]
  · rw [if_neg (mt ht.mp hy)]
    simp only [ballTest, Set.indicator_of_notMem hy, mul_zero]

theorem fourier_ballTestIntegrand_integrable (v : HeightOneSpectrum (𝓞 F))
    (ψ : AddChar (v.adicCompletion F) Circle) (hψ : Continuous ψ)
    (μ : Measure (v.adicCompletion F)) [μ.IsAddHaarMeasure]
    (n : ℤ) (y : v.adicCompletion F) :
    Integrable (fun x => ballTest F v n x * (ψ (-x * y) : ℂ)) μ := by
  have hcl : IsClopen (finiteCompletionBall F v n : Set (v.adicCompletion F)) :=
    ⟨(isCompact_finiteCompletionBall F v n).isClosed, isOpen_finiteCompletionBall F v n⟩
  have hcont : Continuous (ballTest F v n) := (LocallyConstant.charFn ℂ hcl).isLocallyConstant.continuous
  have hsupp : HasCompactSupport (ballTest F v n) := by
    apply HasCompactSupport.intro (isCompact_finiteCompletionBall F v n)
    intro x hx
    exact Set.indicator_of_notMem hx _
  have hphase : Continuous (fun x : v.adicCompletion F => (ψ (-x * y) : ℂ)) :=
    continuous_subtype_val.comp (hψ.comp (continuous_id.neg.mul continuous_const))
  exact (hcont.mul hphase).integrable_of_hasCompactSupport hsupp.mul_right

theorem annularTest_eq_sub (v : HeightOneSpectrum (𝓞 F)) :
    annularTest F v = ballTest F v 0 - ballTest F v 1 := by
  funext x
  have hsub := (finiteCompletionBall_le_iff F v 0 1).mpr (by omega)
  by_cases h1 : x ∈ finiteCompletionBall F v 1
  · have h0 := hsub h1
    simp [annularTest, unitShell, ballTest, Set.indicator, h0, h1]
  · by_cases h0 : x ∈ finiteCompletionBall F v 0
    · simp [annularTest, unitShell, ballTest, Set.indicator, h0, h1]
    · simp [annularTest, unitShell, ballTest, Set.indicator, h0, h1]

theorem fourier_annularTest (v : HeightOneSpectrum (𝓞 F))
    (ψ : AddChar (v.adicCompletion F) Circle) (hψ : Continuous ψ)
    (hc : HasConductor F v ψ 0)
    (μ : Measure (v.adicCompletion F)) [μ.IsAddHaarMeasure]
    (hμ : μ (v.adicCompletionIntegers F : Set (v.adicCompletion F)) = 1)
    (y : v.adicCompletion F) :
    fourier F v ψ μ (annularTest F v) y =
      ballTest F v 0 y - (↑((q F v : ℝ)⁻¹) : ℂ) * ballTest F v (-1) y := by
  rw [annularTest_eq_sub]
  have heq : fourier F v ψ μ (ballTest F v 0 - ballTest F v 1) y =
      fourier F v ψ μ (ballTest F v 0) y - fourier F v ψ μ (ballTest F v 1) y := by
    unfold fourier
    simp only [Pi.sub_apply, sub_mul]
    exact integral_sub (fourier_ballTestIntegrand_integrable F v ψ hψ μ 0 y)
      (fourier_ballTestIntegrand_integrable F v ψ hψ μ 1 y)
  rw [heq, fourier_ballTest F v ψ hψ hc μ hμ, fourier_ballTest F v ψ hψ hc μ hμ]
  simp

theorem unitShell_mass (v : HeightOneSpectrum (𝓞 F))
    (μ : Measure (v.adicCompletion F)) [μ.IsAddHaarMeasure]
    (hμ : μ (v.adicCompletionIntegers F : Set (v.adicCompletion F)) = 1) :
    μ (unitShell F v) = ENNReal.ofReal (1 - (q F v : ℝ)⁻¹) := by
  have hs : μ (unitShell F v) ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_finiteCompletionBall F v 0).measure_lt_top.ne
      (measure_mono Set.diff_subset)
  apply ENNReal.toReal_eq_toReal_iff' hs ENNReal.ofReal_ne_top |>.mp
  have hq : 1 < (q F v : ℝ) := by exact_mod_cast finiteCompletion_residueCard_gt_one F v
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (inv_le_one_of_one_le₀ hq.le))]
  change μ.real ((finiteCompletionBall F v 0 : Set _) \ (finiteCompletionBall F v 1 : Set _)) = _
  rw [measureReal_sdiff ((finiteCompletionBall_le_iff F v 0 1).mpr (by omega))
    (isCompact_finiteCompletionBall F v 1).measurableSet
    (isCompact_finiteCompletionBall F v 0).measure_lt_top.ne,
    finiteCompletionBall_mass F v μ hμ, finiteCompletionBall_mass F v μ hμ]
  simp

theorem multiplicativeHaar_unitShell (v : HeightOneSpectrum (𝓞 F))
    (μ : Measure (v.adicCompletion F)) [μ.IsAddHaarMeasure]
    (hμ : μ (v.adicCompletionIntegers F : Set (v.adicCompletion F)) = 1) :
    multiplicativeHaar F v μ (unitShell F v) = 1 := by
  have hS : MeasurableSet (unitShell F v) :=
    (isCompact_finiteCompletionBall F v 0).measurableSet.diff
      (isCompact_finiteCompletionBall F v 1).measurableSet
  have hzero : unitShell F v ⊆ ({0}ᶜ : Set (v.adicCompletion F)) := by
    intro x hx
    have hv := (mem_unitShell_iff F v x).mp hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro hx0
    simpa [hx0] using hv
  unfold multiplicativeHaar
  rw [withDensity_apply _ hS, Measure.restrict_restrict hS,
    Set.inter_eq_left.mpr hzero]
  calc
    (∫⁻ x in unitShell F v, ENNReal.ofReal (((1 - (q F v : ℝ)⁻¹) * ‖x‖)⁻¹) ∂μ) =
        ∫⁻ _ in unitShell F v, ENNReal.ofReal ((1 - (q F v : ℝ)⁻¹)⁻¹) ∂μ := by
      apply setLIntegral_congr_fun hS
      intro x hx
      dsimp only
      rw [Valued.toNormedField.norm_eq_one_iff.mpr ((mem_unitShell_iff F v x).mp hx), mul_one]
    _ = 1 := by
      have hq : 1 < (q F v : ℝ) := by exact_mod_cast finiteCompletion_residueCard_gt_one F v
      have hh : 0 < 1 - (q F v : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hq)
      rw [lintegral_const, Measure.restrict_apply_univ, unitShell_mass F v μ hμ,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hh.le)]
      rw [inv_mul_cancel₀ (sub_pos.mpr (inv_lt_one_of_one_lt₀ hq)).ne']
      simp

theorem mellin_annularTest (v : HeightOneSpectrum (𝓞 F))
    (μ : Measure (v.adicCompletion F)) [μ.IsAddHaarMeasure]
    (hμ : μ (v.adicCompletionIntegers F : Set (v.adicCompletion F)) = 1) (s : ℝ) :
    Integrable (fun x => annularTest F v x * (↑(‖x‖ ^ s) : ℂ))
      (multiplicativeHaar F v μ) ∧ mellin F v μ (annularTest F v) s = 1 := by
  have hS : MeasurableSet (unitShell F v) :=
    (isCompact_finiteCompletionBall F v 0).measurableSet.diff
      (isCompact_finiteCompletionBall F v 1).measurableSet
  have heq : (fun x => annularTest F v x * (↑(‖x‖ ^ s) : ℂ)) =
      (unitShell F v).indicator (fun _ => (1 : ℂ)) := by
    funext x
    by_cases hx : x ∈ unitShell F v
    · have hn := Valued.toNormedField.norm_eq_one_iff.mpr ((mem_unitShell_iff F v x).mp hx)
      simp only [annularTest, Set.indicator_of_mem hx, hn, Real.one_rpow, Complex.ofReal_one, mul_one]
    · simp only [annularTest, Set.indicator_of_notMem hx, zero_mul]
  have hfinite : IsFiniteMeasure ((multiplicativeHaar F v μ).restrict (unitShell F v)) := by
    constructor
    simp only [Measure.restrict_apply_univ, multiplicativeHaar_unitShell F v μ hμ]
    exact ENNReal.one_lt_top
  haveI := hfinite
  constructor
  · rw [heq]
    rw [integrable_indicator_iff hS]
    exact integrableOn_const (C := (1 : ℂ))
      (by rw [multiplicativeHaar_unitShell F v μ hμ]; exact ENNReal.one_ne_top)
  · unfold mellin
    rw [heq, integral_indicator hS, setIntegral_const]
    simp only [Measure.real, multiplicativeHaar_unitShell F v μ hμ, ENNReal.toReal_one, Complex.real_smul,
      Complex.ofReal_one, mul_one]

theorem multiplicativeHaar_map_mul (v : HeightOneSpectrum (𝓞 F))
    (μ : Measure (v.adicCompletion F)) [μ.IsAddHaarMeasure]
    (a : v.adicCompletion F) (ha : a ≠ 0) :
    Measure.map (fun x => a * x) (multiplicativeHaar F v μ) = multiplicativeHaar F v μ := by
  let D := fun x : v.adicCompletion F =>
    ({0}ᶜ : Set (v.adicCompletion F)).indicator
      (fun x => ENNReal.ofReal (((1 - (q F v : ℝ)⁻¹) * ‖x‖)⁻¹)) x
  have hD : Measurable D := by
    apply Measurable.indicator _ (MeasurableSet.singleton 0).compl
    exact ENNReal.measurable_ofReal.comp ((measurable_const.mul measurable_norm).inv)
  have hν : multiplicativeHaar F v μ = μ.withDensity D := by
    exact (withDensity_indicator (MeasurableSet.singleton 0).compl _).symm
  have hq : 1 < (q F v : ℝ) := by exact_mod_cast finiteCompletion_residueCard_gt_one F v
  have hp : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hh : 0 < 1 - (q F v : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hq)
  have hmul (x : v.adicCompletion F) : D (a * x) = (ENNReal.ofReal ‖a‖)⁻¹ * D x := by
    by_cases hx : x = 0
    · simp [D, hx]
    · have hax : a * x ≠ 0 := mul_ne_zero ha hx
      simp only [D, Set.indicator_of_mem (show x ∈ ({0}ᶜ : Set _) by simpa),
        Set.indicator_of_mem (show a * x ∈ ({0}ᶜ : Set _) by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hax)]
      rw [norm_mul]
      have he : ((1 - (q F v : ℝ)⁻¹) * (‖a‖ * ‖x‖))⁻¹ =
          ‖a‖⁻¹ * (((1 - (q F v : ℝ)⁻¹) * ‖x‖)⁻¹) := by
        rw [show (1 - (q F v : ℝ)⁻¹) * (‖a‖ * ‖x‖) =
          ‖a‖ * ((1 - (q F v : ℝ)⁻¹) * ‖x‖) by ring, mul_inv]
      rw [he, ENNReal.ofReal_mul (inv_nonneg.mpr hp.le), ENNReal.ofReal_inv_of_pos hp]
  rw [hν]
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs, withDensity_apply _ (hs.preimage (by fun_prop)),
    withDensity_apply _ hs]
  have hm := setLIntegral_map (μ := μ) (g := fun x => a * x) (s := s) hs hD (by fun_prop)
  have hscale : Measure.map (fun x => a * x) μ = (ENNReal.ofReal ‖a‖)⁻¹ • μ := by
    simpa only [Units.val_mk0] using CompletionHaarModule.map_mul F v μ (Units.mk0 a ha)
  rw [hscale, Measure.restrict_smul, lintegral_smul_measure] at hm
  simp only [ENNReal.smul_def, smul_eq_mul, Units.val_mk0] at hm
  simp_rw [hmul] at hm
  rw [lintegral_const_mul _ hD] at hm
  exact (ENNReal.mul_right_inj (by simp [ha]) (by simp [ha])).mp hm.symm

theorem multiplicativeHaar_eq_smul (v : HeightOneSpectrum (𝓞 F)) (μ : Measure (v.adicCompletion F)) :
    multiplicativeHaar F v μ = ENNReal.ofReal ((1 - (q F v : ℝ)⁻¹)⁻¹) •
      KPRankOneMellin.multiplicativeMeasure F v μ := by
  unfold multiplicativeHaar KPRankOneMellin.multiplicativeMeasure
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext x
  dsimp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_inv, ENNReal.ofReal_mul]
  have hq : 1 < (q F v : ℝ) := by exact_mod_cast finiteCompletion_residueCard_gt_one F v
  exact inv_nonneg.mpr (sub_nonneg.mpr (inv_le_one_of_one_le₀ hq.le))

theorem finiteCompletionBall_eq_closedBall (v : HeightOneSpectrum (𝓞 F)) (n : ℤ) :
    (finiteCompletionBall F v n : Set _) = Metric.closedBall (0 : v.adicCompletion F) ((q F v : ℝ) ^ (-n)) := by
  have hq : (v.asIdeal.absNorm : ℝ≥0) ≠ 0 := HeightOneSpectrum.absNorm_ne_zero v
  have hpn : ‖finiteCompletionUniformizer F v ^ n‖ = (q F v : ℝ) ^ (-n) := by
    rw [norm_zpow, FinitePlace.norm_def, finiteCompletionUniformizer_valuation,
      WithZeroMulInt.toNNReal_neg_apply hq WithZero.exp_ne_zero, WithZero.log_exp,
      NNReal.coe_zpow, ← zpow_mul]
    simp
  ext x
  change Valued.v x ≤ WithZero.exp (-n) ↔ dist x 0 ≤ _
  rw [dist_zero_right, ← hpn, Valued.toNormedField.norm_le_iff]
  simp [map_zpow₀, finiteCompletionUniformizer_valuation, ← WithZero.exp_zsmul]

theorem realMellinIntegrand_eq_complex (v : HeightOneSpectrum (𝓞 F)) (f : v.adicCompletion F → ℂ) (s : ℝ) :
    (fun x => f x * (↑(‖x‖ ^ s) : ℂ)) = (fun x => f x * (‖x‖ : ℂ) ^ (s : ℂ)) := by
  funext x
  congr 1
  exact Complex.ofReal_cpow (norm_nonneg x) s

theorem mellin_ballTest (v : HeightOneSpectrum (𝓞 F))
    (μ : Measure (v.adicCompletion F)) [μ.IsAddHaarMeasure]
    (hμ : μ (v.adicCompletionIntegers F : Set (v.adicCompletion F)) = 1)
    (n : ℤ) (s : ℝ) (hs : 0 < s) :
    Integrable (fun x => ballTest F v n x * (↑(‖x‖ ^ s) : ℂ)) (multiplicativeHaar F v μ) ∧
      mellin F v μ (ballTest F v n) s =
        (↑((q F v : ℝ) ^ (-s)) : ℂ) ^ n / (1 - (↑((q F v : ℝ) ^ (-s)) : ℂ)) := by
  have hq : 1 < (q F v : ℝ) := by exact_mod_cast finiteCompletion_residueCard_gt_one F v
  have ha := KPRankOneMellin.FiniteShellExpansion.q_ball_mellin_integrable F v μ n (s : ℂ) (by simpa)
  have he := KPRankOneMellin.FiniteShellExpansion.q_ball_mellin_eq_shell_series F v μ n (s : ℂ) (by simpa)
  have hg := KPRankOneMellin.FiniteShellExpansion.mellin_shell_series_eq_geometric_tail
    (q F v : ℝ) 1 hq n (s : ℂ) (by simpa)
  have hmass : (μ (v.adicCompletionIntegers F : Set _)).toReal = 1 := by rw [hμ]; simp
  have ha' : Integrable (fun x => ballTest F v n x * (‖x‖ : ℂ) ^ ((s : ℂ) - 1)) μ := by
    simpa only [ballTest, finiteCompletionBall_eq_closedBall] using ha
  letI : NullSingletonClass μ := KPRankOneMellin.completion_addHaar_nullSingletonClass F v μ
  have hi := (KPRankOneMellin.mellin_integrable_iff_additive F v μ (ballTest F v n) (s : ℂ)).mpr ha'
  constructor
  · rw [realMellinIntegrand_eq_complex, multiplicativeHaar_eq_smul]
    exact hi.smul_measure ENNReal.ofReal_ne_top
  · unfold mellin
    rw [realMellinIntegrand_eq_complex, multiplicativeHaar_eq_smul, integral_smul_measure]
    change ((ENNReal.ofReal ((1 - (q F v : ℝ)⁻¹)⁻¹)).toReal) •
      KPRankOneMellin.mellin F v μ (ballTest F v n) (s : ℂ) = _
    rw [KPRankOneMellin.mellin_eq_additive_integral]
    have he' : (∫ x, ballTest F v n x * (‖x‖ : ℂ) ^ ((s : ℂ) - 1) ∂μ) =
        (↑(1 - (q F v : ℝ)⁻¹) : ℂ) *
          Complex.exp (-(s : ℂ) * (Real.log (q F v : ℝ) : ℂ)) ^ n /
            (1 - Complex.exp (-(s : ℂ) * (Real.log (q F v : ℝ) : ℂ))) := by
      simpa only [ballTest, finiteCompletionBall_eq_closedBall, hmass, one_mul] using he.trans (by simpa only [hmass, one_mul] using hg)
    rw [he']
    have hQ : Complex.exp (-(s : ℂ) * (Real.log (q F v : ℝ) : ℂ)) =
        (↑((q F v : ℝ) ^ (-s)) : ℂ) := by
      rw [Real.rpow_def_of_pos (by linarith)]
      simp only [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg]
      congr 1
      ring
    rw [hQ, ENNReal.toReal_ofReal (inv_nonneg.mpr (sub_nonneg.mpr (inv_le_one_of_one_le₀ hq.le))),
      Complex.real_smul]
    have hh : (1 - (q F v : ℝ)⁻¹) ≠ 0 := (sub_pos.mpr (inv_lt_one_of_one_lt₀ hq)).ne'
    have hhC : (1 - (q F v : ℂ)⁻¹) ≠ 0 := by
      simpa only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_inv,
        Complex.ofReal_natCast, ne_eq, Complex.ofReal_eq_zero] using
          (show (↑(1 - (q F v : ℝ)⁻¹) : ℂ) ≠ 0 by exact_mod_cast hh)
    push_cast
    field_simp [hhC]

theorem mellin_fourier_annularTest (v : HeightOneSpectrum (𝓞 F))
    (ψ : AddChar (v.adicCompletion F) Circle) (hψ : Continuous ψ)
    (hc : HasConductor F v ψ 0)
    (μ : Measure (v.adicCompletion F)) [μ.IsAddHaarMeasure]
    (hμ : μ (v.adicCompletionIntegers F : Set (v.adicCompletion F)) = 1)
    (s : ℝ) (hs : 0 < s) (hs1 : s < 1) :
    Integrable (fun x => fourier F v ψ μ (annularTest F v) x * (↑(‖x‖ ^ s) : ℂ))
      (multiplicativeHaar F v μ) ∧
    mellin F v μ (fourier F v ψ μ (annularTest F v)) s =
      (↑(tateRatio F v s) : ℂ) * mellin F v μ (annularTest F v) (1 - s) ∧
    0 < tateRatio F v s ∧
    mellin F v μ (fourier F v ψ μ (annularTest F v)) s ≠ 0 := by
  have h0 := mellin_ballTest F v μ hμ 0 s hs
  have h1 := mellin_ballTest F v μ hμ (-1) s hs
  have heq : (fun x => fourier F v ψ μ (annularTest F v) x * (↑(‖x‖ ^ s) : ℂ)) =
      (fun x => ballTest F v 0 x * (↑(‖x‖ ^ s) : ℂ)) -
        (fun x => (↑((q F v : ℝ)⁻¹) : ℂ) * (ballTest F v (-1) x * (↑(‖x‖ ^ s) : ℂ))) := by
    funext x
    rw [fourier_annularTest F v ψ hψ hc μ hμ]
    simp only [Pi.sub_apply]
    ring
  have hi : Integrable (fun x => fourier F v ψ μ (annularTest F v) x * (↑(‖x‖ ^ s) : ℂ))
      (multiplicativeHaar F v μ) := by
    rw [heq]
    exact h0.1.sub (h1.1.const_mul _)
  have hm : mellin F v μ (fourier F v ψ μ (annularTest F v)) s = (↑(tateRatio F v s) : ℂ) := by
    unfold mellin
    rw [heq]
    change (∫ x, ballTest F v 0 x * (↑(‖x‖ ^ s) : ℂ) -
      (↑((q F v : ℝ)⁻¹) : ℂ) * (ballTest F v (-1) x * (↑(‖x‖ ^ s) : ℂ)) ∂multiplicativeHaar F v μ) = _
    rw [integral_sub h0.1 (h1.1.const_mul _), integral_const_mul]
    change mellin F v μ (ballTest F v 0) s -
      (↑((q F v : ℝ)⁻¹) : ℂ) * mellin F v μ (ballTest F v (-1)) s = _
    rw [h0.2, h1.2]
    simp only [zpow_zero, zpow_neg_one]
    have hq : 0 < (q F v : ℝ) := by exact_mod_cast Nat.zero_lt_one.trans (finiteCompletion_residueCard_gt_one F v)
    have hpow : (q F v : ℝ)⁻¹ * ((q F v : ℝ) ^ (-s))⁻¹ = (q F v : ℝ) ^ (s - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_neg hq.le, neg_neg, ← Real.rpow_add hq]
      congr 1
      ring
    have hQ : ((q F v : ℝ) ^ (-s)) ≠ 0 := (Real.rpow_pos_of_pos hq _).ne'
    unfold tateRatio
    push_cast
    rw [← hpow]
    push_cast
    ring
  refine ⟨hi, ?_, tateRatio_pos F v s hs hs1, ?_⟩
  · rw [hm, (mellin_annularTest F v μ hμ (1 - s)).2, mul_one]
  · rw [hm]
    exact_mod_cast (tateRatio_pos F v s hs hs1).ne'

theorem exists_conductorZero_rescaling (v : HeightOneSpectrum (𝓞 F))
    (ψ : AddChar (v.adicCompletion F) Circle) (hψ : Continuous ψ)
    (hn : ∃ x, ψ x ≠ 1) :
    ∃ a : v.adicCompletion F, a ≠ 0 ∧ HasConductor F v (rescaledCharacter F v ψ a) 0 := by
  obtain ⟨r, hr, htr⟩ := KPFiniteLocal.character_trivial_near_zero ψ hψ
  obtain ⟨x, hx⟩ := hn
  have hx0 : x ≠ 0 := by intro h; simpa [h] using hx
  let π := finiteCompletionUniformizer F v
  have hπ0 : π ≠ 0 := finiteCompletionUniformizer_ne_zero F v
  have hπn : ‖π‖ = (q F v : ℝ)⁻¹ := by
    rw [FinitePlace.norm_def, finiteCompletionUniformizer_valuation,
      WithZeroMulInt.toNNReal_neg_apply (HeightOneSpectrum.absNorm_ne_zero v) WithZero.exp_ne_zero,
      WithZero.log_exp, NNReal.coe_zpow]
    simp [q]
  have hq : 1 < (q F v : ℝ) := by exact_mod_cast finiteCompletion_residueCard_gt_one F v
  let P : ℕ → Prop := fun n => ∀ u ∈ finiteCompletionBall F v 0, ψ (x * π ^ n * u) = 1
  have hP : ∃ n, P n := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hr (norm_pos_iff.mpr hx0))
      (inv_lt_one_of_one_lt₀ hq)
    refine ⟨n, fun u hu => htr _ ?_⟩
    have hu' : ‖u‖ ≤ 1 := Valued.toNormedField.norm_le_one_iff.mpr hu
    rw [norm_mul, norm_mul, norm_pow, hπn]
    have hnn : ‖x‖ * ((q F v : ℝ)⁻¹ ^ n) < r := by simpa [mul_comm] using (lt_div_iff₀ (norm_pos_iff.mpr hx0)).mp hn
    exact (mul_le_of_le_one_right (by positivity) hu').trans_lt hnn
  let n := Nat.find hP
  have hnP : P n := Nat.find_spec hP
  have hn0 : n ≠ 0 := by
    intro he
    have ht := hnP 1 (by simp [mem_finiteCompletionBall])
    simp [he] at ht
    exact hx ht
  have hprev : ¬ P (n - 1) := Nat.find_min hP (by omega)
  obtain ⟨u, hu⟩ := not_forall.mp hprev
  obtain ⟨huO, hu⟩ := not_imp.mp hu
  let a := x * π ^ n
  have ha : a ≠ 0 := mul_ne_zero hx0 (pow_ne_zero _ hπ0)
  have hnt : ψ (a * (u / π)) ≠ 1 := by
    have he : a * (u / π) = x * π ^ (n - 1) * u := by
      dsimp [a]
      rw [show n = n - 1 + 1 by omega, pow_succ]
      field_simp
      simp [mul_comm]
    rwa [he]
  refine ⟨a, ha, ?_⟩
  intro y
  constructor
  · intro hy
    by_contra hyO
    have hy0 : y ≠ 0 := by intro he; simp [he, mem_finiteCompletionBall] at hyO
    have hval : 1 ≤ Valued.v (π * y) := by
      rw [map_mul, finiteCompletionUniformizer_valuation]
      change 1 ≤ WithZero.exp (-1) * Valued.v y
      have hv0 : Valued.v y ≠ 0 := (Valuation.ne_zero_iff (Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰)).mpr hy0
      rw [← WithZero.exp_log hv0]
      rw [← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]
      have : ¬ Valued.v y ≤ WithZero.exp (-(0 : ℤ)) := hyO
      rw [← WithZero.exp_log hv0, WithZero.exp_le_exp] at this
      omega
    have hmem : u / (π * y) ∈ finiteCompletionBall F v 0 := by
      change Valued.v (u / (π * y)) ≤ 1
      rw [map_div₀]
      exact div_le_one₀ (lt_of_lt_of_le (by simp) hval) |>.mpr
        (le_trans huO hval)
    have ht := hy (u / (π * y)) hmem
    apply hnt
    simpa only [rescaledCharacter, AddChar.mulShift_apply,
      show a * (u / (π * y) * y) = a * (u / π) by field_simp] using ht
  · intro hy u hu
    have hm : u * y ∈ finiteCompletionBall F v 0 := by
      change Valued.v (u * y) ≤ 1
      rw [map_mul]
      exact mul_le_one₀ hu (by simp) hy
    simpa [rescaledCharacter, AddChar.mulShift_apply, a, mul_assoc] using hnP (u * y) hm

theorem mellin_dilate_test (v : HeightOneSpectrum (𝓞 F))
    (μ : Measure (v.adicCompletion F)) [μ.IsAddHaarMeasure]
    (f : v.adicCompletion F → ℂ) (a : v.adicCompletion F) (ha : a ≠ 0) (s : ℝ) :
    mellin F v μ (fun x => f (x / a)) s =
      (↑(‖a‖ ^ s) : ℂ) * mellin F v μ f s := by
  let e : v.adicCompletion F ≃ᵐ v.adicCompletion F := MeasurableEquiv.smul₀ a ha
  have he : (e : v.adicCompletion F → v.adicCompletion F) = fun x => a * x := rfl
  have hm : Measure.map e (multiplicativeHaar F v μ) = multiplicativeHaar F v μ :=
    multiplicativeHaar_map_mul F v μ a ha
  have hi := integral_map_equiv (μ := multiplicativeHaar F v μ) e
    (fun x => f (x / a) * (↑(‖x‖ ^ s) : ℂ))
  rw [hm] at hi
  unfold mellin
  rw [hi, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [he, norm_mul, Real.mul_rpow (norm_nonneg a) (norm_nonneg x), Complex.ofReal_mul]
  rw [mul_div_cancel_left₀ _ ha]
  ring

theorem canonicalTrace_adapter (v : HeightOneSpectrum (𝓞 F)) :
    HasConductor F v (localFiniteCharacter F v) (-(localDifferentExponent F v : ℤ)) ∧
    conductorHaar F v
      (Measure.addHaarMeasure (finiteCompletionIntegersPositiveCompacts F v))
      (-(localDifferentExponent F v : ℤ)) = localNormalizedHaar F v ∧
    (∀ (f : v.adicCompletion F → ℂ) (y : v.adicCompletion F),
      fourier F v (localFiniteCharacter F v) (localNormalizedHaar F v) f y =
        localFourierIntegral F v f y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y
    have h := localFiniteAnnihilator_finiteCompletionBall F v 0
    have hy := SetLike.ext_iff.mp h y
    simpa only [mem_localFiniteAnnihilator, neg_zero, zero_sub] using hy
  · unfold conductorHaar localNormalizedHaar localHalfDifferentFactor q
    simp only [Int.cast_neg, Int.cast_natCast]
  · intro f y
    exact (localFourierIntegral_apply F v f y).symm

end DedekindZetaZeroFree.TateFiniteShell

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Fourier.LocalSchwartzInversion
section







noncomputable section

open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree

variable (F : Type) [Field F] [NumberField F]

local instance invCompletionMeasurable (v : HeightOneSpectrum (𝓞 F)) :
    MeasurableSpace (v.adicCompletion F) := borel _

local instance invCompletionBorel (v : HeightOneSpectrum (𝓞 F)) :
    BorelSpace (v.adicCompletion F) := ⟨rfl⟩

 def dualDepth (v : HeightOneSpectrum (𝓞 F)) (n : ℤ) : ℤ :=
  -n - (localDifferentExponent F v : ℤ)

private theorem localSchwartz_mul_locallyConstant (v : HeightOneSpectrum (𝓞 F))
    (c f : v.adicCompletion F → ℂ) (hc : IsLocallyConstant c)
    (hf : f ∈ localSchwartz F v) :
    (fun y => c y * f y) ∈ localSchwartz F v :=
  ⟨hc.mul hf.1, hf.2.mul_left⟩

private theorem localFourierIntegral_modulation (v : HeightOneSpectrum (𝓞 F))
    (b : v.adicCompletion F) (m : ℤ) (x : v.adicCompletion F) :
    localFourierIntegral F v (fun y => (localFiniteCharacter F v (-b * y) : ℂ) *
        localCosetIndicator F v 0 (finiteCompletionBall F v m) y) x =
      localFourierIntegral F v
        (localCosetIndicator F v 0 (finiteCompletionBall F v m)) (b + x) := by
  rw [localFourierIntegral_apply, localFourierIntegral_apply]
  apply integral_congr_ae
  filter_upwards with y
  have hchar : (localFiniteCharacter F v (-b * y) : ℂ) *
        (localFiniteCharacter F v (-y * x) : ℂ) =
      (localFiniteCharacter F v (-y * (b + x)) : ℂ) := by
    have harg : (-b * y : v.adicCompletion F) + (-y * x) = -y * (b + x) := by ring
    rw [← harg, localFiniteCharacter_add, Circle.coe_mul]
  rw [← hchar]
  ring

private theorem localFourierIntegral_ballIndicator_mem (v : HeightOneSpectrum (𝓞 F))
    (b : v.adicCompletion F) (n : ℤ) :
    localFourierIntegral F v (localCosetIndicator F v b (finiteCompletionBall F v n)) ∈
      localSchwartz F v := by
  have hfun : localFourierIntegral F v
        (localCosetIndicator F v b (finiteCompletionBall F v n)) =
      fun y => (localBallMass F v n : ℂ) * (localFiniteCharacter F v (-b * y) : ℂ) *
        localCosetIndicator F v 0 (finiteCompletionBall F v (dualDepth F v n)) y := by
    funext y
    rw [localFourierIntegral_localCosetIndicator_ball F v n b y]
    simp only [dualDepth]
  rw [hfun]
  exact localSchwartz_mul_locallyConstant F v
    (fun y => (localBallMass F v n : ℂ) * (localFiniteCharacter F v (-b * y) : ℂ))
    (localCosetIndicator F v 0 (finiteCompletionBall F v (dualDepth F v n)))
    ((IsLocallyConstant.const _).mul (isLocallyConstant_localFiniteCharacter_neg_mul F v b))
    (localCosetIndicator_ball_mem_localSchwartz F v 0 _)

private theorem localFourierIntegral_sq_ballIndicator (v : HeightOneSpectrum (𝓞 F))
    (b : v.adicCompletion F) (n : ℤ) (x : v.adicCompletion F) :
    localFourierIntegral F v
        (localFourierIntegral F v (localCosetIndicator F v b (finiteCompletionBall F v n))) x =
      localCosetIndicator F v b (finiteCompletionBall F v n) (-x) := by
  have hstep : localFourierIntegral F v (localCosetIndicator F v b (finiteCompletionBall F v n)) =
      (localBallMass F v n : ℂ) •
        (fun y => (localFiniteCharacter F v (-b * y) : ℂ) *
          localCosetIndicator F v 0 (finiteCompletionBall F v (dualDepth F v n)) y) := by
    funext y
    rw [localFourierIntegral_localCosetIndicator_ball F v n b y]
    simp only [Pi.smul_apply, smul_eq_mul, dualDepth]
    ring
  rw [hstep, localFourierIntegral_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [localFourierIntegral_modulation F v b (dualDepth F v n) x]
  rw [localFourierIntegral_localCosetIndicator_ball F v (dualDepth F v n) 0 (b + x)]
  have hidx : -dualDepth F v n - (localDifferentExponent F v : ℤ) = n := by
    simp only [dualDepth]
    ring
  rw [hidx]
  have hphase : (localFiniteCharacter F v (-0 * (b + x)) : ℂ) = 1 := by simp
  simp only [hphase, mul_one]
  have hM : (localBallMass F v n : ℂ) * (localBallMass F v (dualDepth F v n) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, show localBallMass F v n * localBallMass F v (dualDepth F v n) = 1 by
      simpa only [dualDepth] using localBallMass_mul_dual F v n, Complex.ofReal_one]
  rw [← mul_assoc, hM, one_mul]
  rw [localCosetIndicator_apply, localCosetIndicator_apply]
  simp only [sub_zero]
  apply if_congr _ rfl rfl
  constructor
  · intro h
    have hh : -(b + x) ∈ finiteCompletionBall F v n := (finiteCompletionBall F v n).neg_mem h
    rwa [show -x - b = -(b + x) from by ring]
  · intro h
    have hh : -(b + x) ∈ finiteCompletionBall F v n := by
      rwa [show -x - b = -(b + x) from by ring] at h
    exact (finiteCompletionBall F v n).neg_mem_iff.mp hh

theorem localFourierIntegral_fourierIntegral
    (v : HeightOneSpectrum (𝓞 F)) (f : v.adicCompletion F → ℂ)
    (hf : f ∈ localSchwartz F v) (x : v.adicCompletion F) :
    localFourierIntegral F v (localFourierIntegral F v f) x = f (-x) := by
  obtain ⟨r, n, T, hrn, hsupp, hTsub, hdisj, hcover, hinv, hexp⟩ :=
    localSchwartz_finite_ball_coset_expansion F v f hf
  have hfsum : f = ∑ t ∈ T, f t • localCosetIndicator F v t (finiteCompletionBall F v n) := by
    funext y
    rw [hexp y]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hFTf : localFourierIntegral F v f =
      ∑ t ∈ T, f t •
        localFourierIntegral F v (localCosetIndicator F v t (finiteCompletionBall F v n)) := by
    conv_lhs => rw [hfsum]
    exact localFourierIntegral_finset_sum_smul F v T f
      (fun t => localCosetIndicator F v t (finiteCompletionBall F v n))
      (fun t _ => localCosetIndicator_ball_mem_localSchwartz F v t n)
  have hFT2 : localFourierIntegral F v (localFourierIntegral F v f) =
      ∑ t ∈ T, f t •
        localFourierIntegral F v
          (localFourierIntegral F v (localCosetIndicator F v t (finiteCompletionBall F v n))) := by
    conv_lhs => rw [hFTf]
    exact localFourierIntegral_finset_sum_smul F v T f
      (fun t => localFourierIntegral F v (localCosetIndicator F v t (finiteCompletionBall F v n)))
      (fun t _ => localFourierIntegral_ballIndicator_mem F v t n)
  rw [hFT2]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hexp (-x)]
  apply Finset.sum_congr rfl
  intro t ht
  rw [localFourierIntegral_sq_ballIndicator F v t n x]

def localInverseFourierIntegral (v : HeightOneSpectrum (𝓞 F))
    (f : v.adicCompletion F → ℂ) : v.adicCompletion F → ℂ :=
  fun x => localFourierIntegral F v f (-x)

@[simp] theorem localInverseFourierIntegral_apply
    (v : HeightOneSpectrum (𝓞 F)) (f : v.adicCompletion F → ℂ)
    (x : v.adicCompletion F) :
    localInverseFourierIntegral F v f x = localFourierIntegral F v f (-x) := rfl

theorem localInverseFourierIntegral_fourierIntegral
    (v : HeightOneSpectrum (𝓞 F)) (f : v.adicCompletion F → ℂ)
    (hf : f ∈ localSchwartz F v) :
    localInverseFourierIntegral F v (localFourierIntegral F v f) = f := by
  funext x
  rw [localInverseFourierIntegral_apply, localFourierIntegral_fourierIntegral F v f hf]
  simp

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Tate.UnitShellFourierIntegrability
section







noncomputable section

open scoped NumberField Classical

open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.TateFiniteShellFourierIntegrals

variable (F : Type) [Field F] [NumberField F]

instance unitShellFourierAdicCompletionMeasurableSpace (v : HeightOneSpectrum (𝓞 F)) :
    MeasurableSpace (v.adicCompletion F) := borel _

instance unitShellFourierAdicCompletionBorelSpace (v : HeightOneSpectrum (𝓞 F)) :
    BorelSpace (v.adicCompletion F) := ⟨rfl⟩

end DedekindZetaZeroFree.TateFiniteShellFourierIntegrals

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Fourier.LocalCompactOpenAnnihilators
section






noncomputable section

open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree

variable (F : Type) [Field F] [NumberField F]

local instance compactOpenDualCompletionMeasurable
    (v : HeightOneSpectrum (𝓞 F)) :
    MeasurableSpace (v.adicCompletion F) := borel _

local instance compactOpenDualCompletionBorel
    (v : HeightOneSpectrum (𝓞 F)) :
    BorelSpace (v.adicCompletion F) := ⟨rfl⟩

private theorem dual_antitone (v : HeightOneSpectrum (𝓞 F))
    {U V : AddSubgroup (v.adicCompletion F)} (h : U ≤ V) :
    localFiniteAnnihilator F v V ≤ localFiniteAnnihilator F v U := by
  intro y hy u hu
  exact hy u (h hu)

private theorem dual_closed (v : HeightOneSpectrum (𝓞 F))
    (U : AddSubgroup (v.adicCompletion F)) :
    IsClosed (localFiniteAnnihilator F v U : Set (v.adicCompletion F)) := by
  have he : (localFiniteAnnihilator F v U : Set (v.adicCompletion F)) =
      ⋂ u : U, {y | localFiniteCharacter F v (u.val * y) = 1} := by
    ext y
    simp only [Set.mem_iInter, Set.mem_setOf_eq, mem_localFiniteAnnihilator]
    exact ⟨fun h u => h u u.property, fun h u hu => h ⟨u, hu⟩⟩
  rw [he]
  apply isClosed_iInter
  intro u
  exact isClosed_eq ((continuous_localFiniteCharacter F v).comp
    (continuous_const.mul continuous_id)) continuous_const

private theorem dual_inner_ball (v : HeightOneSpectrum (𝓞 F))
    (U : AddSubgroup (v.adicCompletion F)) (ho : IsOpen (U : Set (v.adicCompletion F))) :
    ∃ n : ℤ, finiteCompletionBall F v n ≤ U := by
  obtain ⟨n, _, hn⟩ := (finiteCompletionBall_hasBasis_nhds F v 0).mem_iff.mp
    (ho.mem_nhds U.zero_mem)
  exact ⟨n, fun x hx => hn (by simpa using hx)⟩

private theorem dual_outer_ball (v : HeightOneSpectrum (𝓞 F))
    (U : AddSubgroup (v.adicCompletion F)) (hc : IsCompact (U : Set (v.adicCompletion F))) :
    ∃ n : ℤ, U ≤ finiteCompletionBall F v n := by
  obtain ⟨k, hk⟩ := hc.elim_directed_cover
    (fun k : ℕ => (finiteCompletionBall F v (-(k : ℤ)) : Set _))
    (fun k => isOpen_finiteCompletionBall F v _)
    (by rw [iUnion_finiteCompletionBall_neg_nat]; exact Set.subset_univ _)
    (by
      intro i j
      refine ⟨max i j, ?_, ?_⟩ <;>
        apply (finiteCompletionBall_le_iff F v _ _).mpr <;> omega)
  exact ⟨-(k : ℤ), hk⟩

theorem isCompact_localFiniteAnnihilator
    (v : HeightOneSpectrum (𝓞 F)) (U : AddSubgroup (v.adicCompletion F))
    (hUcompact : IsCompact (U : Set (v.adicCompletion F)))
    (hUopen : IsOpen (U : Set (v.adicCompletion F))) :
    IsCompact (localFiniteAnnihilator F v U : Set (v.adicCompletion F)) := by
  obtain ⟨n, hn⟩ := dual_inner_ball F v U hUopen
  have h := dual_antitone F v hn
  rw [localFiniteAnnihilator_finiteCompletionBall] at h
  exact (isCompact_finiteCompletionBall F v _).of_isClosed_subset
    (dual_closed F v U) h

theorem isOpen_localFiniteAnnihilator
    (v : HeightOneSpectrum (𝓞 F)) (U : AddSubgroup (v.adicCompletion F))
    (hUcompact : IsCompact (U : Set (v.adicCompletion F)))
    (hUopen : IsOpen (U : Set (v.adicCompletion F))) :
    IsOpen (localFiniteAnnihilator F v U : Set (v.adicCompletion F)) := by
  obtain ⟨n, hn⟩ := dual_outer_ball F v U hUcompact
  have h := dual_antitone F v hn
  rw [localFiniteAnnihilator_finiteCompletionBall] at h
  apply AddSubgroup.isOpen_of_zero_mem_interior
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    ((isOpen_finiteCompletionBall F v _).mem_nhds (AddSubgroup.zero_mem _)) h)

private theorem dual_indicator_identity
    (v : HeightOneSpectrum (𝓞 F)) (U : AddSubgroup (v.adicCompletion F))
    (hc : IsCompact (U : Set (v.adicCompletion F)))
    (ho : IsOpen (U : Set (v.adicCompletion F))) (x : v.adicCompletion F) :
    ((localNormalizedHaar F v (U : Set (v.adicCompletion F))).toReal : ℂ) *
      ((localNormalizedHaar F v
        (localFiniteAnnihilator F v U : Set (v.adicCompletion F))).toReal : ℂ) *
      localCosetIndicator F v 0
        (localFiniteAnnihilator F v (localFiniteAnnihilator F v U)) x =
      localCosetIndicator F v 0 U (-x) := by
  have he : localFourierIntegral F v (localCosetIndicator F v 0 U) =
      ((localNormalizedHaar F v (U : Set (v.adicCompletion F))).toReal : ℂ) •
        localCosetIndicator F v 0 (localFiniteAnnihilator F v U) := by
    funext y
    simpa using localFourierIntegral_localCosetIndicator F v U hc ho 0 y
  have hi := localFourierIntegral_fourierIntegral F v
    (localCosetIndicator F v 0 U) (localCosetIndicator_mem_localSchwartz F v U hc ho 0) x
  rw [he, localFourierIntegral_smul] at hi
  simp only [Pi.smul_apply, smul_eq_mul] at hi
  rw [localFourierIntegral_localCosetIndicator F v _
    (isCompact_localFiniteAnnihilator F v U hc ho)
    (isOpen_localFiniteAnnihilator F v U hc ho)] at hi
  simpa [mul_assoc] using hi

private theorem dual_mass_complex
    (v : HeightOneSpectrum (𝓞 F)) (U : AddSubgroup (v.adicCompletion F))
    (hc : IsCompact (U : Set (v.adicCompletion F)))
    (ho : IsOpen (U : Set (v.adicCompletion F))) :
    ((localNormalizedHaar F v (U : Set (v.adicCompletion F))).toReal : ℂ) *
      ((localNormalizedHaar F v
        (localFiniteAnnihilator F v U : Set (v.adicCompletion F))).toReal : ℂ) = 1 := by
  simpa using dual_indicator_identity F v U hc ho 0

theorem localFiniteAnnihilator_localFiniteAnnihilator
    (v : HeightOneSpectrum (𝓞 F)) (U : AddSubgroup (v.adicCompletion F))
    (hUcompact : IsCompact (U : Set (v.adicCompletion F)))
    (hUopen : IsOpen (U : Set (v.adicCompletion F))) :
    localFiniteAnnihilator F v (localFiniteAnnihilator F v U) = U := by
  ext x
  have h := dual_indicator_identity F v U hUcompact hUopen x
  rw [dual_mass_complex F v U hUcompact hUopen, one_mul] at h
  simp only [localCosetIndicator_apply, sub_zero, AddSubgroup.neg_mem_iff] at h
  by_cases ha : x ∈ localFiniteAnnihilator F v (localFiniteAnnihilator F v U) <;>
    by_cases hb : x ∈ U <;> simp_all

theorem localNormalizedHaar_integerRing_of_not_mem
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : localDifferentSupport F ⊆ (S : Set (HeightOneSpectrum (𝓞 F))))
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ S) :
    localNormalizedHaar F v
      (v.adicCompletionIntegers F : Set (v.adicCompletion F)) = 1 := by
  rw [localNormalizedHaar_integerRing]
  simp [localHalfDifferentFactor, localDifferentExponent_eq_zero_of_not_mem F S hS v hv]

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Tate.UnitShellFourierNonvanishing
section






noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.TateFiniteShellFourierIntegrals

variable (F : Type) [Field F] [NumberField F]

 instance finiteShellWeightedFourierAdicCompletionMeasurableSpace (v : HeightOneSpectrum (𝓞 F)) :
    MeasurableSpace (v.adicCompletion F) := borel _
 instance finiteShellWeightedFourierAdicCompletionBorelSpace (v : HeightOneSpectrum (𝓞 F)) :
    BorelSpace (v.adicCompletion F) := ⟨rfl⟩

theorem finiteShell_weighted_fourier_integral_ne_zero
    (v : HeightOneSpectrum (𝓞 F)) (s : ℝ) (hs : 0 < s) (hs1 : s < 1) :
    (∫ z in ({0}ᶜ : Set (v.adicCompletion F)),
      TateFiniteShell.fourier F v (localFiniteCharacter F v)
        (localNormalizedHaar F v) (TateFiniteShell.annularTest F v) z *
        (‖z‖ ^ (s - 1) : ℝ) ∂localNormalizedHaar F v) ≠ 0 := by
  let μ := Measure.addHaarMeasure (finiteCompletionIntegersPositiveCompacts F v)
  have hμ : μ (v.adicCompletionIntegers F : Set (v.adicCompletion F)) = 1 :=
    Measure.addHaarMeasure_self
  let m : ℤ := -(localDifferentExponent F v : ℤ)
  let a : v.adicCompletion F := finiteCompletionUniformizer F v ^ m
  have ha : Valued.v a = WithZero.exp (-m) := by
    simp [a, map_zpow₀, finiteCompletionUniformizer_valuation, ← WithZero.exp_zsmul]
  have ha0 : a ≠ 0 := zpow_ne_zero _ (finiteCompletionUniformizer_ne_zero F v)
  let ψ := TateFiniteShell.rescaledCharacter F v (localFiniteCharacter F v) a
  have hψ : Continuous ψ := TateFiniteShell.rescaledCharacter_continuous F v
    (localFiniteCharacter F v) (continuous_localFiniteCharacter F v) a
  have hc : TateFiniteShell.HasConductor F v ψ 0 :=
    TateFiniteShell.rescaledCharacter_conductorZero F v (localFiniteCharacter F v)
      m (TateFiniteShell.canonicalTrace_adapter F v).1 a ha
  let f := TateFiniteShell.fourier F v ψ μ (TateFiniteShell.annularTest F v)
  let g := TateFiniteShell.fourier F v (localFiniteCharacter F v)
    (localNormalizedHaar F v) (TateFiniteShell.annularTest F v)
  have hg : g = fun y => (localHalfDifferentFactor F v : ℂ) * f (y / a) := by
    funext y
    dsimp only [g, f, ψ]
    rw [← (TateFiniteShell.canonicalTrace_adapter F v).2.1,
      TateFiniteShell.fourier_conductorHaar,
      TateFiniteShell.fourier_rescaledCharacter F v _ μ _ a ha0]
    simp only [localHalfDifferentFactor, Int.cast_neg, Int.cast_natCast]
    rfl
  have hz := TateFiniteShell.mellin_fourier_annularTest F v ψ hψ hc μ hμ s hs hs1
  have hn : TateFiniteShell.mellin F v μ g s ≠ 0 := by
    rw [hg]
    unfold TateFiniteShell.mellin
    simp_rw [mul_assoc]
    rw [integral_const_mul]
    change (localHalfDifferentFactor F v : ℂ) *
      TateFiniteShell.mellin F v μ (fun y => f (y / a)) s ≠ 0
    rw [TateFiniteShell.mellin_dilate_test F v μ f a ha0 s]
    apply mul_ne_zero
    · exact_mod_cast (localHalfDifferentFactor_pos F v).ne'
    · apply mul_ne_zero
      · exact_mod_cast (Real.rpow_pos_of_pos (norm_pos_iff.mpr ha0) s).ne'
      · exact hz.2.2.2
  letI : NullSingletonClass μ := KPRankOneMellin.completion_addHaar_nullSingletonClass F v μ
  have hm : TateFiniteShell.mellin F v μ g s =
      (↑((1 - (TateFiniteShell.q F v : ℝ)⁻¹)⁻¹) : ℂ) *
        (∫ y in ({0}ᶜ : Set (v.adicCompletion F)), g y * (‖y‖ ^ (s - 1) : ℝ) ∂μ) := by
    unfold TateFiniteShell.mellin
    rw [TateFiniteShell.realMellinIntegrand_eq_complex,
      TateFiniteShell.multiplicativeHaar_eq_smul, integral_smul_measure]
    rw [ENNReal.toReal_ofReal]
    · rw [Complex.real_smul]
      congr 1
      change KPRankOneMellin.mellin F v μ g (s : ℂ) = _
      rw [KPRankOneMellin.mellin_eq_additive_integral]
      have hr : μ.restrict ({0}ᶜ : Set (v.adicCompletion F)) = μ := by simp
      rw [hr]
      apply integral_congr_ae
      filter_upwards with y
      rw [Complex.ofReal_cpow (norm_nonneg y) (s - 1)]
      simp only [Complex.ofReal_sub, Complex.ofReal_one]
    · have hq : 1 < (TateFiniteShell.q F v : ℝ) := by
        exact_mod_cast finiteCompletion_residueCard_gt_one F v
      exact inv_nonneg.mpr (sub_nonneg.mpr (inv_le_one_of_one_le₀ hq.le))
  have hi : (∫ y in ({0}ᶜ : Set (v.adicCompletion F)),
      g y * (‖y‖ ^ (s - 1) : ℝ) ∂μ) ≠ 0 := by
    intro hi
    exact hn (by rw [hm, hi, mul_zero])
  change (∫ y in ({0}ᶜ : Set (v.adicCompletion F)),
    g y * (‖y‖ ^ (s - 1) : ℝ) ∂localNormalizedHaar F v) ≠ 0
  unfold localNormalizedHaar
  rw [Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (localHalfDifferentFactor_pos F v).le, Complex.real_smul]
  exact mul_ne_zero (by exact_mod_cast (localHalfDifferentFactor_pos F v).ne') hi

end DedekindZetaZeroFree.TateFiniteShellFourierIntegrals

end

section

noncomputable section
open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.TateFiniteShellFourierIntegrals

variable (F : Type) [Field F] [NumberField F]

private instance completionMeasurable (v : HeightOneSpectrum (𝓞 F)) :
    MeasurableSpace (v.adicCompletion F) := borel _
private instance completionBorel (v : HeightOneSpectrum (𝓞 F)) :
    BorelSpace (v.adicCompletion F) := ⟨rfl⟩

end DedekindZetaZeroFree.TateFiniteShellFourierIntegrals

end
end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Schwartz.PolynomialGaussianAbsorption
section






namespace DedekindZetaZeroFree

theorem thetaPolynomialGaussianAbsorption (d : ℕ) (a : ℝ) (ha : 0 < a) :
    ∃ P : ℝ, 0 < P ∧ ∀ u : ℝ, 0 ≤ u →
      (1 + u) ^ d * Real.exp (-a * u ^ 2) ≤
        P * Real.exp (-(a / 2) * u ^ 2) := by
  have ha2 : 0 < a / 2 := by linarith

  have hlit : (fun x : ℝ => Real.exp (-(a / 2) * x ^ 2)) =o[Filter.atTop]
      (fun x : ℝ => x ^ (-(d : ℝ))) := by
    have h := rexp_neg_quadratic_isLittleO_rpow_atTop (a := -(a / 2)) (b := 0)
      (s := -(d : ℝ)) (by linarith)
    simpa using h
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      Real.exp (-(a / 2) * x ^ 2) ≤ x ^ (-(d : ℝ)) := by
    filter_upwards [hlit.bound (c := 1) one_pos,
      Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul] at hx
    exact hx
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max ((1 + max N₀ 1) ^ d) (2 ^ d), ?_, ?_⟩
  · exact lt_of_lt_of_le (pow_pos (by norm_num) d) (le_max_right _ _)
  · intro u hu

    have hfu : (1 + u) ^ d * Real.exp (-(a / 2) * u ^ 2) ≤
        max ((1 + max N₀ 1) ^ d) (2 ^ d) := by
      rcases le_or_gt u (max N₀ 1) with hle | hlt
      · calc (1 + u) ^ d * Real.exp (-(a / 2) * u ^ 2)
            ≤ (1 + max N₀ 1) ^ d * 1 := by
              refine mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) d) ?_
                (Real.exp_pos _).le (by positivity)
              rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg u]
            _ = (1 + max N₀ 1) ^ d := by ring
            _ ≤ max ((1 + max N₀ 1) ^ d) (2 ^ d) := le_max_left _ _
      · have huN₀ : N₀ ≤ u := le_trans (le_max_left _ _) hlt.le
        have hu1 : 1 ≤ u := le_trans (le_max_right _ _) hlt.le
        have htail : Real.exp (-(a / 2) * u ^ 2) ≤ u ^ (-(d : ℝ)) := hN₀ u huN₀
        calc (1 + u) ^ d * Real.exp (-(a / 2) * u ^ 2)
            ≤ (2 * u) ^ d * u ^ (-(d : ℝ)) := by
              refine mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) d) htail
                (Real.exp_pos _).le (by positivity)
            _ = 2 ^ d * (u ^ d * u ^ (-(d : ℝ))) := by rw [mul_pow]; ring
            _ = 2 ^ d * 1 := by
              congr 1
              rw [← Real.rpow_natCast u d, ← Real.rpow_add (by linarith : (0 : ℝ) < u)]
              rw [show (d : ℝ) + -(d : ℝ) = 0 by ring, Real.rpow_zero]
            _ = 2 ^ d := by ring
            _ ≤ max ((1 + max N₀ 1) ^ d) (2 ^ d) := le_max_right _ _

    have hexp : Real.exp (-a * u ^ 2) =
        Real.exp (-(a / 2) * u ^ 2) * Real.exp (-(a / 2) * u ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (1 + u) ^ d * Real.exp (-a * u ^ 2)
        = (1 + u) ^ d * Real.exp (-(a / 2) * u ^ 2) *
            Real.exp (-(a / 2) * u ^ 2) := by rw [hexp]; ring
      _ ≤ max ((1 + max N₀ 1) ^ d) (2 ^ d) * Real.exp (-(a / 2) * u ^ 2) :=
          mul_le_mul_of_nonneg_right hfu (Real.exp_pos _).le

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.MeasureTheory.StereographicProjection.MeasureTransport
section






namespace DedekindZetaZeroFree.ComplexLocal.StereographicTransport
open MeasureTheory Set
open scoped Pointwise ENNReal
open ComplexFractionalInverse.RawSphereProjection
open KPCplxCharacterHaar

noncomputable def denominator (z : ℂ) : ℝ := 1 + ‖z‖ ^ 2

private theorem denominator_pos (z : ℂ) : 0 < denominator z := by
  unfold denominator
  positivity

noncomputable def sigmaVector (z : ℂ) : rawAmbient :=
  WithLp.toLp 2 ![2 * z.re / denominator z, -2 * z.im / denominator z,
    (1 - ‖z‖ ^ 2) / denominator z]

theorem sigmaVector_norm (z : ℂ) : ‖sigmaVector z‖ = 1 := by
  have hn : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    simpa only [Complex.normSq_apply, ← sq] using (Complex.normSq_eq_norm_sq z)
  have hD := (denominator_pos z).ne'
  have hs : ‖sigmaVector z‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [sigmaVector, Fin.sum_univ_three, PiLp.toLp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    change (2 * z.re / denominator z)^2 + (-2 * z.im / denominator z)^2 +
      ((1 - ‖z‖^2) / denominator z)^2 = 1
    dsimp [denominator] at *
    field_simp
    nlinarith
  nlinarith [norm_nonneg (sigmaVector z)]

noncomputable def sigma (z : ℂ) : rawSphere :=
  ⟨sigmaVector z, mem_sphere_zero_iff_norm.mpr (sigmaVector_norm z)⟩

noncomputable def planeProbability : Measure ℂ :=
  euclideanArea.withDensity
    (fun z => ENNReal.ofReal (denominator z ^ (-2 : ℝ) / Real.pi))

theorem stereographic_measure_transport :
    MeasurePreserving sigma planeProbability rawSphereArea ∧
      (∀ z : ℂ, denominator z ^ (-2 : ℝ) / Real.pi =
        1 / (Real.pi * denominator z ^ 2)) := by
  constructor
  ·
    change MeasurePreserving RawCone.sigma RawCone.planeProbability rawSphereArea
    refine ⟨RawCone.sigma_continuous.measurable, ?_⟩
    apply Measure.ext
    intro s hs
    rw [Measure.map_apply RawCone.sigma_continuous.measurable hs, RawCone.planeProbability,
      withDensity_apply _ (RawCone.sigma_continuous.measurable hs)]
    rw [rawSphereArea, Measure.smul_apply, smul_eq_mul, raw_mass,
      Measure.toSphere_apply' _ hs, RawCone.cone_volume_stereographic s hs]
    have hd : ∀ z : ℂ, 0 ≤ denominator z ^ (-2 : ℝ) := fun z => Real.rpow_nonneg
      (by unfold denominator; positivity) _
    simp_rw [ENNReal.ofReal_div_of_pos Real.pi_pos]
    simp_rw [div_eq_mul_inv]
    rw [lintegral_mul_const' _ _ (by simp [Real.pi_pos])]
    have he : (ENNReal.ofReal (4 * Real.pi))⁻¹ * ↑(Module.finrank ℝ rawAmbient) *
        ENNReal.ofReal (4 / 3 : ℝ) = (ENNReal.ofReal Real.pi)⁻¹ := by
      have hr : Module.finrank ℝ rawAmbient = 3 := by simp [rawAmbient]
      rw [hr]
      norm_num only [Nat.cast_ofNat]
      rw [← ENNReal.ofReal_inv_of_pos (by positivity)]
      rw [show (3 : ℝ≥0∞) = ENNReal.ofReal (3 : ℝ) by norm_num]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_inv_of_pos Real.pi_pos]
      congr 1
      field_simp
      <;> ring
    simp only [← div_eq_mul_inv] at *
    rw [← mul_assoc, ← mul_assoc, he, mul_comm]
    rfl

  · intro z
    rw [Real.rpow_neg (denominator_pos z).le, Real.rpow_two]
    field_simp

end DedekindZetaZeroFree.ComplexLocal.StereographicTransport

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Complex.IntertwinerSphericalKernelTransport
section









section

namespace DedekindZetaZeroFree.KPCplxHarmonicIntertwinerSpectrum.HarmonicIntegral
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts MeasureTheory
open ComplexFractionalInverse.RawSphereProjection
open ComplexLocal.StereographicTransport
open scoped RealInnerProductSpace

noncomputable def rawPolynomialSphere (p : MvPolynomial (Fin 3) ℂ)
    (y : rawSphere) : ℂ :=
  MvPolynomial.eval (fun i => ((y : rawAmbient) i : ℂ)) p

noncomputable def rawLatitudeKernel (w : ℝ → ℝ) (x : rawSphere)
    (p : MvPolynomial (Fin 3) ℂ) (y : rawSphere) : ℂ :=
  (w ((1 - inner ℝ (x : rawAmbient) (y : rawAmbient)) / 2) : ℂ) *
    rawPolynomialSphere p y

private theorem coords_norm (k : ComplexSU2) :
    ‖(WithLp.toLp 2 (fun i => (compactSphereCoordinate k i).re) : rawAmbient)‖ = 1 := by
  have hu := Matrix.mem_unitaryGroup_iff.mp (Matrix.specialUnitaryGroup_le_unitaryGroup k.property)
  have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => (A 1 1).re) hu
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
    Complex.mul_re, Complex.star_def, Complex.normSq_apply] at h
  have hs : ‖(WithLp.toLp 2 (fun i => (compactSphereCoordinate k i).re) : rawAmbient)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [compactSphereCoordinate, Fin.sum_univ_three, Complex.mul_re, Complex.mul_im,
      Complex.star_def, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith [sq_nonneg (((k : Matrix (Fin 2) (Fin 2) ℂ) 1 0).re ^ 2 +
      ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 0).im ^ 2 +
      ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 1).re ^ 2 +
      ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 1).im ^ 2 - 1)]
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun i => (compactSphereCoordinate k i).re) : rawAmbient)]

namespace TransportGeometry

noncomputable def radius (z : ℂ) : ℝ := Real.sqrt (denominator z)

theorem radius_pos (z : ℂ) : 0 < radius z := by
  apply Real.sqrt_pos.mpr
  unfold denominator
  positivity

theorem radius_sq (z : ℂ) : radius z ^ 2 = denominator z := by
  apply Real.sq_sqrt
  unfold denominator
  positivity

noncomputable def kappa (z : ℂ) : ComplexSU2 :=
  ⟨!![star z / (radius z : ℂ), -1 / (radius z : ℂ);
      1 / (radius z : ℂ), z / (radius z : ℂ)], by
    have hn : ‖(1 : ℂ) / (radius z : ℂ)‖ ^ 2 +
        ‖z / (radius z : ℂ)‖ ^ 2 = 1 := by
      rw [norm_div, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (radius_pos z), norm_one, div_pow, div_pow, radius_sq]
      unfold denominator
      field_simp
    have hm : !![star z / (radius z : ℂ), -1 / (radius z : ℂ);
        1 / (radius z : ℂ), z / (radius z : ℂ)] =
        !![star (z / (radius z : ℂ)), -star (1 / (radius z : ℂ));
        1 / (radius z : ℂ), z / (radius z : ℂ)] := by
      simp [star_div₀, neg_div]
    rw [hm]
    generalize ha : (1 : ℂ) / (radius z : ℂ) = a at *
    generalize hb : z / (radius z : ℂ) = b at *
    have hn' : ‖b‖ ^ 2 + ‖a‖ ^ 2 = 1 := by linarith
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
          Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
          ← Complex.ofReal_add, hn, hn', mul_comm]
    · simp [Matrix.det_fin_two, Complex.star_def, Complex.mul_conj',
        mul_comm, ← Complex.ofReal_pow, ← Complex.ofReal_add, hn, hn']⟩

noncomputable def unsignedUpper (z : ℂ) : ComplexGL2 :=
  upperTriangular (Units.mk0 (-1 / (radius z : ℂ)) (by
    exact div_ne_zero (by simp) (Complex.ofReal_ne_zero.mpr (radius_pos z).ne')))
    (Units.mk0 (radius z : ℂ) (Complex.ofReal_ne_zero.mpr (radius_pos z).ne'))
    (star z / (radius z : ℂ))

private theorem normalized_bruhat_factorization (z : ℂ) :
    weyl * upperUnipotent z = unsignedUpper z * complexSU2Embedding (kappa z) ∧
      (∀ (f : PrincipalSeries positiveParameter) (k : ComplexSU2),
        f (weyl * upperUnipotent z * complexSU2Embedding k) =
          ((denominator z ^ (-(4 / 3) : ℝ) : ℝ) : ℂ) *
            compactRestriction positiveParameter f (kappa z * k)) := by
  have hr : (radius z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (radius_pos z).ne'
  have hs : (radius z : ℂ)^2 = 1 + z * star z := by
    rw [← Complex.ofReal_pow, radius_sq, denominator, Complex.star_def,
      Complex.mul_conj', ← Complex.ofReal_pow]
    simp
  have hfac : weyl * upperUnipotent z = unsignedUpper z * complexSU2Embedding (kappa z) := by
    apply Units.ext
    change !![(0 : ℂ), 1; 1, 0] * !![(1 : ℂ), z; 0, 1] =
      !![-1 / (radius z : ℂ), star z / (radius z : ℂ); 0, (radius z : ℂ)] *
      !![star z / (radius z : ℂ), -1 / (radius z : ℂ);
        1 / (radius z : ℂ), z / (radius z : ℂ)]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp
      ring
    · field_simp
      simpa [Complex.star_def, mul_comm] using hs
    · field_simp
    · field_simp
  refine ⟨hfac, ?_⟩
  intro f k
  rw [hfac, mul_assoc, ← map_mul]
  have hc := f.property.1
  dsimp [HasCovariance] at hc
  rw [unsignedUpper, hc]
  change _ * _ = _ * _
  congr 1
  congr 1
  dsimp [inductionWeight, complexAbs]
  have hn : ‖(-1 / (radius z : ℂ)) / (radius z : ℂ)‖ ^ 2 =
      denominator z ^ (-2 : ℝ) := by
    simp only [norm_div, norm_neg, norm_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (radius_pos z)]
    rw [div_div, ← sq, div_pow, radius_sq, one_pow, Real.rpow_neg (by
      unfold denominator; positivity), Real.rpow_two]
    ring
  rw [hn, ← Real.rpow_mul (by unfold denominator; positivity)]
  congr 1
  norm_num [positiveParameter]

def HasRawHopfCoordinates (H : ComplexSU2 → rawSphere) : Prop :=
  ∀ k, (H k : rawAmbient) =
    WithLp.toLp 2 (fun i => (compactSphereCoordinate k i).re)

private theorem su2_entries (k : ComplexSU2) : (k : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = star ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 1) ∧
  (k : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = -star ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 0) := by
  let m : Matrix (Fin 2) (Fin 2) ℂ := k
  have hu := Matrix.mem_unitaryGroup_iff.mp (Matrix.specialUnitaryGroup_le_unitaryGroup k.property)
  have hd := (Matrix.mem_specialUnitaryGroup_iff.mp k.property).2
  have ha : star m = Matrix.adjugate m := by
    calc
      star m = 1 * star m := by simp
      _ = (Matrix.adjugate m * m) * star m := by rw [Matrix.adjugate_mul, hd]; simp
      _ = Matrix.adjugate m * (m * star m) := by rw [mul_assoc]
      _ = Matrix.adjugate m := by rw [hu]; simp
  have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 0) ha
  have h10 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 1 0) ha
  simp only [Matrix.star_apply, Matrix.adjugate_fin_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00 h10
  constructor
  · simpa using congrArg star h00
  · simpa using congrArg star h10

private theorem su2_row_norm (k : ComplexSU2) :
    ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 0).re ^ 2 +
    ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 0).im ^ 2 +
    ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 1).re ^ 2 +
    ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 1).im ^ 2 = 1 := by
  have hu := Matrix.mem_unitaryGroup_iff.mp (Matrix.specialUnitaryGroup_le_unitaryGroup k.property)
  have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => (A 1 1).re) hu
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
    Complex.mul_re, Complex.star_def, Complex.normSq_apply] at h
  nlinarith

noncomputable def hopfLinear (a b : ℂ) : rawAmbient →ₗ[ℝ] rawAmbient where
  toFun x := WithLp.toLp 2 ![
    (b.re^2-b.im^2-a.re^2+a.im^2)*x 0 + (2*b.re*b.im-2*a.re*a.im)*x 1 +
      (-2*a.re*b.re-2*a.im*b.im)*x 2,
    (-2*b.re*b.im-2*a.re*a.im)*x 0 + (b.re^2-b.im^2+a.re^2-a.im^2)*x 1 +
      (-2*a.im*b.re+2*a.re*b.im)*x 2,
    (2*a.re*b.re-2*a.im*b.im)*x 0 + (2*a.re*b.im+2*a.im*b.re)*x 1 +
      (b.re^2+b.im^2-a.re^2-a.im^2)*x 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring

private theorem hopfLinear_norm (a b : ℂ)
    (h : a.re^2+a.im^2+b.re^2+b.im^2 = 1) (x : rawAmbient) :
    ‖hopfLinear a b x‖ = ‖x‖ := by
  have hs : ‖hopfLinear a b x‖^2 = ‖x‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_three, hopfLinear, LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_fin_one, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one]
    calc
      _ = (a.re^2+a.im^2+b.re^2+b.im^2)^2 * (x 0^2+x 1^2+x 2^2) := by ring
      _ = _ := by rw [h]; ring
  nlinarith [norm_nonneg x, norm_nonneg (hopfLinear a b x)]

private theorem hopfLinear_action (H : ComplexSU2 → rawSphere)
    (hH : HasRawHopfCoordinates H) (l k : ComplexSU2) :
    (H (l * k) : rawAmbient) = hopfLinear
      ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 0)
      ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 1) (H l) := by
  rw [hH, hH]
  obtain ⟨h0, h1⟩ := su2_entries k
  ext i
  fin_cases i <;>
    simp [compactSphereCoordinate, hopfLinear, Matrix.mul_apply, Fin.sum_univ_two,
      h0, h1, Complex.mul_re, Complex.mul_im, Complex.star_def,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] <;> ring

private theorem hopf_kappa (H : ComplexSU2 → rawSphere)
    (hH : HasRawHopfCoordinates H) (z : ℂ) : H (kappa z) = sigma z := by
  apply Subtype.ext
  rw [hH]
  have hr : radius z ≠ 0 := (radius_pos z).ne'
  ext i
  fin_cases i <;>
    simp [compactSphereCoordinate, kappa, sigma, sigmaVector, Complex.star_def,
      Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im,
      Complex.normSq_apply, ← Complex.normSq_eq_norm_sq]
  · rw [← radius_sq]
    field_simp
  · rw [← radius_sq]
    field_simp
  · simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im,
      zero_pow (by decide : 2 ≠ 0), add_zero, ← Complex.ofReal_div,
      ← Complex.ofReal_pow, Complex.ofReal_re, abs_of_pos (radius_pos z)]
    have hn := Complex.normSq_eq_norm_sq z
    simp [Complex.normSq_apply] at hn
    rw [div_pow, ← hn, ← radius_sq]
    field_simp
    ring

private theorem hopf_rotation_geometry (H : ComplexSU2 → rawSphere)
    (hH : HasRawHopfCoordinates H) :
    (∀ z : ℂ, H (kappa z) = sigma z) ∧
      (∀ k : ComplexSU2, ∃ R : rawAmbient ≃ₗᵢ[ℝ] rawAmbient,
        (∀ l : ComplexSU2, H (l * k) = rotation R (H l)) ∧
        (∀ z : ℂ, (1 - inner ℝ (H k : rawAmbient)
          (H (kappa z * k) : rawAmbient)) / 2 = 1 / denominator z)) := by
  refine ⟨hopf_kappa H hH, ?_⟩
  intro k
  let L := hopfLinear ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 0)
    ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 1)
  let J : rawAmbient →ₗᵢ[ℝ] rawAmbient :=
    ⟨L, hopfLinear_norm _ _ (su2_row_norm k)⟩
  let R : rawAmbient ≃ₗᵢ[ℝ] rawAmbient := J.toLinearIsometryEquiv rfl
  have ha (l : ComplexSU2) : H (l * k) = rotation R (H l) := by
    apply Subtype.ext
    exact hopfLinear_action H hH l k
  refine ⟨R, ha, ?_⟩
  intro z
  have h1 : (H (1 : ComplexSU2) : rawAmbient) = WithLp.toLp 2 ![0, 0, -1] := by
    rw [hH]
    ext i
    fin_cases i <;> simp [compactSphereCoordinate]
  have hk : H k = rotation R (H 1) := by simpa using ha 1
  rw [hk, ha, hopf_kappa H hH]
  change (1 - inner ℝ (R (H 1 : rawAmbient)) (R (sigma z : rawAmbient))) / 2 = _
  rw [R.inner_map_map, h1]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
    sigma, sigmaVector]
  unfold denominator
  field_simp
  ring

private theorem positive_section_stereographic (H : ComplexSU2 → rawSphere)
    (hH : HasRawHopfCoordinates H) (f : PrincipalSeries positiveParameter)
    (F : rawSphere → ℂ)
    (hf : ∀ k, compactRestriction positiveParameter f k = F (H k))
    (k : ComplexSU2) :
    MeasurePreserving (fun z => H (kappa z * k)) planeProbability rawSphereArea ∧
      (∀ z : ℂ, f (weyl * upperUnipotent z * complexSU2Embedding k) =
        (3 * Real.pi : ℂ) *
          (denominator z ^ (-2 : ℝ) / Real.pi : ℝ) *
          (((1 / 3 : ℝ) *
            ((1 - inner ℝ (H k : rawAmbient)
              (H (kappa z * k) : rawAmbient)) / 2) ^ (1 / 3 - 1 : ℝ) : ℝ) : ℂ) *
          F (H (kappa z * k))) := by
  obtain ⟨hσ, hg⟩ := hopf_rotation_geometry H hH
  obtain ⟨R, hR, ht⟩ := hg k
  constructor
  · have he : (fun z => H (kappa z * k)) = rotation R ∘ sigma := by
      funext z
      rw [hR, hσ]
      rfl
    rw [he]
    have hmp : MeasurePreserving (rotation R) rawSphereArea rawSphereArea := by
      refine ⟨(rotation_continuous R).measurable, ?_⟩
      rw [rawSphereArea, Measure.map_smul, (rotation_preserving R).map_eq]
      exact (rotation_continuous R).measurable.aemeasurable
    exact hmp.comp stereographic_measure_transport.1
  · intro z
    rw [(normalized_bruhat_factorization z).2 f k, hf, ht]
    have hD : 0 < denominator z := by unfold denominator; positivity
    have hs : denominator z ^ (-(4 / 3) : ℝ) =
        3 * Real.pi * (denominator z ^ (-2 : ℝ) / Real.pi) *
        ((1 / 3 : ℝ) * (1 / denominator z) ^ (1 / 3 - 1 : ℝ)) := by
      rw [show (1 / denominator z) = (denominator z)⁻¹ by simp,
        ← Real.rpow_neg_eq_inv_rpow]
      have he : -(4 / 3 : ℝ) = -2 + -(1 / 3 - 1) := by norm_num
      rw [he, Real.rpow_add hD]
      field_simp
    rw [show (3 * Real.pi : ℂ) *
        (↑(denominator z ^ (-2 : ℝ) / Real.pi) : ℂ) *
        (↑((1 / 3 : ℝ) * (1 / denominator z) ^ (1 / 3 - 1 : ℝ)) : ℂ) =
        ↑(denominator z ^ (-(4 / 3) : ℝ)) by
      exact_mod_cast hs.symm]

end TransportGeometry
open TransportGeometry

theorem compact_section_spherical_transport (k : ComplexSU2) :
    ∃ (x : rawSphere) (q : ℂ → rawSphere),
      (∀ i : Fin 3, ((x : rawAmbient) i : ℂ) = compactSphereCoordinate k i) ∧
      MeasurePreserving q ComplexLocal.StereographicTransport.planeProbability
        rawSphereArea ∧
      (∀ (p : MvPolynomial (Fin 3) ℂ) (f : PrincipalSeries positiveParameter),
        (∀ h : ComplexSU2,
          f (complexSU2Embedding h) = MvPolynomial.eval (compactSphereCoordinate h) p) →
        ∀ z : ℂ, f (weyl * upperUnipotent z * complexSU2Embedding k) =
          (3 * Real.pi : ℂ) *
            (ComplexLocal.StereographicTransport.denominator z ^ (-2 : ℝ) / Real.pi : ℝ) *
            rawLatitudeKernel (fun u : ℝ => (1 / 3) * u ^ (1 / 3 - 1 : ℝ)) x p (q z)) := by
  let H : ComplexSU2 → rawSphere := fun h =>
    ⟨WithLp.toLp 2 (fun i => (compactSphereCoordinate h i).re),
      mem_sphere_zero_iff_norm.mpr (coords_norm h)⟩
  have hH : HasRawHopfCoordinates H := fun _ => rfl
  have hc (h : ComplexSU2) (i : Fin 3) :
      ((H h : rawAmbient) i : ℂ) = compactSphereCoordinate h i := by
    fin_cases i <;> simp [H, compactSphereCoordinate, ← Complex.ofReal_pow]
  refine ⟨H k, fun z => H (kappa z * k), hc k, ?_, ?_⟩
  · exact (positive_section_stereographic H hH 0 (fun _ => 0) (fun _ => rfl) k).1
  · intro p f hf
    have hp : ∀ h, KPCplxHarmonicIntertwinerSpectrum.compactRestriction positiveParameter f h =
        rawPolynomialSphere p (H h) := by
      intro h
      change f (complexSU2Embedding h) = _
      rw [hf]
      unfold rawPolynomialSphere
      rw [show (fun i => ((H h : rawAmbient) i : ℂ)) = compactSphereCoordinate h from funext (hc h)]
    intro z
    simpa only [rawLatitudeKernel, mul_assoc] using
      (positive_section_stereographic H hH f (rawPolynomialSphere p) hp k).2 z

end DedekindZetaZeroFree.KPCplxHarmonicIntertwinerSpectrum.HarmonicIntegral

end

section

namespace DedekindZetaZeroFree.KPCplxHarmonicIntertwinerSpectrum.HarmonicIntegral
open MeasureTheory ComplexFractionalInverse.RawSphereProjection

theorem raw_polynomial_latitude_integrable (p : MvPolynomial (Fin 3) ℂ)
    (w : ℝ → ℝ) (hw : Integrable w (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (x : rawSphere) :
    Integrable (rawLatitudeKernel w x p) rawSphereArea := by
  let φ : rawSphere → ℝ := fun y => (1 - inner ℝ (x : rawAmbient) (y : rawAmbient)) / 2
  have hφ : Measurable φ := by dsimp [φ]; fun_prop
  have hkm : Integrable w (Measure.map φ rawSphereArea) := by
    rw [show Measure.map φ rawSphereArea = volume.restrict (Set.Icc (0 : ℝ) 1) from
      (ComplexFractionalInverse.KernelMass.normalized_area_projection_rotation 3 0 x).trans
        normalized_coordinate_projection]
    exact hw
  have hi : Integrable (fun y => (w (φ y) : ℂ)) rawSphereArea :=
    ((integrable_map_measure hkm.aestronglyMeasurable hφ.aemeasurable).mp hkm).ofReal
  have hp : Continuous (rawPolynomialSphere p) := by
    unfold rawPolynomialSphere
    induction p using MvPolynomial.induction_on with
    | C c => simpa using (continuous_const : Continuous (fun _ : rawSphere => c))
    | add p q hp hq =>
      convert hp.add hq using 1 <;> ext y <;> simp
    | mul_X p i hp =>
      convert hp.mul (Complex.continuous_ofReal.comp
        ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val)) using 1
      ext y
      simp
  have h := (show IntegrableOn (fun y => (w (φ y) : ℂ)) Set.univ rawSphereArea by
    simpa using hi).mul_continuousOn hp.continuousOn isCompact_univ
  change Integrable (fun y => (w (φ y) : ℂ) * rawPolynomialSphere p y) rawSphereArea
  simpa only [IntegrableOn, Measure.restrict_univ] using h

end DedekindZetaZeroFree.KPCplxHarmonicIntertwinerSpectrum.HarmonicIntegral

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Fourier.Sphere.PolynomialFunkHecke
section













set_option maxHeartbeats 800000

namespace DedekindZetaZeroFree.KPCplxHarmonicIntertwinerSpectrum.HarmonicIntegral.RawFiniteFunkHecke
open MeasureTheory ComplexFractionalInverse
open scoped RealInnerProductSpace BigOperators BoundedContinuousFunction
abbrev Ambient := RawSphereProjection.rawAmbient
abbrev Sphere := RawSphereProjection.rawSphere
noncomputable abbrev sphereArea := RawSphereProjection.rawSphereArea
noncomputable abbrev sphereArea_isProbabilityMeasure := RawSphereProjection.rawSphereArea_isProbabilityMeasure
noncomputable def polynomialSphere (p : MvPolynomial (Fin 3) ℂ) (x : Sphere) : ℂ :=
  MvPolynomial.eval (fun i => ((x : Ambient) i : ℂ)) p

noncomputable def north : Ambient := EuclideanSpace.single 0 1

@[simp] theorem north_norm : ‖north‖ = 1 := by
  simp [north, PiLp.norm_single]

theorem exists_north_rotation (x : Sphere) :
    ∃ g : Ambient ≃ₗᵢ[ℝ] Ambient, g north = (x : Ambient) := by
  let g := (ℝ ∙ (north - (x : Ambient)))ᗮ.reflection
  refine ⟨g, ?_⟩
  exact Submodule.reflection_sub (by
    rw [north_norm, mem_sphere_zero_iff_norm.mp x.property])

noncomputable def latitudeAmbient (g : Ambient ≃ₗᵢ[ℝ] Ambient) (u θ : ℝ) : Ambient :=
  g (WithLp.toLp 2 ![1 - 2*u,
    Real.sqrt (4*u*(1-u)) * Real.cos θ,
    Real.sqrt (4*u*(1-u)) * Real.sin θ])

theorem latitudeAmbient_norm (g : Ambient ≃ₗᵢ[ℝ] Ambient) (u θ : ℝ)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) : ‖latitudeAmbient g u θ‖ = 1 := by
  have hs : 0 ≤ 4*u*(1-u) := by nlinarith [hu.1, hu.2]
  have hsq := Real.sq_sqrt hs
  have ht := Real.cos_sq_add_sin_sq θ
  have hn : ‖latitudeAmbient g u θ‖ ^ 2 = 1 := by
    rw [latitudeAmbient, g.norm_map, EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_succ, Fin.val_zero, Matrix.cons_val_zero,
      Fin.val_succ, Matrix.cons_val_succ, Fin.sum_univ_zero, add_zero]
    nlinarith [sq_nonneg (Real.sqrt (4*u*(1-u)))]
  nlinarith [norm_nonneg (latitudeAmbient g u θ)]

noncomputable def latitudePoint (g : Ambient ≃ₗᵢ[ℝ] Ambient) (u θ : ℝ) : Sphere :=
  if hu : u ∈ Set.Icc (0 : ℝ) 1 then
    ⟨latitudeAmbient g u θ, mem_sphere_zero_iff_norm.mpr (latitudeAmbient_norm g u θ hu)⟩
  else ⟨g north, mem_sphere_zero_iff_norm.mpr (by rw [g.norm_map, north_norm])⟩

theorem latitudePoint_val (g : Ambient ≃ₗᵢ[ℝ] Ambient) (u θ : ℝ)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (latitudePoint g u θ : Ambient) = latitudeAmbient g u θ := by
  simp [latitudePoint, hu]

theorem latitudePoint_projection (x : Sphere) (g : Ambient ≃ₗᵢ[ℝ] Ambient)
    (hg : g north = (x : Ambient)) (u θ : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (1 - inner ℝ (x : Ambient) (latitudePoint g u θ : Ambient)) / 2 = u := by
  rw [latitudePoint_val g u θ hu, ← hg, latitudeAmbient, g.inner_map_map]
  simp [north, EuclideanSpace.inner_single_left]

noncomputable def angleMeasure : Measure ℝ :=
  (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Icc 0 (2 * Real.pi))

instance angleMeasure_isFiniteMeasure : IsFiniteMeasure angleMeasure := by
  exact (volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))).smul_finite
    (ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr
      (mul_pos (by norm_num) Real.pi_pos))))

noncomputable def spinMap (θ : ℝ) : Ambient →ₗ[ℝ] Ambient :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap.comp
    (LinearMap.pi ![LinearMap.proj 0,
      Real.cos θ • LinearMap.proj 1 - Real.sin θ • LinearMap.proj 2,
      Real.sin θ • LinearMap.proj 1 + Real.cos θ • LinearMap.proj 2])
    |>.comp (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap

private lemma spinMap_apply (θ : ℝ) (v : Ambient) :
    spinMap θ v = WithLp.toLp 2 ![v 0, Real.cos θ * v 1 - Real.sin θ * v 2,
      Real.sin θ * v 1 + Real.cos θ * v 2] := by
  ext i
  fin_cases i <;> simp [spinMap, WithLp.linearEquiv]

lemma spinMap_norm (θ : ℝ) (v : Ambient) : ‖spinMap θ v‖ = ‖v‖ := by
  have ht := Real.cos_sq_add_sin_sq θ
  have he : ‖spinMap θ v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [spinMap_apply]
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.sum_univ_zero, add_zero]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    have h := congrArg (fun t : ℝ => t * (v 1 ^ 2 + v 2 ^ 2)) ht
    nlinarith [h]
  nlinarith [norm_nonneg (spinMap θ v), norm_nonneg v]

noncomputable def spin (θ : ℝ) : Ambient ≃ₗᵢ[ℝ] Ambient :=
  LinearIsometryEquiv.ofSurjective
    ({spinMap θ with norm_map' := spinMap_norm θ} : Ambient →ₗᵢ[ℝ] Ambient)
    ((LinearMap.injective_iff_surjective).mp
      ({spinMap θ with norm_map' := spinMap_norm θ} : Ambient →ₗᵢ[ℝ] Ambient).injective)

private lemma spin_apply (θ : ℝ) (v : Ambient) :
    spin θ v = WithLp.toLp 2 ![v 0, Real.cos θ * v 1 - Real.sin θ * v 2,
      Real.sin θ * v 1 + Real.cos θ * v 2] := spinMap_apply θ v

private lemma latitudePoint_measurable (g : Ambient ≃ₗᵢ[ℝ] Ambient) :
    Measurable (fun z : ℝ × ℝ => latitudePoint g z.1 z.2) := by
  classical
  suffices hm : Measurable (fun z : ℝ × ℝ => (latitudePoint g z.1 z.2 : Ambient)) from
    hm.subtype_mk
  change Measurable (fun z : ℝ × ℝ => (latitudePoint g z.1 z.2 : Ambient))
  have h : Measurable (fun z : ℝ × ℝ => latitudeAmbient g z.1 z.2) := by
    unfold latitudeAmbient
    fun_prop
  have he : (fun z : ℝ × ℝ => (latitudePoint g z.1 z.2 : Ambient)) =
      (Set.Icc (0 : ℝ) 1 |> fun s => (Prod.fst ⁻¹' s).piecewise
        (fun z => latitudeAmbient g z.1 z.2) (fun _ => g north)) := by
    funext z
    by_cases hz : z.1 ∈ Set.Icc (0 : ℝ) 1 <;> simp [latitudePoint, hz, Set.piecewise]
  rw [he]
  exact h.piecewise (measurableSet_Icc.preimage measurable_fst) measurable_const

private lemma latitude_spin (u θ t : ℝ) :
    RawSphereProjection.rotation (spin t) (latitudePoint (.refl ℝ Ambient) u θ) =
      latitudePoint (.refl ℝ Ambient) u (θ + t) := by
  apply Subtype.ext
  by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
  · simp only [RawSphereProjection.rotation, latitudePoint_val _ _ _ hu,
      latitudeAmbient, spin_apply]
    ext i
    fin_cases i <;> simp [Real.cos_add, Real.sin_add] <;> ring
  · simp only [RawSphereProjection.rotation, latitudePoint, dif_neg hu]
    rw [spin_apply]
    ext i
    fin_cases i <;> simp [north]

private lemma latitude_periodic (u : ℝ) :
    Function.Periodic (latitudePoint (.refl ℝ Ambient) u) (2 * Real.pi) := by
  intro θ
  apply Subtype.ext
  by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
  · simp [latitudePoint_val _ _ _ hu, latitudeAmbient, Real.cos_add_two_pi,
      Real.sin_add_two_pi]
  · simp [latitudePoint, hu]

private lemma angle_shift (f : ℝ → ℝ) (hf : Function.Periodic f (2 * Real.pi))
    (θ : ℝ) :
    (∫ t, f (θ + t) ∂angleMeasure) = ∫ t, f t ∂angleMeasure := by
  rw [angleMeasure, integral_smul_measure, integral_smul_measure]
  congr 1
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by positivity),
    ← intervalIntegral.integral_of_le (by positivity)]
  simp_rw [add_comm θ]
  rw [intervalIntegral.integral_comp_add_right]
  simpa only [zero_add, add_comm θ] using hf.intervalIntegral_add_eq θ 0

private lemma latitude_surjective (y : Sphere) :
    ∃ θ : ℝ, latitudePoint (.refl ℝ Ambient)
      ((1 - (y : Ambient) 0) / 2) θ = y := by
  let u := (1 - (y : Ambient) 0) / 2
  have hu : u ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨hlo, hhi⟩ := RawSphereProjection.coordinate_bound y 0
    constructor <;> dsimp [u] <;> linarith
  let z : ℂ := ⟨(y : Ambient) 1, (y : Ambient) 2⟩
  have hn : ‖z‖ = Real.sqrt (4*u*(1-u)) := by
    have hy := mem_sphere_zero_iff_norm.mp y.property
    have hs : (y : Ambient) 0 ^ 2 + ((y : Ambient) 1 ^ 2 + (y : Ambient) 2 ^ 2) = 1 := by
      have h := congrArg (fun t : ℝ => t ^ 2) hy
      rw [EuclideanSpace.real_norm_sq_eq] at h
      simpa [Fin.sum_univ_succ] using h
    rw [Complex.norm_def]
    congr 1
    simp only [Complex.normSq, z]
    dsimp [u]
    ring_nf at hs ⊢
    nlinarith
  refine ⟨z.arg, ?_⟩
  apply Subtype.ext
  rw [latitudePoint_val _ _ _ hu]
  ext i
  fin_cases i
  · simp [latitudeAmbient, u]
    ring
  · simpa [latitudeAmbient, ← hn, z] using Complex.norm_mul_cos_arg z
  · simpa [latitudeAmbient, ← hn, z] using Complex.norm_mul_sin_arg z

private lemma spin_preserving (t : ℝ) :
    MeasurePreserving (RawSphereProjection.rotation (spin t)) sphereArea sphereArea := by
  exact (RawSphereProjection.rotation_preserving (spin t)).smul_measure _

private lemma spin_rotation_measurable :
    Measurable (fun z : Sphere × ℝ => RawSphereProjection.rotation (spin z.2) z.1) := by
  suffices hm : Measurable (fun z : Sphere × ℝ =>
      (RawSphereProjection.rotation (spin z.2) z.1 : Ambient)) from hm.subtype_mk
  simp only [RawSphereProjection.rotation, spin_apply]
  fun_prop

private lemma bounded_integrable {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (f : Sphere →ᵇ ℝ) (p : X → Sphere) (hp : Measurable p) :
    Integrable (fun x => f (p x)) μ := by
  apply Integrable.mono' (integrable_const ‖f‖)
    (f.continuous.measurable.comp hp).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => f.norm_coe_le_norm (p x)

private lemma angle_mass : angleMeasure Set.univ = 1 := by
  rw [angleMeasure, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Icc, sub_zero]
  exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)

private lemma latitude_integral (f : Sphere →ᵇ ℝ) :
    (∫ z : ℝ × ℝ, f (latitudePoint (.refl ℝ Ambient) z.1 z.2)
      ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).prod angleMeasure)) =
      ∫ y : Sphere, f y ∂sphereArea := by
  letI := sphereArea_isProbabilityMeasure
  let p : Sphere → ℝ := fun y => (1 - (y : Ambient) 0) / 2
  let A : ℝ → ℝ := fun u => ∫ t, f (latitudePoint (.refl ℝ Ambient) u t) ∂angleMeasure
  have hlat : Measurable (fun z : ℝ × ℝ => f (latitudePoint (.refl ℝ Ambient) z.1 z.2)) :=
    f.continuous.measurable.comp (latitudePoint_measurable _)
  have hA : StronglyMeasurable A := hlat.stronglyMeasurable.integral_prod_right'
  have hp : Measurable p := by dsimp [p]; fun_prop
  have hmap : Measure.map p sphereArea = volume.restrict (Set.Icc (0 : ℝ) 1) :=
    RawSphereProjection.normalized_coordinate_projection
  rw [integral_prod _ (bounded_integrable _ f _ (latitudePoint_measurable _))]
  change (∫ u, A u ∂volume.restrict (Set.Icc 0 1)) = _
  rw [← hmap, integral_map hp.aemeasurable hA.aestronglyMeasurable]
  have havg (y : Sphere) : A (p y) =
      ∫ t, f (RawSphereProjection.rotation (spin t) y) ∂angleMeasure := by
    obtain ⟨θ, hθ⟩ := latitude_surjective y
    conv_rhs => rw [← hθ]
    simp_rw [latitude_spin]
    exact (angle_shift (fun t => f (latitudePoint (.refl ℝ Ambient) (p y) t))
      ((latitude_periodic (p y)).comp f) θ).symm
  simp_rw [havg]
  have hi : Integrable (fun z : Sphere × ℝ =>
      f (RawSphereProjection.rotation (spin z.2) z.1)) (sphereArea.prod angleMeasure) :=
    bounded_integrable _ f _ spin_rotation_measurable
  rw [integral_integral_swap hi]
  have he (t : ℝ) : (∫ y : Sphere, f (RawSphereProjection.rotation (spin t) y) ∂sphereArea) =
      ∫ y : Sphere, f y ∂sphereArea :=
    by
      have h := integral_map (spin_preserving t).measurable.aemeasurable
        (f.continuous.aestronglyMeasurable (μ := Measure.map
          (RawSphereProjection.rotation (spin t)) sphereArea))
      rw [(spin_preserving t).map_eq] at h
      exact h.symm
  simp_rw [he]
  rw [integral_const, Measure.real, angle_mass]
  simp

private lemma latitude_disintegration_identity :
    MeasurePreserving (fun z : ℝ × ℝ => latitudePoint (.refl ℝ Ambient) z.1 z.2)
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod angleMeasure) sphereArea := by
  letI := sphereArea_isProbabilityMeasure
  refine ⟨latitudePoint_measurable _, ?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map (latitudePoint_measurable _).aemeasurable
    f.continuous.aestronglyMeasurable]
  exact latitude_integral f

theorem latitude_disintegration (g : Ambient ≃ₗᵢ[ℝ] Ambient) :
    MeasurePreserving (fun z : ℝ × ℝ => latitudePoint g z.1 z.2)
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod angleMeasure) sphereArea := by
  have hg : MeasurePreserving (RawSphereProjection.rotation g) sphereArea sphereArea :=
    (RawSphereProjection.rotation_preserving g).smul_measure _
  convert hg.comp latitude_disintegration_identity using 1
  funext z
  apply Subtype.ext
  by_cases hu : z.1 ∈ Set.Icc (0 : ℝ) 1
  · simp [latitudePoint_val _ _ _ hu, RawSphereProjection.rotation, latitudeAmbient]
  · change (latitudePoint g z.1 z.2 : Ambient) =
      g (latitudePoint (.refl ℝ Ambient) z.1 z.2 : Ambient)
    simp only [latitudePoint, dif_neg hu]
    rfl

noncomputable def rotationVector (i : Fin 3) (x : Ambient) : Ambient :=
  WithLp.toLp 2 (fun j : Fin 3 =>
    if j = i + 1 then -x (i + 2) else if j = i + 2 then x (i + 1) else 0)

noncomputable def sphereOrthogonal (e : Ambient ≃ₗᵢ[ℝ] Ambient) : Sphere ≃ₜ Sphere :=
  e.toHomeomorph.subtype (fun x => by
    change ‖x - 0‖ = 1 ↔ ‖e x - 0‖ = 1
    simp only [sub_zero, e.norm_map])
@[simp] theorem sphereOrthogonal_coe (e : Ambient ≃ₗᵢ[ℝ] Ambient) (x : Sphere) :
    (sphereOrthogonal e x : Ambient) = e x := rfl

noncomputable def rotationFlowMap (i : Fin 3) (t : ℝ) : Ambient →ₗ[ℝ] Ambient where
  toFun x := WithLp.toLp 2 (fun j : Fin 3 =>
    if j = i then x i else if j = i + 1 then
      Real.cos t * x (i+1) - Real.sin t * x (i+2)
    else Real.sin t * x (i+1) + Real.cos t * x (i+2))
  map_add' x y := by ext j; simp only [PiLp.toLp_apply, PiLp.add_apply]; split_ifs <;> ring
  map_smul' c x := by ext j; simp only [PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

theorem rotationFlowMap_inverse (i : Fin 3) (t : ℝ) (x : Ambient) :
    rotationFlowMap i (-t) (rotationFlowMap i t x) = x := by
  have ht := Real.cos_sq_add_sin_sq t
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [rotationFlowMap, Fin.reduceAdd, Real.sin_neg, Real.cos_neg] <;>
    nlinarith [congrArg (fun a : ℝ => a * x 0) ht,
      congrArg (fun a : ℝ => a * x 1) ht,
      congrArg (fun a : ℝ => a * x 2) ht]

theorem rotationFlowMap_norm (i : Fin 3) (t : ℝ) (x : Ambient) :
    ‖rotationFlowMap i t x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have ht := Real.cos_sq_add_sin_sq t
  fin_cases i <;> simp only [Fin.sum_univ_three, rotationFlowMap, LinearMap.coe_mk,
    AddHom.coe_mk, PiLp.toLp_apply, Fin.reduceAdd, Real.norm_eq_abs, sq_abs] <;>
    simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

noncomputable def rotationFlow (i : Fin 3) (t : ℝ) : Ambient ≃ₗᵢ[ℝ] Ambient where
  toLinearEquiv :=
    { rotationFlowMap i t with
      invFun := rotationFlowMap i (-t)
      left_inv := rotationFlowMap_inverse i t
      right_inv := fun x => by
        change rotationFlowMap i t (rotationFlowMap i (-t) x) = x
        simpa only [neg_neg] using rotationFlowMap_inverse i (-t) x }
  norm_map' := rotationFlowMap_norm i t

@[simp] theorem rotationFlow_apply (i : Fin 3) (t : ℝ) (x : Ambient) :
    rotationFlow i t x = rotationFlowMap i t x := rfl
@[simp] theorem rotationFlow_zero (i : Fin 3) (x : Ambient) : rotationFlow i 0 x = x := by
  ext j
  fin_cases i <;> fin_cases j <;> simp [rotationFlowMap, rotationFlow, Fin.reduceAdd]
theorem rotationFlow_hasDerivAt (i : Fin 3) (x : Ambient) (t : ℝ) :
    HasDerivAt (fun t => rotationFlow i t x) (rotationVector i (rotationFlow i t x)) t := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  have hp : HasDerivAt (fun t => (rotationFlow i t x).ofLp)
      ((rotationVector i (rotationFlow i t x)).ofLp) t := by
    apply hasDerivAt_pi.mpr
    intro j
    fin_cases i <;> fin_cases j <;>
      simp [rotationFlow_apply, rotationFlowMap, rotationVector, Fin.reduceAdd]
    all_goals
      first
      | exact hasDerivAt_const t _
      | convert ((Real.hasDerivAt_cos t).mul_const _).sub ((Real.hasDerivAt_sin t).mul_const _) using 1 <;> ring
      | convert ((Real.hasDerivAt_sin t).mul_const _).add ((Real.hasDerivAt_cos t).mul_const _) using 1 <;> ring
  exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hp

namespace CircleAverage
open MvPolynomial
private lemma shift (f : ℝ → ℂ) (hf : Function.Periodic f (2 * Real.pi)) (θ : ℝ) :
    (∫ t, f (θ + t) ∂angleMeasure) = ∫ t, f t ∂angleMeasure := by
  rw [angleMeasure, integral_smul_measure, integral_smul_measure]
  congr 1
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by positivity),
    ← intervalIntegral.integral_of_le (by positivity)]
  simp_rw [add_comm θ]
  rw [intervalIntegral.integral_comp_add_right]
  simpa only [zero_add, add_comm θ] using hf.intervalIntegral_add_eq θ 0
noncomputable def moment (i j : ℕ) : ℂ :=
  ∫ θ : ℝ, (Real.cos θ : ℂ)^i * (Real.sin θ : ℂ)^j ∂angleMeasure
private lemma moment_odd (i j : ℕ) (h : Odd (i+j)) : moment i j = 0 := by
  let f : ℝ → ℂ := fun θ => (Real.cos θ : ℂ)^i * (Real.sin θ : ℂ)^j
  have hp : Function.Periodic f (2*Real.pi) := by
    intro θ
    dsimp only [f]
    rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hn (θ : ℝ) : f (Real.pi + θ) = - f θ := by
    dsimp only [f]
    rw [add_comm Real.pi, Real.cos_add_pi, Real.sin_add_pi]
    simp only [Complex.ofReal_neg]
    rw [neg_eq_neg_one_mul (Real.cos θ : ℂ), neg_eq_neg_one_mul (Real.sin θ : ℂ),
      mul_pow, mul_pow]
    calc
      (-1 : ℂ)^i * (Real.cos θ : ℂ)^i * ((-1 : ℂ)^j * (Real.sin θ : ℂ)^j) =
          (-1 : ℂ)^(i+j) * ((Real.cos θ : ℂ)^i * (Real.sin θ : ℂ)^j) := by rw [pow_add]; ring
      _ = - ((Real.cos θ : ℂ)^i * (Real.sin θ : ℂ)^j) := by rw [h.neg_one_pow]; ring
  have he := shift f hp Real.pi
  simp_rw [hn] at he
  rw [integral_neg] at he
  change -moment i j = moment i j at he
  linear_combination -he / 2
private lemma mono_formula (d : Fin 3 →₀ ℕ) (a : ℂ) (u θ : ℝ)
    (hu : u ∈ Set.Icc (0:ℝ) 1) :
    polynomialSphere (MvPolynomial.monomial d a) (latitudePoint (.refl ℝ Ambient) u θ) =
      a * ((1-2*u : ℝ):ℂ)^(d 0) * (Real.sqrt (4*u*(1-u)) : ℂ)^(d 1+d 2) *
        ((Real.cos θ : ℂ)^(d 1) * (Real.sin θ : ℂ)^(d 2)) := by
  rw [polynomialSphere, MvPolynomial.eval_monomial, latitudePoint_val _ _ _ hu]
  rw [Finsupp.prod_fintype _ _ (by simp)]
  simp [latitudeAmbient, Fin.prod_univ_succ, mul_pow, pow_add]
  ring
private lemma mono_integral (d : Fin 3 →₀ ℕ) (a : ℂ) (u : ℝ)
    (hu : u ∈ Set.Icc (0:ℝ) 1) :
    (∫ θ : ℝ, polynomialSphere (MvPolynomial.monomial d a)
      (latitudePoint (.refl ℝ Ambient) u θ) ∂angleMeasure) =
      a * ((1-2*u : ℝ):ℂ)^(d 0) * (Real.sqrt (4*u*(1-u)) : ℂ)^(d 1+d 2) * moment (d 1) (d 2) := by
  simp_rw [mono_formula d a u _ hu]
  exact integral_const_mul _ _
private lemma poly_integrable (p : MvPolynomial (Fin 3) ℂ) (u : ℝ)
    (hu : u ∈ Set.Icc (0:ℝ) 1) :
    Integrable (fun θ => polynomialSphere p (latitudePoint (.refl ℝ Ambient) u θ)) angleMeasure := by
  have hc : Continuous (fun θ => polynomialSphere p (latitudePoint (.refl ℝ Ambient) u θ)) := by
    simp only [polynomialSphere, latitudePoint_val _ _ _ hu]
    apply (MvPolynomial.continuous_eval p).comp
    apply continuous_pi
    intro i
    fin_cases i <;> change Continuous _ <;> dsimp [latitudeAmbient]
    all_goals fun_prop
  exact (hc.integrableOn_Icc).smul_measure (by simp [ENNReal.inv_ne_top]; positivity)
private lemma exists_profile (p : MvPolynomial (Fin 3) ℂ) :
    ∃ Q : Polynomial ℂ, ∀ u : ℝ, u ∈ Set.Icc (0:ℝ) 1 →
      (∫ θ : ℝ, polynomialSphere p (latitudePoint (.refl ℝ Ambient) u θ) ∂angleMeasure) = Q.eval (u:ℂ) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial d a =>
    rcases Nat.even_or_odd (d 1 + d 2) with he | ho
    · obtain ⟨k, hk⟩ := he
      refine ⟨Polynomial.C (a * moment (d 1) (d 2)) *
        (1 - Polynomial.C 2 * Polynomial.X)^(d 0) *
        (Polynomial.C 4 * Polynomial.X * (1-Polynomial.X))^k, ?_⟩
      intro u hu
      rw [mono_integral d a u hu]
      have hs : (Real.sqrt (4*u*(1-u)) : ℂ)^(d 1+d 2) = ((4*u*(1-u) : ℝ):ℂ)^k := by
        rw [hk, ← two_mul, pow_mul]
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by nlinarith [hu.1, hu.2])]
      rw [hs]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
        Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_ofNat]
      ring
    · refine ⟨0, ?_⟩
      intro u hu
      rw [mono_integral d a u hu, moment_odd _ _ ho]
      simp
  | add p q hp hq =>
    obtain ⟨P, hP⟩ := hp
    obtain ⟨Q, hQ⟩ := hq
    refine ⟨P+Q, ?_⟩
    intro u hu
    simp only [polynomialSphere, map_add]
    change (∫ θ : ℝ, polynomialSphere p (latitudePoint (.refl ℝ Ambient) u θ) +
      polynomialSphere q (latitudePoint (.refl ℝ Ambient) u θ) ∂angleMeasure) = _
    rw [integral_add (poly_integrable p u hu) (poly_integrable q u hu)]
    exact (congrArg₂ (· + ·) (hP u hu) (hQ u hu)).trans (Polynomial.eval_add).symm

theorem latitude_average_polynomial (p : MvPolynomial (Fin 3) ℂ) :
    ∃ Q : Polynomial ℂ,
      (∀ (u : ℝ), u ∈ Set.Icc (0 : ℝ) 1 →
        (∫ θ : ℝ, polynomialSphere p
          (latitudePoint (.refl ℝ Ambient) u θ) ∂angleMeasure) = Q.eval (u : ℂ)) ∧
      Q.eval 0 = polynomialSphere p
        ⟨north, mem_sphere_zero_iff_norm.mpr north_norm⟩ := by
  obtain ⟨Q,hQ⟩ := exists_profile p
  refine ⟨Q,hQ,?_⟩
  have hm : angleMeasure Set.univ = 1 := by
    rw [angleMeasure, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc]
    simp only [sub_zero, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)
  have hz (θ : ℝ) : latitudePoint (.refl ℝ Ambient) 0 θ =
      ⟨north, mem_sphere_zero_iff_norm.mpr north_norm⟩ := by
    apply Subtype.ext
    rw [latitudePoint_val _ _ _ (by constructor <;> norm_num)]
    ext i
    fin_cases i <;> simp [latitudeAmbient, north, PiLp.single_apply]
  have he := hQ 0 (by constructor <;> norm_num)
  simp only [hz, Complex.ofReal_zero, integral_const, Measure.real, hm,
    ENNReal.toReal_one, one_smul] at he
  exact he.symm

noncomputable def rot (i : Fin 3) (p : MvPolynomial (Fin 3) ℂ) :=
  X (i + 1) * pderiv (i + 2) p - X (i + 2) * pderiv (i + 1) p
noncomputable def euler (p : MvPolynomial (Fin 3) ℂ) :=
  ∑ i : Fin 3, X i * pderiv i p
noncomputable def casOp (p : MvPolynomial (Fin 3) ℂ) :=
  -(∑ i : Fin 3, rot i (rot i p))
private theorem casimir (p : MvPolynomial (Fin 3) ℂ) :
    casOp p = euler (euler p) + euler p -
      (∑ i : Fin 3, X i ^ 2) * polynomialLaplacian p := by
  simp only [casOp, rot, euler, polynomialLaplacian, Fin.sum_univ_three,
    LinearMap.add_apply, LinearMap.comp_apply, Derivation.coeFn_coe,
    map_add, map_sub, pderiv_mul, Fin.reduceAdd, pderiv_X, Pi.single_apply]
  norm_num
  ring
private theorem casOp_eigen (ℓ : ℕ) (p : MvPolynomial (Fin 3) ℂ)
    (hp : p ∈ harmonicPolynomials ℓ) :
    casOp p = ((ℓ : ℂ) * ((ℓ : ℂ) + 1)) • p := by
  have he : euler p = ℓ • p :=
    (MvPolynomial.mem_homogeneousSubmodule ℓ p).mp hp.1 |>.sum_X_mul_pderiv
  have hee : euler (euler p) = ℓ • (ℓ • p) := by
    calc
      euler (euler p) = euler (ℓ • p) := by rw [he]
      _ = ℓ • euler p := by
        simp only [euler, Fin.sum_univ_three, map_nsmul]
        simp only [nsmul_eq_mul]
        ring
      _ = ℓ • (ℓ • p) := by rw [he]
  have hl : polynomialLaplacian p = 0 := hp.2
  rw [casimir, hee, he, hl, mul_zero, sub_zero]
  simp only [nsmul_eq_mul, smul_eq_C_mul, map_mul, map_add, map_natCast, map_one]
  ring
private theorem rot_X (i j : Fin 3) (x : Ambient) :
    eval (fun k => (x k : ℂ)) (rot i (X j)) = ((rotationVector i x) j : ℂ) := by
  fin_cases i <;> fin_cases j <;>
    simp [rot, pderiv_X, Pi.single_apply, rotationVector, Fin.reduceAdd]
private theorem rot_eval_flow (i : Fin 3) (p : MvPolynomial (Fin 3) ℂ)
    (x : Ambient) (t : ℝ) :
    HasDerivAt (fun t => eval (fun j => ((rotationFlow i t x) j : ℂ)) p)
      (eval (fun j => ((rotationFlow i t x) j : ℂ)) (rot i p)) t := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa [rot] using (hasDerivAt_const t a)
  | add p q hp hq =>
    have hd := hp.add hq
    change HasDerivAt (fun t => eval _ p + eval _ q) _ t at hd
    convert hd using 1
    · simp only [map_add]
    · simp only [rot, map_add, map_sub, map_mul, eval_X]
      ring
  | mul_X p j hp =>
    have hj := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t
        (rotationFlow_hasDerivAt i x t))
    change HasDerivAt (fun t => ((rotationFlow i t x) j : ℂ))
      ((rotationVector i (rotationFlow i t x)) j : ℂ) t at hj
    have hd := hp.mul hj
    change HasDerivAt (fun t => eval _ p * ((rotationFlow i t x) j : ℂ)) _ t at hd
    convert hd using 1
    · simp only [map_mul, eval_X]
    · rw [← rot_X i j (rotationFlow i t x)]
      simp only [rot, pderiv_mul, map_sub, map_add, map_mul, eval_X]
      ring
private theorem rot_zero (i : Fin 3) (p : MvPolynomial (Fin 3) ℂ)
    (h : ∀ x : Sphere, polynomialSphere p x = 0) :
    ∀ x : Sphere, polynomialSphere (rot i p) x = 0 := by
  intro x
  have hd := rot_eval_flow i p (x : Ambient) 0
  have he : (fun t => eval (fun j => ((rotationFlow i t (x : Ambient)) j : ℂ)) p) =
      (fun _ : ℝ => (0 : ℂ)) := by
    funext t
    exact h (sphereOrthogonal (rotationFlow i t) x)
  rw [he] at hd
  simpa only [rotationFlow_zero, polynomialSphere] using hd.unique (hasDerivAt_const 0 (0 : ℂ))
private theorem casOp_zero (p : MvPolynomial (Fin 3) ℂ)
    (h : ∀ x : Sphere, polynomialSphere p x = 0) :
    ∀ x : Sphere, polynomialSphere (casOp p) x = 0 := by
  intro x
  simp only [polynomialSphere, casOp, map_neg, map_sum]
  rw [Finset.sum_eq_zero]
  · simp
  · intro i hi
    exact rot_zero i (rot i p) (rot_zero i p h) x
noncomputable def heightLift : Polynomial ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
  Polynomial.aeval ((1 - X 0) * C (1 / 2))
private theorem pderiv_heightLift (i : Fin 3) (Q : Polynomial ℂ) :
    pderiv i (heightLift Q) = (if i = 0 then C (-1 / 2) else 0) *
      heightLift Q.derivative := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.derivative_add, hp, hq, mul_add]
  | monomial n a =>
    simp only [heightLift, Polynomial.aeval_monomial, Polynomial.derivative_monomial,
      Polynomial.aeval_C, Polynomial.aeval_mul, map_pow, Polynomial.aeval_X, algebraMap_eq]
    rw [pderiv_C_mul, pderiv_pow]
    have hx : pderiv i ((1 - X 0) * C (1 / 2 : ℂ)) = if i = 0 then C (-1 / 2 : ℂ) else 0 := by
      by_cases hi : i = 0
      · subst i; simp [div_eq_mul_inv]
      · simp [pderiv_mul, pderiv_X, Pi.single_apply, hi, Ne.symm hi]
    simp only [hx, map_mul, map_natCast]
    by_cases hi : i = 0 <;> simp [hi] <;> ring
private theorem casOp_heightLift (Q : Polynomial ℂ) :
    casOp (heightLift Q) =
      -(X 1 ^ 2 + X 2 ^ 2) * C (1 / 4) * heightLift Q.derivative.derivative -
        X 0 * heightLift Q.derivative := by
  simp only [casOp, rot, Fin.sum_univ_three, Fin.reduceAdd, pderiv_heightLift,
    pderiv_mul, map_sub, pderiv_X, Pi.single_apply, pderiv_C]
  norm_num
  have hc : C (1 / 2 : ℂ) ^ 2 = (C (1 / 4 : ℂ) : MvPolynomial (Fin 3) ℂ) := by
    rw [← map_pow]; congr 1; norm_num
  have ht : C (1 / 2 : ℂ) * 2 = (1 : MvPolynomial (Fin 3) ℂ) := by
    rw [show (2 : MvPolynomial (Fin 3) ℂ) = C (2 : ℂ) by exact (map_ofNat C 2).symm, ← map_mul]; norm_num
  linear_combination -(X 0 * heightLift Q.derivative) * ht -
    ((X 1 ^ 2 + X 2 ^ 2) * heightLift Q.derivative.derivative) * hc
private theorem casOp_sub (p q : MvPolynomial (Fin 3) ℂ) :
    casOp (p - q) = casOp p - casOp q := by
  simp only [casOp, rot, map_sub, mul_sub, Fin.sum_univ_three]
  ring
private theorem eval_heightLift (Q : Polynomial ℂ) (x : Fin 3 → ℂ) :
    eval x (heightLift Q) = Q.eval ((1 - x 0) / 2) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | monomial n a => simp [heightLift, Polynomial.aeval_monomial, div_eq_mul_inv]
private theorem sphere_radius (x : Sphere) :
    ((x : Ambient) 0 : ℂ) ^ 2 + ((x : Ambient) 1 : ℂ) ^ 2 +
      ((x : Ambient) 2 : ℂ) ^ 2 = 1 := by
  have hn := mem_sphere_zero_iff_norm.mp x.property
  have h := congrArg (fun t : ℝ => t ^ 2) hn
  rw [EuclideanSpace.real_norm_sq_eq] at h
  norm_num [Fin.sum_univ_three] at h
  exact_mod_cast h

theorem zonal_harmonic_legendre_ode (ℓ : ℕ) (p : MvPolynomial (Fin 3) ℂ)
    (hp : p ∈ harmonicPolynomials ℓ) (Q : Polynomial ℂ)
    (hQ : ∀ x : Sphere, polynomialSphere p x =
      Q.eval ((1 - ((x : Ambient) 0 : ℂ)) / 2)) :
    Polynomial.X * (1 - Polynomial.X) * Q.derivative.derivative +
      (1 - 2 * Polynomial.X) * Q.derivative +
      Polynomial.C ((ℓ : ℂ) * ((ℓ : ℂ) + 1)) * Q = 0 := by
  have hz : ∀ x : Sphere, polynomialSphere (casOp (p - heightLift Q)) x = 0 :=
    casOp_zero _ (by
      intro x
      simp only [polynomialSphere, map_sub, eval_heightLift]
      exact sub_eq_zero.mpr (hQ x))
  have he (x : Sphere) :
      let u : ℂ := (1 - ((x : Ambient) 0 : ℂ)) / 2
      u * (1 - u) * Q.derivative.derivative.eval u +
        (1 - 2 * u) * Q.derivative.eval u +
        ((ℓ : ℂ) * ((ℓ : ℂ) + 1)) * Q.eval u = 0 := by
    have hx := hz x
    rw [casOp_sub, casOp_eigen ℓ p hp, casOp_heightLift] at hx
    simp only [polynomialSphere, map_sub, map_mul, map_add, map_neg, map_pow,
      eval_C, eval_X, smul_eq_C_mul, eval_heightLift] at hx
    rw [show eval (fun i => ((x : Ambient) i : ℂ)) p = _ from hQ x] at hx
    have hr := sphere_radius x
    dsimp
    linear_combination hx - (Q.derivative.derivative.eval
      ((1 - ((x : Ambient) 0 : ℂ)) / 2) / 4) * hr
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply Set.Infinite.mono (s := Complex.ofReal '' Set.Icc (0 : ℝ) 1)
  · intro z hz
    obtain ⟨u, hu, rfl⟩ := hz
    have hh := he (latitudePoint (.refl ℝ Ambient) u 0)
    have hc : ((latitudePoint (.refl ℝ Ambient) u 0 : Ambient) 0 : ℂ) = 1 - 2 * (u : ℂ) := by
      rw [latitudePoint_val _ _ _ hu]
      simp [latitudeAmbient, Complex.ofReal_sub, Complex.ofReal_mul]
    dsimp at hh
    rw [hc, show (1 - (1 - 2 * (u : ℂ))) / 2 = (u : ℂ) by ring] at hh
    simpa [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul] using hh
  · exact (Set.Icc_infinite (by norm_num : (0 : ℝ) < 1)).image
      Complex.ofReal_injective.injOn

noncomputable def spinSubst (A : Matrix (Fin 3) (Fin 3) ℂ) :
    MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.aeval (fun i => ∑ j, MvPolynomial.C (A i j) * MvPolynomial.X j)

private theorem pderiv_spinSubst (A : Matrix (Fin 3) (Fin 3) ℂ)
    (p : MvPolynomial (Fin 3) ℂ) (j : Fin 3) :
    MvPolynomial.pderiv j (spinSubst A p) =
      ∑ i, MvPolynomial.C (A i j) * spinSubst A (MvPolynomial.pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp [spinSubst]
  | add p q ihp ihq =>
      simp only [map_add, ihp, ihq, mul_add, Finset.sum_add_distrib]
  | mul_X p i ih =>
      simp only [map_mul, spinSubst, MvPolynomial.aeval_X]
      rw [MvPolynomial.pderiv_mul]
      simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
        map_add, map_mul, map_sum, MvPolynomial.pderiv_C, zero_mul, zero_add]
      unfold spinSubst at ih
      rw [ih]
      simp [Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib,
        Pi.single_apply, mul_add, mul_ite, mul_assoc, mul_comm, mul_left_comm]

private theorem polynomialLaplacian_spinSubst (A : Matrix (Fin 3) (Fin 3) ℂ)
    (hA : ∀ i k, ∑ j, A i j * A k j = if i = k then 1 else 0)
    (p : MvPolynomial (Fin 3) ℂ) :
    polynomialLaplacian (spinSubst A p) = spinSubst A (polynomialLaplacian p) := by
  classical
  simp only [polynomialLaplacian, LinearMap.sum_apply, LinearMap.comp_apply,
    map_sum]
  change (∑ j, MvPolynomial.pderiv j (MvPolynomial.pderiv j (spinSubst A p))) =
    ∑ j, spinSubst A (MvPolynomial.pderiv j (MvPolynomial.pderiv j p))
  simp only [pderiv_spinSubst, map_sum, MvPolynomial.pderiv_C_mul]
  simp only [pderiv_spinSubst, Finset.mul_sum, ← mul_assoc, ← MvPolynomial.C_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← map_sum]
  simp_rw [hA]
  simp

private theorem spinSubst_homogeneous (A : Matrix (Fin 3) (Fin 3) ℂ)
    (p : MvPolynomial (Fin 3) ℂ) (ℓ : ℕ) (hp : p.IsHomogeneous ℓ) :
    (spinSubst A p).IsHomogeneous ℓ := by
  unfold spinSubst
  simpa using hp.aeval (fun i => ∑ j, MvPolynomial.C (A i j) * MvPolynomial.X j)
    (fun i => MvPolynomial.IsHomogeneous.sum _ _ 1 (fun j _ =>
      MvPolynomial.isHomogeneous_C_mul_X _ _))

private theorem spinSubst_harmonic (A : Matrix (Fin 3) (Fin 3) ℂ)
    (hA : ∀ i k, ∑ j, A i j * A k j = if i = k then 1 else 0)
    (ℓ : ℕ) (p : MvPolynomial (Fin 3) ℂ) (hp : p ∈ harmonicPolynomials ℓ) :
    spinSubst A p ∈ harmonicPolynomials ℓ := by
  refine ⟨spinSubst_homogeneous A p ℓ hp.1, ?_⟩
  change polynomialLaplacian (spinSubst A p) = 0
  rw [polynomialLaplacian_spinSubst A hA]
  have hh : polynomialLaplacian p = 0 := hp.2
  rw [hh, map_zero]

noncomputable def spinMatrix (t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ![![1,0,0], ![0,(Real.cos t : ℂ),-(Real.sin t : ℂ)],
    ![0,(Real.sin t : ℂ),(Real.cos t : ℂ)]]
private theorem spinMatrix_orthogonal (t : ℝ) (i k : Fin 3) :
    ∑ j, spinMatrix t i j * spinMatrix t k j = if i = k then 1 else 0 := by
  have h : (Real.cos t : ℂ)^2 + (Real.sin t : ℂ)^2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq t
  simp only [Complex.ofReal_cos, Complex.ofReal_sin] at h
  fin_cases i <;> fin_cases k <;> simp [spinMatrix, Fin.sum_univ_three] <;>
    (first | (solve | ring) | (linear_combination h))
private theorem spinSubst_eval (t : ℝ) (p : MvPolynomial (Fin 3) ℂ) (x : Ambient) :
    eval (fun j => (x j : ℂ)) (spinSubst (spinMatrix t) p) =
      eval (fun j => ((rotationFlow 0 t x) j : ℂ)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [spinSubst]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, spinSubst, aeval_X, map_sum, eval_C, eval_X]
    congr 1
    fin_cases i <;> simp [spinMatrix, Fin.sum_univ_three, rotationFlowMap,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul] <;> ring
instance sphere_compact : CompactSpace Sphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Ambient) 1)
noncomputable def polyCM : MvPolynomial (Fin 3) ℂ →ₗ[ℂ] C(Sphere, ℂ) where
  toFun p := ⟨polynomialSphere p, (MvPolynomial.continuous_eval p).comp (by fun_prop)⟩
  map_add' p q := by ext x; change polynomialSphere (p + q) x = polynomialSphere p x + polynomialSphere q x; simp [polynomialSphere]
  map_smul' c p := by ext x; change polynomialSphere (c • p) x = c • polynomialSphere p x; simp [polynomialSphere]
noncomputable def spinCM (p : MvPolynomial (Fin 3) ℂ) (t : ℝ) : C(Sphere, ℂ) :=
  ⟨fun x => polynomialSphere p (sphereOrthogonal (rotationFlow 0 t) x),
    (polyCM p).continuous.comp (sphereOrthogonal (rotationFlow 0 t)).continuous⟩
private theorem spinCM_continuous (p : MvPolynomial (Fin 3) ℂ) : Continuous (spinCM p) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun tx : ℝ × Sphere => eval
    (fun j => ((rotationFlow 0 tx.1 (tx.2 : Ambient)) j : ℂ)) p)
  apply (MvPolynomial.continuous_eval p).comp
  apply continuous_pi
  intro j
  fin_cases j <;> simp [rotationFlowMap] <;> fun_prop
private theorem spinCM_integrable (p : MvPolynomial (Fin 3) ℂ) :
    Integrable (spinCM p) angleMeasure :=
  (spinCM_continuous p).integrableOn_Icc.smul_measure (by
    simp [ENNReal.inv_ne_top]; positivity)
private theorem average_harmonic (ℓ : ℕ) (p : MvPolynomial (Fin 3) ℂ)
    (hp : p ∈ harmonicPolynomials ℓ) :
    ∃ q ∈ harmonicPolynomials ℓ, ∀ x : Sphere,
      polynomialSphere q x = ∫ t, polynomialSphere p
        (sphereOrthogonal (rotationFlow 0 t) x) ∂angleMeasure := by
  classical
  let H := (harmonicPolynomials ℓ).map polyCM
  haveI : Module.Finite ℂ (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ ℓ) :=
    Module.Finite.of_fg (MvPolynomial.homogeneousSubmodule_fg (Fin 3) ℂ ℓ)
  haveI : FiniteDimensional ℂ (harmonicPolynomials ℓ) :=
    Submodule.finiteDimensional_of_le (show harmonicPolynomials ℓ ≤
      MvPolynomial.homogeneousSubmodule (Fin 3) ℂ ℓ from inf_le_left)
  haveI : FiniteDimensional ℂ H := inferInstance
  have hm (t : ℝ) : spinCM p t ∈ H := by
    refine ⟨spinSubst (spinMatrix t) p,
      spinSubst_harmonic _ (spinMatrix_orthogonal t) ℓ p hp, ?_⟩
    ext x
    exact spinSubst_eval t p x
  have hmass : angleMeasure Set.univ = 1 := by
    rw [angleMeasure, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc]
    simp only [sub_zero, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)
  letI : IsProbabilityMeasure angleMeasure := ⟨hmass⟩
  have hmem : (∫ t, spinCM p t ∂angleMeasure) ∈ H :=
    (H.restrictScalars ℝ).convex.integral_mem H.closed_of_finiteDimensional
      (Filter.Eventually.of_forall hm) (spinCM_integrable p)
  obtain ⟨q, hq, he⟩ := hmem
  refine ⟨q, hq, fun x => ?_⟩
  have hex := congrArg (fun f : C(Sphere, ℂ) => f x) he
  exact hex.trans (ContinuousMap.integral_apply (spinCM_integrable p) x)

private lemma latitude_surjective_aux (y : Sphere) :
    ∃ θ : ℝ, latitudePoint (.refl ℝ Ambient)
      ((1 - (y : Ambient) 0) / 2) θ = y := by
  let u := (1 - (y : Ambient) 0) / 2
  have hu : u ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨hlo, hhi⟩ := RawSphereProjection.coordinate_bound y 0
    constructor <;> dsimp [u] <;> linarith
  let z : ℂ := ⟨(y : Ambient) 1, (y : Ambient) 2⟩
  have hn : ‖z‖ = Real.sqrt (4*u*(1-u)) := by
    have hy := mem_sphere_zero_iff_norm.mp y.property
    have hs : (y : Ambient) 0 ^ 2 + ((y : Ambient) 1 ^ 2 + (y : Ambient) 2 ^ 2) = 1 := by
      have h := congrArg (fun t : ℝ => t ^ 2) hy
      rw [EuclideanSpace.real_norm_sq_eq] at h
      simpa [Fin.sum_univ_succ] using h
    rw [Complex.norm_def]
    congr 1
    simp only [Complex.normSq, z]
    dsimp [u]
    ring_nf at hs ⊢
    nlinarith
  refine ⟨z.arg, ?_⟩
  apply Subtype.ext
  rw [latitudePoint_val _ _ _ hu]
  ext i
  fin_cases i
  · simp [latitudeAmbient, u]
    ring
  · simpa [latitudeAmbient, ← hn, z] using Complex.norm_mul_cos_arg z
  · simpa [latitudeAmbient, ← hn, z] using Complex.norm_mul_sin_arg z

private lemma angle_shift_aux (f : ℝ → ℂ) (hf : Function.Periodic f (2 * Real.pi))
    (θ : ℝ) :
    (∫ t, f (θ + t) ∂angleMeasure) = ∫ t, f t ∂angleMeasure := by
  rw [angleMeasure, integral_smul_measure, integral_smul_measure]
  congr 1
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by positivity),
    ← intervalIntegral.integral_of_le (by positivity)]
  simp_rw [add_comm θ]
  rw [intervalIntegral.integral_comp_add_right]
  simpa only [zero_add, add_comm θ] using hf.intervalIntegral_add_eq θ 0

private theorem latitude_flow (u θ t : ℝ) :
    sphereOrthogonal (rotationFlow 0 t) (latitudePoint (.refl ℝ Ambient) u θ) =
      latitudePoint (.refl ℝ Ambient) u (θ + t) := by
  apply Subtype.ext
  by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
  · simp only [sphereOrthogonal_coe, latitudePoint_val _ _ _ hu,
      latitudeAmbient, rotationFlow_apply, rotationFlowMap]
    ext i
    fin_cases i <;> simp [Real.cos_add, Real.sin_add] <;> ring
  · simp only [sphereOrthogonal_coe, latitudePoint, dif_neg hu]
    ext i
    fin_cases i <;> simp [rotationFlowMap, north, PiLp.single_apply]
private theorem latitude_periodic_aux (u : ℝ) :
    Function.Periodic (latitudePoint (.refl ℝ Ambient) u) (2 * Real.pi) := by
  intro θ
  apply Subtype.ext
  by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
  · simp [latitudePoint_val _ _ _ hu, latitudeAmbient, Real.cos_add_two_pi,
      Real.sin_add_two_pi]
  · simp [latitudePoint, hu]

theorem latitude_average_legendre_ode (ℓ : ℕ) (p : MvPolynomial (Fin 3) ℂ)
    (hp : p ∈ harmonicPolynomials ℓ) (Q : Polynomial ℂ)
    (hQ : ∀ (u : ℝ), u ∈ Set.Icc (0 : ℝ) 1 →
      (∫ θ : ℝ, polynomialSphere p
        (latitudePoint (.refl ℝ Ambient) u θ) ∂angleMeasure) = Q.eval (u : ℂ)) :
    Polynomial.X * (1 - Polynomial.X) * Q.derivative.derivative +
      (1 - 2 * Polynomial.X) * Q.derivative +
      Polynomial.C ((ℓ : ℂ) * ((ℓ : ℂ) + 1)) * Q = 0 := by
  obtain ⟨q, hq, havg⟩ := average_harmonic ℓ p hp
  apply zonal_harmonic_legendre_ode ℓ q hq Q
  intro x
  obtain ⟨θ, hθ⟩ := latitude_surjective_aux x
  let u : ℝ := (1 - (x : Ambient) 0) / 2
  have hu : u ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨hlo, hhi⟩ := RawSphereProjection.coordinate_bound x 0
    constructor <;> dsimp [u] <;> linarith
  rw [havg x]
  have hflow (t : ℝ) : sphereOrthogonal (rotationFlow 0 t) x =
      latitudePoint (.refl ℝ Ambient) u (θ + t) := by
    rw [← hθ, latitude_flow]
  simp_rw [hflow]
  have hshift := angle_shift_aux _
    ((latitude_periodic_aux u).comp (polynomialSphere p)) θ
  simp only [Function.comp_apply] at hshift
  rw [hshift, hQ u hu]
  congr 1
  simp [u, Complex.ofReal_div, Complex.ofReal_sub]

end CircleAverage
noncomputable def linearSubstitution (A : Matrix (Fin 3) (Fin 3) ℂ) :
    MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.aeval (fun i => ∑ j, MvPolynomial.C (A i j) * MvPolynomial.X j)

theorem pderiv_linearSubstitution (A : Matrix (Fin 3) (Fin 3) ℂ)
    (p : MvPolynomial (Fin 3) ℂ) (j : Fin 3) :
    MvPolynomial.pderiv j (linearSubstitution A p) =
      ∑ i, MvPolynomial.C (A i j) * linearSubstitution A (MvPolynomial.pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp [linearSubstitution]
  | add p q ihp ihq =>
      simp only [map_add, ihp, ihq, mul_add, Finset.sum_add_distrib]
  | mul_X p i ih =>
      simp only [map_mul, linearSubstitution, MvPolynomial.aeval_X]
      rw [MvPolynomial.pderiv_mul]
      simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
        map_add, map_mul, map_sum, MvPolynomial.pderiv_C, zero_mul, zero_add]
      unfold linearSubstitution at ih
      rw [ih]
      simp [Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib,
        Pi.single_apply, mul_add, mul_ite, mul_assoc, mul_comm, mul_left_comm]

theorem polynomialLaplacian_linearSubstitution (A : Matrix (Fin 3) (Fin 3) ℂ)
    (hA : ∀ i k, ∑ j, A i j * A k j = if i = k then 1 else 0)
    (p : MvPolynomial (Fin 3) ℂ) :
    polynomialLaplacian (linearSubstitution A p) = linearSubstitution A (polynomialLaplacian p) := by
  classical
  simp only [polynomialLaplacian, LinearMap.sum_apply, LinearMap.comp_apply,
    map_sum]
  change (∑ j, MvPolynomial.pderiv j (MvPolynomial.pderiv j (linearSubstitution A p))) =
    ∑ j, linearSubstitution A (MvPolynomial.pderiv j (MvPolynomial.pderiv j p))
  simp only [pderiv_linearSubstitution, map_sum, MvPolynomial.pderiv_C_mul]
  simp only [pderiv_linearSubstitution, Finset.mul_sum, ← mul_assoc, ← MvPolynomial.C_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← map_sum]
  simp_rw [hA]
  simp

theorem linearSubstitution_homogeneous (A : Matrix (Fin 3) (Fin 3) ℂ)
    (p : MvPolynomial (Fin 3) ℂ) (ℓ : ℕ) (hp : p.IsHomogeneous ℓ) :
    (linearSubstitution A p).IsHomogeneous ℓ := by
  unfold linearSubstitution
  simpa using hp.aeval (fun i => ∑ j, MvPolynomial.C (A i j) * MvPolynomial.X j)
    (fun i => MvPolynomial.IsHomogeneous.sum _ _ 1 (fun j _ =>
      MvPolynomial.isHomogeneous_C_mul_X _ _))

theorem linearSubstitution_harmonic (A : Matrix (Fin 3) (Fin 3) ℂ)
    (hA : ∀ i k, ∑ j, A i j * A k j = if i = k then 1 else 0)
    (ℓ : ℕ) (p : MvPolynomial (Fin 3) ℂ) (hp : p ∈ harmonicPolynomials ℓ) :
    linearSubstitution A p ∈ harmonicPolynomials ℓ := by
  refine ⟨linearSubstitution_homogeneous A p ℓ hp.1, ?_⟩
  change polynomialLaplacian (linearSubstitution A p) = 0
  rw [polynomialLaplacian_linearSubstitution A hA]
  have hh : polynomialLaplacian p = 0 := hp.2
  rw [hh, map_zero]

noncomputable def orthogonalSubstitutionMatrix (g : Ambient ≃ₗᵢ[ℝ] Ambient) :
    Matrix (Fin 3) (Fin 3) ℂ := fun i j => (g.symm (EuclideanSpace.single i 1)) j

theorem orthogonalSubstitutionMatrix_orthogonal (g : Ambient ≃ₗᵢ[ℝ] Ambient) (i k : Fin 3) :
    ∑ j, orthogonalSubstitutionMatrix g i j * orthogonalSubstitutionMatrix g k j =
      if i = k then 1 else 0 := by
  simp only [orthogonalSubstitutionMatrix, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  have hh := g.symm.inner_map_map (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)
  rw [PiLp.inner_apply] at hh
  simp only [RCLike.inner_apply, conj_trivial] at hh
  rw [show (∑ j, (g.symm (EuclideanSpace.single i 1)) j * (g.symm (EuclideanSpace.single k 1)) j) =
    inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single k 1) by
      simpa [mul_comm] using hh]
  by_cases h : i = k
  · subst k
    simp [EuclideanSpace.inner_single_left, PiLp.single_apply]
  · simp [EuclideanSpace.inner_single_left, PiLp.single_apply, h, Ne.symm h]

theorem orthogonalSubstitutionMatrix_eval (g : Ambient ≃ₗᵢ[ℝ] Ambient) (v : Ambient) (i : Fin 3) :
    ∑ j, orthogonalSubstitutionMatrix g i j * (v j : ℂ) = ((g v) i : ℂ) := by
  simp only [orthogonalSubstitutionMatrix, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  congr 1
  have hh := g.symm.inner_map_map (EuclideanSpace.single i 1) (g v)
  simp only [g.symm_apply_apply, EuclideanSpace.inner_single_left, mul_one] at hh
  rw [PiLp.inner_apply] at hh
  simp only [RCLike.inner_apply, conj_trivial] at hh
  simpa [mul_comm] using hh

theorem orthogonalSubstitution_eval (g : Ambient ≃ₗᵢ[ℝ] Ambient)
    (p : MvPolynomial (Fin 3) ℂ) (v : Ambient) :
    MvPolynomial.eval (fun j => (v j : ℂ)) (linearSubstitution (orthogonalSubstitutionMatrix g) p) =
      MvPolynomial.eval (fun i => ((g v) i : ℂ)) p := by
  unfold linearSubstitution
  change MvPolynomial.aeval (fun j => (v j : ℂ))
    (MvPolynomial.aeval (fun i => ∑ j, MvPolynomial.C (orthogonalSubstitutionMatrix g i j) * MvPolynomial.X j) p) =
    MvPolynomial.aeval (fun i => ((g v) i : ℂ)) p
  rw [MvPolynomial.comp_aeval_apply]
  congr 2
  funext i
  simp only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Algebra.algebraMap_self]
  exact orthogonalSubstitutionMatrix_eval g v i

theorem orthogonalSubstitution_latitude (g : Ambient ≃ₗᵢ[ℝ] Ambient)
    (p : MvPolynomial (Fin 3) ℂ) (u θ : ℝ) :
    polynomialSphere (linearSubstitution (orthogonalSubstitutionMatrix g) p)
      (latitudePoint (.refl ℝ Ambient) u θ) = polynomialSphere p (latitudePoint g u θ) := by
  simp only [polynomialSphere, orthogonalSubstitution_eval]
  apply congrArg (fun v : Ambient => MvPolynomial.eval (fun i => (v i : ℂ)) p)
  by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
  · simp [latitudePoint_val _ _ _ hu, latitudeAmbient]
  · simp [latitudePoint, hu]

theorem harmonic_latitude_average_of_standardFrame (ℓ : ℕ)
    (hstandard : ∀ q : MvPolynomial (Fin 3) ℂ, q ∈ harmonicPolynomials ℓ →
      ∀ (u : ℝ), u ∈ Set.Icc (0 : ℝ) 1 →
      (∫ θ : ℝ, polynomialSphere q (latitudePoint (.refl ℝ Ambient) u θ) ∂angleMeasure) =
        ((Polynomial.shiftedLegendre ℓ).eval₂ (Int.castRingHom ℝ) u : ℝ) *
          polynomialSphere q ⟨north, mem_sphere_zero_iff_norm.mpr north_norm⟩)
    (p : MvPolynomial (Fin 3) ℂ) (hp : p ∈ harmonicPolynomials ℓ)
    (g : Ambient ≃ₗᵢ[ℝ] Ambient) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (∫ θ : ℝ, polynomialSphere p (latitudePoint g u θ) ∂angleMeasure) =
        ((Polynomial.shiftedLegendre ℓ).eval₂ (Int.castRingHom ℝ) u : ℝ) *
          polynomialSphere p ⟨g north,
            mem_sphere_zero_iff_norm.mpr (by rw [g.norm_map, north_norm])⟩ := by
  have hh := hstandard (linearSubstitution (orthogonalSubstitutionMatrix g) p)
    (linearSubstitution_harmonic _ (orthogonalSubstitutionMatrix_orthogonal g) ℓ p hp) u hu
  simp_rw [orthogonalSubstitution_latitude] at hh
  simpa only [polynomialSphere, orthogonalSubstitution_eval] using hh

theorem harmonic_latitude_average (ℓ : ℕ) (p : MvPolynomial (Fin 3) ℂ)
    (hp : p ∈ harmonicPolynomials ℓ) (g : Ambient ≃ₗᵢ[ℝ] Ambient)
    (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (∫ θ : ℝ, polynomialSphere p (latitudePoint g u θ) ∂angleMeasure) =
      ((Polynomial.shiftedLegendre ℓ).eval₂ (Int.castRingHom ℝ) u : ℝ) *
        polynomialSphere p ⟨g north,
          mem_sphere_zero_iff_norm.mpr (by rw [g.norm_map, north_norm])⟩ := by
  apply harmonic_latitude_average_of_standardFrame ℓ _ p hp g u hu
  intro q hq v hv
  obtain ⟨Q, hprofile, hnorth⟩ := CircleAverage.latitude_average_polynomial q
  have hode := CircleAverage.latitude_average_legendre_ode ℓ q hq Q hprofile
  have hunique := DedekindZetaZeroFree.ComplexFractionalInverse.FunkHecke.CircleAverage.polynomial_shiftedLegendre_ode_unique ℓ Q hode
  rw [hprofile v hv, hunique, Polynomial.eval_mul, Polynomial.eval_C, hnorth]
  rw [Polynomial.eval_map]
  have hcast := Polynomial.hom_eval₂ (Polynomial.shiftedLegendre ℓ)
    (Int.castRingHom ℝ) Complex.ofRealHom v
  have hcomp : Complex.ofRealHom.comp (Int.castRingHom ℝ) = Int.castRingHom ℂ := by
    ext n
    simp
  rw [hcomp] at hcast
  change (((Polynomial.shiftedLegendre ℓ).eval₂ (Int.castRingHom ℝ) v : ℝ) : ℂ) =
    (Polynomial.shiftedLegendre ℓ).eval₂ (Int.castRingHom ℂ) (v : ℂ) at hcast
  rw [hcast, mul_comm]

private theorem uniform_projection (x : Sphere) :
    Measure.map (fun y : Sphere => (1 - inner ℝ (x : Ambient) (y : Ambient)) / 2)
      sphereArea = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  change Measure.map (fun y : Sphere => (1 - inner ℝ (x : Ambient) (y : Ambient)) / 2)
    (((volume : Measure Ambient).toSphere Set.univ)⁻¹ • (volume : Measure Ambient).toSphere) = _
  rw [ComplexFractionalInverse.KernelMass.normalized_area_projection_rotation 3 0 x]
  exact RawSphereProjection.normalized_coordinate_projection
instance instCompactSpaceFunkHeckeSphere : CompactSpace Sphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Ambient) 1)
private theorem weighted_integrable (p : MvPolynomial (Fin 3) ℂ) (k : ℝ → ℝ)
    (hk : Integrable k (volume.restrict (Set.Icc (0 : ℝ) 1))) (x : Sphere) :
    Integrable (fun y : Sphere =>
      (k ((1 - inner ℝ (x : Ambient) (y : Ambient)) / 2) : ℂ) *
        polynomialSphere p y) sphereArea := by
  let φ : Sphere → ℝ := fun y => (1 - inner ℝ (x : Ambient) (y : Ambient)) / 2
  have hφ : Measurable φ := by dsimp [φ]; fun_prop
  have hkm : Integrable k (Measure.map φ sphereArea) := by
    rw [uniform_projection x]
    exact hk
  have hi : Integrable (fun y => (k (φ y) : ℂ)) sphereArea :=
    ((integrable_map_measure hkm.aestronglyMeasurable hφ.aemeasurable).mp hkm).ofReal
  have hp : Continuous (polynomialSphere p) := by
    unfold polynomialSphere
    induction p using MvPolynomial.induction_on with
    | C c => simpa using (continuous_const : Continuous (fun _ : Sphere => c))
    | add p q hp hq =>
      convert hp.add hq using 1 <;> ext y <;> simp
    | mul_X p i hp =>
      convert hp.mul (Complex.continuous_ofReal.comp
        ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val)) using 1
      ext y
      simp
  have h := (show IntegrableOn (fun y => (k (φ y) : ℂ)) Set.univ sphereArea by
    simpa using hi).mul_continuousOn hp.continuousOn isCompact_univ
  simpa [φ] using h

end DedekindZetaZeroFree.KPCplxHarmonicIntertwinerSpectrum.HarmonicIntegral.RawFiniteFunkHecke

namespace DedekindZetaZeroFree.KPCplxHarmonicIntertwinerSpectrum.HarmonicIntegral
open MeasureTheory ComplexFractionalInverse.RawSphereProjection

open scoped RealInnerProductSpace

theorem raw_polynomial_funkHecke (ℓ : ℕ) (p : MvPolynomial (Fin 3) ℂ)
    (hp : p ∈ harmonicPolynomials ℓ) (w : ℝ → ℝ)
    (hw : Integrable w (volume.restrict (Set.Icc (0 : ℝ) 1))) (x : rawSphere) :
    (∫ y, rawLatitudeKernel w x p y ∂rawSphereArea) =
      ((∫ u : ℝ in Set.Icc 0 1,
        w u * (Polynomial.shiftedLegendre ℓ).eval₂ (Int.castRingHom ℝ) u : ℝ) : ℂ) *
        rawPolynomialSphere p x := by
  obtain ⟨g, hg⟩ := RawFiniteFunkHecke.exists_north_rotation x
  let F : rawSphere → ℂ := fun y =>
    (w ((1 - inner ℝ (x : rawAmbient) (y : rawAmbient)) / 2) : ℂ) * RawFiniteFunkHecke.polynomialSphere p y
  have hF : Integrable F rawSphereArea := RawFiniteFunkHecke.weighted_integrable p w hw x
  have hμ := RawFiniteFunkHecke.latitude_disintegration g
  have hprod := hμ.integrable_comp_of_integrable hF
  have hmap := integral_map hμ.measurable.aemeasurable
    (show AEStronglyMeasurable F (Measure.map
      (fun z : ℝ × ℝ => RawFiniteFunkHecke.latitudePoint g z.1 z.2)
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod RawFiniteFunkHecke.angleMeasure)) by
        rw [hμ.map_eq]
        exact hF.aestronglyMeasurable)
  rw [hμ.map_eq] at hmap
  change (∫ y, F y ∂rawSphereArea) = _
  rw [hmap]
  have hprod' : Integrable (fun z : ℝ × ℝ => F (RawFiniteFunkHecke.latitudePoint g z.1 z.2))
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod RawFiniteFunkHecke.angleMeasure) := hprod
  rw [integral_prod _ hprod']
  have hx : (⟨g RawFiniteFunkHecke.north,
      mem_sphere_zero_iff_norm.mpr (by rw [g.norm_map, RawFiniteFunkHecke.north_norm])⟩ : rawSphere) = x :=
    Subtype.ext hg
  calc
    _ = ∫ u : ℝ in Set.Icc 0 1,
        (w u : ℂ) *
          ((Polynomial.shiftedLegendre ℓ).eval₂ (Int.castRingHom ℝ) u : ℝ) *
            RawFiniteFunkHecke.polynomialSphere p x := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      change (∫ θ : ℝ, F (RawFiniteFunkHecke.latitudePoint g u θ) ∂RawFiniteFunkHecke.angleMeasure) = _
      have hpoint (θ : ℝ) : F (RawFiniteFunkHecke.latitudePoint g u θ) =
          (w u : ℂ) * RawFiniteFunkHecke.polynomialSphere p (RawFiniteFunkHecke.latitudePoint g u θ) := by
        dsimp [F, rawLatitudeKernel]
        rw [RawFiniteFunkHecke.latitudePoint_projection x g hg u θ hu]
      simp_rw [hpoint]
      rw [integral_const_mul, RawFiniteFunkHecke.harmonic_latitude_average ℓ p hp g u hu, hx]
      ring
    _ = _ := by
      rw [integral_mul_const]
      congr 1
      simp_rw [← Complex.ofReal_mul]
      exact integral_complex_ofReal
end DedekindZetaZeroFree.KPCplxHarmonicIntertwinerSpectrum.HarmonicIntegral

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Complex.PositiveIntertwinerHarmonicIntegrals
section








namespace DedekindZetaZeroFree.KPCplxHarmonicIntertwinerSpectrum
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts MeasureTheory
open scoped BigOperators

theorem positive_haar_integral_of_transport
    (β : ℂˣ)
    (q : ℂ → ComplexFractionalInverse.RawSphereProjection.rawSphere)
    (hq : MeasurePreserving q
      ComplexLocal.StereographicTransport.planeProbability
      ComplexFractionalInverse.RawSphereProjection.rawSphereArea)
    (K : ComplexFractionalInverse.RawSphereProjection.rawSphere → ℂ)
    (hK : AEStronglyMeasurable K
      ComplexFractionalInverse.RawSphereProjection.rawSphereArea)
    (g : ℂ → ℂ)
    (hg : ∀ z, g z = (3 * Real.pi : ℂ) *
      (ComplexLocal.StereographicTransport.denominator z ^ (-2 : ℝ) / Real.pi : ℝ) *
        K (q z)) :
    (∫ z, g z ∂characterHaar β) =
      ((3 * characterScale β / 2 : ℝ) : ℂ) *
        ∫ y, K y ∂ComplexFractionalInverse.RawSphereProjection.rawSphereArea := by
  let d : ℂ → ℝ := fun z =>
    ComplexLocal.StereographicTransport.denominator z ^ (-2 : ℝ) / Real.pi
  have hd : Measurable (fun z => ENNReal.ofReal (d z)) := by
    dsimp [d, ComplexLocal.StereographicTransport.denominator]
    fun_prop
  have hdpos (z : ℂ) : 0 ≤ d z := by
    dsimp [d]
    exact div_nonneg (Real.rpow_nonneg (by
      unfold ComplexLocal.StereographicTransport.denominator
      positivity) _) Real.pi_pos.le
  have hm := integral_map hq.measurable.aemeasurable (hq.map_eq ▸ hK)
  rw [hq.map_eq] at hm
  have he : (∫ z, (d z : ℂ) * K (q z) ∂euclideanArea) =
      ∫ y, K y ∂ComplexFractionalInverse.RawSphereProjection.rawSphereArea := by
    change _ = _ at hm
    rw [ComplexLocal.StereographicTransport.planeProbability,
      integral_withDensity_eq_integral_toReal_smul hd
        (Filter.Eventually.of_forall (fun z => ENNReal.ofReal_lt_top))] at hm
    simpa only [ENNReal.toReal_ofReal (hdpos _), Complex.real_smul] using hm.symm
  have hc : 0 ≤ characterScale β / (2 * Real.pi) :=
    div_nonneg (characterScale_pos β).le (mul_pos (by norm_num) Real.pi_pos).le
  rw [characterHaar, integral_smul_measure, ENNReal.toReal_ofReal hc,
    Complex.real_smul]
  simp_rw [hg]
  change ((characterScale β / (2 * Real.pi) : ℝ) : ℂ) *
    (∫ z, (3 * Real.pi : ℂ) * (d z : ℂ) * K (q z) ∂euclideanArea) = _
  simp_rw [show ∀ z, (3 * Real.pi : ℂ) * (d z : ℂ) * K (q z) =
    (3 * Real.pi : ℂ) * ((d z : ℂ) * K (q z)) from fun z => mul_assoc _ _ _]
  rw [integral_const_mul (3 * Real.pi : ℂ), he]
  push_cast
  field_simp
  <;> ring

theorem positive_intertwiner_harmonic_integral (β : ℂˣ) (ℓ : ℕ)
    (p : MvPolynomial (Fin 3) ℂ) (hp : p ∈ harmonicPolynomials ℓ)
    (f : PrincipalSeries positiveParameter)
    (hf : ∀ k : ComplexSU2,
      f (complexSU2Embedding k) = MvPolynomial.eval (compactSphereCoordinate k) p)
    (k : ComplexSU2) :
    (∫ x : ℂ, f (weyl * upperUnipotent x * complexSU2Embedding k) ∂characterHaar β) =
      (((3 * characterScale β / 2) *
        ∏ j ∈ Finset.Icc 1 ℓ, (((j : ℝ) - 1 / 3) / ((j : ℝ) + 1 / 3)) : ℝ) : ℂ) *
      MvPolynomial.eval (compactSphereCoordinate k) p := by
  obtain ⟨x, q, hx, hq, hsection⟩ :=
    HarmonicIntegral.compact_section_spherical_transport k
  let w : ℝ → ℝ := fun u => (1 / 3) * u ^ (1 / 3 - 1 : ℝ)
  have hw : Integrable w (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ComplexFractionalInverse.HarmonicIdentity.powerWeight_integrable
      (1 / 3) (by norm_num)
  have hK := HarmonicIntegral.raw_polynomial_latitude_integrable p w hw x
  rw [positive_haar_integral_of_transport β q hq
    (HarmonicIntegral.rawLatitudeKernel w x p) hK.aestronglyMeasurable
    (fun z => f (weyl * upperUnipotent z * complexSU2Embedding k))
    (hsection p f hf)]
  rw [HarmonicIntegral.raw_polynomial_funkHecke ℓ p hp w hw x]
  have hbeta := ComplexFractionalInverse.HarmonicIdentity.shiftedLegendre_beta
    ℓ (1 / 3) (by norm_num) (by norm_num)
  change (∫ u : ℝ in Set.Icc 0 1,
    w u * (Polynomial.shiftedLegendre ℓ).eval₂ (Int.castRingHom ℝ) u) = _ at hbeta
  rw [hbeta]
  have hpoint : HarmonicIntegral.rawPolynomialSphere p x =
      MvPolynomial.eval (compactSphereCoordinate k) p := by
    unfold HarmonicIntegral.rawPolynomialSphere
    rw [show (fun i => ((x : ComplexFractionalInverse.RawSphereProjection.rawAmbient) i : ℂ)) =
      compactSphereCoordinate k from funext hx]
  rw [hpoint]
  push_cast
  ring

end DedekindZetaZeroFree.KPCplxHarmonicIntertwinerSpectrum

end
