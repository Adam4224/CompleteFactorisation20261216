-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import DZ436.P0294
public import DZ436.P0248
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.NumberTheory.LSeries.AbstractFuncEq
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.MellinInversion
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Algebra.Order.Positive.Field
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import DZ436.P0309
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Algebra.BigOperators.Ring.Nat
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.DifferentMassProduct
section








namespace DedekindZetaZeroFree.DifferentMass

noncomputable section

def exponent (F : Type*) [Field F] [NumberField F]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) : ℕ :=
  multiplicity v.asIdeal (differentIdeal ℤ (NumberField.RingOfIntegers F))

def halfNormMass (F : Type*) [Field F] [NumberField F]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) : ℝ :=
  1 / Real.sqrt ((Ideal.absNorm v.asIdeal : ℝ) ^ exponent F v)

theorem differentIdeal_ne_bot (F : Type*) [Field F] [NumberField F] :
    differentIdeal ℤ (NumberField.RingOfIntegers F) ≠ ⊥ := by
  exact _root_.differentIdeal_ne_bot

theorem one_lt_absNorm (F : Type*) [Field F] [NumberField F]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) :
    1 < Ideal.absNorm v.asIdeal := by
  exact NumberField.HeightOneSpectrum.one_lt_absNorm v

theorem exponent_finite_support (F : Type*) [Field F] [NumberField F] :
    Set.Finite {v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F) |
      exponent F v ≠ 0} := by
  refine (Ideal.finite_factors (differentIdeal_ne_bot F)).subset ?_
  intro v hv
  exact dvd_of_multiplicity_pos (Nat.pos_of_ne_zero hv)

end

end DedekindZetaZeroFree.DifferentMass

section

namespace DedekindZetaZeroFree.DifferentMass

noncomputable section

theorem halfNormMass_eq_one (F : Type*) [Field F] [NumberField F]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))
    (hv : exponent F v = 0) : halfNormMass F v = 1 := by
  simp [halfNormMass, hv]

theorem finprod_halfNormMass_eq_natAbs_discr (F : Type*) [Field F] [NumberField F] :
    (∏ᶠ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F),
      halfNormMass F v) = 1 / Real.sqrt ((NumberField.discr F).natAbs : ℝ) := by
  classical
  let s := (exponent_finite_support F).toFinset
  have hs (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))
      (hv : exponent F v ≠ 0) : v ∈ s := by
    exact (exponent_finite_support F).mem_toFinset.mpr hv
  have hfactor : (∏ v ∈ s, v.asIdeal ^ exponent F v) =
      differentIdeal ℤ (NumberField.RingOfIntegers F) := by
    rw [← Ideal.finprod_heightOneSpectrum_pow_multiplicity (differentIdeal_ne_bot F)]
    symm
    apply finprod_eq_prod_of_mulSupport_subset
    intro v hv
    apply hs
    intro h
    exact hv (by simp [exponent] at h ⊢; simp [h])
  have hnorm : (∏ v ∈ s, (Ideal.absNorm v.asIdeal : ℝ) ^ exponent F v) =
      ((NumberField.discr F).natAbs : ℝ) := by
    have h := congrArg (fun I => (Ideal.absNorm I : ℝ)) hfactor
    simpa only [map_prod, map_pow, Nat.cast_prod, Nat.cast_pow,
      NumberField.absNorm_differentIdeal F (NumberField.RingOfIntegers F)] using h
  rw [finprod_eq_prod_of_mulSupport_subset (halfNormMass F) (s := s) (by
    intro v hv
    exact hs v (fun h => hv (halfNormMass_eq_one F v h)))]
  simp only [halfNormMass, Finset.prod_div_distrib, Finset.prod_const_one]
  rw [← Real.sqrt_prod s (fun v _ => pow_nonneg (Nat.cast_nonneg _) _), hnorm]

theorem finprod_halfNormMass_eq_abs_discr (F : Type*) [Field F] [NumberField F] :
    (∏ᶠ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F),
      halfNormMass F v) = 1 / Real.sqrt |(NumberField.discr F : ℝ)| := by
  rw [finprod_halfNormMass_eq_natAbs_discr]
  congr 2
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

end

end DedekindZetaZeroFree.DifferentMass

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.NormalizedFiniteAdelicMeasure
section








noncomputable section

open scoped NumberField
open NumberField IsDedekindDomain MeasureTheory TopologicalSpace

namespace DedekindZetaZeroFree.FiniteHaarNormalization

variable (F : Type) [Field F] [NumberField F]

abbrev Adeles := FiniteAdeleRing (𝓞 F) F

instance numberField_countable : Countable F :=
  Finsupp.Countable.of_moduleFinite (R := ℚ)

instance integers_countable : Countable (𝓞 F) :=
  Function.Injective.countable RingOfIntegers.coe_injective

instance ideals_countable : Countable (Ideal (𝓞 F)) := by
  classical
  have h : Function.Surjective (fun s : Finset (𝓞 F) =>
      Ideal.span (↑s : Set (𝓞 F))) := by
    intro I
    exact IsNoetherian.noetherian I
  exact h.countable

instance finitePlaces_countable : Countable (HeightOneSpectrum (𝓞 F)) :=
  Function.Injective.countable (fun _ _ h => HeightOneSpectrum.ext h)

instance completion_secondCountable (v : HeightOneSpectrum (𝓞 F)) :
    SecondCountableTopology (v.adicCompletion F) := by
  letI : SeparableSpace (v.adicCompletion F) :=
    SeparableSpace.of_denseRange _ (v.denseRange_algebraMap F)
  infer_instance

instance adeles_secondCountable : SecondCountableTopology (Adeles F) := by
  exact KPAdelicTopology.finiteAdeles_secondCountableTopology F

def integralCompact : Set (Adeles F) :=
  Set.range (RestrictedProduct.structureMap
    (fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F)
    (fun v => (v.adicCompletionIntegers F : Set (v.adicCompletion F)))
    Filter.cofinite)

set_option backward.isDefEq.respectTransparency false in

theorem integralCompact_eq_coordinatewise :
    integralCompact F = {a : Adeles F | ∀ v, a v ∈ v.adicCompletionIntegers F} := by
  unfold integralCompact
  rw [RestrictedProduct.range_structureMap]
  rfl

def integralSubgroup : AddSubgroup (Adeles F) :=
  KPAdelicTopology.integralAdeles F

@[simp] theorem coe_integralSubgroup :
    (integralSubgroup F : Set (Adeles F)) = integralCompact F := by
  rw [integralCompact_eq_coordinatewise]
  rfl

theorem integralCompact_isOpen : IsOpen (integralCompact F) := by
  rw [← coe_integralSubgroup]
  exact KPAdelicTopology.integralAdeles_isOpen F

theorem integralCompact_isCompact : IsCompact (integralCompact F) := by
  rw [← coe_integralSubgroup]
  exact KPAdelicTopology.integralAdeles_isCompact F

theorem integralCompact_interior_nonempty :
    (interior (integralCompact F)).Nonempty := by
  rw [(integralCompact_isOpen F).interior_eq]
  refine ⟨0, ?_⟩
  rw [← coe_integralSubgroup]
  exact (integralSubgroup F).zero_mem

def K0 : PositiveCompacts (Adeles F) :=
  ⟨⟨integralCompact F, integralCompact_isCompact F⟩,
    integralCompact_interior_nonempty F⟩

@[simp] theorem coe_K0 : (K0 F : Set (Adeles F)) = integralCompact F := rfl

def kappa : ℝ := 1 / Real.sqrt |(NumberField.discr F : ℝ)|

theorem kappa_pos : 0 < kappa F := by
  apply one_div_pos.mpr
  apply Real.sqrt_pos_of_pos
  apply abs_pos.mpr
  exact_mod_cast NumberField.discr_ne_zero F

def measure : Measure (Adeles F) :=
  ENNReal.ofReal (kappa F) • Measure.addHaarMeasure (K0 F)

instance measure_isAddHaarMeasure : (measure F).IsAddHaarMeasure := by
  exact Measure.IsAddHaarMeasure.smul (Measure.addHaarMeasure (K0 F))
    (ENNReal.ofReal_ne_zero_iff.mpr (kappa_pos F)) ENNReal.ofReal_ne_top

instance measure_regular : (measure F).Regular := by
  exact Measure.Regular.smul ENNReal.ofReal_ne_top

instance measure_sigmaFinite : SigmaFinite (measure F) := by
  infer_instance

end DedekindZetaZeroFree.FiniteHaarNormalization

end

section

noncomputable section

open scoped NumberField
open NumberField IsDedekindDomain MeasureTheory TopologicalSpace

namespace DedekindZetaZeroFree.FiniteHaarNormalization

variable (F : Type) [Field F] [NumberField F]

theorem finprod_halfNormMass_eq_kappa :
    (∏ᶠ v : HeightOneSpectrum (𝓞 F), DifferentMass.halfNormMass F v) = kappa F := by
  exact DifferentMass.finprod_halfNormMass_eq_abs_discr F

theorem measure_integralCompact :
    measure F (integralCompact F) = ENNReal.ofReal (kappa F) := by
  change (ENNReal.ofReal (kappa F) • Measure.addHaarMeasure (K0 F))
    (K0 F : Set (Adeles F)) = _
  rw [Measure.smul_apply, Measure.addHaarMeasure_self, smul_eq_mul, mul_one]

theorem measure_integralCompact_toReal :
    (measure F (integralCompact F)).toReal = kappa F := by
  rw [measure_integralCompact, ENNReal.toReal_ofReal (le_of_lt (kappa_pos F))]

end DedekindZetaZeroFree.FiniteHaarNormalization

end
end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.PeriodicCubeIntegration
section







/-
The translation change-of-variables and fundamental-domain comparison pattern is adapted
from LeanPool/lean-pool, commit `68aa6ee63d20ad76bcc15f595adfc72949991f06`,
`LeanPool/Odlyzko/CompletedZeta/UnitSlabTranslation.lean`.
Copyright (c) 2026 The FLT Project; released under the Apache 2.0 license.
-/

open MeasureTheory

namespace DedekindZetaZeroFree.Hecke

theorem periodicCubeIntegral_translation {ι : Type*} [Fintype ι]
    (f : (ι → ℝ) → ℂ) (hf : Continuous f)
    (hperiodic : ∀ (z : ι → ℤ) (u : ι → ℝ),
      f (u + fun i => (z i : ℝ)) = f u) :
    ∀ d : ι → ℝ,
      (∫ u in Set.univ.pi (fun _ : ι => Set.Ico (0 : ℝ) 1), f (u + d)) =
        ∫ u in Set.univ.pi (fun _ : ι => Set.Ico (0 : ℝ) 1), f u := by
  intro d
  classical
  let L := Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))
  let Q := Set.univ.pi (fun _ : ι => Set.Ico (0 : ℝ) 1)
  have hQ : IsAddFundamentalDomain L Q volume := by
    simpa [L, Q, ZSpan.fundamentalDomain_pi_basisFun] using
      ZSpan.isAddFundamentalDomain (Pi.basisFun ℝ ι) (volume : Measure (ι → ℝ))
  letI : VAddInvariantMeasure L (ι → ℝ) volume := ⟨fun g s hs =>
    (measurePreserving_add_left volume (g : ι → ℝ)).measure_preimage hs.nullMeasurableSet⟩
  have hf : ∀ (g : L) u, f (g +ᵥ u) = f u := by
    intro g u
    have hg := ((Pi.basisFun ℝ ι).mem_span_iff_repr_mem ℤ g).mp g.prop
    choose z hz using hg
    have heq : (g : ι → ℝ) = fun i => (z i : ℝ) := by
      ext i
      simpa using (hz i).symm
    change f ((g : ι → ℝ) + u) = f u
    rw [heq, add_comm]
    exact hperiodic z u
  let e : (ι → ℝ) ≃ᵐ (ι → ℝ) := MeasurableEquiv.addRight d
  have he : MeasurePreserving e volume volume :=
    ⟨e.measurable, by simpa [e] using map_add_right_eq_self volume d⟩
  have hT : IsAddFundamentalDomain L (e '' Q) volume := by
    apply hQ.image_of_equiv e.toEquiv ?_ (Equiv.refl L) ?_
    · exact (measurePreserving_add_right volume (-d)).quasiMeasurePreserving
    · intro g x
      change ((g : ι → ℝ) + x) + d = (g : ι → ℝ) + (x + d)
      exact add_assoc _ _ _
  calc
    _ = ∫ u in e '' Q, f u := (he.setIntegral_image_emb e.measurableEmbedding f Q).symm
    _ = ∫ u in Q, f u := hT.setIntegral_eq hQ hf

theorem periodicCubeIntegral_negation {ι : Type*} [Fintype ι]
    (f : (ι → ℝ) → ℂ) (hf : Continuous f)
    (hperiodic : ∀ (z : ι → ℤ) (u : ι → ℝ),
      f (u + fun i => (z i : ℝ)) = f u) :
    (∫ u in Set.univ.pi (fun _ : ι => Set.Ico (0 : ℝ) 1), f (-u)) =
      ∫ u in Set.univ.pi (fun _ : ι => Set.Ico (0 : ℝ) 1), f u := by
  classical
  let L := Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))
  let Q := Set.univ.pi (fun _ : ι => Set.Ico (0 : ℝ) 1)
  have hQ : IsAddFundamentalDomain L Q volume := by
    simpa [L, Q, ZSpan.fundamentalDomain_pi_basisFun] using
      ZSpan.isAddFundamentalDomain (Pi.basisFun ℝ ι) (volume : Measure (ι → ℝ))
  letI : VAddInvariantMeasure L (ι → ℝ) volume := ⟨fun g s hs =>
    (measurePreserving_add_left volume (g : ι → ℝ)).measure_preimage hs.nullMeasurableSet⟩
  have hf : ∀ (g : L) u, f (g +ᵥ u) = f u := by
    intro g u
    have hg := ((Pi.basisFun ℝ ι).mem_span_iff_repr_mem ℤ g).mp g.prop
    choose z hz using hg
    have heq : (g : ι → ℝ) = fun i => (z i : ℝ) := by
      ext i
      simpa using (hz i).symm
    change f ((g : ι → ℝ) + u) = f u
    rw [heq, add_comm]
    exact hperiodic z u
  let e : (ι → ℝ) ≃ᵐ (ι → ℝ) := MeasurableEquiv.neg (ι → ℝ)
  have he : MeasurePreserving e volume volume := Measure.measurePreserving_neg volume
  have hT : IsAddFundamentalDomain L (e '' Q) volume := by
    apply hQ.image_of_equiv e.toEquiv ?_ (Equiv.neg L) ?_
    · exact (Measure.measurePreserving_neg volume).quasiMeasurePreserving
    · intro g x
      change -(-(g : ι → ℝ) + x) = (g : ι → ℝ) + -x
      simp [add_comm]
  calc
    _ = ∫ u in e '' Q, f u := (he.setIntegral_image_emb e.measurableEmbedding f Q).symm
    _ = ∫ u in Q, f u := hT.setIntegral_eq hQ hf

end DedekindZetaZeroFree.Hecke

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Mellin.TailRemainder
section






namespace DedekindZetaZeroFree.Hecke

open MeasureTheory

theorem mellinSplitRemainder_f_integrable (P : WeakFEPair ℂ) (hk : P.k = 1)
    (s : ℂ) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * (P.f t - P.f₀))
      (Set.Ioi 1) volume := by
  have h := (P.isStrongFEPair_toStrongFEPair.hasMellin s).1
  change IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • P.f_modif t)
    (Set.Ioi 0) volume at h
  refine (h.mono_set (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))).congr_fun
    (fun t ht => ?_) measurableSet_Ioi
  simp [WeakFEPair.f_modif, Set.mem_Ioi.mp ht,
    Set.notMem_Ioo_of_ge (Set.mem_Ioi.mp ht).le, smul_eq_mul]

theorem mellinSplitRemainder_g_integrable (P : WeakFEPair ℂ) (hk : P.k = 1)
    (s : ℂ) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s) * (P.g t - P.g₀))
      (Set.Ioi 1) volume := by
  simpa only [WeakFEPair.symm_f, WeakFEPair.symm_f₀, sub_sub_cancel_left]
    using mellinSplitRemainder_f_integrable P.symm hk (1 - s)

private lemma lower_eq (P : WeakFEPair ℂ) (hk : P.k = 1) (t : ℝ) (ht : 0 < t) :
    (Set.Ioo 0 1).indicator
        (fun x => P.f x - (P.ε * ↑(x ^ (-P.k))) • P.g₀) t =
      P.ε • ((t : ℂ) ^ (-1 : ℂ) •
        (Set.Ioi 1).indicator (fun x => P.g x - P.g₀) t⁻¹) := by
  by_cases hlt : t < 1
  · have hi : 1 < t⁻¹ := by simpa only [one_div] using (lt_one_div ht zero_lt_one).1 (by simpa using hlt)
    have hfe := P.h_feq t⁻¹ (Set.mem_Ioi.mpr (inv_pos.mpr ht))
    simp only [one_div, inv_inv, hk, Real.rpow_one, Complex.ofReal_inv, smul_eq_mul] at hfe
    rw [Set.indicator_of_mem (show t ∈ Set.Ioo 0 1 from ⟨ht, hlt⟩),
      Set.indicator_of_mem (show t⁻¹ ∈ Set.Ioi 1 from hi)]
    simp only [hk, Real.rpow_neg_one, Complex.ofReal_inv, Complex.cpow_neg,
      Complex.cpow_one, smul_eq_mul, hfe]
    ring
  · have hi : t⁻¹ ≤ 1 := by
      simpa only [one_div, inv_one] using (one_div_le_one_div_of_le zero_lt_one (le_of_not_gt hlt))
    simp [Set.indicator_of_notMem (show t ∉ Set.Ioo 0 1 from fun h => hlt h.2),
      Set.indicator_of_notMem (show t⁻¹ ∉ Set.Ioi 1 from not_lt.mpr hi)]

private lemma mellin_tail (f : ℝ → ℂ) (s : ℂ) :
    mellin ((Set.Ioi 1).indicator f) s =
      ∫ t : ℝ in Set.Ioi 1, (t : ℂ) ^ (s - 1) * f t := by
  unfold mellin
  change (∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ (s - 1) * (Set.Ioi 1).indicator f t) = _
  simp_rw [← Set.indicator_mul_right (Set.Ioi 1) (fun t : ℝ => (t : ℂ) ^ (s - 1)) f]
  rw [setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))]

theorem mellinSplitRemainder (P : WeakFEPair ℂ) (hk : P.k = 1) (s : ℂ) :
    P.Λ₀ s =
      (∫ t : ℝ in Set.Ioi 1, (t : ℂ) ^ (s - 1) * (P.f t - P.f₀)) +
      P.ε * (∫ t : ℝ in Set.Ioi 1, (t : ℂ) ^ (-s) * (P.g t - P.g₀)) := by
  let A := (Set.Ioi 1).indicator (fun t => P.f t - P.f₀)
  let B := (Set.Ioo 0 1).indicator
    (fun t => P.f t - (P.ε * ↑(t ^ (-P.k))) • P.g₀)
  have hA : MellinConvergent A s := by
    change IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * A t) (Set.Ioi 0) volume
    dsimp [A]
    simp_rw [← Set.indicator_mul_right (Set.Ioi 1)
      (fun t : ℝ => (t : ℂ) ^ (s - 1)) (fun t => P.f t - P.f₀)]
    rw [integrableOn_indicator_iff measurableSet_Ioi.nullMeasurableSet,
      Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))]
    exact mellinSplitRemainder_f_integrable P hk s
  have htotal := (P.isStrongFEPair_toStrongFEPair.hasMellin s).1
  change IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • P.f_modif t)
    (Set.Ioi 0) volume at htotal
  have hB : MellinConvergent B s := by
    refine (htotal.sub hA).congr_fun (fun t ht => ?_) measurableSet_Ioi
    change (t : ℂ) ^ (s - 1) • (A t + B t) - (t : ℂ) ^ (s - 1) • A t =
      (t : ℂ) ^ (s - 1) • B t
    rw [smul_add, add_sub_cancel_left]
  have hsplit : P.Λ₀ s = mellin A s + mellin B s := by
    change (∫ t : ℝ in Set.Ioi 0, (t : ℂ) ^ (s - 1) • (A t + B t)) = _
    simp_rw [smul_add]
    exact integral_add hA hB
  have hlower : mellin B s = P.ε • mellin
      (fun t => (t : ℂ) ^ (-1 : ℂ) •
        (Set.Ioi 1).indicator (fun x => P.g x - P.g₀) t⁻¹) s := by
    rw [← mellin_const_smul]
    exact setIntegral_congr_fun measurableSet_Ioi (fun t ht =>
      congrArg (fun z : ℂ => (t : ℂ) ^ (s - 1) • z) (lower_eq P hk t ht))
  rw [hsplit, hlower, mellin_cpow_smul, mellin_comp_inv, mellin_tail, mellin_tail]
  simp only [smul_eq_mul]
  have hexp : -(s + (-1 : ℂ)) - 1 = -s := by ring
  simp only [hexp]

end DedekindZetaZeroFree.Hecke

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Mellin.WeakPairPoleClearing
section






namespace DedekindZetaZeroFree.Hecke

noncomputable section

def poleCleared (P : WeakFEPair ℂ) (s : ℂ) : ℂ :=
  s * (s - 1) * P.Λ₀ s - (s - 1) * P.f₀ + s * P.ε * P.g₀

theorem weakFEPair_differentiableOn_weightOne (P : WeakFEPair ℂ) (hk : P.k = 1) :
    DifferentiableOn ℂ P.Λ {s : ℂ | s ≠ 0 ∧ s ≠ 1} := by
  intro s hs
  apply DifferentiableAt.differentiableWithinAt
  exact P.differentiableAt_Λ (Or.inl hs.1) (Or.inl (by simpa [hk] using hs.2))

theorem poleCleared_differentiable (P : WeakFEPair ℂ) (hk : P.k = 1) :
    Differentiable ℂ (poleCleared P) := by
  unfold poleCleared
  have hΛ := P.differentiable_Λ₀
  fun_prop

theorem poleCleared_eq (P : WeakFEPair ℂ) (hk : P.k = 1) :
    ∀ s : ℂ, s ≠ 0 → s ≠ 1 → poleCleared P s = s * (s - 1) * P.Λ s := by
  intro s hs₀ hs₁
  simp only [poleCleared, WeakFEPair.Λ, hk, Complex.ofReal_one, smul_eq_mul]
  have hs : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs₁)
  field_simp
  <;> ring

theorem weakFEPair_selfDual_reflection (P : WeakFEPair ℂ) (hk : P.k = 1)
    (hg : P.g = P.f) (hg₀ : P.g₀ = P.f₀) (hε : P.ε = 1) :
    ∀ s : ℂ, s ≠ 0 → s ≠ 1 → P.Λ s = P.Λ (1 - s) := by
  have hsymm : P.symm.Λ = P.Λ := by
    unfold WeakFEPair.Λ WeakFEPair.Λ₀ WeakFEPair.f_modif
    simp only [WeakFEPair.symm_f, WeakFEPair.symm_g, WeakFEPair.symm_f₀,
      WeakFEPair.symm_g₀, WeakFEPair.symm_k, WeakFEPair.symm_ε, hg, hg₀, hε, inv_one]
  intro s _ _
  have h := P.functional_equation (1 - s)
  simpa [hk, hε, hsymm] using h

end

end DedekindZetaZeroFree.Hecke

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Fourier.Tori.CharacterSeparation
section






namespace DedekindZetaZeroFree.AdelicSeparation

theorem unitAddTorus_characters_separate {d : Type*}
    (x y : UnitAddTorus d) (hxy : x ≠ y) :
    ∃ χ : AddChar (UnitAddTorus d) Circle, Continuous χ ∧ χ x ≠ χ y := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra h
    apply hxy
    funext i
    exact not_not.mp (not_exists.mp h i)
  let χ : AddChar (UnitAddTorus d) Circle :=
    { toFun := fun z => AddCircle.toCircle (z i)
      map_zero_eq_one' := AddCircle.toCircle_zero
      map_add_eq_mul' := fun a b => AddCircle.toCircle_add (a i) (b i) }
  refine ⟨χ, AddCircle.continuous_toCircle.comp (continuous_apply i), ?_⟩
  exact fun h => hi (AddCircle.injective_toCircle one_ne_zero h)

end DedekindZetaZeroFree.AdelicSeparation

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Mellin.StrongPairContinuation
section






namespace DedekindZetaZeroFree.Hecke

theorem mellinStrongPairContinuation (P : WeakFEPair ℂ) (hk : P.k = 1)
    (hP : IsStrongFEPair P) :
    Differentiable ℂ P.Λ ∧
    Differentiable ℂ P.symm.Λ ∧
    (∀ s : ℂ, HasMellin P.f s (P.Λ s)) ∧
    (∀ s : ℂ, HasMellin P.g s (P.symm.Λ s)) ∧
    (∀ s : ℂ, P.Λ s = P.ε * P.symm.Λ (1 - s)) := by
  refine ⟨hP.differentiable_Λ, hP.symm.differentiable_Λ, hP.hasMellin,
    hP.symm.hasMellin, ?_⟩
  intro s
  have h := P.functional_equation (1 - s)
  rw [hk, Complex.ofReal_one, sub_sub_cancel, smul_eq_mul] at h
  exact h

end DedekindZetaZeroFree.Hecke

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Mellin.SpectrumRecovery
section






/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
-/

open MeasureTheory Set

namespace DedekindZetaZeroFree.LargeSieve.Vendor

theorem mellin_eq_of_eq_mellinInv (f : ℝ → ℂ) (A : ℂ → ℂ) (c : ℝ) (z : ℂ)
    (hz : z.re = c) (hf : MellinConvergent f z)
    (hA_cont : Continuous (fun t : ℝ => A ((c : ℂ) + (t : ℂ) * Complex.I)))
    (hA_int : Complex.VerticalIntegrable A c MeasureTheory.volume)
    (hInv : ∀ x : ℝ, 0 < x → f x = mellinInv c A x) :
    mellin f z = A z := by
  let q : ℝ → ℂ := fun y => A ((c : ℂ) + 2 * Real.pi * y * Complex.I)
  let g : ℝ → ℂ := fun u => Real.exp (-c * u) • f (Real.exp (-u))
  have hq : MeasureTheory.Integrable q := by
    convert hA_int.comp_mul_right' (show 2 * Real.pi ≠ 0 by positivity) using 1 <;>
      simp [q, Complex.ofReal_mul, mul_comm, mul_left_comm, mul_assoc]
  have hqc : Continuous q := by
    convert hA_cont.comp (show Continuous (fun y : ℝ => 2 * Real.pi * y) by fun_prop) using 1
    funext y
    simp [q, Function.comp_def, Complex.ofReal_mul, mul_comm, mul_left_comm, mul_assoc]
  have hreal : MellinConvergent f (c : ℂ) := by
    have hpow : ContinuousOn (fun x : ℝ => (x : ℂ) ^ ((c : ℂ) - z)) (Set.Ioi 0) :=
      continuousOn_of_forall_continuousAt fun x hx =>
        Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hx.ne')
    have hb : ∀ᵐ x : ℝ ∂MeasureTheory.volume.restrict (Set.Ioi 0),
        ‖(x : ℂ) ^ ((c : ℂ) - z)‖ ≤ 1 := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
      simp [hz]
    have hi := hf.bdd_mul (hpow.aestronglyMeasurable measurableSet_Ioi) hb
    apply hi.congr
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
    simp only [smul_eq_mul]
    rw [← mul_assoc, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne')]
    congr 2
    ring
  have hg : MeasureTheory.Integrable g := by
    have he := (integrable_comp_exp
      (fun x : ℝ => (x : ℂ) ^ ((c : ℂ) - 1) • f x)).mpr hreal
    have heq : (fun u : ℝ => Real.exp u •
        ((Real.exp u : ℂ) ^ ((c : ℂ) - 1) • f (Real.exp u))) =
        (fun u : ℝ => Real.exp (c * u) • f (Real.exp u)) := by
      funext u
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub,
        ← Complex.ofReal_cpow (Real.exp_pos u).le]
      simp only [Complex.real_smul, smul_eq_mul]
      rw [← mul_assoc, ← Complex.ofReal_mul]
      congr 2
      rw [Real.rpow_def_of_pos (Real.exp_pos u), Real.log_exp, ← Real.exp_add]
      congr 1
      ring
    rw [heq] at he
    simpa [g] using he.comp_neg
  have hgeq : g = FourierTransform.fourierInv q := by
    funext u
    have hx := Real.exp_pos (-u)
    have hi := mellinInv_eq_fourierInv c A hx
    rw [← hInv _ hx] at hi
    dsimp [g]
    rw [hi, Real.log_exp, neg_neg]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow hx.le]
    rw [Real.rpow_def_of_pos hx, Real.log_exp]
    simp only [Complex.real_smul, smul_eq_mul]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    rw [show -c * u + -u * -c = 0 by ring]
    simp [q]
  have hFq : MeasureTheory.Integrable (FourierTransform.fourier q) := by
    have hinv : MeasureTheory.Integrable (FourierTransform.fourierInv q) := by rwa [← hgeq]
    have hn := hinv.comp_neg
    simpa only [Real.fourierInv_eq_fourier_neg, neg_neg] using hn
  rw [mellin_eq_fourier, hz]
  change FourierTransform.fourier g (z.im / (2 * Real.pi)) = _
  rw [hgeq, hqc.fourier_fourierInv_eq hq hFq]
  dsimp [q]
  congr 1
  rw [show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_mul,
    mul_div_cancel₀ _ (show 2 * Real.pi ≠ 0 by positivity)]
  rw [← hz]
  exact Complex.re_add_im z

end DedekindZetaZeroFree.LargeSieve.Vendor

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Fourier.BoxCoefficientBounds
section






/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
-/

noncomputable section
open scoped Classical ContDiff
open MeasureTheory

namespace DedekindZetaZeroFree.LargeSieve.Vendor.BoxFourier

def phase (t x : ℝ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (x : ℂ))

def coefficient (H : ℝ × ℝ → ℂ) (t s : ℝ) : ℂ :=
  ∫ x : ℝ, ∫ y : ℝ, H (x, y) * phase (-t) x * phase (-s) y

def mixedDeriv (i j : ℕ) (H : ℝ × ℝ → ℂ) (x y : ℝ) : ℂ :=
  iteratedDeriv i (fun u : ℝ => iteratedDeriv j (fun v : ℝ => H (u, v)) y) x

def boxJet (R : ℝ) (H : ℝ × ℝ → ℂ) : ℝ :=
  ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3,
    sSup {v : ℝ | ∃ x ∈ Set.Icc (-R) R, ∃ y ∈ Set.Icc (-R) R,
      v = ‖mixedDeriv i j H x y‖}

open scoped FourierTransform SchwartzMap
open LineDeriv
set_option maxHeartbeats 800000

abbrev P := WithLp 2 (ℝ × ℝ)
def e : P ≃L[ℝ] ℝ × ℝ := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ
def ax : P := e.symm (1,0)
def ay : P := e.symm (0,1)
def dx (f : 𝓢(P,ℂ)) := ∂_{ax} f
def dy (f : 𝓢(P,ℂ)) := ∂_{ay} f
private lemma dx_eval (f : 𝓢(P,ℂ)) (x y : ℝ) : dx f (e.symm (x,y)) = deriv (fun u => f (e.symm (u,y))) x := by
  rw [dx, SchwartzMap.lineDerivOp_apply]
  unfold lineDeriv
  have hh : (fun t : ℝ => f (e.symm (x,y) + t • ax)) = (fun t => f (e.symm (t+x,y))) := by
    ext t
    congr 1
    apply e.injective
    simp [ax, e, map_add, map_smul]
    ring
  rw [hh]
  simpa only [zero_add] using deriv_comp_add_const (fun u => f (e.symm (u,y))) x 0
private lemma dy_eval (f : 𝓢(P,ℂ)) (x y : ℝ) : dy f (e.symm (x,y)) = deriv (fun u => f (e.symm (x,u))) y := by
  rw [dy, SchwartzMap.lineDerivOp_apply]
  unfold lineDeriv
  have hh : (fun t : ℝ => f (e.symm (x,y) + t • ay)) = (fun t => f (e.symm (x,t+y))) := by
    ext t
    congr 1
    apply e.injective
    simp [ay, e, map_add, map_smul]
    ring
  rw [hh]
  simpa only [zero_add] using deriv_comp_add_const (fun u => f (e.symm (x,u))) y 0
def md (i j : ℕ) (f : 𝓢(P,ℂ)) : 𝓢(P,ℂ) := dx^[i] (dy^[j] f)
private lemma dxn_eval (i : ℕ) (f : 𝓢(P,ℂ)) (x y : ℝ) : (dx^[i] f) (e.symm (x,y)) = iteratedDeriv i (fun u => f (e.symm (u,y))) x := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', dx_eval, iteratedDeriv_succ]
    congr 1
    ext u
    exact ih u
private lemma dyn_eval (j : ℕ) (f : 𝓢(P,ℂ)) (x y : ℝ) : (dy^[j] f) (e.symm (x,y)) = iteratedDeriv j (fun u => f (e.symm (x,u))) y := by
  induction j generalizing y with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', dy_eval, iteratedDeriv_succ]
    congr 1
    ext u
    exact ih u
private lemma md_eval (i j : ℕ) (f : 𝓢(P,ℂ)) (x y : ℝ) : md i j f (e.symm (x,y)) = mixedDeriv i j (fun p => f (e.symm p)) x y := by
  rw [md, dxn_eval]
  unfold mixedDeriv
  congr 2
  ext u
  exact dyn_eval j f u y
private lemma fourier_dx (f : 𝓢(P,ℂ)) (t s : ℝ) : 𝓕 (dx f) (e.symm (t,s)) = (2 * Real.pi * Complex.I * (t : ℂ)) * 𝓕 f (e.symm (t,s)) := by
  rw [dx, SchwartzMap.fourier_lineDerivOp_eq]
  have hh : (inner ℝ · ax).HasTemperateGrowth := by fun_prop
  change (2 * Real.pi * Complex.I) • (SchwartzMap.smulLeftCLM ℂ (inner ℝ · ax) (𝓕 f) (e.symm (t,s))) = _
  rw [SchwartzMap.smulLeftCLM_apply_apply hh]
  simp [ax, e, WithLp.prod_inner_apply, Real.inner_apply, smul_eq_mul]
  ring
private lemma fourier_dy (f : 𝓢(P,ℂ)) (t s : ℝ) : 𝓕 (dy f) (e.symm (t,s)) = (2 * Real.pi * Complex.I * (s : ℂ)) * 𝓕 f (e.symm (t,s)) := by
  rw [dy, SchwartzMap.fourier_lineDerivOp_eq]
  have hh : (inner ℝ · ay).HasTemperateGrowth := by fun_prop
  change (2 * Real.pi * Complex.I) • (SchwartzMap.smulLeftCLM ℂ (inner ℝ · ay) (𝓕 f) (e.symm (t,s))) = _
  rw [SchwartzMap.smulLeftCLM_apply_apply hh]
  simp [ay, e, WithLp.prod_inner_apply, Real.inner_apply, smul_eq_mul]
  ring
private lemma fourier_dxn (i : ℕ) (f : 𝓢(P,ℂ)) (t s : ℝ) : 𝓕 (dx^[i] f) (e.symm (t,s)) = (2 * Real.pi * Complex.I * (t : ℂ))^i * 𝓕 f (e.symm (t,s)) := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', fourier_dx, ih]; ring
private lemma fourier_dyn (j : ℕ) (f : 𝓢(P,ℂ)) (t s : ℝ) : 𝓕 (dy^[j] f) (e.symm (t,s)) = (2 * Real.pi * Complex.I * (s : ℂ))^j * 𝓕 f (e.symm (t,s)) := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', fourier_dy, ih]; ring
private lemma fourier_md (i j : ℕ) (f : 𝓢(P,ℂ)) (t s : ℝ) : 𝓕 (md i j f) (e.symm (t,s)) = (2 * Real.pi * Complex.I * (t : ℂ))^i * (2 * Real.pi * Complex.I * (s : ℂ))^j * 𝓕 f (e.symm (t,s)) := by
  rw [md, fourier_dxn, fourier_dyn]
  ring
private lemma md_support (i j : ℕ) (f : 𝓢(P,ℂ)) : tsupport (md i j f) ⊆ tsupport f := by
  have hx (i : ℕ) (g : 𝓢(P,ℂ)) : tsupport (dx^[i] g) ⊆ tsupport g := by
    induction i with
    | zero => exact Set.Subset.rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', dx]
      exact (SchwartzMap.tsupport_lineDerivOp_subset ax _).trans ih
  have hy (j : ℕ) : tsupport (dy^[j] f) ⊆ tsupport f := by
    induction j with
    | zero => exact Set.Subset.rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', dy]
      exact (SchwartzMap.tsupport_lineDerivOp_subset ay _).trans ih
  exact (hx i _).trans (hy j)
def box (R : ℝ) : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.Icc (-R) R
def supjet (R : ℝ) (i j : ℕ) (f : 𝓢(P,ℂ)) : ℝ := sSup ((fun p : ℝ × ℝ => ‖md i j f (e.symm p)‖) '' box R)
private lemma sj_nonneg (R : ℝ) (hR : 0 < R) (i j : ℕ) (f : 𝓢(P,ℂ)) : 0 ≤ supjet R i j f := by
  have hc : IsCompact ((fun p : ℝ × ℝ => ‖md i j f (e.symm p)‖) '' box R) := by
    apply (isCompact_Icc.prod isCompact_Icc).image
    exact ((md i j f).continuous.comp e.symm.continuous).norm
  have hm : (0,0) ∈ box R := by dsimp [box]; constructor <;> constructor <;> linarith
  exact (norm_nonneg _).trans (le_csSup hc.bddAbove ⟨(0,0), hm, rfl⟩)
private lemma sj_le (R : ℝ) (i j : ℕ) (f : 𝓢(P,ℂ)) (x y : ℝ) (hp : (x,y) ∈ box R) : ‖md i j f (e.symm (x,y))‖ ≤ supjet R i j f := by
  apply le_csSup (s := (fun p : ℝ × ℝ => ‖md i j f (e.symm p)‖) '' box R) _ ⟨(x,y), hp, rfl⟩
  exact ((isCompact_Icc.prod isCompact_Icc).image (((md i j f).continuous.comp e.symm.continuous).norm)).bddAbove
private lemma fourier_sup_bound (R : ℝ) (hR : 0 < R) (f : 𝓢(P,ℂ))
    (hs : tsupport f ⊆ e ⁻¹' box R) (i j : ℕ) (t s : ℝ) :
    ‖𝓕 (md i j f) (e.symm (t,s))‖ ≤ supjet R i j f * (2 * R)^2 := by
  let g := md i j f
  have he : MeasurePreserving (e : P → ℝ × ℝ) volume (volume.prod volume) := WithLp.volume_preserving_ofLp ℝ ℝ
  have hmass : volume (e ⁻¹' box R) = ENNReal.ofReal (2 * R)^2 := by
    rw [he.measure_preimage (show NullMeasurableSet (box R) (volume.prod volume) from (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet)]
    change (volume.prod volume) (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) = _
    rw [Measure.prod_prod, Real.volume_Icc]
    simp only [sub_neg_eq_add, ← two_mul, pow_two]
  have hmassr : volume.real (e ⁻¹' box R) = (2 * R)^2 := by
    rw [measureReal_def, hmass, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
  have hzero : ∀ p ∉ e ⁻¹' box R, ‖g p‖ = 0 := by
    intro p hp
    rw [show g p = 0 from image_eq_zero_of_notMem_tsupport (fun h => hp (hs (md_support i j f h))), norm_zero]
  have hnorm : ∫ p : P, ‖g p‖ = ∫ p in e ⁻¹' box R, ‖g p‖ := by
    rw [← integral_indicator (show MeasurableSet (e ⁻¹' box R) from (measurableSet_Icc.prod measurableSet_Icc).preimage e.continuous.measurable)]
    congr 1
    ext p
    by_cases hp : p ∈ e ⁻¹' box R
    · simp [hp]
    · simp [hp, hzero p hp]
  calc
    ‖𝓕 g (e.symm (t,s))‖ ≤ ∫ p : P, ‖g p‖ := VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
    _ = ∫ p in e ⁻¹' box R, ‖g p‖ := hnorm
    _ ≤ supjet R i j f * (2 * R)^2 := by
      have hb : ‖∫ p in e ⁻¹' box R, ‖g p‖‖ ≤ supjet R i j f * volume.real (e ⁻¹' box R) := by
        apply norm_setIntegral_le_of_norm_le_const (by rw [hmass]; exact ENNReal.pow_lt_top (ENNReal.ofReal_lt_top) )
        intro p hp
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        have hn := sj_le R i j f (e p).1 (e p).2 hp
        simpa only [Prod.eta, e.symm_apply_apply] using hn
      rw [hmassr, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))] at hb
      exact hb
private lemma weighted_sup_bound (R : ℝ) (hR : 0 < R) (f : 𝓢(P,ℂ))
    (hs : tsupport f ⊆ e ⁻¹' box R) (i j : ℕ) (t s : ℝ) :
    |t|^i * |s|^j * ‖𝓕 f (e.symm (t,s))‖ ≤ supjet R i j f * (2 * R)^2 := by
  have ha : 1 ≤ 2 * Real.pi := by have := Real.two_le_pi; linarith
  have hnorm (u : ℝ) : ‖(2 * Real.pi * Complex.I * (u : ℂ))‖ = (2 * Real.pi) * |u| := by
    simp [norm_mul, Complex.norm_real, abs_of_pos Real.pi_pos]
  have hn := fourier_sup_bound R hR f hs i j t s
  rw [fourier_md, norm_mul, norm_mul, norm_pow, norm_pow, hnorm, hnorm] at hn
  calc
    |t|^i * |s|^j * ‖𝓕 f (e.symm (t,s))‖ ≤ ((2 * Real.pi) * |t|)^i * ((2 * Real.pi) * |s|)^j * ‖𝓕 f (e.symm (t,s))‖ := by
      gcongr
      · exact le_mul_of_one_le_left (abs_nonneg t) ha
      · exact le_mul_of_one_le_left (abs_nonneg s) ha
    _ ≤ _ := hn
private lemma supjet_le_sum (R : ℝ) (hR : 0 < R) (f : 𝓢(P,ℂ)) (i j : ℕ) (hi : i < 3) (hj : j < 3) :
    supjet R i j f ≤ ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, supjet R i j f := by
  apply (Finset.single_le_sum (fun j _ => sj_nonneg R hR i j f) (Finset.mem_range.mpr hj)).trans
  apply Finset.single_le_sum _ (Finset.mem_range.mpr hi)
  intro k hk
  exact Finset.sum_nonneg (fun j _ => sj_nonneg R hR k j f)
private lemma weighted_bound (R : ℝ) (hR : 0 < R) (f : 𝓢(P,ℂ))
    (hs : tsupport f ⊆ e ⁻¹' box R) (t s : ℝ) :
    (1+t^2)*(1+s^2)*‖𝓕 f (e.symm (t,s))‖ ≤ 4 * (2 * R)^2 * (∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, supjet R i j f) := by
  have hh (i j : ℕ) (hi : i < 3) (hj : j < 3) :=
    (weighted_sup_bound R hR f hs i j t s).trans (mul_le_mul_of_nonneg_right (supjet_le_sum R hR f i j hi hj) (sq_nonneg (2*R)))
  have h00 := hh 0 0 (by decide) (by decide)
  have h20 := hh 2 0 (by decide) (by decide)
  have h02 := hh 0 2 (by decide) (by decide)
  have h22 := hh 2 2 (by decide) (by decide)
  simp only [pow_zero, sq_abs, one_mul, mul_one] at h00 h20 h02 h22
  nlinarith [h00, h20, h02, h22]

def lifted (H : ℝ × ℝ → ℂ) : P → ℂ := fun p => H p.ofLp
def sm (H : ℝ × ℝ → ℂ) (hH : ContDiff ℝ ∞ H) (hc : HasCompactSupport H) : 𝓢(P,ℂ) :=
  (hc.comp_homeomorph e.toHomeomorph).toSchwartzMap (hH.comp e.contDiff)
private lemma np (t x : ℝ) : ‖phase t x‖ = 1 := by
  rw [phase, Complex.norm_exp]
  simp
private lemma kernel (p q : P) :
    Complex.exp (↑(-2 * Real.pi * inner ℝ p q) * Complex.I) =
      phase (-q.ofLp.1) p.ofLp.1 * phase (-q.ofLp.2) p.ofLp.2 := by
  simp only [phase, ← Complex.exp_add]
  congr 1
  simp only [WithLp.prod_inner_apply, Real.inner_apply]
  push_cast
  ring
private lemma coef (H : ℝ × ℝ → ℂ) (hH : ContDiff ℝ ∞ H)
    (hc : HasCompactSupport H) (t s : ℝ) :
    coefficient H t s = 𝓕 (lifted H) ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm (t,s)) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ
  have he : MeasurePreserving (e : P → ℝ × ℝ) volume (volume.prod volume) :=
    WithLp.volume_preserving_ofLp ℝ ℝ
  have hi : Integrable (fun p : ℝ × ℝ => H p * phase (-t) p.1 * phase (-s) p.2)
      (volume.prod volume) := by
    refine Integrable.mono' (hH.continuous.integrable_of_hasCompactSupport hc).norm ?_ ?_
    · apply Continuous.aestronglyMeasurable
      dsimp [phase]
      fun_prop
    · filter_upwards with p
      simp only [norm_mul, np, mul_one, le_refl]
  rw [Real.fourier_eq']
  simp_rw [kernel]
  simp only [smul_eq_mul]
  change coefficient H t s = ∫ p : P, (phase (-t) p.ofLp.1 * phase (-s) p.ofLp.2) * H p.ofLp
  rw [show (∫ p : P, (phase (-t) p.ofLp.1 * phase (-s) p.ofLp.2) * H p.ofLp) =
      ∫ p : P, (fun q : ℝ × ℝ => H q * phase (-t) q.1 * phase (-s) q.2) (e p) by
    apply integral_congr_ae
    filter_upwards with p
    change phase (-t) p.ofLp.1 * phase (-s) p.ofLp.2 * H p.ofLp =
      H p.ofLp * phase (-t) p.ofLp.1 * phase (-s) p.ofLp.2
    ring]
  rw [he.integral_comp e.toHomeomorph.measurableEmbedding (fun q => H q * phase (-t) q.1 * phase (-s) q.2), integral_prod _ hi]
  rfl
private lemma finish (R : ℝ) (hR : 0 < R) (H : ℝ × ℝ → ℂ)
    (hH : ContDiff ℝ ∞ H) (hs : Function.support H ⊆ box R) (t s : ℝ) :
    (1+t^2)*(1+s^2)*‖coefficient H t s‖ ≤ 4 * (2 * R)^2 * boxJet R H := by
  have hclosed : IsClosed (box R) := isClosed_Icc.prod isClosed_Icc
  have hts : tsupport H ⊆ box R := closure_minimal hs hclosed
  have hc : HasCompactSupport H := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_closure hts
  let f := sm H hH hc
  have hf : ∀ p : P, f p = H (e p) := fun _ => rfl
  have hsf : tsupport f ⊆ e ⁻¹' box R := by
    apply closure_minimal _ (hclosed.preimage e.continuous)
    intro p hp
    apply hs
    exact hp
  have hjet : (∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, supjet R i j f) = boxJet R H := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    unfold supjet
    apply congrArg sSup
    ext v
    constructor
    · rintro ⟨⟨x,y⟩, hxy, rfl⟩
      refine ⟨x, hxy.1, y, hxy.2, ?_⟩
      dsimp only
      rw [md_eval]
      have heq : (fun p => f (e.symm p)) = H := by ext p; rw [hf, e.apply_symm_apply]
      rw [heq]
    · rintro ⟨x,hx,y,hy,rfl⟩
      refine ⟨(x,y), ⟨hx,hy⟩, ?_⟩
      dsimp only
      rw [md_eval]
      have heq : (fun p => f (e.symm p)) = H := by ext p; rw [hf, e.apply_symm_apply]
      rw [heq]
  have hh := weighted_bound R hR f hsf t s
  rw [hjet] at hh
  rw [coef H hH hc]
  exact hh

theorem coefficient_box_bound (R : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ × ℝ → ℂ,
      ContDiff ℝ ∞ H →
      Function.support H ⊆ Set.Icc (-R) R ×ˢ Set.Icc (-R) R →
      ∀ t s : ℝ,
        (1 + t ^ 2) * (1 + s ^ 2) * ‖coefficient H t s‖ ≤ C * boxJet R H := by
  refine ⟨4 * (2 * R)^2, by positivity, ?_⟩
  intro H hH hs t s
  exact finish R hR H hH hs t s

end DedekindZetaZeroFree.LargeSieve.Vendor.BoxFourier

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Fourier.SchwartzProductFrequencySupport
section






open Metric MeasureTheory
open scoped FourierTransform Convolution

namespace DedekindZetaZeroFree

private lemma fourier_fourier_apply_neg {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (f : SchwartzMap W ℂ) (x : W) :
    ((𝓕 (𝓕 f) : SchwartzMap W ℂ) : W → ℂ) x = f (-x) := by
  have h := Continuous.fourierInv_fourier_eq f.continuous f.integrable (𝓕 f).integrable
  have hx := congrFun h (-x)
  rw [Real.fourierInv_eq_fourier_neg] at hx
  simpa only [SchwartzMap.fourier_coe, neg_neg] using hx

private lemma schwartz_pairing_fourier_eq_convolution {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (f g : SchwartzMap W ℂ) :
    (𝓕 (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g) : SchwartzMap W ℂ)
      = SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (𝓕 f) (𝓕 g) := by
  have hA : (𝓕 (𝓕 (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g)) : SchwartzMap W ℂ)
      = 𝓕 (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (𝓕 f) (𝓕 g)) := by
    ext x
    rw [SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply]
    rw [fourier_fourier_apply_neg, fourier_fourier_apply_neg]
    rw [fourier_fourier_apply_neg, SchwartzMap.pairing_apply_apply]
  have h2 := congrArg (fun (h : SchwartzMap W ℂ) => (𝓕⁻ h : SchwartzMap W ℂ)) hA
  simpa using h2

theorem schwartz_product_fourier_tsupport_subset_closedBall
    (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (f g : SchwartzMap W ℂ) (R Q : ℝ) (hR : 0 ≤ R) (hQ : 0 ≤ Q)
    (hf : tsupport ((𝓕 f : SchwartzMap W ℂ) : W → ℂ) ⊆ closedBall (0 : W) R)
    (hg : tsupport ((𝓕 g : SchwartzMap W ℂ) : W → ℂ) ⊆ closedBall (0 : W) Q) :
    tsupport ((𝓕 (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g) :
      SchwartzMap W ℂ) : W → ℂ) ⊆ closedBall (0 : W) (R + Q) := by
  have hfun : ((𝓕 (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g) : SchwartzMap W ℂ) :
        W → ℂ)
      = fun x => (((𝓕 f : SchwartzMap W ℂ) : W → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ]
                    ((𝓕 g : SchwartzMap W ℂ) : W → ℂ)) x := by
    rw [schwartz_pairing_fourier_eq_convolution]
    ext x
    exact SchwartzMap.convolution_apply (ContinuousLinearMap.mul ℂ ℂ) (𝓕 f) (𝓕 g) x
  have hsupp : Function.support ((𝓕 (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g) :
        SchwartzMap W ℂ) : W → ℂ) ⊆ closedBall (0 : W) (R + Q) := by
    rw [hfun]
    refine (MeasureTheory.support_convolution_subset (L := ContinuousLinearMap.mul ℂ ℂ)
      (f := ((𝓕 f : SchwartzMap W ℂ) : W → ℂ))
      (g := ((𝓕 g : SchwartzMap W ℂ) : W → ℂ))).trans ?_
    refine (Set.add_subset_add ((subset_tsupport _).trans hf)
      ((subset_tsupport _).trans hg)).trans ?_
    intro x hx
    rcases hx with ⟨a, ha, b, hb, rfl⟩
    simp only [mem_closedBall, dist_eq_norm, sub_zero] at ha hb ⊢
    exact (norm_add_le a b).trans (add_le_add ha hb)
  exact closure_minimal hsupp isClosed_closedBall

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Mellin.ComplexAngularLogSchwartzKernel
section







section

namespace DedekindZetaZeroFree.ProbeSheetLogDensityRegularity.Angular
noncomputable section
open MeasureTheory

def circleAverage (g : ℂ → ℂ) (t : ℝ) : ℂ :=
  ∫ θ : ℝ in Set.Icc 0 (2 * Real.pi),
    g ((Real.exp (t / 2) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))

def weightedCircleAverage (g : ℂ → ℂ) (σ t : ℝ) : ℂ :=
  ((Real.exp (σ * t) : ℂ) / 2) * circleAverage g t

def rawEulerOp (h : SchwartzMap ℂ ℂ) : SchwartzMap ℂ ℂ :=
  (1 / 2 : ℝ) • SchwartzMap.bilinLeftCLM
    (ContinuousLinearMap.apply (E' := ℂ) ℝ ℂ).flip
    (Function.HasTemperateGrowth.id') (SchwartzMap.fderivCLM ℝ ℂ ℂ h)

@[simp] theorem rawEulerOp_apply (h : SchwartzMap ℂ ℂ) (z : ℂ) :
    rawEulerOp h z = (1 / 2 : ℝ) • fderiv ℝ h z z := rfl

def angPoint (a : ℝ) : ℂ := Complex.exp ((a : ℂ) * Complex.I)

private theorem continuous_angPoint : Continuous angPoint := by
  unfold angPoint; fun_prop

private theorem continuous_flow (h : SchwartzMap ℂ ℂ) (x : ℝ) :
    Continuous (fun a : ℝ => h (Real.exp (x / 2) • angPoint a)) :=
  h.continuous.comp
    ((continuous_const : Continuous (fun _ : ℝ => Real.exp (x / 2))).smul continuous_angPoint)

private theorem hasDerivAt_flow (h : SchwartzMap ℂ ℂ) (y : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => h (Real.exp (s / 2) • y))
      (rawEulerOp h (Real.exp (t / 2) • y)) t := by
  have hz : HasDerivAt (fun s : ℝ => Real.exp (s / 2)) (Real.exp (t / 2) / 2) t := by
    have h1 : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) t := by
      simpa using (hasDerivAt_id t).div_const 2
    simpa only [div_eq_mul_inv, one_mul] using h1.exp
  have hinner : HasDerivAt (fun s : ℝ => Real.exp (s / 2) • y)
      ((Real.exp (t / 2) / 2) • y) t := hz.smul_const y
  have houter : HasFDerivAt (fun z : ℂ => h z) (fderiv ℝ h (Real.exp (t / 2) • y))
      (Real.exp (t / 2) • y) := h.hasFDerivAt _
  have hcomp := houter.comp_hasDerivAt t hinner
  have hkey : fderiv ℝ h (Real.exp (t / 2) • y) ((Real.exp (t / 2) / 2) • y)
      = rawEulerOp h (Real.exp (t / 2) • y) := by
    have hsplit : (Real.exp (t / 2) / 2) • y = (1 / 2 : ℝ) • (Real.exp (t / 2) • y) := by
      rw [smul_smul]; congr 1; ring
    rw [hsplit, map_smul, rawEulerOp_apply]
  simpa only [Function.comp_def, hkey] using hcomp

private theorem hasDerivAt_circleAverage (h : SchwartzMap ℂ ℂ) (t : ℝ) :
    HasDerivAt (circleAverage h) (circleAverage (rawEulerOp h) t) t := by
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Icc 0 (2 * Real.pi)))
    (F := fun x a => h (Real.exp (x / 2) • angPoint a))
    (F' := fun x a => rawEulerOp h (Real.exp (x / 2) • angPoint a))
    (s := Metric.ball t 1) (x₀ := t)
    (bound := fun _ => SchwartzMap.seminorm ℝ 0 0 (rawEulerOp h))
    (Metric.ball_mem_nhds t one_pos)
    (Filter.Eventually.of_forall fun x => (continuous_flow h x).aestronglyMeasurable)
    (Integrable.of_bound (continuous_flow h t).aestronglyMeasurable _
      (Filter.Eventually.of_forall fun a => SchwartzMap.norm_le_seminorm ℝ h _))
    ((continuous_flow (rawEulerOp h) t).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun a x _ =>
      SchwartzMap.norm_le_seminorm ℝ (rawEulerOp h) _)
    (integrable_const _)
    (Filter.Eventually.of_forall fun a x _ => hasDerivAt_flow h (angPoint a) x)
  obtain ⟨-, hderiv⟩ := hmain
  have hfun : (fun n : ℝ => ∫ a, h (Real.exp (n / 2) • angPoint a)
      ∂(volume.restrict (Set.Icc 0 (2 * Real.pi)))) = circleAverage h := by
    funext n
    simp only [circleAverage, angPoint, Complex.real_smul]
  have hder : (∫ a, rawEulerOp h (Real.exp (t / 2) • angPoint a)
      ∂(volume.restrict (Set.Icc 0 (2 * Real.pi)))) = circleAverage (rawEulerOp h) t := by
    simp only [circleAverage, angPoint, Complex.real_smul]
  rw [hfun, hder] at hderiv
  exact hderiv

theorem circleAverage_contDiff_iteratedDeriv (g : SchwartzMap ℂ ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (circleAverage g) ∧
      ∀ (n : ℕ) (t : ℝ),
        iteratedDeriv n (circleAverage g) t =
          circleAverage (rawEulerOp^[n] g) t := by
  have hiter : ∀ n : ℕ,
      iteratedDeriv n (circleAverage g) = circleAverage (rawEulerOp^[n] g) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      funext t
      rw [Function.iterate_succ_apply']
      exact (hasDerivAt_circleAverage (rawEulerOp^[n] g) t).deriv
  have hdiff : ∀ h : SchwartzMap ℂ ℂ, Differentiable ℝ (circleAverage h) :=
    fun h _ => (hasDerivAt_circleAverage h _).differentiableAt
  have hcont : ∀ h : SchwartzMap ℂ ℂ, Continuous (circleAverage h) :=
    fun h => (hdiff h).continuous
  refine ⟨?_, fun n t => congr_fun (hiter n) t⟩
  rw [contDiff_infty]
  intro n
  rw [contDiff_nat_iff_iteratedDeriv]
  exact ⟨fun m _ => by rw [hiter m]; exact hcont _,
    fun m _ => by rw [hiter m]; exact hdiff _⟩

end
end DedekindZetaZeroFree.ProbeSheetLogDensityRegularity.Angular

end

section
namespace DedekindZetaZeroFree.ProbeSheetLogDensityRegularity.Angular
noncomputable section
open MeasureTheory

private theorem circleAverage_integrable (h : SchwartzMap ℂ ℂ) (t : ℝ) :
    Integrable (fun θ : ℝ => h ((Real.exp (t / 2) : ℂ) *
      Complex.exp ((θ : ℂ) * Complex.I))) (volume.restrict (Set.Icc 0 (2 * Real.pi))) := by
  apply Integrable.of_bound (C := SchwartzMap.seminorm ℝ 0 0 h)
  · apply Continuous.aestronglyMeasurable
    exact h.continuous.comp (by fun_prop)
  · exact Filter.Eventually.of_forall fun θ => SchwartzMap.norm_le_seminorm ℝ h _

private theorem circleAverage_linear (h : SchwartzMap ℂ ℂ) (σ t : ℝ) :
    circleAverage ((σ : ℂ) • h + rawEulerOp h) t =
      (σ : ℂ) * circleAverage h t + circleAverage (rawEulerOp h) t := by
  simp only [circleAverage, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [integral_add ((circleAverage_integrable h t).const_mul _) (circleAverage_integrable _ t),
    integral_const_mul]

private theorem weighted_hasDerivAt (h : SchwartzMap ℂ ℂ) (σ t : ℝ) :
    HasDerivAt (weightedCircleAverage h σ)
      (weightedCircleAverage ((σ : ℂ) • h + rawEulerOp h) σ t) t := by
  have hc := circleAverage_contDiff_iteratedDeriv h
  have hd : HasDerivAt (circleAverage h) (circleAverage (rawEulerOp h) t) t := by
    have he := hc.2 1 t
    simp only [iteratedDeriv_one, Function.iterate_one] at he
    rw [← he]
    exact (hc.1.differentiable (by simp)).differentiableAt.hasDerivAt
  have he : HasDerivAt (fun s : ℝ => (Real.exp (σ * s) : ℂ) / 2)
      ((σ : ℂ) * (Real.exp (σ * t) : ℂ) / 2) t := by
    convert (((hasDerivAt_id t).const_mul σ).exp.ofReal_comp).div_const (2 : ℂ) using 1 <;>
      simp [mul_comm]
  convert he.mul hd using 1
  · rfl
  · rw [weightedCircleAverage, circleAverage_linear]
    ring

private theorem weighted_iterate (h : SchwartzMap ℂ ℂ) (σ : ℝ) (n : ℕ) :
    iteratedDeriv n (weightedCircleAverage h σ) =
      weightedCircleAverage ((fun h : SchwartzMap ℂ ℂ => (σ : ℂ) • h + rawEulerOp h)^[n] h) σ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    rw [Function.iterate_succ_apply']
    exact (weighted_hasDerivAt _ σ t).deriv

private theorem polynomial_exp_bound (k : ℕ) (b : ℝ) (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → x ^ k * Real.exp (-b * x) ≤ C := by
  refine ⟨(k.factorial : ℝ) / b ^ k, by positivity, ?_⟩
  intro x hx
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have he := Real.pow_div_factorial_le_exp (b * x) (mul_nonneg hb.le hx) k
  have he' : b ^ k * x ^ k ≤ Real.exp (b * x) * (k.factorial : ℝ) := by
    simpa only [mul_pow] using (div_le_iff₀ hf).mp he
  apply (le_div_iff₀ (pow_pos hb k)).mpr
  calc
    x ^ k * Real.exp (-b * x) * b ^ k =
        (b ^ k * x ^ k) * Real.exp (-(b * x)) := by ring
    _ ≤ (Real.exp (b * x) * (k.factorial : ℝ)) * Real.exp (-(b * x)) :=
      mul_le_mul_of_nonneg_right he' (Real.exp_pos _).le
    _ = k.factorial := by rw [mul_right_comm, ← Real.exp_add]; simp

private theorem weighted_norm_bound (h : SchwartzMap ℂ ℂ) (σ t : ℝ) (m : ℕ) :
    ‖weightedCircleAverage h σ t‖ ≤
      (SchwartzMap.seminorm ℝ m 0 h *
        (volume.restrict (Set.Icc 0 (2 * Real.pi))).real Set.univ / 2) *
          Real.exp ((σ - (m : ℝ) / 2) * t) := by
  have hp : ∀ θ : ℝ, ‖h ((Real.exp (t / 2) : ℂ) *
      Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
        SchwartzMap.seminorm ℝ m 0 h * Real.exp (-((m : ℝ) * (t / 2))) := by
    intro θ
    have hn : ‖(Real.exp (t / 2) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ =
        Real.exp (t / 2) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      simp only [Complex.norm_exp_ofReal_mul_I, mul_one]
    have hs := SchwartzMap.norm_pow_mul_le_seminorm ℝ h m
      ((Real.exp (t / 2) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
    rw [hn, ← Real.exp_nat_mul] at hs
    have ht := mul_le_mul_of_nonneg_left hs (Real.exp_pos (-((m : ℝ) * (t / 2)))).le
    have hc : Real.exp (-((m : ℝ) * (t / 2))) * Real.exp ((m : ℝ) * (t / 2)) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc
      ‖h ((Real.exp (t / 2) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ =
          Real.exp (-((m : ℝ) * (t / 2))) *
            (Real.exp ((m : ℝ) * (t / 2)) *
              ‖h ((Real.exp (t / 2) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) := by
        rw [← mul_assoc, hc, one_mul]
      _ ≤ _ := by simpa only [mul_comm (Real.exp (-((m : ℝ) * (t / 2))))] using ht
  have hi := norm_integral_le_of_norm_le_const
    (μ := volume.restrict (Set.Icc 0 (2 * Real.pi))) (Filter.Eventually.of_forall hp)
  change ‖circleAverage h t‖ ≤ _ at hi
  rw [weightedCircleAverage, norm_mul, norm_div]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_ofNat]
  calc
    Real.exp (σ * t) / 2 * ‖circleAverage h t‖ ≤
        Real.exp (σ * t) / 2 *
          (SchwartzMap.seminorm ℝ m 0 h * Real.exp (-((m : ℝ) * (t / 2))) *
            (volume.restrict (Set.Icc 0 (2 * Real.pi))).real Set.univ) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by
      have he : Real.exp (σ * t) * Real.exp (-((m : ℝ) * (t / 2))) =
          Real.exp ((σ - (m : ℝ) / 2) * t) := by rw [← Real.exp_add]; congr 1; ring
      calc
        _ = (SchwartzMap.seminorm ℝ m 0 h *
          (volume.restrict (Set.Icc 0 (2 * Real.pi))).real Set.univ / 2) *
          (Real.exp (σ * t) * Real.exp (-((m : ℝ) * (t / 2)))) := by ring
        _ = _ := by rw [he]

theorem weightedCircleAverage_iteratedDeriv_decay (g : SchwartzMap ℂ ℂ)
    (σ : ℝ) (hσ : 0 < σ) :
    ∀ (k n : ℕ), ∃ C : ℝ, ∀ t : ℝ,
      ‖t‖ ^ k * ‖iteratedDeriv n (weightedCircleAverage g σ) t‖ ≤ C := by
  intro k n
  rw [weighted_iterate]
  generalize (fun h : SchwartzMap ℂ ℂ => (σ : ℂ) • h + rawEulerOp h)^[n] g = h
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * σ)
  have hb : 0 < (m : ℝ) / 2 - σ := by linarith
  obtain ⟨C₁, hC₁, hp₁⟩ := polynomial_exp_bound k σ hσ
  obtain ⟨C₂, hC₂, hp₂⟩ := polynomial_exp_bound k ((m : ℝ) / 2 - σ) hb
  let V := (volume.restrict (Set.Icc 0 (2 * Real.pi))).real Set.univ
  let A := SchwartzMap.seminorm ℝ 0 0 h * V / 2
  let B := SchwartzMap.seminorm ℝ m 0 h * V / 2
  have hA : 0 ≤ A := by dsimp [A, V]; positivity
  have hB : 0 ≤ B := by dsimp [B, V]; positivity
  refine ⟨A * C₁ + B * C₂, fun t => ?_⟩
  by_cases ht : 0 ≤ t
  · have he := weighted_norm_bound h σ t m
    have hp := hp₂ t ht
    rw [Real.norm_of_nonneg ht]
    calc
      t ^ k * ‖weightedCircleAverage h σ t‖ ≤
          t ^ k * (B * Real.exp ((σ - (m : ℝ) / 2) * t)) :=
        mul_le_mul_of_nonneg_left he (pow_nonneg ht k)
      _ = B * (t ^ k * Real.exp (-((m : ℝ) / 2 - σ) * t)) := by
        rw [show (σ - (m : ℝ) / 2) * t = -((m : ℝ) / 2 - σ) * t by ring]
        ring
      _ ≤ B * C₂ := mul_le_mul_of_nonneg_left hp hB
      _ ≤ A * C₁ + B * C₂ := le_add_of_nonneg_left (mul_nonneg hA hC₁)
  · have ht' : t ≤ 0 := le_of_not_ge ht
    have he := weighted_norm_bound h σ t 0
    simp only [Nat.cast_zero, zero_div, sub_zero] at he
    have hp := hp₁ (-t) (neg_nonneg.mpr ht')
    rw [Real.norm_of_nonpos ht']
    calc
      (-t) ^ k * ‖weightedCircleAverage h σ t‖ ≤
          (-t) ^ k * (A * Real.exp (σ * t)) :=
        mul_le_mul_of_nonneg_left he (pow_nonneg (neg_nonneg.mpr ht') k)
      _ = A * ((-t) ^ k * Real.exp (-σ * (-t))) := by rw [neg_mul_neg]; ring
      _ ≤ A * C₁ := mul_le_mul_of_nonneg_left hp hA
      _ ≤ A * C₁ + B * C₂ := le_add_of_nonneg_right (mul_nonneg hB hC₂)

end
end DedekindZetaZeroFree.ProbeSheetLogDensityRegularity.Angular

end

section

namespace DedekindZetaZeroFree.ProbeSheetLogDensityRegularity
noncomputable section
open MeasureTheory

def rawComplexAngularLogKernel (g : ℂ → ℂ) (σ t : ℝ) : ℂ :=
  ((Real.exp (σ * t) : ℂ) / 2) *
    ∫ θ : ℝ in Set.Icc 0 (2 * Real.pi),
      g ((Real.exp (t / 2) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))

theorem complex_angular_log_kernel_isSchwartz (g : SchwartzMap ℂ ℂ)
    (σ : ℝ) (hσ : 0 < σ) :
    ∃ k : SchwartzMap ℝ ℂ, ∀ t, k t = rawComplexAngularLogKernel g σ t := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) (Angular.weightedCircleAverage g σ) := by
    unfold Angular.weightedCircleAverage
    apply ContDiff.mul
    · have he : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => Real.exp (σ * t)) := by
        fun_prop
      exact (Complex.ofRealCLM.contDiff.comp he).div_const (2 : ℂ)
    · exact (Angular.circleAverage_contDiff_iteratedDeriv g).1
  have hd : ∀ k n : ℕ, ∃ C : ℝ, ∀ t : ℝ,
      ‖t‖ ^ k * ‖iteratedFDeriv ℝ n (Angular.weightedCircleAverage g σ) t‖ ≤ C := by
    intro k n
    obtain ⟨C, hC⟩ := Angular.weightedCircleAverage_iteratedDeriv_decay g σ hσ k n
    refine ⟨C, fun t => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hC t
  refine ⟨⟨Angular.weightedCircleAverage g σ, hs, hd⟩, fun t => ?_⟩
  rfl

end
end DedekindZetaZeroFree.ProbeSheetLogDensityRegularity

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Mellin.RealSignedLogSchwartzKernel
section






namespace DedekindZetaZeroFree.ProbeSheetLogDensityRegularity
noncomputable section

def rawRealSignedLogKernel (g : ℝ → ℂ) (σ t : ℝ) : ℂ :=
  ((Real.exp (σ * t) : ℂ) / 2) *
    (g (Real.exp (t / 2)) + g (-Real.exp (t / 2)))

def logKernel (g : SchwartzMap ℝ ℂ) (σ : ℝ) : ℝ → ℂ :=
  fun t => g (Real.exp (t / 2)) * (Real.exp (σ * t) : ℂ)

def euler (g : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ :=
  (1 / 2 : ℝ) • SchwartzMap.smulLeftCLM ℂ
    (fun x : ℝ => (x : ℂ)) (SchwartzMap.derivCLM ℂ ℂ g)

@[simp] private theorem euler_apply (g : SchwartzMap ℝ ℂ) (x : ℝ) :
    euler g x = (1 / 2 : ℝ) • ((x : ℂ) * deriv g x) := by
  unfold euler
  rw [SchwartzMap.smul_apply]
  rw [SchwartzMap.smulLeftCLM_apply
    (show Function.HasTemperateGrowth (fun x : ℝ => (x : ℂ)) from
      Complex.ofRealCLM.hasTemperateGrowth)]
  rfl

private theorem logKernel_contDiff (g : SchwartzMap ℝ ℂ) (σ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (logKernel g σ) := by
  unfold logKernel
  apply ContDiff.mul
  · exact g.smooth'.comp (by fun_prop)
  · have he : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => Real.exp (σ * t)) := by fun_prop
    exact Complex.ofRealCLM.contDiff.comp he

private theorem hasDerivAt_logFlow (g : SchwartzMap ℝ ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => g (Real.exp (u / 2)))
      (euler g (Real.exp (t / 2))) t := by
  have he : HasDerivAt (fun u : ℝ => Real.exp (u / 2))
      (Real.exp (t / 2) / 2) t := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id t).div_const 2).exp
  convert g.differentiableAt.hasFDerivAt.comp_hasDerivAt t he using 1
  · rfl
  · rw [euler_apply, fderiv_eq_smul_deriv]
    simp [smul_eq_mul]
    ring

private theorem iteratedDeriv_logFlow (g : SchwartzMap ℝ ℂ) (n : ℕ) :
    iteratedDeriv n (fun u : ℝ => g (Real.exp (u / 2))) =
      fun u => (euler^[n] g) (Real.exp (u / 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    rw [(hasDerivAt_logFlow (euler^[n] g) t).deriv]
    simp only [Function.iterate_succ_apply']

private theorem iteratedDeriv_expWeight (σ : ℝ) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => (Real.exp (σ * t) : ℂ)) =
      fun t => (σ : ℂ) ^ n * (Real.exp (σ * t) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have hd := (((hasDerivAt_id t).const_mul σ).exp.ofReal_comp).const_mul
      ((σ : ℂ) ^ n)
    convert hd.deriv using 1 <;>
      simp only [pow_succ, Complex.ofReal_mul, id_eq, mul_one] <;> ring

private theorem iteratedDeriv_logKernel (g : SchwartzMap ℝ ℂ) (σ : ℝ) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (logKernel g σ) t =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℂ) * (σ : ℂ) ^ (n - i) * logKernel (euler^[i] g) σ t := by
  have hf : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => g (Real.exp (t / 2))) :=
    g.smooth'.comp (by fun_prop)
  have hw : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (Real.exp (σ * t) : ℂ)) := by
    have he : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => Real.exp (σ * t)) := by fun_prop
    exact Complex.ofRealCLM.contDiff.comp he
  change iteratedDeriv n (fun u : ℝ => g (Real.exp (u / 2)) *
      (Real.exp (σ * u) : ℂ)) t = _
  rw [iteratedDeriv_fun_mul (hf.of_le (by simp)).contDiffAt
    (hw.of_le (by simp)).contDiffAt]
  apply Finset.sum_congr rfl
  intro i hi
  rw [iteratedDeriv_logFlow, iteratedDeriv_expWeight]
  dsimp [logKernel]
  ring

private lemma pow_mul_exp_neg_le_const {c : ℝ} (hc : 0 < c) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℝ, 0 ≤ s → s ^ k * Real.exp (-(c * s)) ≤ B := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    refine ⟨1, zero_le_one, fun s hs => ?_⟩
    rw [pow_zero, one_mul]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc.le hs))
  · refine ⟨(k / (c * Real.exp 1)) ^ k, by positivity, fun s hs => ?_⟩
    have hy : (c * s / k) * Real.exp (-(c * s / k)) ≤ Real.exp (-1) :=
      Real.mul_exp_neg_le_exp_neg_one _
    have hbase : s * Real.exp (-(c * s / k)) ≤ k / (c * Real.exp 1) := by
      have h1 : (k / c) * ((c * s / k) * Real.exp (-(c * s / k))) ≤
          (k / c) * Real.exp (-1) :=
        mul_le_mul_of_nonneg_left hy (by positivity)
      have h2 : (k / c) * ((c * s / k) * Real.exp (-(c * s / k))) =
          s * Real.exp (-(c * s / k)) := by
        have hkne : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
        field_simp
      have h3 : (k / c) * Real.exp (-1) = k / (c * Real.exp 1) := by
        rw [Real.exp_neg]
        ring_nf
      rwa [h2, h3] at h1
    calc s ^ k * Real.exp (-(c * s))
        = (s * Real.exp (-(c * s / k))) ^ k := by
          rw [mul_pow, ← Real.exp_nat_mul]
          have hkne : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
          congr 1
          field_simp
      _ ≤ (k / (c * Real.exp 1)) ^ k := pow_le_pow_left₀ (by positivity) hbase k

private theorem logKernel_pow_bound (g : SchwartzMap ℝ ℂ) (σ : ℝ) (hσ : 0 < σ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |t| ^ k * ‖logKernel g σ t‖ ≤ C := by
  obtain ⟨Bpos, hBposnn, hBpos⟩ := pow_mul_exp_neg_le_const (c := 1) one_pos k
  obtain ⟨Bneg, hBnegnn, hBneg⟩ := pow_mul_exp_neg_le_const (c := σ) hσ k
  obtain ⟨m, hm⟩ := exists_nat_ge (2 * (σ + 1))
  obtain ⟨C₀, hC₀pos, hC₀⟩ := g.decay 0 0
  obtain ⟨C₁, hC₁pos, hC₁⟩ := g.decay m 0
  have hC₀' : ∀ x, ‖g x‖ ≤ C₀ := by
    intro x
    simpa [norm_iteratedFDeriv_zero] using hC₀ x
  have hC₁' : ∀ x, ‖x‖ ^ m * ‖g x‖ ≤ C₁ := by
    intro x
    simpa [norm_iteratedFDeriv_zero] using hC₁ x
  have hnorm : ∀ t : ℝ, ‖logKernel g σ t‖ =
      ‖g (Real.exp (t / 2))‖ * Real.exp (σ * t) := by
    intro t
    simp only [logKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  have hσm : σ - (m : ℝ) / 2 ≤ -1 := by
    have hm' : (2 : ℝ) * (σ + 1) ≤ (m : ℝ) := hm
    linarith
  refine ⟨max (C₁ * Bpos) (C₀ * Bneg), le_max_of_le_left (by positivity), fun t => ?_⟩
  rw [hnorm t]
  by_cases ht : t ≤ 0
  · have ht' : 0 ≤ -t := by linarith
    have habs : |t| ^ k = (-t) ^ k := by rw [abs_of_nonpos ht]
    rw [habs]
    calc (-t) ^ k * (‖g (Real.exp (t / 2))‖ * Real.exp (σ * t))
        ≤ (-t) ^ k * (C₀ * Real.exp (σ * t)) := by
          gcongr
          exact hC₀' _
      _ = C₀ * ((-t) ^ k * Real.exp (σ * t)) := by ring
      _ = C₀ * ((-t) ^ k * Real.exp (-(σ * (-t)))) := by
          rw [show σ * t = -(σ * (-t)) by ring]
      _ ≤ C₀ * Bneg := mul_le_mul_of_nonneg_left (hBneg (-t) ht') hC₀pos.le
      _ ≤ max (C₁ * Bpos) (C₀ * Bneg) := le_max_right _ _
  · have ht0 : 0 ≤ t := le_of_lt (lt_of_not_ge ht)
    have habs : |t| ^ k = t ^ k := by rw [abs_of_nonneg ht0]
    have hpownorm : ‖Real.exp (t / 2)‖ ^ m = Real.exp ((m : ℝ) / 2 * t) := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
      congr 1
      ring
    have hgb : ‖g (Real.exp (t / 2))‖ ≤ C₁ / Real.exp ((m : ℝ) / 2 * t) := by
      have h := hC₁' (Real.exp (t / 2))
      rw [hpownorm] at h
      exact (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa [mul_comm] using h)
    have key : (C₁ / Real.exp ((m : ℝ) / 2 * t)) * Real.exp (σ * t) =
        C₁ * Real.exp ((σ - (m : ℝ) / 2) * t) := by
      rw [div_eq_mul_inv, ← Real.exp_neg, mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [habs]
    calc t ^ k * (‖g (Real.exp (t / 2))‖ * Real.exp (σ * t))
        ≤ t ^ k * ((C₁ / Real.exp ((m : ℝ) / 2 * t)) * Real.exp (σ * t)) := by
          gcongr
      _ = t ^ k * (C₁ * Real.exp ((σ - (m : ℝ) / 2) * t)) := by rw [key]
      _ = C₁ * (t ^ k * Real.exp ((σ - (m : ℝ) / 2) * t)) := by ring
      _ ≤ C₁ * (t ^ k * Real.exp (-t)) := by
          apply mul_le_mul_of_nonneg_left _ hC₁pos.le
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht0 k)
          exact Real.exp_le_exp.mpr (by nlinarith)
      _ ≤ C₁ * Bpos :=
          mul_le_mul_of_nonneg_left (by simpa using hBpos t ht0) hC₁pos.le
      _ ≤ max (C₁ * Bpos) (C₀ * Bneg) := le_max_left _ _

private theorem logKernel_decay (g : SchwartzMap ℝ ℂ) (σ : ℝ) (hσ : 0 < σ) :
    ∀ k n : ℕ, ∃ C : ℝ, ∀ x : ℝ,
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (logKernel g σ) x‖ ≤ C := by
  intro k n
  have hb : ∀ i : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ t : ℝ, |t| ^ k * ‖logKernel (euler^[i] g) σ t‖ ≤ C :=
    fun i => logKernel_pow_bound (euler^[i] g) σ hσ k
  choose C hCnn hC using hb
  refine ⟨∑ i ∈ Finset.range (n + 1), ‖(n.choose i : ℂ) * (σ : ℂ) ^ (n - i)‖ * C i,
    fun x => ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_logKernel]
  calc ‖x‖ ^ k * ‖∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℂ) * (σ : ℂ) ^ (n - i) * logKernel (euler^[i] g) σ x‖
      ≤ ‖x‖ ^ k * (∑ i ∈ Finset.range (n + 1),
          ‖(n.choose i : ℂ) * (σ : ℂ) ^ (n - i) * logKernel (euler^[i] g) σ x‖) := by
          gcongr
          exact norm_sum_le _ _
    _ = ∑ i ∈ Finset.range (n + 1), ‖x‖ ^ k *
          ‖(n.choose i : ℂ) * (σ : ℂ) ^ (n - i) * logKernel (euler^[i] g) σ x‖ := by
          rw [Finset.mul_sum]
    _ = ∑ i ∈ Finset.range (n + 1), ‖(n.choose i : ℂ) * (σ : ℂ) ^ (n - i)‖ *
          (‖x‖ ^ k * ‖logKernel (euler^[i] g) σ x‖) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [norm_mul]
          ring
    _ ≤ ∑ i ∈ Finset.range (n + 1), ‖(n.choose i : ℂ) * (σ : ℂ) ^ (n - i)‖ * C i := by
          apply Finset.sum_le_sum
          intro i _
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          rw [Real.norm_eq_abs]
          exact hC i x

private theorem logKernel_isSchwartz (g : SchwartzMap ℝ ℂ) (σ : ℝ) (hσ : 0 < σ) :
    ∃ k : SchwartzMap ℝ ℂ, ∀ t, k t = logKernel g σ t :=
  ⟨⟨logKernel g σ, logKernel_contDiff g σ, logKernel_decay g σ hσ⟩, fun _ => rfl⟩

def negComp (g : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) g

@[simp] private theorem negComp_apply (g : SchwartzMap ℝ ℂ) (x : ℝ) :
    negComp g x = g (-x) := rfl

theorem real_signed_log_kernel_isSchwartz (g : SchwartzMap ℝ ℂ)
    (σ : ℝ) (hσ : 0 < σ) :
    ∃ k : SchwartzMap ℝ ℂ, ∀ t, k t = rawRealSignedLogKernel g σ t := by
  obtain ⟨kA, hkA⟩ := logKernel_isSchwartz g σ hσ
  obtain ⟨kB, hkB⟩ := logKernel_isSchwartz (negComp g) σ hσ
  refine ⟨(1 / 2 : ℝ) • (kA + kB), fun t => ?_⟩
  rw [SchwartzMap.smul_apply]
  change (1 / 2 : ℝ) • (kA t + kB t) = rawRealSignedLogKernel g σ t
  rw [hkA t, hkB t]
  simp only [logKernel, rawRealSignedLogKernel, negComp_apply]
  rw [Algebra.smul_def, Complex.coe_algebraMap]
  push_cast
  ring

end
end DedekindZetaZeroFree.ProbeSheetLogDensityRegularity

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.PositiveAxis
section







open MeasureTheory
namespace DedekindZetaZeroFree.NormSheetsPositiveAxis
noncomputable section

abbrev Axis := {x : ℝ // 0 < x}

instance axisContinuousMul : ContinuousMul Axis where
  continuous_mul := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)

instance axisContinuousInv : ContinuousInv Axis where
  continuous_inv := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.inv₀ (fun x : Axis => ne_of_gt x.property)

instance axisTopologicalGroup : IsTopologicalGroup Axis := ⟨⟩

instance axisLocallyCompact : LocallyCompactSpace Axis :=
  (isOpen_Ioi : IsOpen (Set.Ioi (0 : ℝ))).locallyCompactSpace

def haar : Measure Axis :=
  Measure.comap Subtype.val
    (volume.withDensity (fun x : ℝ => ENNReal.ofReal x⁻¹))

private theorem haar_left : haar.IsMulLeftInvariant := by
  let ev : MeasurableEmbedding (Subtype.val : Axis → ℝ) :=
    (isOpen_Ioi : IsOpen (Set.Ioi (0 : ℝ))).isOpenEmbedding_subtypeVal.measurableEmbedding
  let D := fun x : ℝ => ENNReal.ofReal x⁻¹
  have hD : Measurable D := by dsimp [D]; fun_prop
  constructor
  intro g
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs]
  change (volume.withDensity D).comap Subtype.val ((fun x => g * x) ⁻¹' s) =
    (volume.withDensity D).comap Subtype.val s
  rw [ev.comap_apply, ev.comap_apply]
  have hpre : Subtype.val '' ((fun x => g * x) ⁻¹' s) =
      (fun x : ℝ => (g : ℝ) * x) ⁻¹' (Subtype.val '' s) := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨g * u, hu, rfl⟩
    · rintro ⟨u, hu, he⟩
      refine ⟨g⁻¹ * u, ?_, ?_⟩
      · simpa using hu
      · change (g : ℝ)⁻¹ * (u : ℝ) = x
        rw [he]
        simp [ne_of_gt g.property]
  rw [hpre, withDensity_apply _ (by exact (ev.measurableSet_image.mpr hs).preimage (by fun_prop)),
    withDensity_apply _ (ev.measurableSet_image.mpr hs)]
  have hscale := Real.map_volume_mul_left (ne_of_gt g.property)
  rw [abs_of_pos (inv_pos.mpr g.property), ENNReal.ofReal_inv_of_pos g.property] at hscale
  have hmul (x : ℝ) : D ((g : ℝ) * x) = (ENNReal.ofReal (g : ℝ))⁻¹ * D x := by
    dsimp [D]
    rw [mul_inv, ENNReal.ofReal_mul (le_of_lt (inv_pos.mpr g.property)),
      ENNReal.ofReal_inv_of_pos g.property]
  have hm := setLIntegral_map (μ := volume) (g := fun x : ℝ => (g : ℝ) * x)
    (s := Subtype.val '' s) (ev.measurableSet_image.mpr hs) hD (by fun_prop)
  rw [hscale, Measure.restrict_smul, lintegral_smul_measure] at hm
  simp only [ENNReal.smul_def, smul_eq_mul] at hm
  simp_rw [hmul] at hm
  rw [lintegral_const_mul _ hD] at hm
  exact (ENNReal.mul_right_inj (by simp) (by simp [g.property])).mp hm.symm

theorem density_and_haar :
    Measure.map Subtype.val haar =
      (volume.withDensity (fun x : ℝ => ENNReal.ofReal x⁻¹)).restrict (Set.Ioi 0) ∧
    haar.IsHaarMeasure := by
  refine ⟨map_comap_subtype_coe measurableSet_Ioi _, ?_⟩
  let ev : MeasurableEmbedding (Subtype.val : Axis → ℝ) :=
    (isOpen_Ioi : IsOpen (Set.Ioi (0 : ℝ))).isOpenEmbedding_subtypeVal.measurableEmbedding
  let D := fun x : ℝ => ENNReal.ofReal x⁻¹
  have hD : Measurable D := by dsimp [D]; fun_prop
  letI := haar_left
  obtain ⟨K, hK, hKmem⟩ := exists_compact_mem_nhds (1 : Axis)
  have hint : (interior K).Nonempty := ⟨1, mem_interior_iff_mem_nhds.mpr hKmem⟩
  apply Measure.isHaarMeasure_of_isCompact_nonempty_interior _ K hK hint
  · change (volume.withDensity D).comap Subtype.val K ≠ 0
    rw [ev.comap_apply]
    apply mt (withDensity_apply_eq_zero (μ := volume) (s := Subtype.val '' K) hD).mp
    have heq : {x | D x ≠ 0} ∩ (Subtype.val '' K) = Subtype.val '' K := by
      apply Set.inter_eq_right.mpr
      rintro x ⟨u, hu, rfl⟩
      exact (ENNReal.ofReal_pos.mpr (inv_pos.mpr u.property)).ne'
    rw [heq]
    have hpos : 0 < volume (Subtype.val '' interior K) :=
      ((isOpen_Ioi : IsOpen (Set.Ioi (0 : ℝ))).isOpenEmbedding_subtypeVal.isOpenMap
        _ isOpen_interior).measure_pos volume (hint.image _)
    exact (hpos.trans_le (measure_mono (Set.image_mono interior_subset))).ne'
  · change (volume.withDensity D).comap Subtype.val K ≠ ⊤
    rw [ev.comap_apply, withDensity_apply _ ((hK.image continuous_subtype_val).measurableSet)]
    have hc : ContinuousOn (fun x : ℝ => x⁻¹) (Subtype.val '' K) := by
      apply ContinuousOn.inv₀ continuousOn_id
      rintro x ⟨u, hu, rfl⟩
      exact ne_of_gt u.property
    have hi := ContinuousOn.integrableOn_compact (μ := volume)
      (hK.image continuous_subtype_val) hc
    change (∫⁻ x in Subtype.val '' K, ENNReal.ofReal x⁻¹ ∂volume) ≠ ⊤
    rw [← ofReal_integral_eq_lintegral_ofReal hi ?_]
    · exact ENNReal.ofReal_ne_top
    · filter_upwards [ae_restrict_mem (ev.measurableSet_image.mpr hK.measurableSet)] with x hx
      rcases hx with ⟨u, hu, rfl⟩
      exact le_of_lt (inv_pos.mpr u.property)

instance haar_isHaarMeasure : haar.IsHaarMeasure := density_and_haar.2

end
end DedekindZetaZeroFree.NormSheetsPositiveAxis

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.ProductMeasureFiberIntegration
section






open MeasureTheory
open scoped ENNReal NNReal
namespace DedekindZetaZeroFree.NormSheetsProductHaar
noncomputable section

theorem exists_unique_product_haar
    {X Y G : Type*} [Group X] [Group Y] [Group G]
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace G]
    [IsTopologicalGroup X] [IsTopologicalGroup Y] [IsTopologicalGroup G]
    [LocallyCompactSpace X] [LocallyCompactSpace Y]
    [T2Space X] [T2Space Y] [T2Space G]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace G]
    [BorelSpace X] [BorelSpace Y] [BorelSpace G]
    (e : (X × Y) ≃ₜ* G) (μ : Measure X) [μ.IsHaarMeasure]
    (ρ : Measure G) [ρ.IsHaarMeasure] :
    ∃! ν : Measure Y, ν.IsHaarMeasure ∧ Measure.map e (μ.prod ν) = ρ := by
  classical
  let ν₀ : Measure Y := MeasureTheory.Measure.haar
  let ρ₀ : Measure (X × Y) := Measure.map e.symm ρ
  let c : ℝ≥0 := ρ₀.haarScalarFactor (μ.prod ν₀)
  have hc : c ≠ 0 := (Measure.haarScalarFactor_pos_of_isHaarMeasure ρ₀ (μ.prod ν₀)).ne'
  letI : (c • ν₀).IsHaarMeasure := Measure.IsHaarMeasure.nnreal_smul ν₀ hc
  have hscalar : ρ₀ = c • μ.prod ν₀ := Measure.isMulLeftInvariant_eq_smul ρ₀ (μ.prod ν₀)
  have hprod : μ.prod (c • ν₀) = ρ₀ := by
    rw [Measure.prod_smul_right, ← hscalar]
  have hmap : Measure.map e (μ.prod (c • ν₀)) = ρ := by
    rw [hprod]
    exact e.toHomeomorph.toMeasurableEquiv.map_map_symm
  refine ⟨c • ν₀, ⟨inferInstance, hmap⟩, ?_⟩
  rintro ν ⟨hν, hνmap⟩
  letI := hν
  have heq : μ.prod ν = μ.prod (c • ν₀) :=
    e.toHomeomorph.toMeasurableEquiv.map_measurableEquiv_injective (hνmap.trans hmap.symm)
  let K : TopologicalSpace.PositiveCompacts X := Classical.arbitrary _
  have hK0 : μ (K : Set X) ≠ 0 :=
    (Measure.measure_pos_of_nonempty_interior μ K.interior_nonempty).ne'
  have hKtop : μ (K : Set X) ≠ ∞ := K.isCompact.measure_lt_top.ne
  ext s hs
  have hp := congrArg (fun m : Measure (X × Y) => m ((K : Set X) ×ˢ s)) heq
  simp only [Measure.prod_prod] at hp
  exact (ENNReal.mul_right_inj hK0 hKtop).mp hp

theorem integral_fibers
    {X Y G : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace G]
    (Fiber : X → Type*) [∀ x, MeasurableSpace (Fiber x)]
    (e : (X × Y) ≃ᵐ G) (t : ∀ x, Y ≃ᵐ Fiber x)
    (inclusion : ∀ x, Fiber x → G)
    (hcompat : ∀ x y, inclusion x (t x y) = e (x, y))
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (ρ : Measure G) (hρ : Measure.map e (μ.prod ν) = ρ)
    (g : G → ℂ) (hg : Integrable g ρ) :
    (∀ᵐ x ∂μ, Integrable (fun y : Fiber x => g (inclusion x y))
      (Measure.map (t x) ν)) ∧
    Integrable (fun x => ∫ y : Fiber x, g (inclusion x y) ∂Measure.map (t x) ν) μ ∧
    (∫ y, g y ∂ρ) = ∫ x, (∫ y : Fiber x, g (inclusion x y) ∂Measure.map (t x) ν) ∂μ := by
  have hg' : Integrable (fun p : X × Y => g (e p)) (μ.prod ν) := by
    apply (integrable_map_equiv e g).mp
    simpa [hρ] using hg
  have hfiber (x : X) :
      (∫ y : Fiber x, g (inclusion x y) ∂Measure.map (t x) ν) =
        ∫ y, g (e (x, y)) ∂ν := by
    rw [integral_map_equiv]
    simp only [hcompat]
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hg'.prod_right_ae] with x hx
    apply (integrable_map_equiv (t x) _).mpr
    simpa only [Function.comp_def, hcompat] using hx
  · simp_rw [hfiber]
    exact hg'.integral_prod_left
  · rw [← hρ, integral_map_equiv, integral_prod _ hg']
    simp_rw [hfiber]

end
end DedekindZetaZeroFree.NormSheetsProductHaar

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.Growth.StretchedExponentialExponent
section






namespace DedekindZetaZeroFree.Hecke

theorem stretchedExp_envelope_exponent_le (a p : ℝ) (ha : 0 < a) (hp : 0 < p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, 0 ≤ R →
      (R / p) * Real.log (2 + 2 * R / (a * p)) ≤
        K * (1 + R) * Real.log (2 + R) := by
  have hap : 0 < a * p := mul_pos ha hp
  have h2ap : 0 ≤ 2 / (a * p) := div_nonneg (by norm_num) hap.le
  set c : ℝ := 2 + 2 / (a * p) with hc_def
  have hc1 : 1 < c := by
    have : 0 < 2 / (a * p) := by positivity
    simp only [hc_def]; linarith
  have hc_pos : 0 < c := lt_trans zero_lt_one hc1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogc : 0 < Real.log c := Real.log_pos hc1
  have hB : 0 ≤ 1 + Real.log c / Real.log 2 := by
    have : 0 ≤ Real.log c / Real.log 2 := div_nonneg hlogc.le hlog2.le
    linarith
  refine ⟨(1 / p) * (1 + Real.log c / Real.log 2), ?_, ?_⟩
  · exact mul_nonneg (by positivity) hB
  · intro R hR
    have hR2 : 0 < 2 + R := by linarith
    have hbase_pos : 0 < 2 + 2 * R / (a * p) := by
      have : 0 ≤ 2 * R / (a * p) := div_nonneg (by nlinarith) hap.le
      linarith

    have hle : 2 + 2 * R / (a * p) ≤ c * (2 + R) := by
      have h1 : 2 * R / (a * p) = (2 / (a * p)) * R := by ring
      rw [hc_def, h1]
      nlinarith [hR, h2ap, div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hap.le,
        div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hap.le, mul_nonneg h2ap hR]

    have hD : Real.log c ≤ (Real.log c / Real.log 2) * Real.log (2 + R) := by
      have h1 : Real.log 2 ≤ Real.log (2 + R) :=
        Real.log_le_log (by norm_num) (by linarith)
      have h2 : (Real.log c / Real.log 2) * Real.log 2 ≤
          (Real.log c / Real.log 2) * Real.log (2 + R) :=
        mul_le_mul_of_nonneg_left h1 (div_nonneg hlogc.le hlog2.le)
      rwa [div_mul_cancel₀ (Real.log c) (ne_of_gt hlog2)] at h2
    have hmain : Real.log (2 + 2 * R / (a * p)) ≤
        (1 + Real.log c / Real.log 2) * Real.log (2 + R) := by
      have hC : Real.log (2 + 2 * R / (a * p)) ≤ Real.log (c * (2 + R)) :=
        Real.log_le_log hbase_pos hle
      rw [Real.log_mul (ne_of_gt hc_pos) (ne_of_gt hR2)] at hC
      nlinarith [hC, hD]
    have hlog2R : 0 ≤ Real.log (2 + R) := Real.log_nonneg (by linarith)
    have hstep : (R / p) * Real.log (2 + 2 * R / (a * p)) ≤
        (R / p) * ((1 + Real.log c / Real.log 2) * Real.log (2 + R)) :=
      mul_le_mul_of_nonneg_left hmain (by positivity)
    have hF : (R / p) * ((1 + Real.log c / Real.log 2) * Real.log (2 + R)) ≤
        ((1 / p) * (1 + Real.log c / Real.log 2)) * (1 + R) * Real.log (2 + R) := by
      have hnonneg : 0 ≤ (1 / p) * (1 + Real.log c / Real.log 2) * Real.log (2 + R) :=
        mul_nonneg (mul_nonneg (by positivity) hB) hlog2R
      have hkey : R * ((1 / p) * (1 + Real.log c / Real.log 2) * Real.log (2 + R)) ≤
          (1 + R) * ((1 / p) * (1 + Real.log c / Real.log 2) * Real.log (2 + R)) :=
        mul_le_mul_of_nonneg_right (by linarith) hnonneg
      have hEq1 : (R / p) * ((1 + Real.log c / Real.log 2) * Real.log (2 + R))
          = R * ((1 / p) * (1 + Real.log c / Real.log 2) * Real.log (2 + R)) := by ring
      have hEq2 : ((1 / p) * (1 + Real.log c / Real.log 2)) * (1 + R) * Real.log (2 + R)
          = (1 + R) * ((1 / p) * (1 + Real.log c / Real.log 2) * Real.log (2 + R)) := by
        ring
      rw [hEq1, hEq2]
      exact hkey
    exact hstep.trans hF

end DedekindZetaZeroFree.Hecke

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.Growth.MellinTailBounds
section









namespace DedekindZetaZeroFree.Hecke

open MeasureTheory

private theorem tail_decay_integrable (a p : ℝ) (ha : 0 < a) (hp : 0 < p) :
    IntegrableOn (fun t : ℝ => Real.exp (-(a / 2) * t ^ p)) (Set.Ioi (1 : ℝ)) volume := by
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (b := a / 2)
    (by norm_num) hp (by positivity)
  simp only [Real.rpow_zero, one_mul] at hi
  exact hi.mono_set (fun t ht => by simp only [Set.mem_Ioi] at *; linarith)

private theorem tail_norm_envelope (h : ℝ → ℂ) (A a p : ℝ)
    (hA : 0 ≤ A) (ha : 0 < a) (hp : 0 < p)
    (hdecay : ∀ t : ℝ, 1 ≤ t → ‖h t‖ ≤ A * Real.exp (-a * t ^ p))
    (z : ℂ) (R : ℝ) (hR : 0 ≤ R) (hz : z.re - 1 ≤ R)
    (t : ℝ) (ht : 1 ≤ t) :
    ‖(t : ℂ) ^ (z - 1) * h t‖ ≤
      (A * Real.exp ((R / p) * Real.log (2 + 2 * R / (a * p)))) *
        Real.exp (-(a / 2) * t ^ p) := by
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < t)]
  simp only [Complex.sub_re, Complex.one_re]
  calc
    t ^ (z.re - 1) * ‖h t‖ ≤ t ^ R * (A * Real.exp (-a * t ^ p)) :=
      mul_le_mul (Real.rpow_le_rpow_of_exponent_le ht hz) (hdecay t ht)
        (norm_nonneg _) (Real.rpow_nonneg (by linarith) _)
    _ = A * (t ^ R * Real.exp (-a * t ^ p)) := by ring
    _ ≤ A * (Real.exp ((R / p) * Real.log (2 + 2 * R / (a * p))) *
        Real.exp (-(a / 2) * t ^ p)) :=
      mul_le_mul_of_nonneg_left (power_mul_stretchedExp_le a p ha hp R hR t ht) hA
    _ = _ := by ring

private theorem tail_integrand_measurable (h : ℝ → ℂ)
    (hmeas : AEStronglyMeasurable h (volume.restrict (Set.Ioi (1 : ℝ)))) (z : ℂ) :
    AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (z - 1) * h t)
      (volume.restrict (Set.Ioi (1 : ℝ))) := by
  refine ((continuousOn_of_forall_continuousAt ?_).aestronglyMeasurable
    measurableSet_Ioi).mul hmeas
  intro t ht
  exact Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (by
    simp only [Set.mem_Ioi] at ht
    linarith))

theorem mellinTail_integrable_of_stretchedExp (h : ℝ → ℂ) (A a p : ℝ)
    (hA : 0 ≤ A) (ha : 0 < a) (hp : 0 < p)
    (hmeas : AEStronglyMeasurable h (volume.restrict (Set.Ioi (1 : ℝ))))
    (hdecay : ∀ t : ℝ, 1 ≤ t → ‖h t‖ ≤ A * Real.exp (-a * t ^ p))
    (z : ℂ) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (z - 1) * h t)
      (Set.Ioi (1 : ℝ)) volume := by
  let R := max 0 (z.re - 1)
  have hi := (tail_decay_integrable a p ha hp).const_mul
    (A * Real.exp ((R / p) * Real.log (2 + 2 * R / (a * p))))
  refine hi.mono' (tail_integrand_measurable h hmeas z) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact tail_norm_envelope h A a p hA ha hp hdecay z R (le_max_left _ _)
    (le_max_right _ _) t (le_of_lt ht)

theorem mellinTail_norm_le (h : ℝ → ℂ) (A a p : ℝ)
    (hA : 0 ≤ A) (ha : 0 < a) (hp : 0 < p)
    (hmeas : AEStronglyMeasurable h (volume.restrict (Set.Ioi (1 : ℝ))))
    (hdecay : ∀ t : ℝ, 1 ≤ t → ‖h t‖ ≤ A * Real.exp (-a * t ^ p)) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
      ∀ (z : ℂ) (R : ℝ), 0 ≤ R → z.re - 1 ≤ R →
        ‖∫ t : ℝ in Set.Ioi (1 : ℝ), (t : ℂ) ^ (z - 1) * h t‖ ≤
          C * Real.exp (K * (1 + R) * Real.log (2 + R)) := by
  let J : ℝ := ∫ t : ℝ in Set.Ioi (1 : ℝ), Real.exp (-(a / 2) * t ^ p)
  have hJ : 0 ≤ J := integral_nonneg (fun t => (Real.exp_pos _).le)
  obtain ⟨K, hK, hKbound⟩ := stretchedExp_envelope_exponent_le a p ha hp
  refine ⟨A * J, K, mul_nonneg hA hJ, hK, ?_⟩
  intro z R hR hz
  have hi := mellinTail_integrable_of_stretchedExp h A a p hA ha hp hmeas hdecay z
  have hb := (tail_decay_integrable a p ha hp).const_mul
    (A * Real.exp ((R / p) * Real.log (2 + 2 * R / (a * p))))
  calc
    ‖∫ t : ℝ in Set.Ioi (1 : ℝ), (t : ℂ) ^ (z - 1) * h t‖ ≤
        ∫ t : ℝ in Set.Ioi (1 : ℝ), ‖(t : ℂ) ^ (z - 1) * h t‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ in Set.Ioi (1 : ℝ),
        (A * Real.exp ((R / p) * Real.log (2 + 2 * R / (a * p)))) *
          Real.exp (-(a / 2) * t ^ p) := by
      apply integral_mono_ae hi.norm hb
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact tail_norm_envelope h A a p hA ha hp hdecay z R hR hz t (le_of_lt ht)
    _ = (A * J) * Real.exp ((R / p) * Real.log (2 + 2 * R / (a * p))) := by
      rw [integral_const_mul]
      dsimp [J]
      ring
    _ ≤ (A * J) * Real.exp (K * (1 + R) * Real.log (2 + R)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hKbound R hR)) (mul_nonneg hA hJ)

end DedekindZetaZeroFree.Hecke

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.Growth.FunctionalEquationRemainder
section








namespace DedekindZetaZeroFree.Hecke.WeakFEPair

theorem rlogrBound_Λ₀ (P : _root_.WeakFEPair ℂ) (hk : P.k = 1)
    (hdecay : ∃ A a p : ℝ, 0 ≤ A ∧ 0 < a ∧ 0 < p ∧
      ∀ t : ℝ, 1 ≤ t →
        (‖P.f t - P.f₀‖ ≤ A * Real.exp (-a * Real.rpow t p) ∧
         ‖P.g t - P.g₀‖ ≤ A * Real.exp (-a * Real.rpow t p))) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ s : ℂ,
      ‖P.Λ₀ s‖ ≤ C * Real.exp (K * (1 + ‖s‖) * Real.log (2 + ‖s‖)) := by
  obtain ⟨A, a, p, hA, ha, hp, hd⟩ := hdecay
  have hfm : MeasureTheory.AEStronglyMeasurable (fun t => P.f t - P.f₀)
      (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) := by
    simpa only [sub_self, Complex.cpow_zero, one_mul] using
      (mellinSplitRemainder_f_integrable P hk 1).aestronglyMeasurable
  have hgm : MeasureTheory.AEStronglyMeasurable (fun t => P.g t - P.g₀)
      (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) := by
    simpa only [neg_zero, Complex.cpow_zero, one_mul] using
      (mellinSplitRemainder_g_integrable P hk 0).aestronglyMeasurable
  obtain ⟨Cf, Kf, hCf, hKf, hf⟩ := mellinTail_norm_le
    (fun t => P.f t - P.f₀) A a p hA ha hp hfm (fun t ht => (hd t ht).1)
  obtain ⟨Cg, Kg, hCg, hKg, hg⟩ := mellinTail_norm_le
    (fun t => P.g t - P.g₀) A a p hA ha hp hgm (fun t ht => (hd t ht).2)
  refine ⟨Cf + ‖P.ε‖ * Cg, max Kf Kg,
    add_nonneg hCf (mul_nonneg (norm_nonneg _) hCg),
    le_trans hKf (le_max_left _ _), ?_⟩
  intro s
  have hfirst := hf s ‖s‖ (norm_nonneg _) (by
    have := Complex.re_le_norm s
    linarith)
  have hsecond := hg (1 - s) ‖s‖ (norm_nonneg _) (by
    simp only [Complex.sub_re, Complex.one_re]
    have := Complex.re_le_norm (-s)
    simp only [Complex.neg_re, norm_neg] at this
    linarith)
  simp only [sub_sub_cancel_left] at hsecond
  have hlog : 0 ≤ Real.log (2 + ‖s‖) := Real.log_nonneg (by
    have := norm_nonneg s
    linarith)
  have hmax (K : ℝ) (hK : K ≤ max Kf Kg) :
      Real.exp (K * (1 + ‖s‖) * Real.log (2 + ‖s‖)) ≤
        Real.exp (max Kf Kg * (1 + ‖s‖) * Real.log (2 + ‖s‖)) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK (by positivity)) hlog
  have hf' := hfirst.trans (mul_le_mul_of_nonneg_left
    (hmax Kf (le_max_left _ _)) hCf)
  have hg' := hsecond.trans (mul_le_mul_of_nonneg_left
    (hmax Kg (le_max_right _ _)) hCg)
  rw [mellinSplitRemainder P hk s]
  calc
    _ ≤ ‖∫ t : ℝ in Set.Ioi 1, (t : ℂ) ^ (s - 1) * (P.f t - P.f₀)‖ +
        ‖P.ε‖ * ‖∫ t : ℝ in Set.Ioi 1, (t : ℂ) ^ (-s) * (P.g t - P.g₀)‖ := by
      simpa only [norm_mul] using norm_add_le
        (∫ t : ℝ in Set.Ioi 1, (t : ℂ) ^ (s - 1) * (P.f t - P.f₀))
        (P.ε * ∫ t : ℝ in Set.Ioi 1, (t : ℂ) ^ (-s) * (P.g t - P.g₀))
    _ ≤ Cf * Real.exp (max Kf Kg * (1 + ‖s‖) * Real.log (2 + ‖s‖)) +
        ‖P.ε‖ * (Cg * Real.exp (max Kf Kg * (1 + ‖s‖) * Real.log (2 + ‖s‖))) :=
      add_le_add hf' (mul_le_mul_of_nonneg_left hg' (norm_nonneg _))
    _ = _ := by ring

theorem orderOneBound_Λ₀ (P : _root_.WeakFEPair ℂ) (hk : P.k = 1)
    (hdecay : ∃ A a p : ℝ, 0 ≤ A ∧ 0 < a ∧ 0 < p ∧
      ∀ t : ℝ, 1 ≤ t →
        (‖P.f t - P.f₀‖ ≤ A * Real.exp (-a * Real.rpow t p) ∧
         ‖P.g t - P.g₀‖ ≤ A * Real.exp (-a * Real.rpow t p))) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ s : ℂ,
      ‖P.Λ₀ s‖ ≤ C * Real.exp (Real.rpow ‖s‖ (1 + ε)) := by
  obtain ⟨C, K, hC, hK, hbound⟩ := rlogrBound_Λ₀ P hk hdecay
  exact orderOneBound_of_rlogr P.Λ₀ C K hC hK hbound

end DedekindZetaZeroFree.Hecke.WeakFEPair

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.Growth.PoleClearedLogarithmicBound
section






namespace DedekindZetaZeroFree.Hecke

theorem rlogrBound_poleClear (H : ℂ → ℂ) (a b w : ℂ)
    (hH : ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
      ∀ s : ℂ, ‖H s‖ ≤
        C * Real.exp (K * (1 + ‖s‖) * Real.log (2 + ‖s‖))) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
      ∀ s : ℂ, ‖s * (s - 1) * H s - (s - 1) * a + s * w * b‖ ≤
        C * Real.exp (K * (1 + ‖s‖) * Real.log (2 + ‖s‖)) := by
  obtain ⟨C, K, hC, hK, hH⟩ := hH
  refine ⟨C + ‖a‖ + ‖w‖ * ‖b‖, K + 2, by positivity, by positivity, ?_⟩
  intro s
  let t : ℝ := (1 + ‖s‖) * Real.log (2 + ‖s‖)
  have hR : 0 ≤ ‖s‖ := norm_nonneg s
  have hlog : 0 ≤ Real.log (2 + ‖s‖) := Real.log_nonneg (by linarith)
  have ht : 0 ≤ t := mul_nonneg (by positivity) hlog
  have hlin : 1 + ‖s‖ ≤ Real.exp t := by
    calc
      1 + ‖s‖ ≤ 2 + ‖s‖ := by linarith
      _ = Real.exp (Real.log (2 + ‖s‖)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp t := Real.exp_le_exp.mpr (by dsimp [t]; nlinarith)
  have hsub : ‖s - 1‖ ≤ 1 + ‖s‖ := by
    simpa only [norm_one, add_comm] using norm_sub_le s (1 : ℂ)
  have hquad : ‖s‖ * ‖s - 1‖ ≤ Real.exp t * Real.exp t := by
    apply mul_le_mul
    · linarith
    · exact hsub.trans hlin
    · exact norm_nonneg _
    · exact (Real.exp_pos _).le
  have hE : Real.exp t ≤ Real.exp ((K + 2) * t) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hmain : ‖s‖ * ‖s - 1‖ * ‖H s‖ ≤ C * Real.exp ((K + 2) * t) := by
    calc
      _ ≤ (Real.exp t * Real.exp t) * (C * Real.exp (K * t)) := by
        apply mul_le_mul hquad
        · simpa only [t, mul_assoc] using hH s
        · exact norm_nonneg _
        · positivity
      _ = C * Real.exp ((K + 2) * t) := by
        rw [show (K + 2) * t = t + t + K * t by ring, Real.exp_add, Real.exp_add]
        ring
  have ha : ‖s - 1‖ * ‖a‖ ≤ ‖a‖ * Real.exp ((K + 2) * t) := by
    calc
      _ ≤ Real.exp t * ‖a‖ := mul_le_mul_of_nonneg_right (hsub.trans hlin) (norm_nonneg _)
      _ ≤ Real.exp ((K + 2) * t) * ‖a‖ := mul_le_mul_of_nonneg_right hE (norm_nonneg _)
      _ = _ := mul_comm _ _
  have hb : ‖s‖ * ‖w‖ * ‖b‖ ≤ (‖w‖ * ‖b‖) * Real.exp ((K + 2) * t) := by
    calc
      _ ≤ Real.exp ((K + 2) * t) * ‖w‖ * ‖b‖ := by
        gcongr
        exact (by linarith : ‖s‖ ≤ Real.exp t).trans hE
      _ = _ := by ring
  calc
    _ ≤ ‖s * (s - 1) * H s‖ + ‖(s - 1) * a‖ + ‖s * w * b‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ = ‖s‖ * ‖s - 1‖ * ‖H s‖ + ‖s - 1‖ * ‖a‖ + ‖s‖ * ‖w‖ * ‖b‖ := by
      simp only [norm_mul]
    _ ≤ C * Real.exp ((K + 2) * t) + ‖a‖ * Real.exp ((K + 2) * t) +
        (‖w‖ * ‖b‖) * Real.exp ((K + 2) * t) :=
      add_le_add (add_le_add hmain ha) hb
    _ = (C + ‖a‖ + ‖w‖ * ‖b‖) *
        Real.exp ((K + 2) * (1 + ‖s‖) * Real.log (2 + ‖s‖)) := by
      dsimp [t]
      rw [mul_assoc (K + 2)]
      ring

end DedekindZetaZeroFree.Hecke

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.Growth.PoleClearedOrderOne
section








namespace DedekindZetaZeroFree.Hecke.WeakFEPair

theorem orderOneBound_poleClear (P : _root_.WeakFEPair ℂ) (hk : P.k = 1)
    (hdecay : ∃ A a p : ℝ, 0 ≤ A ∧ 0 < a ∧ 0 < p ∧
      ∀ t : ℝ, 1 ≤ t →
        (‖P.f t - P.f₀‖ ≤ A * Real.exp (-a * Real.rpow t p) ∧
         ‖P.g t - P.g₀‖ ≤ A * Real.exp (-a * Real.rpow t p)))
    (E : ℂ → ℂ)
    (hE : ∀ s : ℂ,
      E s = s * (s - 1) * P.Λ₀ s - (s - 1) * P.f₀ + s * P.ε * P.g₀) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ s : ℂ,
      ‖E s‖ ≤ C * Real.exp (Real.rpow ‖s‖ (1 + ε)) := by
  obtain ⟨C, K, hC, hK, hbound⟩ := DedekindZetaZeroFree.Hecke.rlogrBound_poleClear P.Λ₀ P.f₀ P.g₀ P.ε
    (rlogrBound_Λ₀ P hk hdecay)
  apply DedekindZetaZeroFree.Hecke.orderOneBound_of_rlogr E C K hC hK
  intro s
  rw [hE s]
  exact hbound s

end DedekindZetaZeroFree.Hecke.WeakFEPair

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.Growth.NormalizedCompletionOrderOne
section






namespace DedekindZetaZeroFree.Hecke

theorem strongPair_orderOneBound (P : _root_.WeakFEPair ℂ) (hk : P.k = 1)
    (hP : IsStrongFEPair P)
    (hdecay : ∃ A a p : ℝ, 0 ≤ A ∧ 0 < a ∧ 0 < p ∧
      ∀ t : ℝ, 1 ≤ t →
        (‖P.f t - P.f₀‖ ≤ A * Real.exp (-a * Real.rpow t p) ∧
         ‖P.g t - P.g₀‖ ≤ A * Real.exp (-a * Real.rpow t p))) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ s : ℂ,
      ‖P.Λ s‖ ≤ C * Real.exp (‖s‖ ^ (1 + ε)) := by
  intro ε hε
  obtain ⟨C, hC⟩ := WeakFEPair.orderOneBound_Λ₀ P hk hdecay ε hε
  refine ⟨C, fun s => ?_⟩
  have hΛ : P.Λ s = P.Λ₀ s := by
    simp [_root_.WeakFEPair.Λ, hP.hf₀, hP.hg₀]
  rw [hΛ]
  exact hC s

end DedekindZetaZeroFree.Hecke

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Dedekind.IdealNormAbsoluteSummability
section







namespace DedekindZetaZeroFree

noncomputable section
open scoped NumberField Classical

def idealAbsoluteWeight (F : Type) [Field F] [NumberField F] (σ : ℝ)
    (I : Ideal (𝓞 F)) : ℝ :=
  if I = ⊥ then 0 else (Ideal.absNorm I : ℝ) ^ (-σ)

def idealAbsoluteSum (F : Type) [Field F] [NumberField F] (σ : ℝ) : ℝ :=
  ∑' I : Ideal (𝓞 F), idealAbsoluteWeight F σ I

theorem idealAbsoluteSum_converges (F : Type) [Field F] [NumberField F]
    (σ : ℝ) (hσ : 1 < σ) :
    Summable (idealAbsoluteWeight F σ) ∧
      (∀ I : Ideal (𝓞 F), 0 ≤ idealAbsoluteWeight F σ I) ∧
      0 < idealAbsoluteSum F σ ∧
      HasSum (idealAbsoluteWeight F σ) (idealAbsoluteSum F σ) := by
  classical
  have hnonneg (I : Ideal (𝓞 F)) : 0 ≤ idealAbsoluteWeight F σ I := by
    unfold idealAbsoluteWeight
    split_ifs
    · exact le_rfl
    · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  let a : ℕ → ℝ := fun n => Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n}
  have hlim : Filter.Tendsto
      (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, a k) / (n : ℝ))
      Filter.atTop (nhds (NumberField.dedekindZeta_residue F)) := by
    refine ((NumberField.Ideal.tendsto_norm_le_div_atTop₀ F).comp
      tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
    simp only [Function.comp_apply, Nat.cast_le, a, ← Nat.cast_sum]
    congr
    rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
      show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = 0} by
        simp [Ideal.absNorm_eq_zero_iff],
      Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
      ← Finset.card_preimage_eq_sum_card_image_eq
        (fun k _ ↦ Ideal.finite_setOfPred_absNorm_eq k)]
    simp [a, Set.coe_eq_subtype]
  have hL : LSeriesSummable (fun n => (a n : ℂ)) (σ : ℂ) := by
    apply LSeriesSummable_of_sum_norm_bigO_and_nonneg (r := 1)
    · exact Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow
        (by simpa using hlim)
    · intro n
      exact Nat.cast_nonneg _
    · exact zero_le_one
    · simpa using hσ
  have hfiber (n : ℕ) :
      (∑' I : {I : Ideal (𝓞 F) // Ideal.absNorm I = n},
        idealAbsoluteWeight F σ I.val) =
      ‖LSeries.term (fun n => (a n : ℂ)) (σ : ℂ) n‖ := by
    rw [LSeries.norm_term_eq]
    by_cases hn : n = 0
    · subst n
      simp only [if_pos rfl]
      have hz (I : {I : Ideal (𝓞 F) // Ideal.absNorm I = 0}) :
          idealAbsoluteWeight F σ I.val = 0 := by
        simp [idealAbsoluteWeight, Ideal.absNorm_eq_zero_iff.mp I.property]
      simp [hz]
    · rw [if_neg hn]
      have hweight (I : {I : Ideal (𝓞 F) // Ideal.absNorm I = n}) :
          idealAbsoluteWeight F σ I.val = (n : ℝ) ^ (-σ) := by
        have hI : I.val ≠ ⊥ := by
          intro h
          apply hn
          simpa [h] using I.property.symm
        simp [idealAbsoluteWeight, hI, I.property]
      simp_rw [hweight]
      rw [tsum_const, nsmul_eq_mul]
      simp [a, Real.rpow_neg, div_eq_mul_inv]
  have hs : Summable (idealAbsoluteWeight F σ) := by
    apply (summable_partition (f := idealAbsoluteWeight F σ)
      (s := fun n : ℕ => {I | Ideal.absNorm I = n}) hnonneg ?_).mpr
    · refine ⟨?_, ?_⟩
      · intro n
        letI := (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 F) n).fintype
        exact summable_of_hasFiniteSupport (Set.toFinite _)
      · exact hL.norm.congr (fun n => (hfiber n).symm)
    · intro I
      exact ⟨Ideal.absNorm I, rfl, fun n hn => hn.symm⟩
  refine ⟨hs, hnonneg, ?_, hs.hasSum⟩
  have htop : idealAbsoluteWeight F σ (⊤ : Ideal (𝓞 F)) = 1 := by
    simp [idealAbsoluteWeight]
  have hle := hs.le_tsum (⊤ : Ideal (𝓞 F)) (fun I _ => hnonneg I)
  rw [htop] at hle
  exact lt_of_lt_of_le zero_lt_one hle

end

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Dedekind.ContinuationUniqueness
section








namespace DedekindZetaZeroFree

theorem holomorphic_eqOn_of_open_agreement
    (U V : Set ℂ) (f g : ℂ → ℂ)
    (hU : IsOpen U) (hUc : IsPreconnected U)
    (hV : IsOpen V) (hVne : V.Nonempty) (hVU : V ⊆ U)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hfg : Set.EqOn f g V) : Set.EqOn f g U := by
  obtain ⟨z₀, hz₀⟩ := hVne
  have hf' : AnalyticOnNhd ℂ f U := (Complex.analyticOnNhd_iff_differentiableOn hU).mpr hf
  have hg' : AnalyticOnNhd ℂ g U := (Complex.analyticOnNhd_iff_differentiableOn hU).mpr hg
  have hnhds : f =ᶠ[nhds z₀] g :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨V, hV.mem_nhds hz₀, hfg⟩
  exact fun z hz => hf'.eqOn_of_preconnected_of_eventuallyEq hg' hUc (hVU hz₀) hnhds hz

theorem puncturedPlane_isPreconnected (a : ℂ) :
    IsPreconnected ({a}ᶜ : Set ℂ) := by
  have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]; norm_num
  exact (isConnected_compl_singleton_of_one_lt_rank hrank a).isPreconnected

theorem continuation_unique_off_one
    (f g : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f ({1}ᶜ : Set ℂ))
    (hg : DifferentiableOn ℂ g ({1}ᶜ : Set ℂ))
    (hfg : ∀ s : ℂ, 1 < s.re → f s = g s) :
    Set.EqOn f g ({1}ᶜ : Set ℂ) := by
  refine holomorphic_eqOn_of_open_agreement ({1}ᶜ) {s : ℂ | 1 < s.re} f g
    isOpen_compl_singleton ?_ (isOpen_lt continuous_const Complex.continuous_re)
    ⟨2, by norm_num⟩ ?_ hf hg ?_
  · exact puncturedPlane_isPreconnected 1
  · intro s hs hs1
    rw [hs1] at hs
    norm_num at hs
  · intro s hs
    exact hfg s hs

end DedekindZetaZeroFree

end
