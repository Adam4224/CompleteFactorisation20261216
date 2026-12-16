-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0351
public import DZ436.P0287
public import DZ436.P0348
public import DZ436.P0261
public import DZ436.P0319
public import DZ436.P0343
public import DZ436.P0273
public import DZ436.P0309
public import DedekindZetaZeroFree.LFunctions.Dedekind.IdealNormSeries
public import DedekindZetaZeroFree.Arithmetic.RayClasses.Character

@[expose] public section

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Fourier.SchwartzPeriodizationCoefficients
section







noncomputable section

open Module MeasureTheory Set
open scoped FourierTransform RealInnerProductSpace

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ι : Type*} [Fintype ι]

theorem continuous_intPeriodization_coordinateSchwartz (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (b : Basis ι ℤ L)
    (f : SchwartzMap E ℂ) :
    Continuous (intPeriodization
      (fun x => f ((b.ofZLatticeBasis ℝ L).equivFun.symm x))) := by
  classical
  have hF : Summable (coordinateSchwartzTranslate L b f) := by
    apply ContinuousMap.summable_of_locally_summable_norm
    intro K
    exact schwartzLatticeDecay_coordinates L b f K
  have hcont : Continuous (fun x : ι → ℝ =>
      (∑' n, coordinateSchwartzTranslate L b f n) x) :=
    (∑' n, coordinateSchwartzTranslate L b f n).continuous
  have heval (x : ι → ℝ) :
      (∑' n, coordinateSchwartzTranslate L b f n) x =
        intPeriodization
          (fun x => f ((b.ofZLatticeBasis ℝ L).equivFun.symm x)) x := by
    rw [← ContinuousMap.tsum_apply hF x]
    rfl
  rw [show intPeriodization
        (fun x => f ((b.ofZLatticeBasis ℝ L).equivFun.symm x)) =
      fun x => (∑' n, coordinateSchwartzTranslate L b f n) x from
    funext fun x => (heval x).symm]
  exact hcont

def schwartzTorusPeriodization (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (b : Basis ι ℤ L)
    (f : SchwartzMap E ℂ) : C(UnitAddTorus ι, ℂ) :=
  torusPeriodization
    (fun x => f ((b.ofZLatticeBasis ℝ L).equivFun.symm x))
    (continuous_intPeriodization_coordinateSchwartz L b f)

@[simp] theorem schwartzTorusPeriodization_apply_quotient (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (b : Basis ι ℤ L)
    (f : SchwartzMap E ℂ) (x : ι → ℝ) :
    schwartzTorusPeriodization L b f (torusQuotientMap x) =
      ∑' k : ι → ℤ,
        f ((b.ofZLatticeBasis ℝ L).equivFun.symm
          (x + fun i => (k i : ℝ))) := by
  exact torusPeriodization_apply_quotient _ _ x

noncomputable def coordinateFourierSchwartz (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (b : Basis ι ℤ L)
    (f : SchwartzMap E ℂ) (n : ι → ℤ) (x : ι → ℝ) : ℂ :=
  coordinateFourierCharacter n x *
    f ((b.ofZLatticeBasis ℝ L).equivFun.symm x)

noncomputable def coordinateFourierSchwartzTranslate
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) (f : SchwartzMap E ℂ) (n k : ι → ℤ)
    (x : ι → ℝ) : ℂ :=
  coordinateFourierCharacter n x *
    f ((b.ofZLatticeBasis ℝ L).equivFun.symm
      (x + fun i => (k i : ℝ)))

noncomputable def ambientFourierSchwartz (f : SchwartzMap E ℂ)
    (w y : E) : ℂ :=
  𝐞 (-(inner ℝ y w)) • f y

private theorem continuous_coordinateFourierCharacter (n : ι → ℤ) :
    Continuous (coordinateFourierCharacter n) := by
  unfold coordinateFourierCharacter
  exact (UnitAddTorus.mFourier (-n)).continuous.comp
    (continuous_pi fun i =>
      continuous_quotient_mk'.comp (continuous_apply i))

private theorem coordinateFourierCharacter_add_intPi
    (n k : ι → ℤ) (x : ι → ℝ) :
    coordinateFourierCharacter n ((fun i => (k i : ℝ)) + x) =
      coordinateFourierCharacter n x := by
  unfold coordinateFourierCharacter
  congr 1
  rw [add_comm]
  exact torusQuotientMap_add_intPi x k

private theorem continuous_coordinateFourierSchwartz
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) (f : SchwartzMap E ℂ) (n : ι → ℤ) :
    Continuous (coordinateFourierSchwartz L b f n) := by
  unfold coordinateFourierSchwartz
  exact (continuous_coordinateFourierCharacter n).mul
    (f.continuous.comp (LinearEquiv.toContinuousLinearEquiv
      (b.ofZLatticeBasis ℝ L).equivFun.symm).continuous)

private theorem continuous_coordinateFourierSchwartzTranslate
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) (f : SchwartzMap E ℂ) (n k : ι → ℤ) :
    Continuous (coordinateFourierSchwartzTranslate L b f n k) := by
  unfold coordinateFourierSchwartzTranslate
  refine (continuous_coordinateFourierCharacter n).mul ?_
  exact f.continuous.comp
    ((LinearEquiv.toContinuousLinearEquiv
      (b.ofZLatticeBasis ℝ L).equivFun.symm).continuous.comp
        (continuous_id.add continuous_const))

private theorem coordinateFourierSchwartz_add_intPi
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) (f : SchwartzMap E ℂ) (n k : ι → ℤ) (x : ι → ℝ) :
    coordinateFourierSchwartz L b f n ((fun i => (k i : ℝ)) + x) =
      coordinateFourierSchwartzTranslate L b f n k x := by
  rw [coordinateFourierSchwartz, coordinateFourierSchwartzTranslate,
    coordinateFourierCharacter_add_intPi]
  congr 1
  rw [add_comm]

private theorem coordinateFourierSchwartz_eq_ambient [DecidableEq ι]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) (f : SchwartzMap E ℂ) (n : ι → ℤ) (x : ι → ℝ) :
    coordinateFourierSchwartz L b f n x =
      ambientFourierSchwartz f (dualLatticePoint L b n)
        ((b.ofZLatticeBasis ℝ L).equivFun.symm x) := by
  rw [coordinateFourierSchwartz, ambientFourierSchwartz,
    coordinateFourierCharacter, mFourier_neg_torusQuotientMap,
    real_inner_comm,
    inner_dualLatticePoint_ofZLatticeBasis_equivFun_symm]
  simp only [Circle.smul_def, Real.fourierChar_apply]
  push_cast
  ring_nf

private theorem integrable_coordinateFourierSchwartz
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) (f : SchwartzMap E ℂ) (n : ι → ℤ) :
    Integrable (coordinateFourierSchwartz L b f n) := by
  have hbase : Integrable (fun x : ι → ℝ =>
      f ((b.ofZLatticeBasis ℝ L).equivFun.symm x)) :=
    integrable_comp_ofZLatticeBasis_equivFun_symm L b f.integrable
  refine hbase.congr'
    (continuous_coordinateFourierSchwartz L b f n).aestronglyMeasurable ?_
  filter_upwards with x
  rw [coordinateFourierSchwartz, norm_mul, norm_coordinateFourierCharacter,
    one_mul]

private theorem summable_integral_norm_coordinateFourierSchwartzTranslate
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) (f : SchwartzMap E ℂ) (n : ι → ℤ) :
    Summable (fun k : ι → ℤ =>
      ∫ x in {x : ι → ℝ | ∀ i, x i ∈ Ioc 0 1},
        ‖coordinateFourierSchwartzTranslate L b f n k x‖) := by
  classical
  let S : Set (ι → ℝ) := {x | ∀ i, x i ∈ Ioc 0 1}
  let K : TopologicalSpace.Compacts (ι → ℝ) :=
    ⟨Icc (0 : ι → ℝ) 1, isCompact_Icc⟩
  have hSK : S ⊆ K := fun x hx =>
    ⟨fun i => (hx i).1.le, fun i => (hx i).2⟩
  have hS : MeasurableSet S := measurableSet_pi_Ioc
  have hKsum := schwartzLatticeDecay_coordinates L b f K
  have hmeasure : volume S < (⊤ : ENNReal) :=
    lt_of_le_of_lt (measure_mono hSK) K.2.measure_lt_top
  have hbound (k : ι → ℤ) :
      ∫ x in S, ‖coordinateFourierSchwartzTranslate L b f n k x‖ ≤
        volume.real S *
          ‖(coordinateSchwartzTranslate L b f k).restrict K‖ := by
    have hInt : IntegrableOn
        (fun x => ‖coordinateFourierSchwartzTranslate L b f n k x‖) S :=
      ((continuous_coordinateFourierSchwartzTranslate L b f n k).norm.integrableOn_Icc).mono_set hSK
    have hConst : IntegrableOn (fun _ : ι → ℝ =>
        ‖(coordinateSchwartzTranslate L b f k).restrict K‖) S :=
      integrableOn_const (ne_of_lt hmeasure)
    calc
      ∫ x in S, ‖coordinateFourierSchwartzTranslate L b f n k x‖ ≤
          ∫ _x in S,
            ‖(coordinateSchwartzTranslate L b f k).restrict K‖ := by
        apply integral_mono_ae hInt hConst
        filter_upwards [ae_restrict_mem hS] with x hx
        rw [coordinateFourierSchwartzTranslate, norm_mul,
          norm_coordinateFourierCharacter, one_mul]
        exact ContinuousMap.norm_coe_le_norm
          ((coordinateSchwartzTranslate L b f k).restrict K) ⟨x, hSK hx⟩
      _ = volume.real S *
          ‖(coordinateSchwartzTranslate L b f k).restrict K‖ := by simp
  apply Summable.of_nonneg_of_le
      (fun _ => integral_nonneg fun _ => norm_nonneg _) hbound
  exact hKsum.mul_left (volume.real S)

private theorem integral_tsum_coordinateFourierSchwartzTranslate
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) (f : SchwartzMap E ℂ) (n : ι → ℤ) :
    ∫ x in {x : ι → ℝ | ∀ i, x i ∈ Ioc 0 1},
        ∑' k : ι → ℤ, coordinateFourierSchwartzTranslate L b f n k x =
      ∑' k : ι → ℤ,
        ∫ x in {x : ι → ℝ | ∀ i, x i ∈ Ioc 0 1},
          coordinateFourierSchwartzTranslate L b f n k x := by
  classical
  symm
  apply integral_tsum_of_summable_integral_norm
  · intro k
    let S : Set (ι → ℝ) := {x | ∀ i, x i ∈ Ioc 0 1}
    let K : Set (ι → ℝ) := Icc 0 1
    have hSK : S ⊆ K := fun x hx =>
      ⟨fun i => (hx i).1.le, fun i => (hx i).2⟩
    exact ((continuous_coordinateFourierSchwartzTranslate L b f n k).integrableOn_Icc).mono_set hSK
  · exact summable_integral_norm_coordinateFourierSchwartzTranslate L b f n

private theorem integral_ambientFourierSchwartz (f : SchwartzMap E ℂ)
    (w : E) :
    (∫ y : E, ambientFourierSchwartz f w y) =
      (FourierTransform.fourier f) w := by
  rw [show (FourierTransform.fourier f) w = 𝓕 (f : E → ℂ) w from rfl,
    Real.fourier_eq]
  rfl

private theorem toNNReal_inv_smul (c : ℝ) (hc : 0 < c) (z : ℂ) :
    (Real.toNNReal c)⁻¹ • z = (c : ℂ)⁻¹ * z := by
  rw [NNReal.smul_def, Complex.real_smul]
  congr 1
  rw [NNReal.coe_inv, Real.coe_toNNReal _ (le_of_lt hc), Complex.ofReal_inv]

private theorem integral_coordinateFourierSchwartz [DecidableEq ι]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) (f : SchwartzMap E ℂ) (n : ι → ℤ) :
    (∫ x : ι → ℝ, coordinateFourierSchwartz L b f n x) =
      (ZLattice.covolume L : ℂ)⁻¹ *
        (FourierTransform.fourier f) (dualLatticePoint L b n) := by
  have hfun : (fun x : ι → ℝ => coordinateFourierSchwartz L b f n x) =
      fun x => ambientFourierSchwartz f (dualLatticePoint L b n)
        ((b.ofZLatticeBasis ℝ L).equivFun.symm x) := by
    funext x
    exact coordinateFourierSchwartz_eq_ambient L b f n x
  rw [hfun, integral_comp_ofZLatticeBasis_equivFun_symm L b
      (fun y => ambientFourierSchwartz f (dualLatticePoint L b n) y),
    integral_ambientFourierSchwartz f (dualLatticePoint L b n)]
  exact toNNReal_inv_smul (ZLattice.covolume L volume) (ZLattice.covolume_pos L volume) _

theorem mFourierCoeff_schwartzTorusPeriodization (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] [DecidableEq ι]
    (b : Basis ι ℤ L) (f : SchwartzMap E ℂ) (n : ι → ℤ) :
    UnitAddTorus.mFourierCoeff (schwartzTorusPeriodization L b f) n =
      (ZLattice.covolume L : ℂ)⁻¹ *
        (FourierTransform.fourier f) (dualLatticePoint L b n) := by
  classical
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ n 0]
  simp only [Pi.zero_apply, zero_add]
  have hpoint (x : ι → ℝ) :
      UnitAddTorus.mFourier (-n) (fun i => (x i : UnitAddCircle)) •
          schwartzTorusPeriodization L b f (fun i => (x i : UnitAddCircle)) =
        ∑' k : ι → ℤ, coordinateFourierSchwartzTranslate L b f n k x := by
    rw [schwartzTorusPeriodization, show (fun i => (x i : UnitAddCircle)) = torusQuotientMap x from rfl,
      torusPeriodization_apply_quotient]
    unfold intPeriodization coordinateFourierSchwartzTranslate
      coordinateFourierCharacter
    rw [smul_eq_mul, tsum_mul_left]
  simp_rw [hpoint]
  rw [integral_tsum_coordinateFourierSchwartzTranslate L b f n,
    ← integral_coordinateFourierSchwartz L b f n,
    integral_eq_tsum_integral_pi_Ioc (coordinateFourierSchwartz L b f n)
      (integrable_coordinateFourierSchwartz L b f n)]
  apply tsum_congr
  intro k
  apply setIntegral_congr_fun measurableSet_pi_Ioc
  intro x hx
  exact (coordinateFourierSchwartz_add_intPi L b f n k x).symm

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Poisson.SchwartzLattice
section






/-
Copyright (c) 2026 The FLT Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FLT Project

The Fourier-series evaluation below adapts the proof of
`latticeGaussian_poissonSummation_of_basis` from
https://github.com/LeanPool/lean-pool, commit
68aa6ee63d20ad76bcc15f595adfc72949991f06,
LeanPool/Odlyzko/Theta/PoissonSummation.lean.
The upstream Apache-2.0 license is included in
DedekindZetaZeroFree/LICENSE.
-/

noncomputable section

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem schwartzLatticePoisson (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (f : SchwartzMap E ℂ) :
    Summable (fun ℓ : L => ‖f (ℓ : E)‖) ∧
      Summable (fun ξ : dualLattice L =>
        ‖(FourierTransform.fourier f) (ξ : E)‖) ∧
      HasSum (fun ℓ : L => f (ℓ : E))
        ((ZLattice.covolume L : ℂ)⁻¹ *
          ∑' ξ : dualLattice L, (FourierTransform.fourier f) (ξ : E)) := by
  classical
  let b := Module.Free.chooseBasis ℤ L
  let ι := Module.Free.ChooseBasisIndex ℤ L
  letI := Fintype.ofFinite ι
  letI : IsZLattice ℝ (dualLattice L) := by
    constructor
    rw [← span_range_dualRealBasis L b]
    exact ZSpan.span_top (dualRealBasis L b)
  have habs : Summable (fun ℓ : L => ‖f (ℓ : E)‖) := by
    simpa only [zero_add] using schwartzLatticeDecay_pointwise L f 0
  have hdualabs : Summable (fun ξ : dualLattice L =>
      ‖(FourierTransform.fourier f) (ξ : E)‖) := by
    simpa only [zero_add] using
      schwartzLatticeDecay_pointwise (dualLattice L) (FourierTransform.fourier f) 0
  refine ⟨habs, hdualabs, ?_⟩
  have hdual : Summable (fun n : ι → ℤ =>
      (FourierTransform.fourier f) (dualLatticePoint L b n)) := by
    have hs := (Equiv.summable_iff
      (e := (dualLatticeBasis L b).equivFun.toEquiv.symm)).mpr hdualabs.of_norm
    exact hs
  have hcoeff : Summable
      (UnitAddTorus.mFourierCoeff (schwartzTorusPeriodization L b f)) := by
    change Summable (fun n : ι → ℤ =>
      UnitAddTorus.mFourierCoeff (schwartzTorusPeriodization L b f) n)
    simp_rw [mFourierCoeff_schwartzTorusPeriodization]
    exact hdual.mul_left _
  have hseries := UnitAddTorus.hasSum_mFourier_series_apply_of_summable
    hcoeff (0 : UnitAddTorus ι)
  have hsum : (∑' n : ι → ℤ,
      UnitAddTorus.mFourierCoeff (schwartzTorusPeriodization L b f) n) =
      schwartzTorusPeriodization L b f 0 := by
    rw [← hseries.tsum_eq]
    apply tsum_congr
    intro n
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk,
      Pi.zero_apply, fourier_eval_zero, Finset.prod_const_one,
      smul_eq_mul, mul_one]
  have hzero : schwartzTorusPeriodization L b f 0 = ∑' ℓ : L, f (ℓ : E) := by
    rw [show (0 : UnitAddTorus ι) = torusQuotientMap (0 : ι → ℝ) by rfl,
      schwartzTorusPeriodization_apply_quotient]
    simp_rw [zero_add, ofZLatticeBasis_equivFun_symm_intCast]
    exact b.equivFun.toEquiv.symm.tsum_eq (fun ℓ : L => f (ℓ : E))
  have heq : (∑' ℓ : L, f (ℓ : E)) =
      (ZLattice.covolume L : ℂ)⁻¹ *
        ∑' ξ : dualLattice L, (FourierTransform.fourier f) (ξ : E) := by
    rw [← hzero, ← hsum]
    simp_rw [mFourierCoeff_schwartzTorusPeriodization]
    rw [tsum_mul_left]
    congr 1
    exact (dualLatticeBasis L b).equivFun.toEquiv.symm.tsum_eq
      (fun ξ : dualLattice L => (FourierTransform.fourier f) (ξ : E))
  rw [← heq]
  exact habs.of_norm.hasSum

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Fourier.ParityAffineCovariance
section







noncomputable section

open Classical NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding

namespace DedekindZetaZeroFree.AbelianQuotient.RayParity.AffineFourier

variable (K : Type) [Field K] [NumberField K]

def positiveScaling (q : InfinitePlace K → ℝ) (hq : ∀ v, 0 < q v) :
    euclidean.mixedSpace K ≃L[ℝ] euclidean.mixedSpace K :=
  Theta.traceRadialScale K q (fun v ↦ ne_of_gt (hq v))

theorem positiveScaling_apply (q : InfinitePlace K → ℝ)
    (hq : ∀ v, 0 < q v) (x : euclidean.mixedSpace K) :
    positiveScaling K q hq x = Q K q x := by
  exact (Q_eq_traceRadialScale K q (fun v ↦ ne_of_gt (hq v)) x).symm

theorem positiveScaling_symm_apply (q : InfinitePlace K → ℝ)
    (hq : ∀ v, 0 < q v) (x : euclidean.mixedSpace K) :
    (positiveScaling K q hq).symm x = Q K (fun v ↦ (q v)⁻¹) x := by
  exact (Theta.traceRadialScale_symm_apply K q (fun v ↦ ne_of_gt (hq v)) x).trans
    (Q_eq_traceRadialScale K (fun v ↦ (q v)⁻¹)
      (fun v ↦ inv_ne_zero (ne_of_gt (hq v))) x).symm

theorem det_positiveScaling (q : InfinitePlace K → ℝ)
    (hq : ∀ v, 0 < q v) :
    LinearMap.det (positiveScaling K q hq).toLinearMap = J K q := by
  rw [positiveScaling, Theta.det_traceRadialScale, J]
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun v : InfinitePlace K ↦ IsReal v)]
  simp only [mult_isReal, pow_one]
  congr 1
  exact (Fintype.prod_equiv
    (Equiv.subtypeEquivRight
      (fun v : InfinitePlace K ↦ not_isReal_iff_isComplex))
    (fun v ↦ q v.1 ^ v.1.mult) (fun v ↦ q v.1 ^ 2)
    (fun v ↦ by simp [mult, v.2])).symm

theorem J_pos (q : InfinitePlace K → ℝ) (hq : ∀ v, 0 < q v) :
    0 < J K q := by
  exact Finset.prod_pos (fun v _ ↦ pow_pos (hq v) _)

def shiftedSchwartz (δ : Finset (RayCoset.RealPlaces K))
    (q : InfinitePlace K → ℝ) (hq : ∀ v, 0 < q v)
    (z : euclidean.mixedSpace K) : SchwartzMap (euclidean.mixedSpace K) ℂ :=
  affineSchwartz (rayParitySchwartz K δ) (positiveScaling K q hq) z

theorem shiftedSchwartz_apply (δ : Finset (RayCoset.RealPlaces K))
    (q : InfinitePlace K → ℝ) (hq : ∀ v, 0 < q v)
    (z x : euclidean.mixedSpace K) :
    shiftedSchwartz K δ q hq z x = gδ K δ (Q K q (z + x)) := by
  rw [shiftedSchwartz, affineSchwartz_apply, rayParitySchwartz_apply,
    positiveScaling_apply]

theorem fourier_shiftedSchwartz (δ : Finset (RayCoset.RealPlaces K))
    (q : InfinitePlace K → ℝ) (hq : ∀ v, 0 < q v)
    (z ξ : euclidean.mixedSpace K) :
    (FourierTransform.fourier (shiftedSchwartz K δ q hq z)) ξ =
      (J K q : ℂ)⁻¹ * εδ K δ *
        Complex.exp (2 * Real.pi * Complex.I * (inner ℝ ξ z : ℂ)) *
        gδ K δ (Q K (fun v ↦ (q v)⁻¹) ξ) := by
  have hadj : (positiveScaling K q hq).symm.toContinuousLinearMap.adjoint ξ =
      Q K (fun v ↦ (q v)⁻¹) ξ := by
    apply ext_inner_right ℝ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_left]
    change inner ℝ ξ ((positiveScaling K q hq).symm y) = _
    rw [positiveScaling_symm_apply]
    rw [Q_eq_traceRadialScale K (fun v ↦ (q v)⁻¹)
      (fun v ↦ inv_ne_zero (ne_of_gt (hq v))) ξ,
      Q_eq_traceRadialScale K (fun v ↦ (q v)⁻¹)
      (fun v ↦ inv_ne_zero (ne_of_gt (hq v))) y]
    exact (Theta.inner_traceRadialScale K (fun v ↦ (q v)⁻¹)
      (fun v ↦ inv_ne_zero (ne_of_gt (hq v))) ξ y).symm
  rw [shiftedSchwartz, affineFourierCovariance, hadj, det_positiveScaling,
    abs_of_pos (J_pos K q hq)]
  have hf : (rayParitySchwartz K δ : euclidean.mixedSpace K → ℂ) = gδ K δ := by
    ext x
    exact rayParitySchwartz_apply K δ x
  rw [SchwartzMap.fourier_coe, hf, FourierMellin.fourier]
  ring

theorem gδ_zero (δ : Finset (RayCoset.RealPlaces K)) :
    gδ K δ 0 = if δ = ∅ then 1 else 0 := by
  classical
  by_cases hδ : δ = ∅
  · simp [gδ, hδ, Theta.latticeGaussian]
  · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hδ
    have hp : (∏ v ∈ δ, (Theta.traceRealCoordinateCLM K v 0 : ℂ)) = 0 :=
      Finset.prod_eq_zero hv (by simp)
    simp [gδ, hp, hδ]

end DedekindZetaZeroFree.AbelianQuotient.RayParity.AffineFourier

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Poisson.ShiftedParityGaussian
section







noncomputable section

open Classical NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding

namespace DedekindZetaZeroFree.AbelianQuotient.RayParity.ShiftedPoisson

variable (K : Type) [Field K] [NumberField K]

private lemma norm_εδ (δ : Finset (RayCoset.RealPlaces K)) : ‖εδ K δ‖ = 1 := by
  rw [εδ, norm_pow, norm_neg, Complex.norm_I, one_pow]

private lemma norm_phase (a : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (a : ℂ))‖ = 1 := by
  have h : 2 * Real.pi * Complex.I * (a : ℂ) =
      ((2 * Real.pi * a : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma norm_inv_J (q : InfinitePlace K → ℝ) (hq : ∀ v, 0 < q v) :
    ‖(J K q : ℂ)⁻¹‖ = |J K q|⁻¹ := by
  rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs, abs_inv]

private lemma norm_fourier (δ : Finset (RayCoset.RealPlaces K))
    (q : InfinitePlace K → ℝ) (hq : ∀ v, 0 < q v)
    (z ξ : euclidean.mixedSpace K) :
    ‖(FourierTransform.fourier (AffineFourier.shiftedSchwartz K δ q hq z)) ξ‖ =
      |J K q|⁻¹ * ‖gδ K δ (Q K (fun v ↦ (q v)⁻¹) ξ)‖ := by
  rw [AffineFourier.fourier_shiftedSchwartz, norm_mul, norm_mul, norm_mul,
    norm_inv_J K q hq, norm_εδ, norm_phase]
  ring

theorem poisson (L : Submodule ℤ (euclidean.mixedSpace K))
    [DiscreteTopology L] [IsZLattice ℝ L]
    (δ : Finset (RayCoset.RealPlaces K))
    (q : InfinitePlace K → ℝ) (hq : ∀ v, 0 < q v)
    (z : euclidean.mixedSpace K) :
    Summable (fun ℓ : L => ‖gδ K δ (Q K q (z + (ℓ : euclidean.mixedSpace K)))‖) ∧
      Summable (fun ξ : Theta.dualLattice L =>
        ‖Complex.exp (2 * Real.pi * Complex.I *
            (inner ℝ (ξ : euclidean.mixedSpace K) z : ℂ)) *
          gδ K δ (Q K (fun v ↦ (q v)⁻¹) (ξ : euclidean.mixedSpace K))‖) ∧
      HasSum (fun ℓ : L => gδ K δ (Q K q (z + (ℓ : euclidean.mixedSpace K))))
        (((ZLattice.covolume L * J K q : ℝ) : ℂ)⁻¹ * εδ K δ *
          ∑' ξ : Theta.dualLattice L,
            Complex.exp (2 * Real.pi * Complex.I *
                (inner ℝ (ξ : euclidean.mixedSpace K) z : ℂ)) *
              gδ K δ (Q K (fun v ↦ (q v)⁻¹) (ξ : euclidean.mixedSpace K))) := by
  obtain ⟨hprimal, hdual, hHas⟩ :=
    Theta.schwartzLatticePoisson L (AffineFourier.shiftedSchwartz K δ q hq z)
  refine ⟨?_, ?_, ?_⟩
  · refine hprimal.congr (fun ℓ => ?_)
    rw [AffineFourier.shiftedSchwartz_apply]
  · have hA : Summable (fun ξ : Theta.dualLattice L =>
        |J K q|⁻¹ * ‖gδ K δ (Q K (fun v ↦ (q v)⁻¹)
          (ξ : euclidean.mixedSpace K))‖) :=
      hdual.congr (fun ξ => norm_fourier K δ q hq z (ξ : euclidean.mixedSpace K))
    have hbase : Summable (fun ξ : Theta.dualLattice L =>
        ‖gδ K δ (Q K (fun v ↦ (q v)⁻¹) (ξ : euclidean.mixedSpace K))‖) := by
      have h2 := hA.mul_left (|J K q|)
      refine h2.congr (fun ξ => ?_)
      rw [← mul_assoc, mul_inv_cancel₀
        (ne_of_gt (abs_pos.mpr (ne_of_gt (AffineFourier.J_pos K q hq)))), one_mul]
    refine hbase.congr (fun ξ => ?_)
    rw [norm_mul, norm_phase, one_mul]
  · set S : ℂ := ∑' ξ : Theta.dualLattice L,
        Complex.exp (2 * Real.pi * Complex.I *
            (inner ℝ (ξ : euclidean.mixedSpace K) z : ℂ)) *
          gδ K δ (Q K (fun v ↦ (q v)⁻¹) (ξ : euclidean.mixedSpace K)) with hS
    have htsum : ∑' ξ : Theta.dualLattice L,
        (FourierTransform.fourier (AffineFourier.shiftedSchwartz K δ q hq z))
          (ξ : euclidean.mixedSpace K) = (J K q : ℂ)⁻¹ * εδ K δ * S := by
      rw [hS]
      rw [tsum_congr (fun ξ : Theta.dualLattice L =>
        AffineFourier.fourier_shiftedSchwartz K δ q hq z (ξ : euclidean.mixedSpace K))]
      rw [tsum_congr (fun ξ : Theta.dualLattice L =>
        mul_assoc ((J K q : ℂ)⁻¹ * εδ K δ)
          (Complex.exp (2 * Real.pi * Complex.I *
            (inner ℝ (ξ : euclidean.mixedSpace K) z : ℂ)))
          (gδ K δ (Q K (fun v ↦ (q v)⁻¹) (ξ : euclidean.mixedSpace K))))]
      rw [tsum_mul_left]
    rw [htsum] at hHas
    have hHas' : HasSum (fun ℓ : L =>
        gδ K δ (Q K q (z + (ℓ : euclidean.mixedSpace K))))
        ((ZLattice.covolume L : ℂ)⁻¹ * ((J K q : ℂ)⁻¹ * εδ K δ * S)) := by
      simpa only [AffineFourier.shiftedSchwartz_apply] using hHas
    have hval : (ZLattice.covolume L : ℂ)⁻¹ * ((J K q : ℂ)⁻¹ * εδ K δ * S) =
        ((ZLattice.covolume L * J K q : ℝ) : ℂ)⁻¹ * εδ K δ * S := by
      rw [Complex.ofReal_mul, mul_inv_rev]
      ring
    rw [hval] at hHas'
    exact hHas'

end DedekindZetaZeroFree.AbelianQuotient.RayParity.ShiftedPoisson

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Mellin.RegularizedCompactRegionBounds
section







noncomputable section
open scoped NumberField Classical ContDiff Topology
open MeasureTheory Filter

namespace DedekindZetaZeroFree.LargeSieve.Vendor

private lemma iteratedDeriv_eq_zero_of_lt_support (b : ℝ) (h : ℝ → ℂ)
    (hpos : PositiveSideSupport b h) (m : ℕ) :
    ∀ x : ℝ, b < x → iteratedDeriv m h x = 0 := by
  induction m with
  | zero => intro x hx; simpa using hpos x hx
  | succ m ih =>
    intro x hx
    rw [iteratedDeriv_succ]
    have h1 : iteratedDeriv m h =ᶠ[𝓝 x] (fun _ : ℝ => (0 : ℂ)) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx) (fun y hy => ih y hy)
    simpa using h1.deriv_eq

private lemma norm_iteratedDeriv_le_S (b : ℝ) (hb : 0 < b) (m : ℕ) (h : ℝ → ℂ)
    (hh : ContDiff ℝ ∞ h) {x : ℝ} (hx : x ∈ Set.Icc 0 b) :
    ‖iteratedDeriv m h x‖ ≤ S b m h := by
  have hfin := S_finite b hb m h hh
  have hterm : ‖iteratedDeriv m h x‖ ≤
      sSup ((fun y : ℝ => ‖iteratedDeriv m h y‖) '' Set.Icc 0 b) :=
    le_csSup (hfin m (Finset.mem_range.mpr (Nat.lt_succ_self m)))
      (Set.mem_image_of_mem _ hx)
  have hnonneg : ∀ i ∈ Finset.range (m + 1),
      0 ≤ sSup ((fun y : ℝ => ‖iteratedDeriv i h y‖) '' Set.Icc 0 b) := by
    intro i hi
    exact le_trans (norm_nonneg _)
      (le_csSup (hfin i hi) (Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr hb.le)))
  have hsingle : sSup ((fun y : ℝ => ‖iteratedDeriv m h y‖) '' Set.Icc 0 b) ≤ S b m h := by
    rw [S]
    exact Finset.single_le_sum hnonneg (Finset.mem_range.mpr (Nat.lt_succ_self m))
  exact hterm.trans hsingle

private lemma norm_mellin_le (b : ℝ) (hb : 0 < b) (m : ℕ) (h : ℝ → ℂ)
    (hh : ContDiff ℝ ∞ h) (hpos : PositiveSideSupport b h) (s : ℂ) (hs : 0 < s.re) :
    ‖mellin (iteratedDeriv m h) s‖ ≤ S b m h * b ^ s.re / s.re := by
  set g : ℝ → ℂ := iteratedDeriv m h with hg
  set σ : ℝ := s.re with hσ
  have hσpos : 0 < σ := by rw [hσ]; exact hs
  have hSnn : 0 ≤ S b m h := S_nonneg b hb m h hh
  have hgcont : Continuous g := by
    rw [hg]; exact hh.continuous_iteratedDeriv m (by simp)
  set F : ℝ → ℝ := Set.indicator (Set.Ioc (0 : ℝ) b) (fun t => S b m h * t ^ (σ - 1)) with hF
  have hFapply : ∀ t : ℝ, F t = if t ∈ Set.Ioc (0 : ℝ) b then S b m h * t ^ (σ - 1) else 0 := by
    intro t; rw [hF]; exact Set.indicator_apply ..
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) • g t‖ ≤ F t := by
    intro t ht
    have ht0 : 0 < t := ht
    have hnorm : ‖(t : ℂ) ^ (s - 1) • g t‖ = t ^ (σ - 1) * ‖g t‖ := by
      rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      congr 1
    rw [hnorm]
    by_cases htb : t ≤ b
    · have htmem : t ∈ Set.Ioc (0 : ℝ) b := ⟨ht0, htb⟩
      rw [hFapply t, if_pos htmem]
      have hgt : ‖g t‖ ≤ S b m h := by
        rw [hg]
        exact norm_iteratedDeriv_le_S b hb m h hh ⟨ht0.le, htb⟩
      calc t ^ (σ - 1) * ‖g t‖ ≤ t ^ (σ - 1) * S b m h := by gcongr
        _ = S b m h * t ^ (σ - 1) := by ring
    · have hnotmem : t ∉ Set.Ioc (0 : ℝ) b := fun hmem => htb hmem.2
      rw [hFapply t, if_neg hnotmem]
      have hg0 : g t = 0 := by
        rw [hg]
        exact iteratedDeriv_eq_zero_of_lt_support b h hpos m t (lt_of_not_ge htb)
      rw [hg0, norm_zero, mul_zero]

  have hφint : IntegrableOn (fun t : ℝ => S b m h * t ^ (σ - 1)) (Set.Ioc (0 : ℝ) b) := by
    have h1 : IntervalIntegrable (fun t : ℝ => t ^ (σ - 1)) volume (0 : ℝ) b :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    exact h1.1.const_mul (S b m h)
  have hFint : Integrable F volume := by
    rw [hF]
    exact (integrable_indicator_iff measurableSet_Ioc).2 hφint
  have hFintOn : IntegrableOn F (Set.Ioi (0 : ℝ)) volume := hFint.integrableOn

  have hFint_eq : ∫ t in Set.Ioi (0 : ℝ), F t = S b m h * b ^ σ / σ := by
    have h1 : ∫ t in Set.Ioi (0 : ℝ), F t = ∫ t, F t :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [hFapply x, if_neg]
        intro hmem
        exact hx hmem.1)
    have h2 : ∫ t, F t = ∫ t in Set.Ioc (0 : ℝ) b, (fun t : ℝ => S b m h * t ^ (σ - 1)) t := by
      rw [hF]
      exact integral_indicator measurableSet_Ioc
    have h3 : ∫ t in Set.Ioc (0 : ℝ) b, (fun t : ℝ => S b m h * t ^ (σ - 1)) t
        = ∫ t in (0 : ℝ)..b, (fun t : ℝ => S b m h * t ^ (σ - 1)) t :=
      (intervalIntegral.integral_of_le hb.le).symm
    have h4 : ∫ t in (0 : ℝ)..b, (fun t : ℝ => S b m h * t ^ (σ - 1)) t
        = S b m h * ∫ t in (0 : ℝ)..b, t ^ (σ - 1) :=
      intervalIntegral.integral_const_mul (S b m h) (fun t : ℝ => t ^ (σ - 1))
    have h5 : ∫ t in (0 : ℝ)..b, t ^ (σ - 1) = b ^ σ / σ := by
      rw [integral_rpow (Or.inl (by linarith))]
      have hσ' : σ - 1 + 1 = σ := by ring
      rw [hσ', Real.zero_rpow (ne_of_gt hσpos)]
      simp
    rw [h1, h2, h3, h4, h5]
    ring

  have hcont_cpow : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (s - 1)) (Set.Ioi (0 : ℝ)) :=
    fun t ht => (Complex.continuousAt_ofReal_cpow_const t (s - 1)
      (Or.inr (ne_of_gt ht))).continuousWithinAt
  have hint : Integrable (fun t : ℝ => ‖(t : ℂ) ^ (s - 1) • g t‖)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine Integrable.mono' hFintOn ?_ ?_
    · exact (hcont_cpow.smul hgcont.continuousOn).norm.aestronglyMeasurable measurableSet_Ioi
    · rw [ae_restrict_iff' measurableSet_Ioi]
      exact Eventually.of_forall (fun t ht => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hpt t ht)
  have hle : (fun t : ℝ => ‖(t : ℂ) ^ (s - 1) • g t‖) ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] F :=
    (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall (fun t ht => hpt t ht))
  calc ‖mellin g s‖
      ≤ ∫ t in Set.Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) • g t‖ := by
        rw [mellin]
        exact norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Ioi (0 : ℝ), F t := setIntegral_mono_ae_restrict hint hFintOn hle
    _ = S b m h * b ^ σ / σ := hFint_eq

private theorem originMellinQ_bound_of_re_bounds (b : ℝ) (hb : 0 < b) (K : Set ℂ) (σlo σhi : ℝ)
    (hK : IsCompact K)
    (hlo : ∀ s ∈ K, σlo ≤ s.re) (hhi : ∀ s ∈ K, s.re ≤ σhi) :
    ∃ N : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ h : ℝ → ℂ, ContDiff ℝ ∞ h → HasCompactSupport h → PositiveSideSupport b h →
        ∀ s : ℂ, s ∈ K → ‖originMellinQ h s‖ ≤ C * S b N h := by
  set m : ℕ := Nat.ceil (max 0 (-σlo)) + 1 with hm
  have hmσ : -(m : ℝ) < σlo := by
    have h1 : (-σlo : ℝ) ≤ max 0 (-σlo) := le_max_right _ _
    have h2 : max 0 (-σlo) ≤ (Nat.ceil (max 0 (-σlo)) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (max 0 (-σlo)) : ℝ) + 1 ≤ (m : ℝ) := by
      rw [hm]; push_cast; linarith
    linarith

  obtain ⟨CΓ, hCΓ⟩ : ∃ CΓ : ℝ, ∀ s ∈ K, ‖(Complex.Gammaℂ (s + (m : ℂ)))⁻¹‖ ≤ CΓ :=
    hK.exists_bound_of_continuousOn
      ((Complex.differentiable_Gammaℂ_inv.continuous.comp
        (continuous_id.add continuous_const)).continuousOn)

  obtain ⟨CB, hCB⟩ : ∃ CB : ℝ,
      ∀ x ∈ Set.Icc σlo σhi, ‖b ^ (x + m) / (x + m)‖ ≤ CB := by
    refine isCompact_Icc.exists_bound_of_continuousOn ?_
    apply ContinuousOn.div
    · exact (continuous_const.rpow (continuous_id.add continuous_const)
        (fun x => Or.inl (ne_of_gt hb))).continuousOn
    · fun_prop
    · intro x hx
      have : (0 : ℝ) < x + (m : ℝ) := by linarith [hx.1, hmσ]
      simpa using ne_of_gt this
  refine ⟨m, max CΓ 1 * max CB 1, by positivity, ?_⟩
  intro h hh hc hpos s hs
  have hslo : σlo ≤ s.re := hlo s hs
  have hsm : -(m : ℝ) < s.re := lt_of_lt_of_le hmσ hslo
  have hre : (s + (m : ℂ)).re = s.re + m := by simp
  have hrepos : 0 < (s + (m : ℂ)).re := by
    rw [hre]; push_cast; linarith
  have hSnn : 0 ≤ S b m h := S_nonneg b hb m h hh
  have h1 : ‖((-1 : ℂ) ^ m / (2 * (Real.pi : ℂ)) ^ m)‖ ≤ 1 := by
    rw [norm_div, norm_pow, norm_pow, norm_neg, norm_one, one_pow]
    have h2pi : (1 : ℝ) ≤ ‖(2 * (Real.pi : ℂ))‖ := by
      have hsq : ‖(2 * (Real.pi : ℂ))‖ ^ 2 = (2 * Real.pi) ^ 2 := by
        simp [Complex.sq_norm, Complex.normSq_ofReal, Complex.ofReal_mul]
      nlinarith [norm_nonneg (2 * (Real.pi : ℂ)), Real.pi_gt_three]
    exact div_le_one_of_le₀ (one_le_pow₀ h2pi) (by positivity)
  have h2 : ‖mellin (iteratedDeriv m h) (s + (m : ℂ))‖
      ≤ S b m h * b ^ (s + (m : ℂ)).re / (s + (m : ℂ)).re :=
    norm_mellin_le b hb m h hh hpos (s + (m : ℂ)) hrepos
  have h2' : ‖mellin (iteratedDeriv m h) (s + (m : ℂ))‖
      ≤ S b m h * (b ^ (s + (m : ℂ)).re / (s + (m : ℂ)).re) := by
    rw [← mul_div_assoc]; exact h2
  have h3 : ‖(Complex.Gammaℂ (s + (m : ℂ)))⁻¹‖ ≤ max CΓ 1 :=
    le_trans (hCΓ s hs) (le_max_left _ _)
  have h4 : b ^ (s + (m : ℂ)).re / (s + (m : ℂ)).re ≤ max CB 1 := by
    have hmem : s.re ∈ Set.Icc σlo σhi := ⟨hslo, hhi s hs⟩
    have hthis := hCB s.re hmem
    rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hb.le _) (by linarith [hsm]))] at hthis
    rw [hre]
    exact le_trans hthis (le_max_left _ _)
  rw [originMellinQ_eq_chart h hh hc m s hsm, originMellinChart]
  calc ‖((-1 : ℂ) ^ m / (2 * (Real.pi : ℂ)) ^ m) * mellin (iteratedDeriv m h) (s + (m : ℂ))
        * (Complex.Gammaℂ (s + (m : ℂ)))⁻¹‖
      ≤ ‖((-1 : ℂ) ^ m / (2 * (Real.pi : ℂ)) ^ m)‖ * ‖mellin (iteratedDeriv m h) (s + (m : ℂ))‖
        * ‖(Complex.Gammaℂ (s + (m : ℂ)))⁻¹‖ := by
        calc ‖((-1 : ℂ) ^ m / (2 * (Real.pi : ℂ)) ^ m) * mellin (iteratedDeriv m h) (s + (m : ℂ))
              * (Complex.Gammaℂ (s + (m : ℂ)))⁻¹‖
            ≤ ‖((-1 : ℂ) ^ m / (2 * (Real.pi : ℂ)) ^ m) * mellin (iteratedDeriv m h) (s + (m : ℂ))‖
              * ‖(Complex.Gammaℂ (s + (m : ℂ)))⁻¹‖ := norm_mul_le _ _
          _ ≤ (‖((-1 : ℂ) ^ m / (2 * (Real.pi : ℂ)) ^ m)‖
              * ‖mellin (iteratedDeriv m h) (s + (m : ℂ))‖) * ‖(Complex.Gammaℂ (s + (m : ℂ)))⁻¹‖ := by
              gcongr
              exact norm_mul_le _ _
    _ ≤ 1 * (S b m h * (b ^ (s + (m : ℂ)).re / (s + (m : ℂ)).re)) * (max CΓ 1) := by
        refine mul_le_mul (mul_le_mul h1 h2' (norm_nonneg _) zero_le_one) h3 (norm_nonneg _) ?_
        exact mul_nonneg zero_le_one (mul_nonneg hSnn (by positivity))
    _ ≤ (max CΓ 1 * max CB 1) * S b m h := by
        have hstep : S b m h * (b ^ (s + (m : ℂ)).re / (s + (m : ℂ)).re) ≤ S b m h * max CB 1 :=
          mul_le_mul_of_nonneg_left h4 hSnn
        calc 1 * (S b m h * (b ^ (s + (m : ℂ)).re / (s + (m : ℂ)).re)) * (max CΓ 1)
            ≤ (S b m h * max CB 1) * (max CΓ 1) := by
              rw [one_mul]
              exact mul_le_mul_of_nonneg_right hstep (by positivity)
          _ = (max CΓ 1 * max CB 1) * S b m h := by ring

theorem originMellinQ_compact_source_bound (b : ℝ) (hb : 0 < b)
    (K : Set ℂ) (hK : IsCompact K) :
    ∃ N : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ h : ℝ → ℂ, ContDiff ℝ ∞ h → HasCompactSupport h →
        PositiveSideSupport b h →
          ∀ s : ℂ, s ∈ K → ‖originMellinQ h s‖ ≤ C * S b N h := by
  by_cases hne : K.Nonempty
  · obtain ⟨s0, _, hmin⟩ := hK.exists_isMinOn hne (by fun_prop :
      ContinuousOn (fun s : ℂ => s.re) K)
    obtain ⟨s1, _, hmax⟩ := hK.exists_isMaxOn hne (by fun_prop :
      ContinuousOn (fun s : ℂ => s.re) K)
    exact originMellinQ_bound_of_re_bounds b hb K s0.re s1.re hK (fun s hs => hmin hs)
      (fun s hs => hmax hs)
  · exact ⟨0, 1, one_pos, fun h hh hc hpos s hs => absurd ⟨s, hs⟩ hne⟩

theorem originMellinQ_rectangle_source_bound (b : ℝ) (hb : 0 < b)
    (a a' : ℝ) :
    ∃ N : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ h : ℝ → ℂ, ContDiff ℝ ∞ h → HasCompactSupport h →
        PositiveSideSupport b h →
          ∀ s : ℂ, a ≤ s.re → s.re ≤ a' → |s.im| ≤ 1 →
            ‖originMellinQ h s‖ ≤ C * S b N h := by
  have hK : IsCompact {s : ℂ | a ≤ s.re ∧ s.re ≤ a' ∧ |s.im| ≤ 1} := by
    have himg : {s : ℂ | a ≤ s.re ∧ s.re ≤ a' ∧ |s.im| ≤ 1} =
        (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ''
          (Set.Icc a a' ×ˢ Set.Icc (-1 : ℝ) 1) := by
      ext s
      constructor
      · intro hs
        refine ⟨(s.re, s.im), ⟨⟨hs.1, hs.2.1⟩, ?_⟩, ?_⟩
        · have hs' : |s.im| ≤ 1 := hs.2.2
          rw [abs_le] at hs'
          exact ⟨hs'.1, hs'.2⟩
        · exact Complex.re_add_im s
      · rintro ⟨p, hp, rfl⟩
        simp only [Set.mem_prod, Set.mem_Icc] at hp
        have hre' : ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I).re = p.1 := by simp
        have him' : ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I).im = p.2 := by simp
        simp only [Set.mem_setOf_eq, hre', him']
        exact ⟨hp.1.1, hp.1.2, by rw [abs_le]; exact ⟨hp.2.1, hp.2.2⟩⟩
    rw [himg]
    exact (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  obtain ⟨N, C, hC, h⟩ := originMellinQ_bound_of_re_bounds b hb _ a a' hK (fun s hs => hs.1)
    (fun s hs => hs.2.1)
  exact ⟨N, C, hC, fun h' hh hc hpos s hs1 hs2 hs3 => h h' hh hc hpos s ⟨hs1, hs2, hs3⟩⟩

end DedekindZetaZeroFree.LargeSieve.Vendor

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Poisson.FieldTransform.SpectralMultiplier
section








set_option maxHeartbeats 1000000

noncomputable section

open scoped NumberField Classical ContDiff

namespace DedekindZetaZeroFree.LargeSieve

def B (D : ℝ) (r : ℕ) (h : ℝ → ℂ) (s : ℂ) : ℂ :=
  (D : ℂ) ^ (s - 1 / 2) * Complex.Gammaℂ s ^ r *
    ((Complex.Gammaℂ (1 - s))⁻¹) ^ (r - 1) * Vendor.originMellinQ h (1 - s)

private lemma kernelFactor_diff (D : ℝ) (r : ℕ) (hD : 0 < D)
    (s : ℂ) (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun z : ℂ => (D : ℂ) ^ (z - 1 / 2) *
      Complex.Gammaℂ z ^ r * (Complex.Gammaℂ (1 - z))⁻¹ ^ (r - 1)) s := by
  have hGam : DifferentiableAt ℂ Complex.Gamma s := by
    refine Complex.differentiableAt_Gamma s fun m h => ?_
    have h2 : s.re = -(m : ℝ) := by rw [h]; simp
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    rw [h2] at hs
    linarith
  have hnum : DifferentiableAt ℂ (fun z : ℂ => Complex.Gammaℂ z) s := by
    have heq : (fun z : ℂ => Complex.Gammaℂ z) =
        fun z : ℂ => (2 : ℂ) * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z := by
      funext z; rw [Complex.Gammaℂ_def]
    rw [heq]
    exact ((differentiableAt_const (2 : ℂ)).mul (differentiableAt_id.neg.const_cpow
      (Or.inl (by norm_num : (2 * (Real.pi : ℂ)) ≠ 0)))).mul hGam
  have hden : DifferentiableAt ℂ (fun z : ℂ => (Complex.Gammaℂ (1 - z))⁻¹) s :=
    Complex.differentiable_Gammaℂ_inv.differentiableAt.comp s
      ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id)
  have hpow : DifferentiableAt ℂ (fun z : ℂ => (D : ℂ) ^ (z - 1 / 2)) s :=
    (differentiableAt_id.sub (differentiableAt_const _)).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hD.ne'))
  exact (hpow.mul (hnum.pow r)).mul (hden.pow (r - 1))

theorem B_differentiableOn (D : ℝ) (r : ℕ) (h : ℝ → ℂ)
    (hD : 0 < D) (hr : 1 ≤ r) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) :
    DifferentiableOn ℂ (B D r h) {s : ℂ | 0 < s.re} := by
  intro s hs
  exact ((kernelFactor_diff D r hD s hs).mul
    ((Vendor.originMellinQ_differentiable h hh hhc).differentiableAt.comp s
      ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id))).differentiableWithinAt

private lemma kernel_S_mono (b : ℝ) (m n : ℕ) (h : ℝ → ℂ)
    (hmn : m ≤ n) : Vendor.S b m h ≤ Vendor.S b n h := by
  unfold Vendor.S
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.add_le_add_right hmn 1))
    (fun i _ _ => Real.sSup_nonneg fun y ⟨x, _, hy⟩ => hy ▸ norm_nonneg _)

private lemma kernel_power_bound (D a v : ℝ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, s.re ∈ Set.Icc a v →
      ‖(D : ℂ) ^ (s - 1 / 2)‖ ≤ C := by
  refine ⟨max (D ^ (a - 1 / 2)) (D ^ (v - 1 / 2)),
    lt_of_lt_of_le (Real.rpow_pos_of_pos hD _) (le_max_left _ _), ?_⟩
  intro s hs
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hD]
  have hre : (s - 1 / 2).re = s.re - 1 / 2 := by simp
  rw [hre]
  rcases le_total 1 D with h1 | h1
  · exact (Real.rpow_le_rpow_of_exponent_le h1 (by linarith [hs.2])).trans
      (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_exponent_ge hD h1 (by linarith [hs.1])).trans
      (le_max_left _ _)

private lemma kernel_small_factor_bound (D : ℝ) (r : ℕ) (a v : ℝ)
    (hD : 0 < D) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Set.Icc a v, ∀ t : ℝ, |t| ≤ 1 →
      ‖(D : ℂ) ^ (((σ : ℂ) + (t : ℂ) * Complex.I) - 1 / 2) *
        Complex.Gammaℂ ((σ : ℂ) + (t : ℂ) * Complex.I) ^ r *
        (Complex.Gammaℂ (1 - ((σ : ℂ) + (t : ℂ) * Complex.I)))⁻¹ ^ (r - 1)‖ ≤ C := by
  let f : ℂ → ℂ := fun z : ℂ => (D : ℂ) ^ (z - 1 / 2) * Complex.Gammaℂ z ^ r *
    (Complex.Gammaℂ (1 - z))⁻¹ ^ (r - 1)
  have hc : ContinuousOn (fun p : ℝ × ℝ => f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      (Set.Icc a v ×ˢ Set.Icc (-1 : ℝ) 1) := by
    intro p hp
    have hs : 0 < ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I).re := by
      simp only [Set.mem_prod, Set.mem_Icc] at hp
      simpa using lt_of_lt_of_le ha hp.1.1
    have hf : ContinuousAt f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) :=
      (kernelFactor_diff D r hD _ hs).continuousAt
    have hg : ContinuousAt (fun q : ℝ × ℝ =>
        (q.1 : ℂ) + (q.2 : ℂ) * Complex.I) p := by fun_prop
    exact (ContinuousAt.comp (f := fun q : ℝ × ℝ =>
      (q.1 : ℂ) + (q.2 : ℂ) * Complex.I) (x := p) hf hg).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨max C 0 + 1, by positivity, fun σ hσ t ht => ?_⟩
  exact (hC (σ, t) ⟨hσ, by simpa [Set.mem_Icc, abs_le] using ht⟩).trans
    (by linarith [le_max_left C 0])

private lemma kernel_large_identity (D : ℝ) (r : ℕ) (h : ℝ → ℂ)
    (hr : 1 ≤ r) (s : ℂ) (hs : s.im ≠ 0) :
    B D r h s = (D : ℂ) ^ (s - 1 / 2) *
      (Complex.Gammaℂ s / Complex.Gammaℂ (1 - s)) ^ r *
      (Complex.Gammaℂ (1 - s) * Vendor.originMellinQ h (1 - s)) := by
  have hne : Complex.Gammaℂ (1 - s) ≠ 0 := by
    rw [Complex.Gammaℂ_def]
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) ?_
    · exact Complex.cpow_ne_zero_iff.mpr
        (Or.inl (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
    · intro h0
      rw [Complex.Gamma_eq_zero_iff] at h0
      obtain ⟨m, hm⟩ := h0
      apply hs
      have him := congrArg Complex.im hm
      simpa using him
  have hp : (Complex.Gammaℂ (1 - s))⁻¹ ^ r * Complex.Gammaℂ (1 - s) =
      (Complex.Gammaℂ (1 - s))⁻¹ ^ (r - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ]
    simp [mul_assoc, hne]
  simp only [B, div_eq_mul_inv, mul_pow]
  calc _ = (D : ℂ) ^ (s - 1 * 2⁻¹) * Complex.Gammaℂ s ^ r *
      ((Complex.Gammaℂ (1 - s))⁻¹ ^ r * Complex.Gammaℂ (1 - s)) *
        Vendor.originMellinQ h (1 - s) := by rw [hp]
    _ = _ := by ring

theorem B_uniform_rapid_bound (D : ℝ) (r : ℕ) (b a v : ℝ) (k : ℕ)
    (hD : 0 < D) (hr : 1 ≤ r) (hb : 0 < b) (ha : 0 < a) (hav : a ≤ v) :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧
      ∀ h : ℝ → ℂ, ContDiff ℝ ∞ h → HasCompactSupport h →
        (∀ x : ℝ, b < x → h x = 0) →
        ∀ (σ : ℝ), σ ∈ Set.Icc a v → ∀ t : ℝ,
          (1 + |t|) ^ k * ‖B D r h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            C * Vendor.S b N h := by
  obtain ⟨CD, hCD, hpower⟩ := kernel_power_bound D a v hD
  obtain ⟨CG, l, hCG, hgamma⟩ := Vendor.gammaQuotient_polynomial_bound ha hav r
  obtain ⟨NH, CH, hCH, hlarge⟩ := Vendor.originMellin_source_vertical_bound b hb
    (1 - v) (1 - a) (by linarith) (k + l)
  obtain ⟨NQ, CQ, hCQ, hsmall⟩ := Vendor.originMellinQ_rectangle_source_bound b hb
    (1 - v) (1 - a)
  obtain ⟨CF, hCF, hfactor⟩ := kernel_small_factor_bound D r a v hD ha
  let Cbig := CD * CG * CH
  let Csmall := (2 : ℝ) ^ k * CF * CQ
  have hbig : 0 < Cbig := by dsimp [Cbig]; positivity
  have hsm : 0 < Csmall := by dsimp [Csmall]; positivity
  refine ⟨max NH NQ, Cbig + Csmall, by positivity, ?_⟩
  intro h hh hhc hpos σ hσ t
  have hSH : Vendor.S b NH h ≤ Vendor.S b (max NH NQ) h :=
    kernel_S_mono b NH _ h (le_max_left _ _)
  have hSQ : Vendor.S b NQ h ≤ Vendor.S b (max NH NQ) h :=
    kernel_S_mono b NQ _ h (le_max_right _ _)
  have hS : 0 ≤ Vendor.S b (max NH NQ) h := Vendor.S_nonneg b hb _ h hh
  let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hsre : s.re = σ := by simp [s]
  have hsim : s.im = t := by simp [s]
  have hreflect : 1 - s = ((1 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by
    dsimp [s]; push_cast; ring
  have hσ' : 1 - σ ∈ Set.Icc (1 - v) (1 - a) := ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  by_cases ht : 1 ≤ |t|
  · have hi : s.im ≠ 0 := by rw [hsim]; exact abs_pos.mp (lt_of_lt_of_le zero_lt_one ht)
    have hp := hpower s (by rwa [hsre])
    have hg := hgamma s (by rw [hsre]; exact hσ.1) (by rw [hsre]; exact hσ.2)
    rw [hsim] at hg
    have hH := hlarge h hh hhc hpos (1 - σ) (-t) hσ' (by simpa using ht)
    rw [abs_neg, ← hreflect] at hH
    change (1 + |t|) ^ k * ‖B D r h s‖ ≤ _
    rw [kernel_large_identity D r h hr s hi, norm_mul, norm_mul]
    calc
      (1 + |t|) ^ k *
          (‖(D : ℂ) ^ (s - 1 / 2)‖ *
            ‖(Complex.Gammaℂ s / Complex.Gammaℂ (1 - s)) ^ r‖ *
            ‖Complex.Gammaℂ (1 - s) * Vendor.originMellinQ h (1 - s)‖)
        ≤ (1 + |t|) ^ k * (CD * (CG * (1 + |t|) ^ l) *
            ‖Complex.Gammaℂ (1 - s) * Vendor.originMellinQ h (1 - s)‖) := by
              gcongr
      _ = CD * CG * ((1 + |t|) ^ (k + l) *
            ‖Complex.Gammaℂ (1 - s) * Vendor.originMellinQ h (1 - s)‖) := by
              rw [pow_add]; ring
      _ ≤ CD * CG * (CH * Vendor.S b NH h) :=
        mul_le_mul_of_nonneg_left hH (by positivity)
      _ = Cbig * Vendor.S b NH h := by dsimp [Cbig]; ring
      _ ≤ Cbig * Vendor.S b (max NH NQ) h :=
        mul_le_mul_of_nonneg_left hSH hbig.le
      _ ≤ (Cbig + Csmall) * Vendor.S b (max NH NQ) h := by
        gcongr; linarith
  · have ht1 : |t| ≤ 1 := le_of_lt (lt_of_not_ge ht)
    have hF := hfactor σ hσ t ht1
    have hQ := hsmall h hh hhc hpos (1 - s)
      (by simp [hsre]; linarith [hσ.2]) (by simp [hsre]; linarith [hσ.1])
      (by simp [hsim]; exact ht1)
    have hk : (1 + |t|) ^ k ≤ (2 : ℝ) ^ k := by gcongr; linarith
    change (1 + |t|) ^ k * ‖B D r h s‖ ≤ _
    unfold B
    rw [norm_mul]
    calc
      (1 + |t|) ^ k *
          (‖(D : ℂ) ^ (s - 1 / 2) * Complex.Gammaℂ s ^ r *
            (Complex.Gammaℂ (1 - s))⁻¹ ^ (r - 1)‖ *
            ‖Vendor.originMellinQ h (1 - s)‖)
        ≤ (2 : ℝ) ^ k * (CF * (CQ * Vendor.S b NQ h)) := by
          gcongr
      _ = Csmall * Vendor.S b NQ h := by dsimp [Csmall]; ring
      _ ≤ Csmall * Vendor.S b (max NH NQ) h :=
        mul_le_mul_of_nonneg_left hSQ hsm.le
      _ ≤ (Cbig + Csmall) * Vendor.S b (max NH NQ) h := by
        gcongr; linarith

theorem B_rapid_bound (D : ℝ) (r : ℕ) (h : ℝ → ℂ) (a v : ℝ) (k : ℕ)
    (hD : 0 < D) (hr : 1 ≤ r) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) (ha : 0 < a) (hav : a ≤ v) :
    ∃ C : ℝ, 0 < C ∧ ∀ (σ : ℝ), σ ∈ Set.Icc a v → ∀ t : ℝ,
      (1 + |t|) ^ k * ‖B D r h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C := by
  obtain ⟨K, hK, hK0⟩ := exists_compact_iff_hasCompactSupport.mpr hhc
  obtain ⟨b, hb⟩ := hK.bddAbove
  have hb0 : 0 < max b 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hpos : ∀ x : ℝ, max b 1 < x → h x = 0 := by
    intro x hx
    apply hK0 x
    intro hxK
    exact absurd (hb hxK) (not_le.mpr (lt_of_le_of_lt (le_max_left _ _) hx))
  obtain ⟨N, C, hC, hbound⟩ := B_uniform_rapid_bound D r (max b 1) a v k hD hr hb0 ha hav
  have hS : 0 ≤ Vendor.S (max b 1) N h := Vendor.S_nonneg _ hb0 N h hh
  refine ⟨C * Vendor.S (max b 1) N h + 1, by positivity, ?_⟩
  intro σ hσ t
  exact (hbound h hh hhc hpos σ hσ t).trans (by linarith)

end DedekindZetaZeroFree.LargeSieve

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Poisson.FieldTransform.MeromorphicSpectrumExtension
section






noncomputable section
open scoped Classical ContDiff

namespace DedekindZetaZeroFree.LargeSieve

def A (D : ℝ) (r : ℕ) (h : ℝ → ℂ) (s : ℂ) : ℂ :=
  (D : ℂ) ^ (s - 1 / 2) *
    (((2 * Real.pi : ℝ) : ℂ) * Complex.Gammaℂ (s + 1)) ^ r *
    ((Complex.Gammaℂ (1 - s))⁻¹) ^ (r - 1) * Vendor.originMellinQ h (1 - s)

private lemma differentiableAt_Gammaℂ {s : ℂ} (hs : ∀ m : ℕ, s ≠ -m) :
    DifferentiableAt ℂ Complex.Gammaℂ s := by
  have hfun : Complex.Gammaℂ =
      fun z : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z := by
    funext z; rw [Complex.Gammaℂ_def]
  rw [hfun]
  have hbase : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  refine DifferentiableAt.mul ?_ (Complex.differentiableAt_Gamma s hs)
  exact (differentiableAt_const _).mul ((differentiableAt_id.neg).const_cpow (Or.inl hbase))

private lemma Gammaℂ_mul_add_one {s : ℂ} (hs : s ≠ 0) :
    ((2 * Real.pi : ℝ) : ℂ) * Complex.Gammaℂ (s + 1) = Complex.Gammaℂ s * s := by
  rw [Complex.Gammaℂ_add_one hs, div_eq_mul_inv, div_eq_mul_inv]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

private lemma differentiableAt_A (D : ℝ) (r : ℕ) (h : ℝ → ℂ) (hD : 0 < D)
    (hh : ContDiff ℝ ∞ h) (hhc : HasCompactSupport h) {s : ℂ} (hs : -1 < s.re) :
    DifferentiableAt ℂ (A D r h) s := by
  have hDne : (D : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hD
  have hs1 : ∀ m : ℕ, s + 1 ≠ -m := by
    intro m hc
    have h1 : (s + 1).re = -(m : ℝ) := by rw [hc]; simp
    have h2 : (s + 1).re = s.re + 1 := by simp
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hDcp : DifferentiableAt ℂ (fun z : ℂ => (D : ℂ) ^ (z - 1 / 2)) s :=
    ((differentiableAt_id.sub_const (1 / 2 : ℂ))).const_cpow (Or.inl hDne)
  have hG : DifferentiableAt ℂ
      (fun z : ℂ => (((2 * Real.pi : ℝ) : ℂ) * Complex.Gammaℂ (z + 1)) ^ r) s :=
    (((differentiableAt_const (((2 * Real.pi : ℝ) : ℂ))).mul
      ((differentiableAt_Gammaℂ hs1).comp s (differentiableAt_id.add_const 1)))).pow r
  have hG2 : DifferentiableAt ℂ (fun z : ℂ => ((Complex.Gammaℂ (1 - z))⁻¹) ^ (r - 1)) s :=
    ((Complex.differentiable_Gammaℂ_inv.differentiableAt.comp s
      ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id))).pow (r - 1)
  have hQ : DifferentiableAt ℂ (fun z : ℂ => Vendor.originMellinQ h (1 - z)) s :=
    (Vendor.originMellinQ_differentiable h hh hhc).differentiableAt.comp s
      ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id)
  exact (((hDcp.mul hG).mul hG2).mul hQ)

theorem A_analyticOnNhd (D : ℝ) (r : ℕ) (h : ℝ → ℂ)
    (hD : 0 < D) (hr : 1 ≤ r) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) :
    AnalyticOnNhd ℂ (A D r h) {s : ℂ | -1 < s.re} :=
  DifferentiableOn.analyticOnNhd
    (fun s hs => (differentiableAt_A D r h hD hh hhc hs).differentiableWithinAt)
    (isOpen_lt continuous_const Complex.continuous_re)

theorem B_eq_A_div (D : ℝ) (r : ℕ) (h : ℝ → ℂ)
    (hD : 0 < D) (hr : 1 ≤ r) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) (s : ℂ) (hs : -1 < s.re) (hs0 : s ≠ 0) :
    B D r h s = A D r h s / s ^ r := by
  have hpow : (((2 * Real.pi : ℝ) : ℂ) * Complex.Gammaℂ (s + 1)) ^ r =
      Complex.Gammaℂ s ^ r * s ^ r := by
    rw [Gammaℂ_mul_add_one hs0, mul_pow]
  simp only [B, A, hpow]
  field_simp

theorem A_div_analyticOnNhd (D : ℝ) (r : ℕ) (h : ℝ → ℂ)
    (hD : 0 < D) (hr : 1 ≤ r) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) :
    AnalyticOnNhd ℂ (fun s : ℂ => A D r h s / s ^ r)
      {s : ℂ | -1 < s.re ∧ s ≠ 0} := by
  refine AnalyticOnNhd.div ?_ ?_ ?_
  · exact (A_analyticOnNhd D r h hD hr hh hhc).mono (fun s hs => hs.1)
  · exact (analyticOnNhd_id (𝕜 := ℂ) (s := {s : ℂ | -1 < s.re ∧ s ≠ 0})).pow r
  · intro x hx; exact pow_ne_zero r hx.2

private lemma A_zero_aux (D : ℝ) (r : ℕ) (hr : 1 ≤ r) (m : ℂ) :
    (D : ℂ) ^ (-(1 / 2 : ℂ)) * (((2 * Real.pi : ℝ) : ℂ) * Complex.Gammaℂ 1) ^ r *
      ((Complex.Gammaℂ 1)⁻¹) ^ (r - 1) * (m / Complex.Gammaℂ 1) =
    (D : ℂ) ^ (-(1 / 2 : ℂ)) * (((2 * Real.pi : ℝ) : ℂ) ^ r) * m := by
  rw [Complex.Gammaℂ_one]
  have h2 : ((2 * Real.pi : ℝ) : ℂ) * (1 / (Real.pi : ℂ)) = 2 := by
    push_cast
    field_simp
  have h3 : (1 / (Real.pi : ℂ))⁻¹ = (Real.pi : ℂ) := by
    rw [one_div, inv_inv]
  have h4 : m / (1 / (Real.pi : ℂ)) = m * (Real.pi : ℂ) := by
    rw [one_div, div_eq_mul_inv, inv_inv]
  rw [h2, h3, h4]
  have hpow : (2 : ℂ) ^ r * (Real.pi : ℂ) ^ (r - 1) * (Real.pi : ℂ) =
      (((2 * Real.pi : ℝ) : ℂ)) ^ r := by
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hr, ← mul_pow]
    push_cast
    ring
  rw [← hpow]
  ring

theorem A_zero (D : ℝ) (r : ℕ) (h : ℝ → ℂ)
    (hD : 0 < D) (hr : 1 ≤ r) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) :
    A D r h 0 = (D : ℂ) ^ (-(1 / 2 : ℂ)) *
      (((2 * Real.pi : ℝ) : ℂ) ^ r) * mellin h 1 := by
  have hQ1 : Vendor.originMellinQ h 1 = mellin h 1 / Complex.Gammaℂ 1 :=
    Vendor.originMellinQ_eq_mellin_div_Gammaℂ h hh hhc 1 (by norm_num)
  simp only [A, zero_sub, zero_add, sub_zero, hQ1]
  exact A_zero_aux D r hr (mellin h 1)

theorem A_uniform_disk_bound (D : ℝ) (r : ℕ) (b : ℝ)
    (hD : 0 < D) (hr : 1 ≤ r) (hb : 0 < b) :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧
      ∀ h : ℝ → ℂ, ContDiff ℝ ∞ h → HasCompactSupport h →
        (∀ x : ℝ, b < x → h x = 0) →
        ∀ s : ℂ, ‖s‖ ≤ (1 / 2 : ℝ) → ‖A D r h s‖ ≤ C * Vendor.S b N h := by
  have hDne : (D : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hD
  set K : Set ℂ := Metric.closedBall (0 : ℂ) (1 / 2 : ℝ) with hKdef
  have hK : IsCompact K := isCompact_closedBall (0 : ℂ) (1 / 2 : ℝ)
  set K' : Set ℂ := (fun s : ℂ => 1 - s) '' K with hK'def
  have hK' : IsCompact K' := hK.image (continuous_const.sub continuous_id)
  obtain ⟨N, C', hC'pos, hbound⟩ := Vendor.originMellinQ_compact_source_bound b hb K' hK'
  have hs1 : ∀ s ∈ K, ∀ m : ℕ, s + 1 ≠ -m := by
    intro s hsK m hc
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hre : (s + 1).re = -(m : ℝ) := by rw [hc]; simp
    have hre2 : (s + 1).re = s.re + 1 := by simp
    have hle : ‖s‖ ≤ (1 / 2 : ℝ) := by
      rw [hKdef, Metric.mem_closedBall] at hsK; simpa using hsK
    have habs : |s.re| ≤ ‖s‖ := Complex.abs_re_le_norm s
    rw [hre2] at hre
    linarith [neg_le_abs s.re]
  have hc1 : ContinuousOn (fun s : ℂ => (D : ℂ) ^ (s - 1 / 2)) K :=
    ((differentiable_id.sub_const (1 / 2 : ℂ)).const_cpow (Or.inl hDne)).continuous.continuousOn
  have hdG : DifferentiableOn ℂ (fun s : ℂ => Complex.Gammaℂ (s + 1)) K := fun s hsK =>
    ((differentiableAt_Gammaℂ (hs1 s hsK)).comp s (differentiableAt_id.add_const 1)).differentiableWithinAt
  have hcG : ContinuousOn (fun s : ℂ => Complex.Gammaℂ (s + 1)) K := hdG.continuousOn
  have hc2 : ContinuousOn (fun s : ℂ => (((2 * Real.pi : ℝ) : ℂ) * Complex.Gammaℂ (s + 1)) ^ r) K :=
    (continuousOn_const.mul hcG).pow r
  have hcInv : ContinuousOn (fun s : ℂ => (Complex.Gammaℂ (1 - s))⁻¹) K :=
    Complex.differentiable_Gammaℂ_inv.continuous.comp_continuousOn
      ((continuous_const.sub continuous_id).continuousOn)
  have hc3 : ContinuousOn (fun s : ℂ => ((Complex.Gammaℂ (1 - s))⁻¹) ^ (r - 1)) K :=
    hcInv.pow (r - 1)
  obtain ⟨M1, hM1⟩ := hK.exists_bound_of_continuousOn hc1
  obtain ⟨M2, hM2⟩ := hK.exists_bound_of_continuousOn hc2
  obtain ⟨M3, hM3⟩ := hK.exists_bound_of_continuousOn hc3
  refine ⟨N, max M1 1 * max M2 1 * max M3 1 * C', ?_, ?_⟩
  · exact mul_pos (mul_pos (mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      (lt_of_lt_of_le zero_lt_one (le_max_right _ _)))
      (lt_of_lt_of_le zero_lt_one (le_max_right _ _))) hC'pos
  · intro h hhd hhc hsupp s hsK'
    have hsK : s ∈ K := by
      rw [hKdef, Metric.mem_closedBall] at *; simpa using hsK'
    have b1 : ‖(D : ℂ) ^ (s - 1 / 2)‖ ≤ max M1 1 := (hM1 s hsK).trans (le_max_left _ _)
    have b2 : ‖(((2 * Real.pi : ℝ) : ℂ) * Complex.Gammaℂ (s + 1)) ^ r‖ ≤ max M2 1 :=
      (hM2 s hsK).trans (le_max_left _ _)
    have b3 : ‖((Complex.Gammaℂ (1 - s))⁻¹) ^ (r - 1)‖ ≤ max M3 1 :=
      (hM3 s hsK).trans (le_max_left _ _)
    have bQ : ‖Vendor.originMellinQ h (1 - s)‖ ≤ C' * Vendor.S b N h :=
      hbound h hhd hhc (fun x hx => hsupp x hx) (1 - s) ⟨s, hsK, rfl⟩
    simp only [A]
    calc ‖(D : ℂ) ^ (s - 1 / 2) * (((2 * Real.pi : ℝ) : ℂ) * Complex.Gammaℂ (s + 1)) ^ r *
            ((Complex.Gammaℂ (1 - s))⁻¹) ^ (r - 1) * Vendor.originMellinQ h (1 - s)‖
        ≤ ‖(D : ℂ) ^ (s - 1 / 2)‖ * ‖(((2 * Real.pi : ℝ) : ℂ) * Complex.Gammaℂ (s + 1)) ^ r‖ *
            ‖((Complex.Gammaℂ (1 - s))⁻¹) ^ (r - 1)‖ * ‖Vendor.originMellinQ h (1 - s)‖ := by
          rw [norm_mul, norm_mul, norm_mul]
      _ ≤ max M1 1 * max M2 1 * max M3 1 * (C' * Vendor.S b N h) := by
          gcongr
      _ = (max M1 1 * max M2 1 * max M3 1 * C') * Vendor.S b N h := by ring

end DedekindZetaZeroFree.LargeSieve

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Poisson.FieldTransform.NegativeStripBounds
section






noncomputable section
open MeasureTheory
open scoped Classical ContDiff

namespace DedekindZetaZeroFree.LargeSieve

private lemma gamma_ne_zero_im {s : ℂ} (hs : s.im ≠ 0) :
    Complex.Gammaℂ s ≠ 0 := by
  rw [Complex.Gammaℂ_def]
  refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) ?_
  · exact Complex.cpow_ne_zero_iff.mpr
      (Or.inl (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
  · intro h0
    rw [Complex.Gamma_eq_zero_iff] at h0
    obtain ⟨m, hm⟩ := h0
    exact hs (by rw [hm]; simp)

private lemma gamma_ratio_shift (s : ℂ) (hs : s.im ≠ 0) :
    s.Gammaℂ / (1 - s).Gammaℂ =
      -((2 * Real.pi : ℂ) ^ 2 / s ^ 2) *
        ((s + 1).Gammaℂ / (-s).Gammaℂ) := by
  have hs0 : s ≠ 0 := by intro he; apply hs; rw [he]; simp
  have hms : -s ≠ 0 := neg_ne_zero.mpr hs0
  have hgam : s.Gammaℂ ≠ 0 := gamma_ne_zero_im hs
  have hgamm : (-s).Gammaℂ ≠ 0 := gamma_ne_zero_im (by simpa using neg_ne_zero.mpr hs)
  rw [Complex.Gammaℂ_add_one hs0]
  have heq : 1 - s = -s + 1 := by ring
  rw [heq, Complex.Gammaℂ_add_one hms]
  field_simp

private lemma shifted_gamma_bound (u v : ℝ) (r : ℕ) (hu : -1 < u) (huv : u ≤ v) :
    ∃ C : ℝ, ∃ m : ℕ, 0 < C ∧ ∀ s : ℂ,
      s.re ∈ Set.Icc u v → 1 ≤ |s.im| →
      ‖(s.Gammaℂ / (1 - s).Gammaℂ) ^ r‖ ≤ C * (1 + |s.im|) ^ m := by
  obtain ⟨C, m, hC, hbound⟩ := Vendor.gammaQuotient_polynomial_bound
    (show 0 < u + 1 by linarith) (show u + 1 ≤ v + 1 by linarith) r
  refine ⟨(2 * Real.pi) ^ (2 * r) * C, m, by positivity, ?_⟩
  intro s hs ht
  have hi : s.im ≠ 0 := by intro he; rw [he, abs_zero] at ht; norm_num at ht
  rw [gamma_ratio_shift s hi, mul_pow, norm_mul]
  have hf : ‖(-((2 * Real.pi : ℂ) ^ 2 / s ^ 2)) ^ r‖ ≤ (2 * Real.pi) ^ (2 * r) := by
    rw [norm_pow, norm_neg, norm_div, norm_pow, norm_pow]
    have hn : 1 ≤ ‖s‖ := ht.trans (Complex.abs_im_le_norm s)
    have hpi : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
      norm_cast
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [hpi]
    calc ((2 * Real.pi) ^ 2 / ‖s‖ ^ 2) ^ r ≤ ((2 * Real.pi) ^ 2) ^ r := by
           gcongr
           exact div_le_self (by positivity) (one_le_pow₀ hn)
      _ = (2 * Real.pi) ^ (2 * r) := by rw [pow_mul]
  have he : 1 - (s + 1) = -s := by ring
  have hg := hbound (s + 1) (by simp; linarith [hs.1]) (by simp; linarith [hs.2])
  rw [he] at hg
  simpa only [Complex.add_im, Complex.one_im, add_zero, mul_assoc] using
    mul_le_mul hf hg (norm_nonneg _) (by positivity)

private lemma B_gamma_formula (D : ℝ) (r : ℕ) (h : ℝ → ℂ) (s : ℂ)
    (hr : 1 ≤ r) (hs : s.im ≠ 0) :
    B D r h s = (D : ℂ) ^ (s - 1 / 2) *
      (s.Gammaℂ / (1 - s).Gammaℂ) ^ r *
        ((1 - s).Gammaℂ * Vendor.originMellinQ h (1 - s)) := by
  have hg : (1 - s).Gammaℂ ≠ 0 := gamma_ne_zero_im (by simpa using neg_ne_zero.mpr hs)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  simp only [B, Nat.add_sub_cancel, div_pow, pow_succ]
  simp only [Nat.succ_sub_one, inv_pow, div_pow]
  field_simp

private lemma D_strip_bound (D u v : ℝ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, s.re ∈ Set.Icc u v →
      ‖(D : ℂ) ^ (s - 1 / 2)‖ ≤ C := by
  have hc : ContinuousOn (fun σ : ℝ => D ^ (σ - 1 / 2)) (Set.Icc u v) :=
    (Real.continuous_const_rpow hD.ne').comp (by fun_prop) |>.continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨|M| + 1, by positivity, ?_⟩
  intro s hs
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hD]
  have hre : (s - 1 / 2).re = s.re - 1 / 2 := by simp
  rw [hre]
  exact (le_abs_self _).trans ((hM s.re hs).trans (by simpa [Real.norm_eq_abs] using (le_abs_self M).trans (by linarith : |M| ≤ |M| + 1)))

theorem B_uniform_rapid_bound_negative_strip
    (D : ℝ) (r : ℕ) (b u v : ℝ) (k : ℕ)
    (hD : 0 < D) (hr : 1 ≤ r) (hb : 0 < b) (hu : -1 < u) (huv : u ≤ v) :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧
      ∀ h : ℝ → ℂ, ContDiff ℝ ∞ h → HasCompactSupport h →
        (∀ x : ℝ, b < x → h x = 0) →
        ∀ σ : ℝ, σ ∈ Set.Icc u v → ∀ t : ℝ, 1 ≤ |t| →
          (1 + |t|) ^ k * ‖B D r h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            C * Vendor.S b N h := by
  obtain ⟨Cγ, m, hCγ, hγ⟩ := shifted_gamma_bound u v r hu huv
  obtain ⟨CD, hCD, hDb⟩ := D_strip_bound D u v hD
  obtain ⟨N, CH, hCH, hH⟩ := Vendor.originMellin_source_vertical_bound b hb
    (1 - v) (1 - u) (by linarith) (k + m)
  refine ⟨N, CD * Cγ * CH, by positivity, ?_⟩
  intro h hh hc hp σ hσ t ht
  let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hre : s.re = σ := by simp [s]
  have him : s.im = t := by simp [s]
  have hi : s.im ≠ 0 := by rw [him]; intro he; rw [he, abs_zero] at ht; norm_num at ht
  have he : 1 - s = ((1 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by
    dsimp [s]; push_cast; ring
  have hbH := hH h hh hc hp (1 - σ) (-t) ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
    (by simpa using ht)
  rw [abs_neg, ← he] at hbH
  have hbγ := hγ s (by simpa [hre] using hσ) (by simpa [him] using ht)
  rw [him] at hbγ
  change (1 + |t|) ^ k * ‖B D r h s‖ ≤ _
  rw [B_gamma_formula D r h s hr hi, norm_mul, norm_mul]
  calc (1 + |t|) ^ k *
        (‖(D : ℂ) ^ (s - 1 / 2)‖ * ‖(s.Gammaℂ / (1 - s).Gammaℂ) ^ r‖ *
          ‖(1 - s).Gammaℂ * Vendor.originMellinQ h (1 - s)‖)
      ≤ (1 + |t|) ^ k * (CD * (Cγ * (1 + |t|) ^ m) *
          ‖(1 - s).Gammaℂ * Vendor.originMellinQ h (1 - s)‖) := by
        gcongr
        · exact hDb s (by simpa [hre] using hσ)
    _ = CD * Cγ * ((1 + |t|) ^ (k + m) *
          ‖(1 - s).Gammaℂ * Vendor.originMellinQ h (1 - s)‖) := by rw [pow_add]; ring
    _ ≤ CD * Cγ * (CH * Vendor.S b N h) := by gcongr
    _ = CD * Cγ * CH * Vendor.S b N h := by ring

private lemma S_mono (b : ℝ) (hb : 0 < b) (h : ℝ → ℂ)
    (hh : ContDiff ℝ ∞ h) {n m : ℕ} (hnm : n ≤ m) :
    Vendor.S b n h ≤ Vendor.S b m h := by
  unfold Vendor.S
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) ?_
  intro i hi _
  have hi' := Finset.mem_range.mp hi
  exact le_trans (norm_nonneg _) (le_csSup
    (Vendor.S_finite b hb m h hh i (Finset.mem_range.mpr (by omega)))
    (Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr hb.le)))

private lemma gamma_continuous_pos {s : ℂ} (hs : 0 < s.re) :
    ContinuousAt Complex.Gammaℂ s := by
  have hno : ∀ m : ℕ, s ≠ -m := by
    intro m he
    have : s.re = -(m : ℝ) := by rw [he]; simp
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have heq : Complex.Gammaℂ = fun z : ℂ =>
      2 * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z := by
    funext z; rw [Complex.Gammaℂ_def]
  rw [heq]
  have hb : (2 * (Real.pi : ℂ)) ≠ 0 := by
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  exact (continuousAt_const.mul
    ((continuousAt_id.neg).const_cpow (Or.inl hb))).mul
      (Complex.differentiableAt_Gamma s hno).continuousAt

private lemma B_negative_low_bound (D : ℝ) (r : ℕ) (b δ : ℝ)
    (hD : 0 < D) (hr : 1 ≤ r) (hb : 0 < b) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧
      ∀ h : ℝ → ℂ, ContDiff ℝ ∞ h → HasCompactSupport h →
      Vendor.PositiveSideSupport b h → ∀ t : ℝ, |t| ≤ 1 →
      ‖B D r h ((-δ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * Vendor.S b N h := by
  obtain ⟨N, CQ, hCQ, hQ⟩ := Vendor.originMellinQ_rectangle_source_bound
    b hb (1 + δ) (1 + δ)
  let s : ℝ → ℂ := fun t => (-δ : ℂ) + (t : ℂ) * Complex.I
  let F : ℝ → ℂ := fun t => (D : ℂ) ^ (s t - 1 / 2) *
      (((2 * Real.pi : ℝ) : ℂ) * Complex.Gammaℂ (s t + 1)) ^ r *
      ((Complex.Gammaℂ (1 - s t))⁻¹) ^ (r - 1) / (s t) ^ r
  have hsre (t : ℝ) : (s t + 1).re = 1 - δ := by simp [s]; ring
  have hsnz (t : ℝ) : s t ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp [s] at this
    linarith
  have hcont : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hsc : ContinuousAt s t := by fun_prop (disch := positivity)
    have hgamma : ContinuousAt (fun t => Complex.Gammaℂ (s t + 1)) t :=
      (gamma_continuous_pos (by rw [hsre]; linarith)).comp
        (hsc.add continuousAt_const)
    have hd : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
    have hcp : ContinuousAt (fun t => (D : ℂ) ^ (s t - 1 / 2)) t :=
      (hsc.sub continuousAt_const).const_cpow (Or.inl hd)
    have hinv : ContinuousAt (fun t => (Complex.Gammaℂ (1 - s t))⁻¹) t :=
      Complex.differentiable_Gammaℂ_inv.continuous.continuousAt.comp
        (continuousAt_const.sub hsc)
    exact (((hcp.mul ((continuousAt_const.mul hgamma).pow r)).mul (hinv.pow (r - 1))).div
      (hsc.pow r) (pow_ne_zero _ (hsnz t)))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨N, max M 1 * CQ, mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hCQ, ?_⟩
  intro h hh hc hp t ht
  have hst : -1 < (s t).re := by simp [s]; linarith
  have hsQ : ‖Vendor.originMellinQ h (1 - s t)‖ ≤ CQ * Vendor.S b N h := by
    have he : 1 - s t = ((1 + δ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by
      dsimp [s]; push_cast; ring
    apply hQ h hh hc hp (1 - s t) (by simp [s]) (by simp [s])
    simpa [he] using ht
  have hsB := B_eq_A_div D r h hD hr hh hc (s t) hst (hsnz t)
  change ‖B D r h (s t)‖ ≤ _
  rw [hsB]
  have heq : A D r h (s t) / (s t) ^ r = F t * Vendor.originMellinQ h (1 - s t) := by
    simp only [A, F]; ring
  rw [heq, norm_mul]
  calc ‖F t‖ * ‖Vendor.originMellinQ h (1 - s t)‖
      ≤ max M 1 * (CQ * Vendor.S b N h) := by
        gcongr
        exact (hM t (by simpa [abs_le] using ht)).trans (le_max_left _ _)
    _ = max M 1 * CQ * Vendor.S b N h := by ring

theorem B_negative_line_uniform_integral_bound
    (D : ℝ) (r : ℕ) (b δ : ℝ) (j : ℕ)
    (hD : 0 < D) (hr : 1 ≤ r) (hb : 0 < b)
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧
      ∀ h : ℝ → ℂ, ContDiff ℝ ∞ h → HasCompactSupport h →
        (∀ x : ℝ, b < x → h x = 0) →
        Integrable (fun t : ℝ =>
          (-((-δ : ℂ) + (t : ℂ) * Complex.I)) ^ j *
            B D r h ((-δ : ℂ) + (t : ℂ) * Complex.I)) volume ∧
        (∫ t : ℝ, ‖(-((-δ : ℂ) + (t : ℂ) * Complex.I)) ^ j *
          B D r h ((-δ : ℂ) + (t : ℂ) * Complex.I)‖) ≤
            C * Vendor.S b N h := by
  obtain ⟨NH, CH, hCH, hH⟩ := B_uniform_rapid_bound_negative_strip D r b (-δ) (-δ)
    (j + 2) hD hr hb (by linarith) le_rfl
  obtain ⟨NL, CL, hCL, hL⟩ := B_negative_low_bound D r b δ hD hr hb hδ hδ1
  let N := max NH NL
  let C₀ := (1 + δ) ^ j * (CH + 2 ^ (j + 2) * CL)
  let w : ℝ → ℝ := fun t => (1 + |t|) ^ (-2 : ℝ)
  have hw : Integrable w volume := by
    simpa [w, Real.norm_eq_abs] using
      (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp))
  have hw0 : ∀ t, 0 ≤ w t := by intro t; dsimp [w]; positivity
  let J := ∫ t, w t
  have hJ : 0 ≤ J := integral_nonneg hw0
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  refine ⟨N, C₀ * (J + 1), by positivity, ?_⟩
  intro h hh hc hp
  let s : ℝ → ℂ := fun t => (-δ : ℂ) + (t : ℂ) * Complex.I
  let f : ℝ → ℂ := fun t => (-(s t)) ^ j * B D r h (s t)
  have hS : 0 ≤ Vendor.S b N h := Vendor.S_nonneg b hb N h hh
  have hsnz (t : ℝ) : s t ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp [s] at this
    linarith
  have hsre (t : ℝ) : -1 < (s t).re := by simp [s]; linarith
  have hnorm (t : ℝ) : ‖s t‖ ≤ (1 + δ) * (1 + |t|) := by
    calc ‖s t‖ ≤ ‖(-δ : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = δ + |t| := by simp [norm_mul, abs_of_pos hδ]
      _ ≤ (1 + δ) * (1 + |t|) := by nlinarith [abs_nonneg t]
  have hweighted (t : ℝ) : (1 + |t|) ^ 2 * ‖f t‖ ≤ C₀ * Vendor.S b N h := by
    have ht0 : 0 ≤ 1 + |t| := by positivity
    have hm : (1 + |t|) ^ 2 * ‖f t‖ ≤
        (1 + δ) ^ j * ((1 + |t|) ^ (j + 2) * ‖B D r h (s t)‖) := by
      dsimp [f]
      rw [norm_mul, norm_pow, norm_neg]
      calc (1 + |t|) ^ 2 * (‖s t‖ ^ j * ‖B D r h (s t)‖)
          ≤ (1 + |t|) ^ 2 * (((1 + δ) * (1 + |t|)) ^ j * ‖B D r h (s t)‖) := by
            gcongr; exact hnorm t
        _ = (1 + δ) ^ j * ((1 + |t|) ^ (j + 2) * ‖B D r h (s t)‖) := by
            rw [mul_pow, pow_add]; ring
    apply hm.trans
    by_cases ht : 1 ≤ |t|
    · have hbound := hH h hh hc hp (-δ) (by simp) t ht
      have hSm := S_mono b hb h hh (le_max_left NH NL)
      have hbound' : (1 + |t|) ^ (j + 2) * ‖B D r h (s t)‖ ≤ CH * Vendor.S b N h :=
        by simpa [s, N] using hbound.trans (mul_le_mul_of_nonneg_left hSm hCH.le)
      calc (1 + δ) ^ j * ((1 + |t|) ^ (j + 2) * ‖B D r h (s t)‖)
          ≤ (1 + δ) ^ j * (CH * Vendor.S b N h) := by gcongr
        _ ≤ C₀ * Vendor.S b N h := by dsimp [C₀]; nlinarith [show 0 ≤ (1 + δ) ^ j * (2 ^ (j + 2) * CL) by positivity]
    · have htl : |t| ≤ 1 := le_of_lt (lt_of_not_ge ht)
      have hbound := hL h hh hc hp t htl
      have hSm := S_mono b hb h hh (le_max_right NH NL)
      have hbound' : ‖B D r h (s t)‖ ≤ CL * Vendor.S b N h :=
        hbound.trans (mul_le_mul_of_nonneg_left hSm hCL.le)
      have ht2 : (1 + |t|) ^ (j + 2) ≤ (2 : ℝ) ^ (j + 2) := by gcongr; linarith
      calc (1 + δ) ^ j * ((1 + |t|) ^ (j + 2) * ‖B D r h (s t)‖)
          ≤ (1 + δ) ^ j * (2 ^ (j + 2) * (CL * Vendor.S b N h)) := by gcongr
        _ ≤ C₀ * Vendor.S b N h := by dsimp [C₀]; nlinarith [show 0 ≤ (1 + δ) ^ j * CH by positivity]
  have hdom (t : ℝ) : ‖f t‖ ≤ (C₀ * Vendor.S b N h) * w t := by
    have ht : 0 < (1 + |t|) ^ 2 := by positivity
    have he : w t = ((1 + |t|) ^ 2)⁻¹ := by
      dsimp [w]; rw [Real.rpow_neg (by positivity), Real.rpow_two]
    rw [he, ← div_eq_mul_inv, le_div_iff₀ ht, mul_comm]
    exact hweighted t
  have hcontB : Continuous (fun t => B D r h (s t)) := by
    have hA : Continuous (fun t => A D r h (s t)) :=
      (A_analyticOnNhd D r h hD hr hh hc).continuousOn.comp_continuous
        (by fun_prop) (fun t => hsre t)
    have he : (fun t => B D r h (s t)) = fun t => A D r h (s t) / (s t) ^ r := by
      funext t; exact B_eq_A_div D r h hD hr hh hc (s t) (hsre t) (hsnz t)
    rw [he]
    exact hA.div (by fun_prop) (fun t => pow_ne_zero _ (hsnz t))
  have hf : Integrable f volume :=
    (hw.const_mul (C₀ * Vendor.S b N h)).mono'
      ((by fun_prop : Continuous f).aestronglyMeasurable) (Filter.Eventually.of_forall hdom)
  refine ⟨hf, ?_⟩
  change (∫ t, ‖f t‖) ≤ _
  calc (∫ t, ‖f t‖) ≤ ∫ t, (C₀ * Vendor.S b N h) * w t :=
        integral_mono hf.norm (hw.const_mul _) hdom
    _ = C₀ * Vendor.S b N h * J := by rw [integral_const_mul]
    _ ≤ C₀ * (J + 1) * Vendor.S b N h := by nlinarith

end DedekindZetaZeroFree.LargeSieve

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Fourier.GaussianStripRegulator
section






noncomputable section

namespace DedekindZetaZeroFree.LargeSieve.Vendor.Subquadratic

def gaussianRegulator (f : ℂ → ℂ) (ε : ℝ) (s : ℂ) : ℂ :=
  f s * Complex.exp ((ε : ℂ) * s ^ 2)

end DedekindZetaZeroFree.LargeSieve.Vendor.Subquadratic

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.VerticalStripBounds
section






namespace DedekindZetaZeroFree.LargeSieve.Vendor.Subquadratic

theorem strip_bound_of_tail_bound {a b : ℝ} (f : ℂ → ℂ)
    (hf : ContinuousOn f {s : ℂ | s.re ∈ Set.Icc a b})
    (htail : ∃ B : ℝ, 0 ≤ B ∧ ∀ (σ t : ℝ), σ ∈ Set.Icc a b → 1 ≤ |t| →
      ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ B) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (σ t : ℝ), σ ∈ Set.Icc a b →
      ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ B := by
  obtain ⟨B, hB0, hB⟩ := htail

  have hK : IsCompact {s : ℂ | s.re ∈ Set.Icc a b ∧ |s.im| ≤ 1} := by
    have h : IsCompact (Complex.equivRealProdCLM.toHomeomorph ⁻¹'
        (Set.Icc a b ×ˢ Set.Icc (-1 : ℝ) 1)) :=
      Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
        (isCompact_Icc.prod isCompact_Icc)
    convert h using 1
    ext s
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Icc, Set.mem_setOf_eq,
      Complex.equivRealProdCLM_apply, abs_le]
    tauto
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hf.mono (fun s hs => hs.1))
  refine ⟨max C B, hB0.trans (le_max_right _ _), fun σ t hσ => ?_⟩
  by_cases h1 : |t| ≤ 1
  ·
    have hz : (σ : ℂ) + (t : ℂ) * Complex.I ∈ {s : ℂ | s.re ∈ Set.Icc a b ∧ |s.im| ≤ 1} := by
      have hre : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
      have him : ((σ : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
      simp only [Set.mem_setOf_eq, hre, him]
      exact ⟨hσ, h1⟩
    exact (hC _ hz).trans (le_max_left _ _)
  ·
    exact (hB σ t hσ (not_le.mp h1).le).trans (le_max_right _ _)

end DedekindZetaZeroFree.LargeSieve.Vendor.Subquadratic

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Mellin.CompactSupportAndUniformFourierDecay
section






section

noncomputable section
open scoped Topology
open Filter Asymptotics

namespace DedekindZetaZeroFree.LargeSieve.CompactMellin

private lemma eventually_zero_atTop {h : ℝ → ℂ} {a b : ℝ}
    (hsupp : Function.support h ⊆ Set.Icc a b) : h =ᶠ[Filter.atTop] 0 := by
  filter_upwards [Filter.eventually_gt_atTop b] with x hx
  by_contra hne
  exact absurd (hsupp (Function.mem_support.mpr hne)).2 (not_le.mpr hx)

private lemma eventually_zero_nhdsGT {h : ℝ → ℂ} {a b : ℝ} (ha : 0 < a)
    (hsupp : Function.support h ⊆ Set.Icc a b) : h =ᶠ[𝓝[>] 0] 0 := by
  filter_upwards [Ioo_mem_nhdsGT ha] with x hx
  by_contra hne
  exact absurd (hsupp (Function.mem_support.mpr hne)).1 (not_le.mpr hx.2)

theorem entire_of_positive_compact_support (h : ℝ → ℂ) (a b : ℝ)
    (hh : Continuous h) (hsupp : Function.support h ⊆ Set.Icc a b) (ha : 0 < a) :
    Differentiable ℂ (mellin h) := by
  intro s
  refine mellin_differentiableAt_of_isBigO_rpow (s := s) (a := s.re + 1) (b := s.re - 1)
    ((hh.locallyIntegrable).locallyIntegrableOn _) ?_ ?_ ?_ ?_
  · exact (eventually_zero_atTop hsupp).trans_isBigO (Asymptotics.isBigO_zero _ _)
  · linarith
  · exact (eventually_zero_nhdsGT ha hsupp).trans_isBigO (Asymptotics.isBigO_zero _ _)
  · linarith

end DedekindZetaZeroFree.LargeSieve.CompactMellin

end

end

/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
-/

section
/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
-/

noncomputable section
open scoped NumberField Classical ContDiff Topology FourierTransform
open MeasureTheory Filter
open Asymptotics

namespace DedekindZetaZeroFree.LargeSieve.Vendor

theorem compact_mellin_differentiable (h : ℝ → ℂ) (a b : ℝ)
    (hh : ContDiff ℝ ∞ h) (hsupp : Function.support h ⊆ Set.Icc a b)
    (ha : 0 < a) (hab : a < b) :
    Differentiable ℂ (mellin h) := by
  exact CompactMellin.entire_of_positive_compact_support h a b hh.continuous hsupp ha

end DedekindZetaZeroFree.LargeSieve.Vendor

end

end

end

-- Begin source: DedekindZetaZeroFree.Nonvanishing.Mellin.ReflectedSquareSpectrum
section








noncomputable section

open scoped NumberField Classical ContDiff

namespace DedekindZetaZeroFree.LargeSieve

def squareMellinSpectrum (D : ℝ) (r : ℕ) (W : ℝ → ℂ) (s : ℂ) : ℂ :=
  (1 / 2 : ℂ) * B D r W (s / 2)

def squareReflectionFactor (D : ℝ) (r : ℕ) (s : ℂ) : ℂ :=
  (D : ℂ) ^ (s - 1 / 2) *
    (Complex.Gammaℂ s * (Complex.Gammaℂ (1 - s))⁻¹) ^ r

def reflectedSquareSpectrum (D : ℝ) (r : ℕ) (W : ℝ → ℂ) (s : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (D : ℂ) ^ ((s - 1) / 2) *
    ((2 : ℂ) ^ (2 * s - 1) * Complex.Gammaℂ (s / 2) *
      (Complex.Gammaℂ (1 - s / 2))⁻¹) ^ r *
    mellin W ((1 + s) / 2)

theorem reflectedSquareSpectrum_differentiableOn
    (D : ℝ) (r : ℕ) (W : ℝ → ℂ) (a b : ℝ)
    (hD : 0 < D) (hr : 1 ≤ r) (hW : ContDiff ℝ ∞ W)
    (hsupp : Function.support W ⊆ Set.Icc a b)
    (ha : 0 < a) (hab : a < b) :
    DifferentiableOn ℂ (reflectedSquareSpectrum D r W) {s : ℂ | 0 < s.re} := by
  have hpow : Differentiable ℂ (fun s : ℂ => (D : ℂ) ^ ((s - 1) / 2)) :=
    ((differentiable_id.sub_const 1).div_const (2 : ℂ)).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr (ne_of_gt hD)))
  have hmel : Differentiable ℂ (fun s : ℂ => mellin W ((1 + s) / 2)) :=
    (Vendor.compact_mellin_differentiable W a b hW hsupp ha hab).comp
      (((differentiable_const (1 : ℂ)).add differentiable_id).div_const (2 : ℂ))
  exact (((differentiable_const (c := (1 / 2 : ℂ))).differentiableOn.mul
    hpow.differentiableOn).mul
    (Vendor.reflectedSquareGammaContinuation_differentiableOn.pow r)).mul hmel.differentiableOn

theorem reflectedSquareSpectrum_eq_of_im_ne_zero
    (D : ℝ) (r : ℕ) (W : ℝ → ℂ) (a b : ℝ)
    (hD : 0 < D) (hr : 1 ≤ r) (hW : ContDiff ℝ ∞ W)
    (hsupp : Function.support W ⊆ Set.Icc a b)
    (ha : 0 < a) (hab : a < b) (s : ℂ)
    (hs : 0 < s.re) (hsi : s.im ≠ 0) :
    reflectedSquareSpectrum D r W s =
      squareReflectionFactor D r s * squareMellinSpectrum D r W (1 - s) := by
  have hc : HasCompactSupport W :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp
  have harg : 1 - (1 - s) / 2 = (1 + s) / 2 := by ring
  have hq := Vendor.originMellinQ_eq_mellin_div_Gammaℂ W hW hc ((1 + s) / 2)
    (by simp [Complex.div_re, Complex.add_re]; linarith)
  have hdup := Vendor.reflected_square_gamma_duplication s hsi
  have hDne : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hD)
  have hcp : (D : ℂ) ^ (s - 1 / 2) * (D : ℂ) ^ ((1 - s) / 2 - 1 / 2) =
      (D : ℂ) ^ ((s - 1) / 2) := by
    rw [← Complex.cpow_add _ _ hDne]
    congr 1
    ring
  unfold reflectedSquareSpectrum squareReflectionFactor squareMellinSpectrum B
  rw [harg, hq]
  have hpow : (Complex.Gammaℂ ((1 + s) / 2))⁻¹ ^ (r - 1) *
      (Complex.Gammaℂ ((1 + s) / 2))⁻¹ = (Complex.Gammaℂ ((1 + s) / 2))⁻¹ ^ r := by
    rw [← pow_succ, Nat.sub_add_cancel hr]

  have hgam : (Complex.Gammaℂ s * (Complex.Gammaℂ (1 - s))⁻¹) ^ r *
      Complex.Gammaℂ ((1 - s) / 2) ^ r *
      ((Complex.Gammaℂ ((1 + s) / 2))⁻¹ ^ (r - 1) *
        (Complex.Gammaℂ ((1 + s) / 2))⁻¹) =
      ((2 : ℂ) ^ (2 * s - 1) * Complex.Gammaℂ (s / 2) *
        (Complex.Gammaℂ (1 - s / 2))⁻¹) ^ r := by
    rw [hpow, ← mul_pow, ← mul_pow]
    apply congrArg (fun z : ℂ => z ^ r)
    calc
      _ = Complex.Gammaℂ s * Complex.Gammaℂ ((1 - s) / 2) /
          (Complex.Gammaℂ (1 - s) * Complex.Gammaℂ ((1 + s) / 2)) := by
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ = _ := by rw [hdup, div_eq_mul_inv]
  rw [div_eq_mul_inv]
  calc
    _ = (1 / 2 : ℂ) * ((D : ℂ) ^ (s - 1 / 2) *
        (D : ℂ) ^ ((1 - s) / 2 - 1 / 2)) *
        ((Complex.Gammaℂ s * (Complex.Gammaℂ (1 - s))⁻¹) ^ r *
        Complex.Gammaℂ ((1 - s) / 2) ^ r *
        ((Complex.Gammaℂ ((1 + s) / 2))⁻¹ ^ (r - 1) *
        (Complex.Gammaℂ ((1 + s) / 2))⁻¹)) * mellin W ((1 + s) / 2) := by
      rw [hcp, hgam]
      simp only [div_eq_mul_inv]
    _ = _ := by simp only [div_eq_mul_inv]; ring

private lemma square_S_mono (b : ℝ) (m n : ℕ) (W : ℝ → ℂ)
    (hmn : m ≤ n) : Vendor.S b m W ≤ Vendor.S b n W := by
  unfold Vendor.S
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.add_le_add_right hmn 1))
    (fun i _ _ => Real.sSup_nonneg fun y ⟨x, _, hy⟩ => hy ▸ norm_nonneg _)

private lemma square_cpow_strip_bound (D u v : ℝ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, s.re ∈ Set.Icc u v → ‖(D : ℂ) ^ s‖ ≤ C := by
  refine ⟨max (D ^ u) (D ^ v),
    lt_of_lt_of_le (Real.rpow_pos_of_pos hD _) (le_max_left _ _), ?_⟩
  intro s hs
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hD]
  rcases le_total 1 D with h1 | h1
  · exact (Real.rpow_le_rpow_of_exponent_le h1 hs.2).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_exponent_ge hD h1 hs.1).trans (le_max_left _ _)

private lemma square_gamma_diff_pos (s : ℂ) (hs : 0 < s.re) :
    DifferentiableAt ℂ Complex.Gammaℂ s := by
  have hGam : DifferentiableAt ℂ Complex.Gamma s := by
    refine Complex.differentiableAt_Gamma s fun m h => ?_
    have h2 : s.re = -(m : ℝ) := by rw [h]; simp
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  unfold Complex.Gammaℂ
  exact ((differentiableAt_const (2 : ℂ)).mul (differentiableAt_id.neg.const_cpow
    (Or.inl (by norm_num : (2 * (Real.pi : ℂ)) ≠ 0)))).mul hGam

private lemma square_small_factor_bound (D : ℝ) (r : ℕ) (u v : ℝ)
    (hD : 0 < D) (hu : 0 < u) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Set.Icc u v, ∀ t : ℝ, |t| ≤ 2 →
      ‖(1 / 2 : ℂ) * (D : ℂ) ^ ((((σ : ℂ) + (t : ℂ) * Complex.I) - 1) / 2) *
        Vendor.reflectedSquareGammaContinuation ((σ : ℂ) + (t : ℂ) * Complex.I) ^ r *
        Complex.Gammaℂ ((1 + ((σ : ℂ) + (t : ℂ) * Complex.I)) / 2)‖ ≤ C := by
  let f : ℂ → ℂ := fun s => (1 / 2 : ℂ) * (D : ℂ) ^ ((s - 1) / 2) *
    Vendor.reflectedSquareGammaContinuation s ^ r * Complex.Gammaℂ ((1 + s) / 2)
  have hp : Differentiable ℂ (fun s : ℂ => (D : ℂ) ^ ((s - 1) / 2)) :=
    ((differentiable_id.sub_const 1).div_const (2 : ℂ)).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr (ne_of_gt hD)))
  have hc : ContinuousOn (fun p : ℝ × ℝ => f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      (Set.Icc u v ×ˢ Set.Icc (-2 : ℝ) 2) := by
    intro p hp'
    let s : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
    have hs : 0 < s.re := by
      simpa [s] using lt_of_lt_of_le hu hp'.1.1
    have hg : DifferentiableAt ℂ Vendor.reflectedSquareGammaContinuation s :=
      Vendor.reflectedSquareGammaContinuation_differentiableOn.differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)
    have hG : DifferentiableAt ℂ (fun s : ℂ => Complex.Gammaℂ ((1 + s) / 2)) s :=
      (square_gamma_diff_pos _ (by simp; linarith)).comp s
        (((differentiableAt_const (1 : ℂ)).add differentiableAt_id).div_const (2 : ℂ))
    have hf : ContinuousAt f s :=
      ((((differentiableAt_const (1 / 2 : ℂ)).mul (hp s)).mul (hg.pow r)).mul hG).continuousAt
    have hz : ContinuousAt (fun q : ℝ × ℝ =>
        (q.1 : ℂ) + (q.2 : ℂ) * Complex.I) p := by fun_prop
    exact (ContinuousAt.comp (f := fun q : ℝ × ℝ =>
      (q.1 : ℂ) + (q.2 : ℂ) * Complex.I) (x := p) hf hz).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨max C 0 + 1, by positivity, fun σ hσ t ht => ?_⟩
  exact (hC (σ, t) ⟨hσ, by simpa [Set.mem_Icc, abs_le] using ht⟩).trans
    (by linarith [le_max_left C 0])

theorem reflectedSquareSpectrum_uniform_rapid_bound
    (D : ℝ) (r : ℕ) (a b u v : ℝ) (n : ℕ)
    (hD : 0 < D) (hr : 1 ≤ r) (ha : 0 < a) (hab : a < b)
    (hu : 0 < u) (huv : u ≤ v) :
    ∃ (N : ℕ) (C₀ : ℝ), 0 < C₀ ∧
      ∀ (W : ℝ → ℂ), ContDiff ℝ ∞ W →
        Function.support W ⊆ Set.Icc a b →
        ∀ (σ : ℝ), σ ∈ Set.Icc u v → ∀ (t : ℝ),
          (1 + |t|) ^ n *
            ‖reflectedSquareSpectrum D r W ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
              C₀ * Vendor.S b N W := by
  have hb : 0 < b := lt_trans ha hab
  obtain ⟨CD, hCD, hpower⟩ := square_cpow_strip_bound D ((u - 1) / 2) ((v - 1) / 2) hD
  obtain ⟨C2, hC2, htwo⟩ := square_cpow_strip_bound 2 (2 * u - 1) (2 * v - 1) (by norm_num)
  obtain ⟨CG, l, hCG, hgamma⟩ := Vendor.gammaQuotient_polynomial_bound
    (a := u / 2) (b := v / 2) (by positivity) (by linarith) r
  obtain ⟨NH, CH, hCH, hlarge⟩ := Vendor.originMellin_source_vertical_bound b hb
    ((1 + u) / 2) ((1 + v) / 2) (by linarith) (n + l)
  obtain ⟨NQ, CQ, hCQ, hsmall⟩ := Vendor.originMellinQ_rectangle_source_bound b hb
    ((1 + u) / 2) ((1 + v) / 2)
  obtain ⟨CF, hCF, hfactor⟩ := square_small_factor_bound D r u v hD hu
  let Cbig := (2 : ℝ) ^ n * (1 / 2 : ℝ) * CD * C2 ^ r * CG * CH
  let Csmall := (3 : ℝ) ^ n * CF * CQ
  have hbig : 0 < Cbig := by dsimp [Cbig]; positivity
  have hsm : 0 < Csmall := by dsimp [Csmall]; positivity
  refine ⟨max NH NQ, Cbig + Csmall, by positivity, ?_⟩
  intro W hW hsupp σ hσ t
  have hc : HasCompactSupport W :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp
  have hpos : Vendor.PositiveSideSupport b W := by
    intro x hx
    by_contra h
    exact (not_le.mpr hx) (hsupp h).2
  have hSH := square_S_mono b NH (max NH NQ) W (le_max_left _ _)
  have hSQ := square_S_mono b NQ (max NH NQ) W (le_max_right _ _)
  have hS := Vendor.S_nonneg b hb (max NH NQ) W hW
  let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hsre : s.re = σ := by simp [s]
  have hsim : s.im = t := by simp [s]
  have hzre : ((1 + s) / 2).re = (1 + σ) / 2 := by simp [hsre]
  have hzim : ((1 + s) / 2).im = t / 2 := by simp [hsim]
  have hz : (1 + s) / 2 = (((1 + σ) / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I := by
    dsimp [s]; push_cast; ring
  have hzpos : 0 < ((1 + s) / 2).re := by rw [hzre]; linarith [hσ.1]
  have hσ' : (1 + σ) / 2 ∈ Set.Icc ((1 + u) / 2) ((1 + v) / 2) :=
    ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hmell := Vendor.Gammaℂ_mul_originMellinQ_eq_mellin W hW hc ((1 + s) / 2) hzpos
  by_cases ht : 2 ≤ |t|
  · have ht' : 1 ≤ |t / 2| := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have hp := hpower ((s - 1) / 2) (by simp [hsre]; constructor <;> linarith [hσ.1, hσ.2])
    have h2 := htwo (2 * s - 1) (by simp [hsre]; constructor <;> linarith [hσ.1, hσ.2])
    have hg := hgamma (s / 2) (by simp [hsre]; linarith [hσ.1])
      (by simp [hsre]; linarith [hσ.2])
    have hH := hlarge W hW hc hpos ((1 + σ) / 2) (t / 2) hσ' ht'
    rw [← hz, hmell] at hH
    have hk : (1 + |t|) ^ n ≤ (2 : ℝ) ^ n * (1 + |t / 2|) ^ n := by
      rw [← mul_pow]
      gcongr
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hg' : ‖((2 : ℂ) ^ (2 * s - 1) * Complex.Gammaℂ (s / 2) *
        (Complex.Gammaℂ (1 - s / 2))⁻¹) ^ r‖ ≤
          C2 ^ r * (CG * (1 + |t / 2|) ^ l) := by
      have heq : (2 : ℂ) ^ (2 * s - 1) * Complex.Gammaℂ (s / 2) *
          (Complex.Gammaℂ (1 - s / 2))⁻¹ =
            (2 : ℂ) ^ (2 * s - 1) * (Complex.Gammaℂ (s / 2) / Complex.Gammaℂ (1 - s / 2)) := by
        simp only [div_eq_mul_inv, mul_assoc]
      rw [heq, mul_pow, norm_mul, norm_pow]
      have hi : (s / 2).im = t / 2 := by simp [hsim]
      rw [hi] at hg
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h2 r) hg
        (norm_nonneg _) (by positivity)
    change (1 + |t|) ^ n * ‖reflectedSquareSpectrum D r W s‖ ≤ _
    unfold reflectedSquareSpectrum
    rw [norm_mul, norm_mul, norm_mul]
    have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    rw [hhalf]
    calc
      (1 + |t|) ^ n * ((1 / 2 : ℝ) * ‖(D : ℂ) ^ ((s - 1) / 2)‖ *
          ‖((2 : ℂ) ^ (2 * s - 1) * Complex.Gammaℂ (s / 2) *
            (Complex.Gammaℂ (1 - s / 2))⁻¹) ^ r‖ * ‖mellin W ((1 + s) / 2)‖)
        ≤ ((2 : ℝ) ^ n * (1 + |t / 2|) ^ n) *
          ((1 / 2 : ℝ) * CD * (C2 ^ r * (CG * (1 + |t / 2|) ^ l)) *
            ‖mellin W ((1 + s) / 2)‖) := by gcongr
      _ = (2 : ℝ) ^ n * (1 / 2 : ℝ) * CD * C2 ^ r * CG *
          ((1 + |t / 2|) ^ (n + l) * ‖mellin W ((1 + s) / 2)‖) := by
        rw [pow_add]; ring
      _ ≤ (2 : ℝ) ^ n * (1 / 2 : ℝ) * CD * C2 ^ r * CG * (CH * Vendor.S b NH W) :=
        mul_le_mul_of_nonneg_left hH (by positivity)
      _ = Cbig * Vendor.S b NH W := by dsimp [Cbig]; ring
      _ ≤ Cbig * Vendor.S b (max NH NQ) W := mul_le_mul_of_nonneg_left hSH hbig.le
      _ ≤ (Cbig + Csmall) * Vendor.S b (max NH NQ) W := by gcongr; linarith
  · have ht1 : |t| ≤ 2 := le_of_lt (lt_of_not_ge ht)
    have hF := hfactor σ hσ t ht1
    have hQ := hsmall W hW hc hpos ((1 + s) / 2)
      (by rw [hzre]; exact hσ'.1) (by rw [hzre]; exact hσ'.2)
      (by rw [hzim, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
    have hk : (1 + |t|) ^ n ≤ (3 : ℝ) ^ n := by gcongr; linarith
    have hid : reflectedSquareSpectrum D r W s =
        ((1 / 2 : ℂ) * (D : ℂ) ^ ((s - 1) / 2) *
          Vendor.reflectedSquareGammaContinuation s ^ r * Complex.Gammaℂ ((1 + s) / 2)) *
            Vendor.originMellinQ W ((1 + s) / 2) := by
      unfold reflectedSquareSpectrum Vendor.reflectedSquareGammaContinuation
      rw [← hmell]; ring
    change (1 + |t|) ^ n * ‖reflectedSquareSpectrum D r W s‖ ≤ _
    rw [hid, norm_mul]
    calc
      _ ≤ (3 : ℝ) ^ n * (CF * (CQ * Vendor.S b NQ W)) := by gcongr
      _ = Csmall * Vendor.S b NQ W := by dsimp [Csmall]; ring
      _ ≤ Csmall * Vendor.S b (max NH NQ) W := mul_le_mul_of_nonneg_left hSQ hsm.le
      _ ≤ (Cbig + Csmall) * Vendor.S b (max NH NQ) W := by gcongr; linarith

theorem reflectedSquareSpectrum_rapid_bound
    (D : ℝ) (r : ℕ) (W : ℝ → ℂ) (a b u v : ℝ) (n : ℕ)
    (hD : 0 < D) (hr : 1 ≤ r) (hW : ContDiff ℝ ∞ W)
    (hsupp : Function.support W ⊆ Set.Icc a b)
    (ha : 0 < a) (hab : a < b) (hu : 0 < u) (huv : u ≤ v) :
    ∃ C : ℝ, 0 < C ∧ ∀ (σ : ℝ), σ ∈ Set.Icc u v → ∀ (t : ℝ),
      (1 + |t|) ^ n *
        ‖reflectedSquareSpectrum D r W ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C := by
  obtain ⟨N, C₀, hC₀, hbound⟩ :=
    reflectedSquareSpectrum_uniform_rapid_bound D r a b u v n hD hr ha hab hu huv
  have hS := Vendor.S_nonneg b (by linarith) N W hW
  refine ⟨C₀ * Vendor.S b N W + 1, by positivity, ?_⟩
  intro σ hσ t
  exact (hbound W hW hsupp σ hσ t).trans (by linarith)

end DedekindZetaZeroFree.LargeSieve

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Fourier.MellinStripIntegrability
section






/-
Repository: openai/math.
Revision: adc7f1241b42e322a6451854ab7e4b4c146bf78a.
-/

noncomputable section
open MeasureTheory

namespace DedekindZetaZeroFree.LargeSieve.Vendor.LogReflection

theorem strip_integrability (K : ℂ → ℂ) (a b : ℝ)
    (hhol : ∀ s : ℂ, a < s.re → s.re < b → DifferentiableAt ℂ K s)
    (hrapid : ∀ u v : ℝ, a < u → u ≤ v → v < b → ∀ N : ℕ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ σ t : ℝ, u ≤ σ → σ ≤ v → 1 ≤ |t| →
        (1 + |t|) ^ N * ‖K ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C)
    (c : ℝ) (hac : a < c) (hcb : c < b) :
    Complex.VerticalIntegrable K c volume ∧
    ∀ x : ℝ, 0 < x →
      Integrable (fun t : ℝ => (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) *
        K ((c : ℂ) + (t : ℂ) * Complex.I)) volume := by
  have hline : ∀ t : ℝ, ((c : ℂ) + (t : ℂ) * Complex.I).re = c := by
    intro t; simp
  have hcont : Continuous (fun t : ℝ => K ((c : ℂ) + (t : ℂ) * Complex.I)) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hlin : ContinuousAt (fun t : ℝ => (c : ℂ) + (t : ℂ) * Complex.I) t :=
      continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
    exact ContinuousAt.comp (g := K)
      (f := fun t : ℝ => (c : ℂ) + (t : ℂ) * Complex.I) (x := t)
      ((hhol _ (by rw [hline]; exact hac) (by rw [hline]; exact hcb)).continuousAt) hlin
  obtain ⟨C, hC0, hdec⟩ := hrapid c c hac le_rfl hcb 2
  obtain ⟨C1, hC1⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hcont.continuousOn (s := Set.Icc (-1) 1))
  set K0 : ℝ := 4 * (C + max C1 0) with hK
  have hK0 : 0 ≤ K0 := by rw [hK]; positivity
  have hstep : ∀ t : ℝ, ((1 + |t|) ^ 2)⁻¹ ≤ (1 + t ^ 2)⁻¹ := by
    intro t
    have hle : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by
      nlinarith [abs_nonneg t, sq_abs t, sq_nonneg t]
    simpa only [one_div] using
      one_div_le_one_div_of_le (show (0 : ℝ) < 1 + t ^ 2 by positivity) hle
  have hcase : ∀ t : ℝ,
      ‖K ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤ K0 * ((1 + |t|) ^ 2)⁻¹ := by
    intro t
    by_cases ht : 1 ≤ |t|
    · have hb := hdec c t le_rfl le_rfl ht
      have hpos : (0 : ℝ) < (1 + |t|) ^ 2 := by positivity
      have h2 : ‖K ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * ((1 + |t|) ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hpos]
        linarith [hb]
      refine h2.trans ?_
      have hCK : C ≤ K0 := by rw [hK]; nlinarith [hC0, le_max_right C1 0]
      exact mul_le_mul_of_nonneg_right hCK (by positivity)
    · have ht' : |t| < 1 := not_le.mp ht
      have hb := hC1 t (by
        rw [Set.mem_Icc]
        exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩)
      refine hb.trans ?_
      have h4 : (1 + |t|) ^ 2 ≤ 4 := by
        nlinarith [abs_nonneg t, sq_abs t, sq_nonneg t, le_of_lt ht']
      have hinv : (4 : ℝ)⁻¹ ≤ ((1 + |t|) ^ 2)⁻¹ := by
        simpa only [one_div] using
          one_div_le_one_div_of_le (show (0 : ℝ) < (1 + |t|) ^ 2 by positivity) h4
      have h1 : K0 * (4 : ℝ)⁻¹ ≤ K0 * ((1 + |t|) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left hinv hK0
      have h2 : K0 * (4 : ℝ)⁻¹ = C + max C1 0 := by rw [hK]; ring
      calc C1 ≤ max C1 0 := le_max_left _ _
        _ ≤ C + max C1 0 := by linarith [hC0]
        _ = K0 * (4 : ℝ)⁻¹ := h2.symm
        _ ≤ K0 * ((1 + |t|) ^ 2)⁻¹ := h1
  have hbound_all : ∀ t : ℝ,
      ‖K ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤ K0 * (1 + t ^ 2)⁻¹ :=
    fun t => (hcase t).trans (mul_le_mul_of_nonneg_left (hstep t) hK0)
  have hvert : Complex.VerticalIntegrable K c volume := by
    show Integrable (fun y : ℝ => K ((c : ℂ) + (y : ℂ) * Complex.I)) volume
    exact Integrable.mono' (integrable_inv_one_add_sq.const_mul K0) hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall hbound_all)
  refine ⟨hvert, fun x hx => ?_⟩
  haveI : NeZero (x : ℂ) := ⟨Complex.ofReal_ne_zero.mpr (ne_of_gt hx)⟩
  have hcontx : Continuous (fun t : ℝ => (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))) :=
    (continuous_const_cpow (x : ℂ)).comp (by continuity)
  refine Integrable.bdd_mul (c := x ^ (-c)) hvert hcontx.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun t => ?_
  have hre : (-((c : ℂ) + (t : ℂ) * Complex.I)).re = -c := by simp
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, hre]

end DedekindZetaZeroFree.LargeSieve.Vendor.LogReflection

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.RayClasses.AffineResiduePackets
section







noncomputable section

open scoped NumberField nonZeroDivisors
open MeasureTheory
open DedekindZetaZeroFree.AbelianQuotient

namespace DedekindZetaZeroFree.Hecke.Theta

variable {F : Type} [Field F] [NumberField F]

def affineResidueScale (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : ℝ :=
  (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℝ) ^
    (-(Module.finrank ℚ F : ℝ)⁻¹)

def affineResidueTheta (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (x : {x : F // x ∈ (I : FractionalIdeal (𝓞 F)⁰ F)})
    (u : ℝ) (h : RayCoset.logHyperplane F) : ℂ :=
  ∑' l : {l : F // l ∈
      ((I * rayIdealFractionalIdeal F m hm) : FractionalIdeal (𝓞 F)⁰ F)},
    RayParity.gδ F ∅ (RayParity.Q F (RayTheta.q F u h)
      (affineResidueScale I • Theta.traceEmbedding F (x.val + l.val)))

def affineResidueDualTheta (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (x : {x : F // x ∈ (I : FractionalIdeal (𝓞 F)⁰ F)})
    (u : ℝ) (h : RayCoset.logHyperplane F) : ℂ :=
  ∑' β : {β : F // β ∈
      (Theta.traceDualIdealUnit F (I * rayIdealFractionalIdeal F m hm) :
        FractionalIdeal (𝓞 F)⁰ F)},
    rationalTracePhase (Algebra.trace ℚ F (x.val * β.val)) *
      RayParity.gδ F ∅ (RayParity.Q F (RayTheta.q F u (-h))
        ((affineResidueScale I)⁻¹ •
          Theta.traceConjugation F (Theta.traceEmbedding F β.val)))

def affineResidueAverage (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (x : {x : F // x ∈ (I : FractionalIdeal (𝓞 F)⁰ F)}) (u : ℝ) : ℂ :=
  ∫ h in RayCoset.rayUnitHalfOpenDomain F m hm,
    affineResidueTheta m hm I x u h ∂Theta.normalizedLogHaar F

def affineResidueDualAverage (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (x : {x : F // x ∈ (I : FractionalIdeal (𝓞 F)⁰ F)}) (u : ℝ) : ℂ :=
  ∫ h in RayCoset.rayUnitHalfOpenDomain F m hm,
    affineResidueDualTheta m hm I x u h ∂Theta.normalizedLogHaar F

 theorem residue_trace_phase_congr
    (I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (x y : {x : F // x ∈ (I : FractionalIdeal (𝓞 F)⁰ F)})
    (hxy : x.val - y.val ∈ (J : FractionalIdeal (𝓞 F)⁰ F))
    (β : {β : F // β ∈ (Theta.traceDualIdealUnit F J :
      FractionalIdeal (𝓞 F)⁰ F)}) :
    rationalTracePhase (Algebra.trace ℚ F (x.val * β.val)) =
      rationalTracePhase (Algebra.trace ℚ F (y.val * β.val)) := by
  have ht := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ)
    (Units.ne_zero J)).mp β.property (x.val - y.val) hxy
  obtain ⟨n, hn⟩ := ht
  have hp : rationalTracePhase
      (Algebra.trace ℚ F (x.val * β.val) -
        Algebra.trace ℚ F (y.val * β.val)) = 1 := by
    apply (rationalTracePhase_eq_one_iff _).mpr
    refine ⟨n, ?_⟩
    simpa [Algebra.traceForm_apply, mul_comm, sub_mul, map_sub] using hn
  rw [AddChar.map_sub_eq_div] at hp
  exact (div_eq_one_iff_eq (rationalTracePhase_ne_zero _)).mp hp

def coprimeIdealResiduePhase (m a : Ideal (𝓞 F)) (hm : m ≠ ⊥) (ha : a ≠ ⊥) :
    coprimeIdealResidue F m a hm ha →
      {β : F // β ∈ (Theta.traceDualIdealUnit F
        (rayIdealFractionalIdeal F a ha * rayIdealFractionalIdeal F m hm) :
          FractionalIdeal (𝓞 F)⁰ F)} → ℂ := by
  refine Quotient.lift
    (fun x β => rationalTracePhase (Algebra.trace ℚ F (x.val * β.val))) ?_
  intro x y hxy
  funext β
  apply residue_trace_phase_congr (rayIdealFractionalIdeal F a ha)
    (rayIdealFractionalIdeal F a ha * rayIdealFractionalIdeal F m hm) x y ?_ β
  change x.val - y.val ∈
    ((rayIdealFractionalIdeal F a ha * rayIdealFractionalIdeal F m hm) :
      FractionalIdeal (𝓞 F)⁰ F)
  exact (Submodule.Quotient.eq
    ((((rayIdealFractionalIdeal F a ha * rayIdealFractionalIdeal F m hm) :
      FractionalIdeal (𝓞 F)⁰ F).coeToSubmodule).comap
        (rayIdealFractionalIdeal F a ha : FractionalIdeal (𝓞 F)⁰ F).coeToSubmodule.subtype)).mp
    (Quotient.sound hxy)

theorem coprimeIdealResiduePhase_mk
    (m a : Ideal (𝓞 F)) (hm : m ≠ ⊥) (ha : a ≠ ⊥)
    (x : {x : F // x ∈
      (rayIdealFractionalIdeal F a ha : FractionalIdeal (𝓞 F)⁰ F)})
    (β : {β : F // β ∈ (Theta.traceDualIdealUnit F
      (rayIdealFractionalIdeal F a ha * rayIdealFractionalIdeal F m hm) :
        FractionalIdeal (𝓞 F)⁰ F)}) :
    coprimeIdealResiduePhase m a hm ha
      (fractionalIdealQuotientMk
        (rayIdealFractionalIdeal F a ha : FractionalIdeal (𝓞 F)⁰ F)
        ((rayIdealFractionalIdeal F a ha * rayIdealFractionalIdeal F m hm) :
          FractionalIdeal (𝓞 F)⁰ F) x) β =
      rationalTracePhase (Algebra.trace ℚ F (x.val * β.val)) := by
  rfl

def coprimeIdealResiduePacket (hF : NumberField.IsTotallyComplex F)
    (m a : Ideal (𝓞 F)) (hm : m ≠ ⊥) (ha : a ≠ ⊥)
    (hcop : a ⊔ m = ⊤) (hmt : m ≠ ⊤)
    (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (E : RayCharacterData F m hm η)
    (β : {β : F // β ∈ (Theta.traceDualIdealUnit F
      (rayIdealFractionalIdeal F a ha * rayIdealFractionalIdeal F m hm) :
        FractionalIdeal (𝓞 F)⁰ F)}) : ℂ := by
  letI := coprimeIdealResidue_finite m a hm ha hcop
  letI := Fintype.ofFinite (coprimeIdealResidue F m a hm ha)
  exact ∑ q : coprimeIdealResidue F m a hm ha,
    coprimeIdealResidueCoefficient hF m a hm ha hcop hmt η E q *
      coprimeIdealResiduePhase m a hm ha q β

end DedekindZetaZeroFree.Hecke.Theta

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.RayClasses.PrincipalLogarithmicCoordinates
section






noncomputable section

open scoped NumberField nonZeroDivisors
open Classical NumberField DedekindZetaZeroFree.AbelianQuotient

namespace DedekindZetaZeroFree.Hecke.Theta

variable {F : Type} [Field F] [NumberField F]

def principalNormalizedLogVector (γ : Fˣ) : InfinitePlace F → ℝ :=
  fun v => Real.log (v (γ : F)) -
    Real.log |(Algebra.norm ℚ (γ : F) : ℝ)| / (Module.finrank ℚ F : ℝ)

theorem principalNormalizedLogVector_mem
    (hF : NumberField.IsTotallyComplex F) (γ : Fˣ) :
    principalNormalizedLogVector γ ∈ RayCoset.logHyperplane F := by
  classical
  have hp := InfinitePlace.prod_eq_abs_norm (γ : F)
  have hl := congrArg Real.log hp
  rw [Real.log_prod (fun v _ => pow_ne_zero _
    (InfinitePlace.pos_iff.mpr (Units.ne_zero γ)).ne')] at hl
  simp only [Real.log_pow] at hl
  have hn : (Module.finrank ℚ F : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have hm : (∑ v : InfinitePlace F, (v.mult : ℝ)) = (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast (InfinitePlace.sum_mult_eq (K := F))
  change RayCoset.weightedLogSum F (principalNormalizedLogVector γ) = 0
  simp only [RayCoset.weightedLogSum, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul, principalNormalizedLogVector, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hm]
  push_cast at hl
  rw [← hl]
  field_simp
  ring

def principalNormalizedLogShift (hF : NumberField.IsTotallyComplex F) (γ : Fˣ) :
    RayCoset.logHyperplane F :=
  ⟨principalNormalizedLogVector γ, principalNormalizedLogVector_mem hF γ⟩

theorem affineResidueScale_principal_mul
    (hF : NumberField.IsTotallyComplex F)
    (I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (γ : Fˣ)
    (hJ : (J : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (γ : F) *
        (I : FractionalIdeal (𝓞 F)⁰ F)) (v : InfinitePlace F) :
    affineResidueScale J * v (γ : F) =
      affineResidueScale I * Real.exp ((principalNormalizedLogShift hF γ : InfinitePlace F → ℝ) v) := by
  have hi : 0 < (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℝ) := by
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm (fun h => Units.ne_zero I (FractionalIdeal.absNorm_eq_zero_iff.mp h)))
  have hg : 0 < |(Algebra.norm ℚ (γ : F) : ℝ)| := by
    exact abs_pos.mpr (by exact_mod_cast
      (Algebra.norm_ne_zero_iff.mpr (Units.ne_zero γ)))
  have hv : 0 < v (γ : F) := InfinitePlace.pos_iff.mpr (Units.ne_zero γ)
  have hnorm : (FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 F)⁰ F) : ℝ) =
      |(Algebra.norm ℚ (γ : F) : ℝ)| *
        (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℝ) := by
    rw [hJ, map_mul, FractionalIdeal.absNorm_span_singleton]
    push_cast
    rfl
  change _ = affineResidueScale I * Real.exp (principalNormalizedLogVector γ v)
  unfold affineResidueScale principalNormalizedLogVector
  rw [hnorm, Real.rpow_def_of_pos (mul_pos hg hi), Real.rpow_def_of_pos hi,
    Real.log_mul hg.ne' hi.ne', ← Real.exp_log hv, ← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [Real.log_exp]
  ring

private theorem Q_smul (q : InfinitePlace F → ℝ) (s : ℝ)
    (x : mixedEmbedding.euclidean.mixedSpace F) :
    RayParity.Q F q (s • x) = s • RayParity.Q F q x := by
  apply (Theta.traceToMixed F).injective
  simp [RayParity.Q, map_smul, mul_smul_comm]
private theorem norm_kernel (q : InfinitePlace F → ℝ)
    (hq : ∀ v, q v ≠ 0) (s : ℝ) (x : F) :
    ‖RayParity.Q F q (s • Theta.traceEmbedding F x)‖ ^ 2 =
      ∑ v : InfinitePlace F, (v.mult : ℝ) * (q v * s * v x) ^ 2 := by
  rw [Q_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    RayParity.Q_eq_traceRadialScale F q hq, Theta.norm_sq_traceRadialScale_traceEmbedding,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  ring
private theorem norm_dual (q : InfinitePlace F → ℝ)
    (hq : ∀ v, q v ≠ 0) (s : ℝ) (x : F) :
    ‖RayParity.Q F q (s • Theta.traceConjugation F (Theta.traceEmbedding F x))‖ ^ 2 =
      ∑ v : InfinitePlace F, (v.mult : ℝ) * (q v * s * v x) ^ 2 := by
  rw [← map_smul, RayParity.Q_eq_traceRadialScale F q hq,
    ← Theta.traceConjugation_traceRadialScale, (Theta.traceConjugation F).norm_map,
    ← RayParity.Q_eq_traceRadialScale F q hq]
  exact norm_kernel q hq s x

private theorem q_nonzero (u : ℝ) (hu : 0 < u) (h : RayCoset.logHyperplane F) :
    ∀ v, RayTheta.q F u h v ≠ 0 := by
  intro v
  exact (mul_pos (Real.rpow_pos_of_pos hu _) (Real.exp_pos _)).ne'

private theorem empty_kernel_congr
    (a b : mixedEmbedding.euclidean.mixedSpace F) (hab : ‖a‖ ^ 2 = ‖b‖ ^ 2) :
    RayParity.gδ F ∅ a = RayParity.gδ F ∅ b := by
  simp only [RayParity.gδ, Finset.prod_empty, one_mul, Theta.latticeGaussian,
    ← Complex.ofReal_pow, hab]

theorem affineResidueKernel_principal_mul
    (hF : NumberField.IsTotallyComplex F)
    (I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (γ : Fˣ)
    (hJ : (J : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (γ : F) *
        (I : FractionalIdeal (𝓞 F)⁰ F))
    (u : ℝ) (hu : 0 < u) (h : RayCoset.logHyperplane F) (x : F) :
    RayParity.gδ F ∅ (RayParity.Q F (RayTheta.q F u h)
      (affineResidueScale J • Theta.traceEmbedding F ((γ : F) * x))) =
    RayParity.gδ F ∅ (RayParity.Q F
      (RayTheta.q F u (h + principalNormalizedLogShift hF γ))
      (affineResidueScale I • Theta.traceEmbedding F x)) := by
  apply empty_kernel_congr
  rw [norm_kernel _ (q_nonzero u hu h),
    norm_kernel _ (q_nonzero u hu (h + principalNormalizedLogShift hF γ))]
  apply Finset.sum_congr rfl
  intro v _
  have hs := affineResidueScale_principal_mul hF I J γ hJ v
  simp only [map_mul, RayTheta.q, Submodule.coe_add, Pi.add_apply, Real.exp_add]
  congr 2
  calc
    u ^ (Module.finrank ℚ F : ℝ)⁻¹ * Real.exp (h.val v) *
        affineResidueScale J * (v (γ : F) * v x) =
        u ^ (Module.finrank ℚ F : ℝ)⁻¹ * Real.exp (h.val v) *
          (affineResidueScale J * v (γ : F)) * v x := by ring
    _ = _ := by rw [hs]; ring

theorem affineResidueDualKernel_principal_mul
    (hF : NumberField.IsTotallyComplex F)
    (I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (γ : Fˣ)
    (hJ : (J : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (γ : F) *
        (I : FractionalIdeal (𝓞 F)⁰ F))
    (u : ℝ) (hu : 0 < u) (h : RayCoset.logHyperplane F) (β : F) :
    RayParity.gδ F ∅ (RayParity.Q F (RayTheta.q F u (-h))
      ((affineResidueScale J)⁻¹ • Theta.traceConjugation F
        (Theta.traceEmbedding F (((γ⁻¹ : Fˣ) : F) * β)))) =
    RayParity.gδ F ∅ (RayParity.Q F
      (RayTheta.q F u (-(h + principalNormalizedLogShift hF γ)))
      ((affineResidueScale I)⁻¹ • Theta.traceConjugation F
        (Theta.traceEmbedding F β))) := by
  apply empty_kernel_congr
  rw [norm_dual _ (q_nonzero u hu (-h)),
    norm_dual _ (q_nonzero u hu (-(h + principalNormalizedLogShift hF γ)))]
  apply Finset.sum_congr rfl
  intro v _
  have hs := congrArg (fun r : ℝ => r⁻¹)
    (affineResidueScale_principal_mul hF I J γ hJ v)
  simp only [mul_inv_rev, ← Real.exp_neg] at hs
  simp only [map_mul, Units.val_inv_eq_inv_val, map_inv₀, RayTheta.q,
    Submodule.coe_add, Submodule.coe_neg, Pi.add_apply, Pi.neg_apply,
    neg_add, Real.exp_add]
  congr 2
  calc
    u ^ (Module.finrank ℚ F : ℝ)⁻¹ * Real.exp (-h.val v) *
        (affineResidueScale J)⁻¹ * ((v (γ : F))⁻¹ * v β) =
        u ^ (Module.finrank ℚ F : ℝ)⁻¹ * Real.exp (-h.val v) *
          ((v (γ : F))⁻¹ * (affineResidueScale J)⁻¹) * v β := by ring
    _ = _ := by rw [hs]; ring

end DedekindZetaZeroFree.Hecke.Theta

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.RayClasses.NormalizedDualLatticeIndices
section






noncomputable section

open Classical
open scoped NumberField nonZeroDivisors
open DedekindZetaZeroFree.AbelianQuotient

namespace DedekindZetaZeroFree.Hecke.Theta

variable {F : Type} [Field F] [NumberField F]

theorem affineResidueScale_pos (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    0 < affineResidueScale I := by
  apply Real.rpow_pos_of_pos
  exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg (I : FractionalIdeal (𝓞 F)⁰ F))
    (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero I)))

def commonNormalizedLattice (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Submodule ℤ (NumberField.mixedEmbedding.euclidean.mixedSpace F) :=
  (Theta.traceIdealLattice F (I * rayIdealFractionalIdeal F m hm)).map
    (affineResidueScale I •
      (LinearMap.id : NumberField.mixedEmbedding.euclidean.mixedSpace F →ₗ[ℤ]
        NumberField.mixedEmbedding.euclidean.mixedSpace F))

 theorem mem_commonDual_iff (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (v : NumberField.mixedEmbedding.euclidean.mixedSpace F) :
    v ∈ Theta.dualLattice (commonNormalizedLattice m hm I) ↔
      affineResidueScale I • v ∈ Theta.dualLattice
        (Theta.traceIdealLattice F (I * rayIdealFractionalIdeal F m hm)) := by
  rw [Theta.mem_dualLattice_iff, Theta.mem_dualLattice_iff]
  constructor
  · intro hv x
    obtain ⟨n, hn⟩ := hv ⟨affineResidueScale I • x.val,
      Submodule.mem_map.mpr ⟨x.val, x.property, rfl⟩⟩
    refine ⟨n, ?_⟩
    simpa only [real_inner_smul_left, real_inner_smul_right] using hn
  · intro hv x
    obtain ⟨y, hy, he⟩ := Submodule.mem_map.mp x.property
    obtain ⟨n, hn⟩ := hv ⟨y, hy⟩
    refine ⟨n, ?_⟩
    change affineResidueScale I • y = x.val at he
    rw [← he, real_inner_smul_right]
    simpa only [real_inner_smul_left] using hn

 theorem commonDual_mem (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (β : {β : F // β ∈ (Theta.traceDualIdealUnit F
      (I * rayIdealFractionalIdeal F m hm) : FractionalIdeal (𝓞 F)⁰ F)}) :
    (affineResidueScale I)⁻¹ • Theta.traceConjugation F (Theta.traceEmbedding F β.val) ∈
      Theta.dualLattice (commonNormalizedLattice m hm I) := by
  rw [mem_commonDual_iff, smul_smul, mul_inv_cancel₀ (affineResidueScale_pos I).ne', one_smul,
    Theta.dualLattice_traceIdealLattice]
  exact Submodule.mem_map.mpr ⟨Theta.traceEmbedding F β.val,
    (Theta.traceEmbedding_mem_traceIdealLattice F _).mpr β.property, rfl⟩

def commonDualIndexEquiv (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    {β : F // β ∈ (Theta.traceDualIdealUnit F
      (I * rayIdealFractionalIdeal F m hm) : FractionalIdeal (𝓞 F)⁰ F)} ≃
      Theta.dualLattice (commonNormalizedLattice m hm I) := by
  refine Equiv.ofBijective (fun β ↦ ⟨_, commonDual_mem m hm I β⟩) ⟨?_, ?_⟩
  · intro β γ h
    apply Subtype.ext
    have h₁ := congrArg Subtype.val h
    have h₂ := (smul_right_injective _ (inv_ne_zero (affineResidueScale_pos I).ne')) h₁
    have h₃ := (Theta.traceConjugation F).injective h₂
    apply NumberField.mixedEmbedding_injective F
    simpa [Theta.traceEmbedding] using congrArg (Theta.traceToMixed F) h₃
  · intro v
    have hv := (mem_commonDual_iff m hm I v.val).mp v.property
    rw [Theta.dualLattice_traceIdealLattice] at hv
    obtain ⟨w, hw, he⟩ := Submodule.mem_map.mp hv
    obtain ⟨β, hβ, hβw⟩ := Theta.exists_traceEmbedding_eq_of_mem_traceIdealLattice F _ hw
    refine ⟨⟨β, hβ⟩, ?_⟩
    apply Subtype.ext
    change (affineResidueScale I)⁻¹ • Theta.traceConjugation F (Theta.traceEmbedding F β) = v.val
    rw [hβw]
    change Theta.traceConjugation F w = affineResidueScale I • v.val at he
    rw [he, smul_smul, inv_mul_cancel₀ (affineResidueScale_pos I).ne', one_smul]

@[simp] theorem commonDualIndexEquiv_apply (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (β : {β : F // β ∈ (Theta.traceDualIdealUnit F
      (I * rayIdealFractionalIdeal F m hm) : FractionalIdeal (𝓞 F)⁰ F)}) :
    (commonDualIndexEquiv m hm I β :
      NumberField.mixedEmbedding.euclidean.mixedSpace F) =
      (affineResidueScale I)⁻¹ •
        Theta.traceConjugation F (Theta.traceEmbedding F β.val) := by
  rfl

theorem commonDualIndex_tracePhase (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (x : F)
    (β : {β : F // β ∈ (Theta.traceDualIdealUnit F
      (I * rayIdealFractionalIdeal F m hm) : FractionalIdeal (𝓞 F)⁰ F)}) :
    Complex.exp ((2 * Real.pi : ℝ) * Complex.I *
      (inner ℝ ((affineResidueScale I)⁻¹ •
        Theta.traceConjugation F (Theta.traceEmbedding F β.val))
        (affineResidueScale I • Theta.traceEmbedding F x) : ℂ)) =
      rationalTracePhase (Algebra.trace ℚ F (x * β.val)) := by
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    inv_mul_cancel₀ (affineResidueScale_pos I).ne', one_mul,
    real_inner_comm, Theta.inner_traceEmbedding_traceConjugation,
    rationalTracePhase_apply_real]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]

theorem affineResidueScale_rayIdealFractionalIdeal
    (a : Ideal (𝓞 F)) (ha : a ≠ ⊥) :
    affineResidueScale (rayIdealFractionalIdeal F a ha) =
      (Ideal.absNorm a : ℝ) ^ (-(Module.finrank ℚ F : ℝ)⁻¹) := by
  simp [affineResidueScale, FractionalIdeal.coeIdeal_absNorm]

theorem commonNormalizedLattice_eq_normalizedLattice (D : RayCoset.Data F) :
    commonNormalizedLattice D.m D.modulus_ne_bot
      (rayIdealFractionalIdeal F D.a D.ideal_ne_bot) =
        RayCoset.normalizedLattice D := by
  ext v
  constructor
  · intro hv
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
    obtain ⟨x, hx, rfl⟩ := Theta.exists_traceEmbedding_eq_of_mem_traceIdealLattice F _ hw
    rw [Units.val_mul, rayIdealFractionalIdeal_coe, rayIdealFractionalIdeal_coe,
      ← FractionalIdeal.coeIdeal_mul, FractionalIdeal.mem_coeIdeal] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    refine Submodule.mem_map.mpr ⟨a, ha, ?_⟩
    change RayCoset.normalizationScale D • Theta.traceEmbedding F (a : F) =
      affineResidueScale (rayIdealFractionalIdeal F D.a D.ideal_ne_bot) • Theta.traceEmbedding F (a : F)
    rw [affineResidueScale_rayIdealFractionalIdeal]
    rfl
  · intro hv
    obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hv
    refine Submodule.mem_map.mpr ⟨Theta.traceEmbedding F (a : F), ?_, ?_⟩
    · apply (Theta.traceEmbedding_mem_traceIdealLattice F _).mpr
      rw [Units.val_mul, rayIdealFractionalIdeal_coe, rayIdealFractionalIdeal_coe,
        ← FractionalIdeal.coeIdeal_mul, FractionalIdeal.mem_coeIdeal]
      exact ⟨a, ha, rfl⟩
    · change affineResidueScale (rayIdealFractionalIdeal F D.a D.ideal_ne_bot) •
        Theta.traceEmbedding F (a : F) = RayCoset.normalizationScale D • Theta.traceEmbedding F (a : F)
      rw [affineResidueScale_rayIdealFractionalIdeal]
      rfl

def normalizedCosetDualIndexEquiv (D : RayCoset.Data F) :
    {β : F // β ∈ (Theta.traceDualIdealUnit F
      (rayIdealFractionalIdeal F D.a D.ideal_ne_bot *
        rayIdealFractionalIdeal F D.m D.modulus_ne_bot) :
          FractionalIdeal (𝓞 F)⁰ F)} ≃
      Theta.dualLattice (RayCoset.normalizedLattice D) :=
  (commonDualIndexEquiv D.m D.modulus_ne_bot
    (rayIdealFractionalIdeal F D.a D.ideal_ne_bot)).trans
    (Equiv.subtypeEquivRight (fun v ↦ by
      rw [commonNormalizedLattice_eq_normalizedLattice]))

@[simp] theorem normalizedCosetDualIndexEquiv_apply (D : RayCoset.Data F)
    (β : {β : F // β ∈ (Theta.traceDualIdealUnit F
      (rayIdealFractionalIdeal F D.a D.ideal_ne_bot *
        rayIdealFractionalIdeal F D.m D.modulus_ne_bot) :
          FractionalIdeal (𝓞 F)⁰ F)}) :
    (normalizedCosetDualIndexEquiv D β :
      NumberField.mixedEmbedding.euclidean.mixedSpace F) =
      (affineResidueScale (rayIdealFractionalIdeal F D.a D.ideal_ne_bot))⁻¹ •
        Theta.traceConjugation F (Theta.traceEmbedding F β.val) := by
  rfl

theorem normalizedCosetDualIndex_tracePhase (D : RayCoset.Data F)
    (β : {β : F // β ∈ (Theta.traceDualIdealUnit F
      (rayIdealFractionalIdeal F D.a D.ideal_ne_bot *
        rayIdealFractionalIdeal F D.m D.modulus_ne_bot) :
          FractionalIdeal (𝓞 F)⁰ F)}) :
    Complex.exp ((2 * Real.pi : ℝ) * Complex.I *
      (inner ℝ (normalizedCosetDualIndexEquiv D β :
        NumberField.mixedEmbedding.euclidean.mixedSpace F)
        (RayCoset.normalizedBasepoint D) : ℂ)) =
      rationalTracePhase (Algebra.trace ℚ F ((D.b : F) * β.val)) := by
  rw [normalizedCosetDualIndexEquiv_apply]
  change Complex.exp ((2 * Real.pi : ℝ) * Complex.I *
    (inner ℝ ((affineResidueScale (rayIdealFractionalIdeal F D.a D.ideal_ne_bot))⁻¹ •
      Theta.traceConjugation F (Theta.traceEmbedding F β.val))
      (RayCoset.normalizationScale D • Theta.traceEmbedding F (D.b : F)) : ℂ)) = _
  rw [RayCoset.normalizationScale, ← affineResidueScale_rayIdealFractionalIdeal D.a D.ideal_ne_bot]
  exact commonDualIndex_tracePhase D.m D.modulus_ne_bot
    (rayIdealFractionalIdeal F D.a D.ideal_ne_bot) (D.b : F) β

end DedekindZetaZeroFree.Hecke.Theta

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.RayClasses.AffinePrincipalCovariance
section






noncomputable section

open scoped NumberField nonZeroDivisors
open DedekindZetaZeroFree.AbelianQuotient

namespace DedekindZetaZeroFree.Hecke.Theta

variable {F : Type} [Field F] [NumberField F]

theorem principalMul_mem_ideal
    (I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (γ : Fˣ)
    (hJ : (J : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (γ : F) *
        (I : FractionalIdeal (𝓞 F)⁰ F))
    (x : {x : F // x ∈ (I : FractionalIdeal (𝓞 F)⁰ F)}) :
    (γ : F) * x.val ∈ (J : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [hJ, FractionalIdeal.mem_singleton_mul]
  exact ⟨x.val, x.property, rfl⟩

 theorem principalMul_modulus_eq
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (γ : Fˣ)
    (hJ : (J : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (γ : F) *
        (I : FractionalIdeal (𝓞 F)⁰ F)) :
    ((J * rayIdealFractionalIdeal F m hm) : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (γ : F) *
        ((I * rayIdealFractionalIdeal F m hm) : FractionalIdeal (𝓞 F)⁰ F) := by
  simp only [Units.val_mul, hJ, mul_assoc]

 theorem inverseMul_mem
    (I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (γ : Fˣ)
    (hJ : (J : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (γ : F) *
        (I : FractionalIdeal (𝓞 F)⁰ F))
    (x : {x : F // x ∈ (J : FractionalIdeal (𝓞 F)⁰ F)}) :
    ((γ⁻¹ : Fˣ) : F) * x.val ∈ (I : FractionalIdeal (𝓞 F)⁰ F) := by
  have hx := x.property
  simp only [hJ, FractionalIdeal.mem_singleton_mul] at hx
  rcases hx with ⟨y, hy, he⟩
  simpa [he, ← mul_assoc] using hy

def affineResiduePrimalIndexMulEquiv
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (γ : Fˣ)
    (hJ : (J : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (γ : F) *
        (I : FractionalIdeal (𝓞 F)⁰ F)) :
    {l : F // l ∈ ((I * rayIdealFractionalIdeal F m hm) :
      FractionalIdeal (𝓞 F)⁰ F)} ≃
    {l : F // l ∈ ((J * rayIdealFractionalIdeal F m hm) :
      FractionalIdeal (𝓞 F)⁰ F)} where
  toFun l := ⟨(γ : F) * l.val,
    principalMul_mem_ideal (I * rayIdealFractionalIdeal F m hm) (J * rayIdealFractionalIdeal F m hm) γ (principalMul_modulus_eq m hm I J γ hJ) l⟩
  invFun l := ⟨((γ⁻¹ : Fˣ) : F) * l.val,
    inverseMul_mem (I * rayIdealFractionalIdeal F m hm) (J * rayIdealFractionalIdeal F m hm) γ (principalMul_modulus_eq m hm I J γ hJ) l⟩
  left_inv l := by apply Subtype.ext; simp [← mul_assoc]
  right_inv l := by apply Subtype.ext; simp [← mul_assoc]

@[simp] theorem affineResiduePrimalIndexMulEquiv_apply_val
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (γ : Fˣ)
    (hJ : (J : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (γ : F) *
        (I : FractionalIdeal (𝓞 F)⁰ F))
    (l : {l : F // l ∈ ((I * rayIdealFractionalIdeal F m hm) :
      FractionalIdeal (𝓞 F)⁰ F)}) :
    (affineResiduePrimalIndexMulEquiv m hm I J γ hJ l).val =
      (γ : F) * l.val := by
  rfl

@[simp] theorem affineResiduePrimalIndexMulEquiv_symm_apply_val
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (γ : Fˣ)
    (hJ : (J : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (γ : F) *
        (I : FractionalIdeal (𝓞 F)⁰ F))
    (l : {l : F // l ∈ ((J * rayIdealFractionalIdeal F m hm) :
      FractionalIdeal (𝓞 F)⁰ F)}) :
    ((affineResiduePrimalIndexMulEquiv m hm I J γ hJ).symm l).val =
      ((γ⁻¹ : Fˣ) : F) * l.val := by
  rfl

theorem inverseMul_mem_dual
    (I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (γ : Fˣ)
    (hJ : (J : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (γ : F) *
        (I : FractionalIdeal (𝓞 F)⁰ F))
    (β : {β : F // β ∈ (Theta.traceDualIdealUnit F I :
      FractionalIdeal (𝓞 F)⁰ F)}) :
    ((γ⁻¹ : Fˣ) : F) * β.val ∈ (Theta.traceDualIdealUnit F J :
      FractionalIdeal (𝓞 F)⁰ F) := by
  rw [Theta.coe_traceDualIdealUnit, FractionalIdeal.mem_dual (Units.ne_zero J)]
  have hb := β.property
  simp only [Theta.coe_traceDualIdealUnit, FractionalIdeal.mem_dual (Units.ne_zero I)] at hb
  intro a ha
  rw [hJ, FractionalIdeal.mem_singleton_mul] at ha
  rcases ha with ⟨b, hbI, rfl⟩
  have he : (((γ⁻¹ : Fˣ) : F) * β.val) * ((γ : F) * b) = β.val * b := by
    calc
      _ = (((γ⁻¹ : Fˣ) : F) * (γ : F)) * (β.val * b) := by ring
      _ = β.val * b := by simp
  simpa only [Algebra.traceForm_apply, he] using hb b hbI

 theorem principalMul_mem_dual
    (I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (γ : Fˣ)
    (hJ : (J : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (γ : F) *
        (I : FractionalIdeal (𝓞 F)⁰ F))
    (β : {β : F // β ∈ (Theta.traceDualIdealUnit F J :
      FractionalIdeal (𝓞 F)⁰ F)}) :
    (γ : F) * β.val ∈ (Theta.traceDualIdealUnit F I :
      FractionalIdeal (𝓞 F)⁰ F) := by
  rw [Theta.coe_traceDualIdealUnit, FractionalIdeal.mem_dual (Units.ne_zero I)]
  have hb := β.property
  simp only [Theta.coe_traceDualIdealUnit, FractionalIdeal.mem_dual (Units.ne_zero J)] at hb
  intro a ha
  have ht := hb ((γ : F) * a) (principalMul_mem_ideal I J γ hJ ⟨a, ha⟩)
  simpa [Algebra.traceForm_apply, mul_left_comm, mul_assoc, mul_comm] using ht

def affineResidueDualIndexMulEquiv
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (γ : Fˣ)
    (hJ : (J : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (γ : F) *
        (I : FractionalIdeal (𝓞 F)⁰ F)) :
    {β : F // β ∈ (Theta.traceDualIdealUnit F
      (I * rayIdealFractionalIdeal F m hm) : FractionalIdeal (𝓞 F)⁰ F)} ≃
    {β : F // β ∈ (Theta.traceDualIdealUnit F
      (J * rayIdealFractionalIdeal F m hm) : FractionalIdeal (𝓞 F)⁰ F)} where
  toFun β := ⟨((γ⁻¹ : Fˣ) : F) * β.val,
    inverseMul_mem_dual _ _ γ (principalMul_modulus_eq m hm I J γ hJ) β⟩
  invFun β := ⟨(γ : F) * β.val,
    principalMul_mem_dual _ _ γ (principalMul_modulus_eq m hm I J γ hJ) β⟩
  left_inv β := by apply Subtype.ext; simp [← mul_assoc]
  right_inv β := by apply Subtype.ext; simp [← mul_assoc]

@[simp] theorem affineResidueDualIndexMulEquiv_apply_val
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (γ : Fˣ)
    (hJ : (J : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (γ : F) *
        (I : FractionalIdeal (𝓞 F)⁰ F))
    (β : {β : F // β ∈ (Theta.traceDualIdealUnit F
      (I * rayIdealFractionalIdeal F m hm) : FractionalIdeal (𝓞 F)⁰ F)}) :
    (affineResidueDualIndexMulEquiv m hm I J γ hJ β).val =
      ((γ⁻¹ : Fˣ) : F) * β.val := by
  rfl

@[simp] theorem affineResidueDualIndexMulEquiv_symm_apply_val
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (γ : Fˣ)
    (hJ : (J : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (γ : F) *
        (I : FractionalIdeal (𝓞 F)⁰ F))
    (β : {β : F // β ∈ (Theta.traceDualIdealUnit F
      (J * rayIdealFractionalIdeal F m hm) : FractionalIdeal (𝓞 F)⁰ F)}) :
    ((affineResidueDualIndexMulEquiv m hm I J γ hJ).symm β).val =
      (γ : F) * β.val := by
  rfl

theorem trace_principalMul_inverseMul (γ : Fˣ) (x β : F) :
    Algebra.trace ℚ F (((γ : F) * x) * (((γ⁻¹ : Fˣ) : F) * β)) =
      Algebra.trace ℚ F (x * β) := by
  congr 1
  calc
    _ = ((γ : F) * ((γ⁻¹ : Fˣ) : F)) * (x * β) := by ring
    _ = x * β := by simp

theorem affineResidueTheta_principal_mul
    (hF : NumberField.IsTotallyComplex F)
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (γ : Fˣ)
    (hJ : (J : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (γ : F) *
        (I : FractionalIdeal (𝓞 F)⁰ F))
    (x : {x : F // x ∈ (I : FractionalIdeal (𝓞 F)⁰ F)})
    (u : ℝ) (hu : 0 < u) (h : RayCoset.logHyperplane F) :
    affineResidueTheta m hm J
      ⟨(γ : F) * x.val, principalMul_mem_ideal I J γ hJ x⟩ u h =
    affineResidueTheta m hm I x u (h + principalNormalizedLogShift hF γ) := by
  unfold affineResidueTheta
  rw [← (affineResiduePrimalIndexMulEquiv m hm I J γ hJ).tsum_eq]
  apply tsum_congr
  intro l
  simp only [affineResiduePrimalIndexMulEquiv_apply_val]
  rw [← mul_add]
  exact affineResidueKernel_principal_mul hF I J γ hJ u hu h (x.val + l.val)

theorem affineResidueDualTheta_principal_mul
    (hF : NumberField.IsTotallyComplex F)
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (γ : Fˣ)
    (hJ : (J : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (γ : F) *
        (I : FractionalIdeal (𝓞 F)⁰ F))
    (x : {x : F // x ∈ (I : FractionalIdeal (𝓞 F)⁰ F)})
    (u : ℝ) (hu : 0 < u) (h : RayCoset.logHyperplane F) :
    affineResidueDualTheta m hm J
      ⟨(γ : F) * x.val, principalMul_mem_ideal I J γ hJ x⟩ u h =
    affineResidueDualTheta m hm I x u (h + principalNormalizedLogShift hF γ) := by
  unfold affineResidueDualTheta
  rw [← (affineResidueDualIndexMulEquiv m hm I J γ hJ).tsum_eq]
  apply tsum_congr
  intro β
  simp only [affineResidueDualIndexMulEquiv_apply_val, trace_principalMul_inverseMul]
  rw [affineResidueDualKernel_principal_mul hF I J γ hJ u hu h β.val]

end DedekindZetaZeroFree.Hecke.Theta

end

end

-- Begin source: DedekindZetaZeroFree.Theta.RayClasses.ZeroModeTail
section










noncomputable section

open Classical NumberField MeasureTheory
open NumberField.mixedEmbedding

namespace DedekindZetaZeroFree

open AbelianQuotient

set_option maxHeartbeats 1000000

variable {K : Type} [Field K] [NumberField K]

private theorem kernel_cont (δ : Finset (RayCoset.RealPlaces K)) (t : ℝ) (ht : 0<t)
 (x : euclidean.mixedSpace K) (neg : Bool) :
 Continuous (fun h : RayCoset.logHyperplane K => RayParity.gδ K δ
  (RayParity.Q K (RayTheta.q K t (if neg then -h else h)) x)) := by
 cases neg
 · unfold RayTheta.q
   simpa [Function.comp_def, one_div] using continuousOn_univ.mp
    ((continuousOn_thetaParityShape K δ).comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
      (fun h (_ : h ∈ Set.univ) => ht))
 · unfold RayTheta.q
   simpa [Function.comp_def, one_div] using continuousOn_univ.mp
    ((continuousOn_thetaParityShape_neg K δ).comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
      (fun h (_ : h ∈ Set.univ) => ht))
private theorem phase_norm (x z : euclidean.mixedSpace K) :
 ‖Complex.exp ((2 * Real.pi : ℝ) * Complex.I * (inner ℝ x z : ℂ))‖ = 1 := by
 rw [Complex.norm_exp]; simp
private theorem Q_zero (q : InfinitePlace K → ℝ) : RayParity.Q K q 0 = 0 := by
 simp [RayParity.Q]
private theorem series_integrable
 (D : RayCoset.Data K) (δ : Finset (RayCoset.RealPlaces K))
 (L : Submodule ℤ (euclidean.mixedSpace K)) [DiscreteTopology L] [Countable L]
 (z : euclidean.mixedSpace K) (a : L → ℂ) (ha : ∀ l, ‖a l‖ ≤ 1)
 (neg : Bool) (t : ℝ) (ht : 0 < t) :
 (∀ h ∈ RayCoset.rayUnitHalfOpenDomain K D.m D.modulus_ne_bot,
   Summable (fun l : L => a l * RayParity.gδ K δ (RayParity.Q K
      (RayTheta.q K t (if neg then -h else h)) (z + (l : euclidean.mixedSpace K))))) ∧
 IntegrableOn (fun h => ∑' l : {l : L // z + (l : euclidean.mixedSpace K) ≠ 0},
   a l.val * RayParity.gδ K δ (RayParity.Q K
      (RayTheta.q K t (if neg then -h else h)) (z + (l.val : euclidean.mixedSpace K))))
 (RayCoset.rayUnitHalfOpenDomain K D.m D.modulus_ne_bot) (Theta.normalizedLogHaar K) := by
 let S := RayCoset.rayUnitHalfOpenDomain K D.m D.modulus_ne_bot
 let μ := (Theta.normalizedLogHaar K).restrict S
 haveI : IsFiniteMeasure μ := ⟨by
   dsimp [μ]; rw [Measure.restrict_apply_univ]
   exact RayCoset.measure_rayUnitHalfOpenDomain_lt_top K D.m D.modulus_ne_bot⟩
 obtain ⟨P,c,hP,hc,hbound⟩ := thetaParityShapeBounds K δ (closure S)
   (RayCoset.isCompact_closure_rayUnitHalfOpenDomain K D.m D.modulus_ne_bot)
 let G := fun l : L => P * Real.exp (- (c * t ^ (2 / (Module.finrank ℚ K : ℝ))) * ‖z + (l : euclidean.mixedSpace K)‖ ^ 2)
 have hG : Summable G := (summable_shiftedGaussian L z (mul_pos hc (Real.rpow_pos_of_pos ht _))).mul_left P
 have hb : ∀ h ∈ S, ∀ l : L, ‖a l * RayParity.gδ K δ (RayParity.Q K
      (RayTheta.q K t (if neg then -h else h)) (z + (l : euclidean.mixedSpace K)))‖ ≤ G l := by
   intro h hh l
   rw [norm_mul]
   apply (mul_le_mul_of_nonneg_right (ha l) (norm_nonneg _)).trans
   rw [one_mul]
   have H := hbound t ht h (subset_closure hh) (z + (l : euclidean.mixedSpace K))
   unfold RayTheta.q
   cases neg
   · simpa [RayTheta.q, one_div, G, neg_mul, mul_assoc] using H.1
   · simpa [RayTheta.q, one_div, G, neg_mul, mul_assoc] using H.2
 have hs : ∀ h ∈ S, Summable (fun l : L => a l * RayParity.gδ K δ (RayParity.Q K
      (RayTheta.q K t (if neg then -h else h)) (z + (l : euclidean.mixedSpace K)))) :=
   fun h hh => hG.of_norm_bounded (hb h hh)
 refine ⟨hs, ?_⟩
 let F := fun h => ∑' l : {l : L // z + (l : euclidean.mixedSpace K) ≠ 0},
   a l.val * RayParity.gδ K δ (RayParity.Q K
      (RayTheta.q K t (if neg then -h else h)) (z + (l.val : euclidean.mixedSpace K)))
 have hm : Measurable F := Measurable.tsum (fun l =>
   (continuous_const.mul (kernel_cont δ t ht _ neg)).measurable)
 have hGp : Summable (fun l : {l : L // z + (l : euclidean.mixedSpace K) ≠ 0} => G l.val) :=
   hG.comp_injective Subtype.val_injective
 have hnorm : ∀ h ∈ S, ‖F h‖ ≤ ∑' l : {l : L // z + (l : euclidean.mixedSpace K) ≠ 0}, G l.val := by
   intro h hh
   exact (norm_tsum_le_tsum_norm (hGp.of_norm_bounded (fun l => hb h hh l.val)).norm).trans
     ((hGp.of_norm_bounded (fun l => hb h hh l.val)).norm.tsum_le_tsum (fun l => hb h hh l.val) hGp)
 exact (integrable_const (μ := μ) _).mono' hm.aestronglyMeasurable
   ((ae_restrict_mem (RayCoset.measurableSet_rayUnitHalfOpenDomain K D.m D.modulus_ne_bot)).mono hnorm)

private theorem puncture_sum {ι : Type*} (x : ι → euclidean.mixedSpace K)
 (hx : Function.Injective x) (f : ι → ℂ) (hf : Summable f) (v : ℂ)
 (hv : ∀ i, x i = 0 → f i = v) :
 ∑' i, f i = (if ∃ i, x i = 0 then v else 0) + ∑' i : {i // x i ≠ 0}, f i.val := by
 classical
 by_cases h : ∃ i, x i = 0
 · obtain ⟨i,hi⟩ := h
   have eq : {j | x j = 0} = ({i} : Set ι) := by
     ext j; simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
     exact ⟨fun hj => hx (hj.trans hi.symm), fun hj => hj ▸ hi⟩
   have H := hf.tsum_subtype_add_tsum_subtype_compl {j | x j = 0}
   have hz : (∑' j : ({j | x j = 0} : Set ι), f j.val) = v := by
     rw [show {j | x j = 0} = ({i} : Set ι) from eq]
     simpa [hv i hi] using (tsum_subtype ({i} : Set ι) f).trans
       (tsum_eq_single i (fun j hj => by simp [Set.indicator, hj]))
   rw [hz] at H
   rw [if_pos (show ∃ j, x j = 0 from ⟨i,hi⟩)]
   exact H.symm
 · rw [if_neg h, zero_add]
   symm
   apply tsum_subtype_eq_of_support_subset (s := {i : ι | x i ≠ 0}) (f := f)
   intro i _; exact fun hi => h ⟨i,hi⟩
private theorem puncture_integral
 (D : RayCoset.Data K) (δ : Finset (RayCoset.RealPlaces K))
 (L : Submodule ℤ (euclidean.mixedSpace K)) [DiscreteTopology L] [Countable L]
 (z : euclidean.mixedSpace K) (a : L → ℂ) (ha : ∀ l, ‖a l‖ ≤ 1)
 (hz : ∀ l : L, z + (l : euclidean.mixedSpace K) = 0 → a l = 1)
 (neg : Bool) (t : ℝ) (ht : 0 < t) :
 (∫ h in RayCoset.rayUnitHalfOpenDomain K D.m D.modulus_ne_bot,
   ∑' l : L, a l * RayParity.gδ K δ (RayParity.Q K
      (RayTheta.q K t (if neg then -h else h)) (z + (l : euclidean.mixedSpace K))) ∂Theta.normalizedLogHaar K) =
 (RayCoset.rayUnitDomainVolume K D.m D.modulus_ne_bot : ℂ) *
   (if δ = ∅ ∧ ∃ l : L, z + (l : euclidean.mixedSpace K) = 0 then 1 else 0) +
 (∫ h in RayCoset.rayUnitHalfOpenDomain K D.m D.modulus_ne_bot,
   ∑' l : {l : L // z + (l : euclidean.mixedSpace K) ≠ 0},
   a l.val * RayParity.gδ K δ (RayParity.Q K
      (RayTheta.q K t (if neg then -h else h)) (z + (l.val : euclidean.mixedSpace K))) ∂Theta.normalizedLogHaar K) := by
 let S := RayCoset.rayUnitHalfOpenDomain K D.m D.modulus_ne_bot
 let v : ℂ := if δ = ∅ ∧ ∃ l : L, z + (l : euclidean.mixedSpace K) = 0 then 1 else 0
 have H := series_integrable D δ L z a ha neg t ht
 have he : ∀ h ∈ S,
   (∑' l : L, a l * RayParity.gδ K δ (RayParity.Q K
      (RayTheta.q K t (if neg then -h else h)) (z + (l : euclidean.mixedSpace K)))) =
   v + ∑' l : {l : L // z + (l : euclidean.mixedSpace K) ≠ 0},
   a l.val * RayParity.gδ K δ (RayParity.Q K
      (RayTheta.q K t (if neg then -h else h)) (z + (l.val : euclidean.mixedSpace K))) := by
   intro h hh
   rw [puncture_sum (fun l : L => z + (l : euclidean.mixedSpace K))
     (fun l j he => Subtype.ext (add_left_cancel he)) _ (H.1 h hh)
     (if δ = ∅ then 1 else 0) (fun l hl => by rw [hl,Q_zero,thetaParity_zero,hz l hl,one_mul])]
   congr 1
   dsimp [v]
   split_ifs <;> simp_all
 rw [setIntegral_congr_fun (RayCoset.measurableSet_rayUnitHalfOpenDomain K D.m D.modulus_ne_bot) he]
 have hvint : IntegrableOn (fun _ : RayCoset.logHyperplane K => v) S (Theta.normalizedLogHaar K) :=
   integrableOn_const (RayCoset.measure_rayUnitHalfOpenDomain_lt_top K D.m D.modulus_ne_bot).ne
 rw [integral_add hvint H.2, integral_const]
 congr 1
 simp only [Measure.real, Measure.restrict_apply_univ, RayCoset.rayUnitDomainVolume, smul_eq_mul, Complex.real_smul, S, v]
private theorem averaged_tail
 (D : RayCoset.Data K) (δ : Finset (RayCoset.RealPlaces K))
 (L : Submodule ℤ (euclidean.mixedSpace K)) [DiscreteTopology L] [Countable L]
 (z : euclidean.mixedSpace K) (a : L → ℂ) (ha : ∀ l, ‖a l‖ ≤ 1)
 (neg : Bool) (N : ℂ) :
 ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ t : ℝ, 1 ≤ t →
 ‖N * ∫ h in RayCoset.rayUnitHalfOpenDomain K D.m D.modulus_ne_bot,
   ∑' l : {l : L // z + (l : euclidean.mixedSpace K) ≠ 0},
   a l.val * RayParity.gδ K δ (RayParity.Q K
      (RayTheta.q K t (if neg then -h else h)) (z + (l.val : euclidean.mixedSpace K))) ∂Theta.normalizedLogHaar K‖ ≤
   A * Real.exp (-B * t ^ (2 / (Module.finrank ℚ K : ℝ))) := by
 let S := RayCoset.rayUnitHalfOpenDomain K D.m D.modulus_ne_bot
 let μ := (Theta.normalizedLogHaar K).restrict S
 haveI : IsFiniteMeasure μ := ⟨by
   dsimp [μ]; rw [Measure.restrict_apply_univ]
   exact RayCoset.measure_rayUnitHalfOpenDomain_lt_top K D.m D.modulus_ne_bot⟩
 obtain ⟨P,c,hP,hc,hbound⟩ := thetaParityShapeBounds K δ (closure S)
   (RayCoset.isCompact_closure_rayUnitHalfOpenDomain K D.m D.modulus_ne_bot)
 obtain ⟨η,hη,hgap⟩ := thetaTranslateGap L z
 let p : ℝ := 2 / (Module.finrank ℚ K : ℝ)
 have hp : 0 < p := div_pos (by norm_num) (by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K))
 let F := fun t h (l : {l : L // z + (l : euclidean.mixedSpace K) ≠ 0}) =>
   a l.val * RayParity.gδ K δ (RayParity.Q K (RayTheta.q K t (if neg then -h else h)) (z + (l.val : euclidean.mixedSpace K)))
 have hb : ∀ t : ℝ, 1 ≤ t → ∀ h ∈ S, ∀ l,
   ‖F t h l‖ ≤ P * Real.exp (-c * t ^ p * ‖z + (l.val : euclidean.mixedSpace K)‖ ^ 2) := by
   intro t ht h hh l
   dsimp only [F]
   rw [norm_mul]
   apply (mul_le_mul_of_nonneg_right (ha l.val) (norm_nonneg _)).trans
   rw [one_mul]
   have H := hbound t (lt_of_lt_of_le zero_lt_one ht) h (subset_closure hh) (z + (l.val : euclidean.mixedSpace K))
   unfold RayTheta.q
   cases neg
   · simpa [one_div,p] using H.1
   · simpa [one_div,p] using H.2
 obtain ⟨A,hA,H⟩ := thetaUniformGaussianTail
   (fun l : {l : L // z + (l : euclidean.mixedSpace K) ≠ 0} => z + (l.val : euclidean.mixedSpace K))
   S F P c p η hP hc hp hη (fun l => hgap l.val l.property)
   (summable_shiftedGaussian_punctured L z (half_pos hc)) hb
 let B := c * η ^ 2 / 2
 have hB : 0 < B := by dsimp [B]; positivity
 let A' := ‖N‖ * A * μ.real Set.univ
 have hA' : 0 ≤ A' := by dsimp [A']; positivity
 refine ⟨A'+1,B,by linarith,hB,?_⟩
 intro t ht
 have hi : ‖∫ h, ∑' l, F t h l ∂μ‖ ≤ (A * Real.exp (-B * t ^ p)) * μ.real Set.univ :=
   norm_integral_le_of_norm_le_const
    ((ae_restrict_mem (RayCoset.measurableSet_rayUnitHalfOpenDomain K D.m D.modulus_ne_bot)).mono
      (fun h hh => (H t ht h hh).2))
 change ‖N * ∫ h, ∑' l, F t h l ∂μ‖ ≤ _
 rw [norm_mul]
 calc
   _ ≤ ‖N‖ * ((A * Real.exp (-B * t ^ p)) * μ.real Set.univ) := mul_le_mul_of_nonneg_left hi (norm_nonneg _)
   _ = A' * Real.exp (-B * t ^ p) := by dsimp [A']; ring
   _ ≤ (A' + 1) * Real.exp (-B * t ^ p) := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)

variable (K : Type) [Field K] [NumberField K]

theorem rayTheta_fδ_sub_f0δ
    (D : RayCoset.Data K) (δ : Finset (RayCoset.RealPlaces K))
    (t : ℝ) (ht : 0 < t) :
    RayTheta.fδ D δ t - RayTheta.f0δ D δ =
      (RayCoset.rayUnitTorsionCard K D.m : ℂ)⁻¹ *
        ∫ h in RayCoset.rayUnitHalfOpenDomain K D.m D.modulus_ne_bot,
          ∑' ℓ : {ℓ : RayCoset.normalizedLattice D //
              RayCoset.normalizedBasepoint D + (ℓ : euclidean.mixedSpace K) ≠ 0},
            RayParity.gδ K δ (RayParity.Q K (RayTheta.q K t h)
              (RayCoset.normalizedBasepoint D + (ℓ.val : euclidean.mixedSpace K)))
          ∂Theta.normalizedLogHaar K := by
 have he : (∃ l : RayCoset.normalizedLattice D, RayCoset.normalizedBasepoint D + (l : euclidean.mixedSpace K) = 0) ↔
   (0 : euclidean.mixedSpace K) ∈ RayCoset.normalizedAffineCoset D := by
   constructor
   · rintro ⟨l,hl⟩
     change 0 - RayCoset.normalizedBasepoint D ∈ RayCoset.normalizedLattice D
     have eq : (l : euclidean.mixedSpace K) = 0 - RayCoset.normalizedBasepoint D := by
       exact eq_sub_iff_add_eq.mpr (by simpa [add_comm] using hl)
     exact eq ▸ l.property
   · intro h
     change 0 - RayCoset.normalizedBasepoint D ∈ RayCoset.normalizedLattice D at h
     exact ⟨⟨_,h⟩,by simp⟩
 have H := puncture_integral D δ (RayCoset.normalizedLattice D) (RayCoset.normalizedBasepoint D)
   (fun _ => 1) (fun _ => by simp) (fun _ _ => rfl) false t ht
 simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at H
 rw [RayTheta.fδ, if_pos ht, H, RayTheta.f0δ]
 rw [he]
 split_ifs <;> ring

theorem rayTheta_gδDual_sub_g0δ
    (D : RayCoset.Data K) (δ : Finset (RayCoset.RealPlaces K))
    (t : ℝ) (ht : 0 < t) :
    RayTheta.gδDual D δ t - RayTheta.g0δ D δ =
      ((RayCoset.rayUnitTorsionCard K D.m : ℂ) *
        (RayCoset.modulusCovolume K D.m : ℂ))⁻¹ *
        ∫ h in RayCoset.rayUnitHalfOpenDomain K D.m D.modulus_ne_bot,
          ∑' lam : {lam : Theta.dualLattice (RayCoset.normalizedLattice D) //
              (lam : euclidean.mixedSpace K) ≠ 0},
            Complex.exp ((2 * Real.pi : ℝ) * Complex.I *
              (inner ℝ (lam.val : euclidean.mixedSpace K)
                (RayCoset.normalizedBasepoint D) : ℂ)) *
              RayParity.gδ K δ (RayParity.Q K (RayTheta.q K t (-h))
                (lam.val : euclidean.mixedSpace K))
          ∂Theta.normalizedLogHaar K := by
 let L := Theta.dualLattice (RayCoset.normalizedLattice D)
 letI : Countable L := countable_of_Lindelof_of_discrete
 let a : L → ℂ := fun l => Complex.exp ((2 * Real.pi : ℝ) * Complex.I * (inner ℝ (l : euclidean.mixedSpace K) (RayCoset.normalizedBasepoint D) : ℂ))
 have hz : ∀ l : L, (0 : euclidean.mixedSpace K) + (l : euclidean.mixedSpace K) = 0 → a l = 1 := by
   intro l hl
   simp only [zero_add] at hl
   simp [a,hl]
 have H := puncture_integral D δ L 0 a (fun l => (phase_norm _ _).le) hz true t ht
 have hex : ∃ l : L, (0 : euclidean.mixedSpace K) + (l : euclidean.mixedSpace K) = 0 := ⟨0,by simp⟩
 simp only [zero_add, Bool.true_eq, ↓reduceIte] at H hex
 simp only [RayTheta.gδDual, if_pos ht, RayTheta.g0δ]
 change _ - _ = _
 rw [show (∫ h in RayCoset.rayUnitHalfOpenDomain K D.m D.modulus_ne_bot, ∑' l : L, a l * RayParity.gδ K δ (RayParity.Q K (RayTheta.q K t (-h)) (l : euclidean.mixedSpace K)) ∂Theta.normalizedLogHaar K) = _ from H]
 simp only [hex, and_true]
 dsimp only [a]
 split_ifs <;> ring_nf
 all_goals congr 2
 all_goals funext h
 all_goals
   have eqp : (fun l : L => (0 : euclidean.mixedSpace K) + (l : euclidean.mixedSpace K) ≠ 0) =
       (fun l : L => (l : euclidean.mixedSpace K) ≠ 0) := funext (fun l => by simp)
   change (∑' l : Subtype (fun l : L => (0 : euclidean.mixedSpace K) + (l : euclidean.mixedSpace K) ≠ 0), _) = _
   rw [eqp]

theorem rayTheta_zeroModeTail
    (D : RayCoset.Data K) (δ : Finset (RayCoset.RealPlaces K)) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ t : ℝ, 1 ≤ t →
      ‖RayTheta.fδ D δ t - RayTheta.f0δ D δ‖ ≤
        A * Real.exp (-B * t ^ (2 / (Module.finrank ℚ K : ℝ))) ∧
      ‖RayTheta.gδDual D δ t - RayTheta.g0δ D δ‖ ≤
        A * Real.exp (-B * t ^ (2 / (Module.finrank ℚ K : ℝ))) := by
  obtain ⟨A1,B1,hA1,hB1,H1⟩ := averaged_tail D δ (RayCoset.normalizedLattice D)
    (RayCoset.normalizedBasepoint D) (fun _ => 1) (fun _ => by simp) false
    (RayCoset.rayUnitTorsionCard K D.m : ℂ)⁻¹
  let L := Theta.dualLattice (RayCoset.normalizedLattice D)
  letI : Countable L := countable_of_Lindelof_of_discrete
  let a : L → ℂ := fun l => Complex.exp ((2 * Real.pi : ℝ) * Complex.I *
    (inner ℝ (l : euclidean.mixedSpace K) (RayCoset.normalizedBasepoint D) : ℂ))
  obtain ⟨A2,B2,hA2,hB2,H2⟩ := averaged_tail D δ L 0 a
    (fun l => (phase_norm _ _).le) true
    ((RayCoset.rayUnitTorsionCard K D.m : ℂ) * (RayCoset.modulusCovolume K D.m : ℂ))⁻¹
  refine ⟨A1+A2,min B1 B2,by linarith,lt_min hB1 hB2,?_⟩
  intro t ht
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hp : 0 ≤ t ^ (2 / (Module.finrank ℚ K : ℝ)) := Real.rpow_nonneg ht0.le _
  have e1 : Real.exp (-B1 * t ^ (2 / (Module.finrank ℚ K : ℝ))) ≤
      Real.exp (-min B1 B2 * t ^ (2 / (Module.finrank ℚ K : ℝ))) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hp
  have e2 : Real.exp (-B2 * t ^ (2 / (Module.finrank ℚ K : ℝ))) ≤
      Real.exp (-min B1 B2 * t ^ (2 / (Module.finrank ℚ K : ℝ))) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hp
  constructor
  · rw [rayTheta_fδ_sub_f0δ K D δ t ht0]
    have H := H1 t ht
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at H
    exact H.trans ((mul_le_mul_of_nonneg_left e1 hA1.le).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)))
  · rw [rayTheta_gδDual_sub_g0δ K D δ t ht0]
    have H := H2 t ht
    dsimp only [a] at H
    have eqp : (fun l : L => (0 : euclidean.mixedSpace K) + (l : euclidean.mixedSpace K) ≠ 0) =
      (fun l : L => (l : euclidean.mixedSpace K) ≠ 0) := funext (fun _ => by simp)
    change ‖_ * ∫ h in _, ∑' l : Subtype (fun l : L => (0 : euclidean.mixedSpace K) + (l : euclidean.mixedSpace K) ≠ 0), _ ∂_‖ ≤ _ at H
    rw [eqp] at H
    simp only [zero_add, Bool.true_eq, ↓reduceIte] at H
    exact H.trans ((mul_le_mul_of_nonneg_left e2 hA2.le).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)))

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Theta.RayClasses.RapidDecay
section








noncomputable section

open MeasureTheory

namespace DedekindZetaZeroFree.AbelianQuotient.RayTheta

variable {K : Type} [Field K] [NumberField K]

theorem locallyIntegrableOn_fδ
    (D : RayCoset.Data K) (δ : Finset (RayCoset.RealPlaces K)) :
    LocallyIntegrableOn (fδ D δ) (Set.Ioi (0 : ℝ)) volume := by
  exact DedekindZetaZeroFree.rayTheta_locallyIntegrableOn_fδ D δ

theorem locallyIntegrableOn_gδDual
    (D : RayCoset.Data K) (δ : Finset (RayCoset.RealPlaces K)) :
    LocallyIntegrableOn (gδDual D δ) (Set.Ioi (0 : ℝ)) volume := by
  exact DedekindZetaZeroFree.rayTheta_locallyIntegrableOn_gδDual D δ

theorem fδ_sub_f0δ_isBigO_rpow
    (D : RayCoset.Data K) (δ : Finset (RayCoset.RealPlaces K)) (r : ℝ) :
    Asymptotics.IsBigO Filter.atTop
      (fun t : ℝ => fδ D δ t - f0δ D δ)
      (fun t : ℝ => t ^ r) := by
  obtain ⟨A, B, hA, hB, hbound⟩ := DedekindZetaZeroFree.rayTheta_zeroModeTail K D δ
  have hp : 0 < 2 / (Module.finrank ℚ K : ℝ) := by
    apply div_pos (by norm_num)
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have h := DedekindZetaZeroFree.thetaStretchedExponentialPower_bound
    (2 / (Module.finrank ℚ K : ℝ)) B hp hB
    (fun t : ℝ => fδ D δ t - f0δ D δ) A hA.le
    (fun t ht => (hbound t ht).1) r
  simpa only [Real.rpow_eq_pow] using h

theorem gδDual_sub_g0δ_isBigO_rpow
    (D : RayCoset.Data K) (δ : Finset (RayCoset.RealPlaces K)) (r : ℝ) :
    Asymptotics.IsBigO Filter.atTop
      (fun t : ℝ => gδDual D δ t - g0δ D δ)
      (fun t : ℝ => t ^ r) := by
  obtain ⟨A, B, hA, hB, hbound⟩ := DedekindZetaZeroFree.rayTheta_zeroModeTail K D δ
  have hp : 0 < 2 / (Module.finrank ℚ K : ℝ) := by
    apply div_pos (by norm_num)
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have h := DedekindZetaZeroFree.thetaStretchedExponentialPower_bound
    (2 / (Module.finrank ℚ K : ℝ)) B hp hB
    (fun t : ℝ => gδDual D δ t - g0δ D δ) A hA.le
    (fun t ht => (hbound t ht).2) r
  simpa only [Real.rpow_eq_pow] using h

end DedekindZetaZeroFree.AbelianQuotient.RayTheta

end

end

-- Begin source: DedekindZetaZeroFree.Theta.RayClasses.RegularityAndTailBounds
section








noncomputable section

open scoped NumberField
open MeasureTheory
open DedekindZetaZeroFree.AbelianQuotient

namespace DedekindZetaZeroFree.Hecke.Theta

variable {F : Type} [Field F] [NumberField F]
variable {m : Ideal (𝓞 F)} {hm : m ≠ ⊥}

theorem normalizedRayTheta_continuousOn
    (D : RayThetaRepresentatives F m hm)
    {η : DedekindZetaZeroFree.RayClassCharacter F m}
    (χ : RayCharacterData F m hm η) :
    ContinuousOn (normalizedRayTheta D χ.ψ) (Set.Ioi (0 : ℝ)) := by
  classical
  letI : Fintype (RayIdealClass F m hm) := Fintype.ofFinite _
  unfold normalizedRayTheta
  apply continuousOn_const.mul
  apply continuousOn_finsetSum
  intro c hc
  apply continuousOn_const.mul
  exact (DedekindZetaZeroFree.rayTheta_continuousOn_fδ (D.coset c) ∅).comp
    (continuous_id.div_const _).continuousOn
    (fun t ht => div_pos ht (conductorScale_pos hm))

theorem normalizedRayConjugateTheta_continuousOn
    (D : RayThetaRepresentatives F m hm)
    {η : DedekindZetaZeroFree.RayClassCharacter F m}
    (χ : RayCharacterData F m hm η) :
    ContinuousOn (normalizedRayConjugateTheta D χ.ψ) (Set.Ioi (0 : ℝ)) := by
  classical
  letI : Fintype (RayIdealClass F m hm) := Fintype.ofFinite _
  unfold normalizedRayConjugateTheta
  apply continuousOn_const.mul
  apply continuousOn_finsetSum
  intro c hc
  apply continuousOn_const.mul
  exact (DedekindZetaZeroFree.rayTheta_continuousOn_fδ (D.coset c) ∅).comp
    (continuous_id.div_const _).continuousOn
    (fun t ht => div_pos ht (conductorScale_pos hm))

theorem normalizedRayTheta_locallyIntegrableOn
    (D : RayThetaRepresentatives F m hm)
    {η : DedekindZetaZeroFree.RayClassCharacter F m}
    (χ : RayCharacterData F m hm η) :
    LocallyIntegrableOn (normalizedRayTheta D χ.ψ) (Set.Ioi (0 : ℝ)) := by
  exact (normalizedRayTheta_continuousOn D χ).locallyIntegrableOn measurableSet_Ioi

theorem normalizedRayConjugateTheta_locallyIntegrableOn
    (D : RayThetaRepresentatives F m hm)
    {η : DedekindZetaZeroFree.RayClassCharacter F m}
    (χ : RayCharacterData F m hm η) :
    LocallyIntegrableOn (normalizedRayConjugateTheta D χ.ψ) (Set.Ioi (0 : ℝ)) := by
  exact (normalizedRayConjugateTheta_continuousOn D χ).locallyIntegrableOn measurableSet_Ioi

private theorem tail_rate_mono (a b p t : ℝ) (hab : a ≤ b) (ht : 0 ≤ t) :
    Real.exp (-b * t ^ p) ≤ Real.exp (-a * t ^ p) := by
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (neg_le_neg hab) (Real.rpow_nonneg ht p)

private theorem tail_rescale (f : ℝ → ℂ) (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hf : ContinuousOn f (Set.Ioi 0))
    (h : ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ t, 1 ≤ t →
      ‖f t‖ ≤ A * Real.exp (-B * t ^ p)) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ t, 1 ≤ t →
      ‖f (q * t)‖ ≤ A * Real.exp (-B * t ^ p) := by
  obtain ⟨A, B, hA, hB, hb⟩ := h
  let b := B * q ^ p
  have hbpos : 0 < b := mul_pos hB (Real.rpow_pos_of_pos hq p)
  let T := max 1 (1 / q)
  have hfc : ContinuousOn (fun t => f (q * t)) (Set.Ioi 0) :=
    hf.comp (continuous_const.mul continuous_id).continuousOn
      (fun t ht => mul_pos hq ht)
  have hec : Continuous (fun t : ℝ => Real.exp (b * t ^ p)) :=
    Real.continuous_exp.comp (continuous_const.mul (Real.continuous_rpow_const hp.le))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hfc.norm.mul hec.continuousOn).mono
      (show Set.Icc 1 T ⊆ Set.Ioi 0 from fun t ht => lt_of_lt_of_le zero_lt_one ht.1))
  refine ⟨A + |M| + 1, b, by positivity, hbpos, ?_⟩
  intro t ht
  have ht0 : 0 ≤ t := le_trans zero_le_one ht
  by_cases hT : T ≤ t
  · have hqt : 1 ≤ q * t := by
      have h := (le_max_right 1 (1 / q)).trans hT
      have h' := (div_le_iff₀ hq).mp h
      simpa [mul_comm] using h'
    have H := hb (q * t) hqt
    rw [Real.mul_rpow hq.le ht0] at H
    have heq : -B * (q ^ p * t ^ p) = -b * t ^ p := by dsimp [b]; ring
    rw [heq] at H
    exact H.trans (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg M])
      (Real.exp_pos _).le)
  · have H := hM t ⟨ht, le_of_not_ge hT⟩
    have H' : ‖f (q * t)‖ * Real.exp (b * t ^ p) ≤ A + |M| + 1 := by
      simp only [Real.norm_eq_abs] at H
      have H0 : ‖f (q * t)‖ * Real.exp (b * t ^ p) ≤ M :=
        (le_abs_self _).trans H
      linarith [le_abs_self M]
    have H'' := (le_div_iff₀ (Real.exp_pos (b * t ^ p))).mpr H'
    simpa [div_eq_mul_inv, ← Real.exp_neg, neg_mul] using H''

private theorem tail_mul (f : ℝ → ℂ) (p : ℝ) (c : ℂ)
    (h : ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ t, 1 ≤ t →
      ‖f t‖ ≤ A * Real.exp (-B * t ^ p)) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ t, 1 ≤ t →
      ‖c * f t‖ ≤ A * Real.exp (-B * t ^ p) := by
  obtain ⟨A, B, hA, hB, hb⟩ := h
  refine ⟨(‖c‖ + 1) * A, B, mul_pos (by positivity) hA, hB, ?_⟩
  intro t ht
  rw [norm_mul]
  calc
    _ ≤ ‖c‖ * (A * Real.exp (-B * t ^ p)) :=
      mul_le_mul_of_nonneg_left (hb t ht) (norm_nonneg _)
    _ ≤ (‖c‖ + 1) * (A * Real.exp (-B * t ^ p)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

private theorem tail_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (p : ℝ)
    (h : ∀ i ∈ s, ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ t, 1 ≤ t →
      ‖f i t‖ ≤ A * Real.exp (-B * t ^ p)) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ t, 1 ≤ t →
      ‖∑ i ∈ s, f i t‖ ≤ A * Real.exp (-B * t ^ p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨1, 1, one_pos, one_pos, ?_⟩
      intro t ht
      simpa using (Real.exp_pos (-1 * t ^ p)).le
  | @insert i s hi ih =>
      obtain ⟨A, B, hA, hB, hb⟩ := h i (Finset.mem_insert_self i s)
      obtain ⟨C, D, hC, hD, hd⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      refine ⟨A + C, min B D, add_pos hA hC, lt_min hB hD, ?_⟩
      intro t ht
      rw [Finset.sum_insert hi]
      have ht0 : 0 ≤ t := le_trans zero_le_one ht
      calc
        _ ≤ ‖f i t‖ + ‖∑ j ∈ s, f j t‖ := norm_add_le _ _
        _ ≤ A * Real.exp (-B * t ^ p) + C * Real.exp (-D * t ^ p) :=
          add_le_add (hb t ht) (hd t ht)
        _ ≤ A * Real.exp (-(min B D) * t ^ p) + C * Real.exp (-(min B D) * t ^ p) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (tail_rate_mono _ _ _ _ (min_le_left _ _) ht0) hA.le)
            (mul_le_mul_of_nonneg_left (tail_rate_mono _ _ _ _ (min_le_right _ _) ht0) hC.le)
        _ = _ := (add_mul _ _ _).symm

theorem normalizedRayTheta_tail_bound
    (D : RayThetaRepresentatives F m hm)
    {η : DedekindZetaZeroFree.RayClassCharacter F m}
    (χ : RayCharacterData F m hm η) (hη : ¬ η.IsPrincipal) :
    0 < 2 / (Module.finrank ℚ F : ℝ) ∧
    ∃ C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ t : ℝ, 1 ≤ t →
      ‖normalizedRayTheta D χ.ψ t‖ ≤
        C * Real.exp (-b * t ^ (2 / (Module.finrank ℚ F : ℝ))) ∧
      ‖normalizedRayDualTheta D χ.ψ t‖ ≤
        C * Real.exp (-b * t ^ (2 / (Module.finrank ℚ F : ℝ))) ∧
      ‖normalizedRayConjugateTheta D χ.ψ t‖ ≤
        C * Real.exp (-b * t ^ (2 / (Module.finrank ℚ F : ℝ))) := by
  classical
  letI : Fintype (RayIdealClass F m hm) := Fintype.ofFinite _
  let p : ℝ := 2 / (Module.finrank ℚ F : ℝ)
  have hp : 0 < p := div_pos (by norm_num)
    (Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := F)))
  refine ⟨hp, ?_⟩
  have hf : ∀ c : RayIdealClass F m hm, ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ t, 1 ≤ t →
        ‖RayTheta.fδ (D.coset c) ∅ (t / conductorScale F m) -
          RayTheta.f0δ (D.coset c) ∅‖ ≤ A * Real.exp (-B * t ^ p) := by
    intro c
    have H := DedekindZetaZeroFree.rayTheta_zeroModeTail F (D.coset c) ∅
    obtain ⟨A, B, hA, hB, hb⟩ := H
    have H' := tail_rescale
      (fun t => RayTheta.fδ (D.coset c) ∅ t - RayTheta.f0δ (D.coset c) ∅)
      p (conductorScale F m)⁻¹ hp (inv_pos.mpr (conductorScale_pos hm))
      ((DedekindZetaZeroFree.rayTheta_continuousOn_fδ (D.coset c) ∅).sub continuousOn_const)
      ⟨A, B, hA, hB, fun t ht => (hb t ht).1⟩
    simpa [div_eq_mul_inv, mul_comm] using H'
  have hg : ∀ c : RayIdealClass F m hm, ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ t, 1 ≤ t →
        ‖RayTheta.gδDual (D.coset c) ∅ (conductorScale F m * t) -
          RayTheta.g0δ (D.coset c) ∅‖ ≤ A * Real.exp (-B * t ^ p) := by
    intro c
    obtain ⟨A, B, hA, hB, hb⟩ :=
      DedekindZetaZeroFree.rayTheta_zeroModeTail F (D.coset c) ∅
    exact tail_rescale
      (fun t => RayTheta.gδDual (D.coset c) ∅ t - RayTheta.g0δ (D.coset c) ∅)
      p (conductorScale F m) hp (conductorScale_pos hm)
      ((DedekindZetaZeroFree.rayTheta_continuousOn_gδDual (D.coset c) ∅).sub continuousOn_const)
      ⟨A, B, hA, hB, fun t ht => (hb t ht).2⟩
  have hprimal : ∀ k : RayIdealClass F m hm → ℂ,
      ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ t, 1 ≤ t →
        ‖(4 : ℂ) ^ NumberField.InfinitePlace.nrComplexPlaces F *
          ∑ c, k c * (RayTheta.fδ (D.coset c) ∅ (t / conductorScale F m) -
            RayTheta.f0δ (D.coset c) ∅)‖ ≤ A * Real.exp (-B * t ^ p) := by
    intro k
    exact tail_mul _ p _ (tail_sum Finset.univ _ p (fun c _ => tail_mul _ p (k c) (hf c)))
  obtain ⟨A1, B1, hA1, hB1, hb1⟩ := hprimal χ.ψ
  obtain ⟨A3, B3, hA3, hB3, hb3⟩ := hprimal (fun c => (starRingEnd ℂ) (χ.ψ c))
  obtain ⟨A2, B2, hA2, hB2, hb2⟩ :=
    tail_mul _ p ((4 : ℂ) ^ NumberField.InfinitePlace.nrComplexPlaces F *
      (conductorScale F m : ℂ))
      (tail_sum Finset.univ _ p (fun c _ => tail_mul _ p (χ.ψ c) (hg c)))
  let C := A1 + A2 + A3
  let b := min B1 (min B2 B3)
  have hb : 0 < b := lt_min hB1 (lt_min hB2 hB3)
  refine ⟨C, b, by dsimp [C]; positivity, hb, ?_⟩
  intro t ht
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have H : ∀ A B : ℝ, 0 < A → A ≤ C → b ≤ B →
      A * Real.exp (-B * t ^ p) ≤ C * Real.exp (-b * t ^ p) := by
    intro A B hA hAC hbB
    exact (mul_le_mul_of_nonneg_left (tail_rate_mono b B p t hbB htpos.le) hA.le).trans
      (mul_le_mul_of_nonneg_right hAC (Real.exp_pos _).le)
  rw [normalizedRayTheta_eq_sub_zero_modes D χ hη t htpos,
    normalizedRayDualTheta_eq_sub_zero_modes D χ hη t htpos,
    normalizedRayConjugateTheta_eq_sub_zero_modes D χ hη t htpos]
  refine ⟨(hb1 t ht).trans (H A1 B1 hA1 ?_ (min_le_left _ _)),
    (hb2 t ht).trans (H A2 B2 hA2 ?_ ((min_le_right _ _).trans (min_le_left _ _))),
    (hb3 t ht).trans (H A3 B3 hA3 ?_ ((min_le_right _ _).trans (min_le_right _ _)))⟩
  all_goals dsimp [C]; linarith

end DedekindZetaZeroFree.Hecke.Theta

end

end

-- Begin source: DedekindZetaZeroFree.Theta.RayClasses.FunctionalEquationPair
section







noncomputable section

open Classical NumberField MeasureTheory
open NumberField.mixedEmbedding

namespace DedekindZetaZeroFree.AbelianQuotient.RayTheta

variable {K : Type} [Field K] [NumberField K]

private lemma q_pos (t : ℝ) (ht : 0 < t) (h : RayCoset.logHyperplane K)
    (v : InfinitePlace K) : 0 < q K t h v := by
  exact mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _)

private lemma q_inv (t : ℝ) (ht : 0 < t) (h : RayCoset.logHyperplane K) :
    (fun v => (q K (1 / t) h v)⁻¹) = q K t (-h) := by
  funext v
  simp [q, one_div, Real.inv_rpow ht.le, Real.exp_neg, mul_inv_rev, mul_comm]

private lemma J_q (t : ℝ) (ht : 0 < t) (h : RayCoset.logHyperplane K) :
    RayParity.J K (q K t h) = t := by
  have hn : (Module.finrank ℚ K : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
  have hh : ∑ v : InfinitePlace K, (v.mult : ℝ) * h.val v = 0 := by
    simpa [RayCoset.logHyperplane, RayCoset.weightedLogSum] using h.property
  simp only [RayParity.J, q, mul_pow, Finset.prod_mul_distrib]
  have he : (∏ v : InfinitePlace K, Real.exp (h.val v) ^ v.mult) = 1 := by
    simp_rw [← Real.exp_nat_mul]
    rw [← Real.exp_sum, hh, Real.exp_zero]
  rw [he, mul_one, Finset.prod_pow_eq_pow_sum,
    InfinitePlace.sum_mult_eq, ← Real.rpow_natCast,
    ← Real.rpow_mul ht.le, inv_mul_cancel₀ hn, Real.rpow_one]

theorem fδ_one_div
    (D : RayCoset.Data K) (δ : Finset (RayCoset.RealPlaces K))
    (t : ℝ) (ht : 0 < t) :
    fδ D δ (1 / t) = RayParity.εδ K δ * (t : ℂ) * gδDual D δ t := by
  letI := RayCoset.normalizedLattice_discrete D
  letI := RayCoset.normalizedLattice_isZLattice D
  have heq (h : RayCoset.logHyperplane K) :=
    (RayParity.ShiftedPoisson.poisson K (RayCoset.normalizedLattice D) δ
      (q K (1 / t) h) (q_pos (1 / t) (one_div_pos.mpr ht) h)
      (RayCoset.normalizedBasepoint D)).2.2.tsum_eq
  simp only [RayCoset.covolume_normalizedLattice, J_q (1 / t) (one_div_pos.mpr ht),
    q_inv t ht] at heq
  unfold fδ gδDual
  rw [if_pos (one_div_pos.mpr ht), if_pos ht]
  rw [integral_congr_ae (Filter.Eventually.of_forall heq), integral_const_mul]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
  simp only [one_div, mul_inv_rev, inv_inv]
  simp only [Complex.ofReal_one, inv_one, inv_inv, mul_one]
  field_simp
  <;> ring

def Pδ (D : RayCoset.Data K) (δ : Finset (RayCoset.RealPlaces K)) :
    WeakFEPair ℂ where
  f := fδ D δ
  g := gδDual D δ
  k := 1
  ε := RayParity.εδ K δ
  f₀ := f0δ D δ
  g₀ := g0δ D δ
  hf_int := locallyIntegrableOn_fδ D δ
  hg_int := locallyIntegrableOn_gδDual D δ
  hk := by norm_num
  hε := by
    exact pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)
  h_feq := by
    intro t ht
    simpa only [Real.rpow_one, smul_eq_mul] using fδ_one_div D δ t ht
  hf_top := fδ_sub_f0δ_isBigO_rpow D δ
  hg_top := gδDual_sub_g0δ_isBigO_rpow D δ

@[simp] theorem Pδ_f (D : RayCoset.Data K) (δ : Finset (RayCoset.RealPlaces K)) :
    (Pδ D δ).f = fδ D δ := rfl

@[simp] theorem Pδ_g (D : RayCoset.Data K) (δ : Finset (RayCoset.RealPlaces K)) :
    (Pδ D δ).g = gδDual D δ := rfl

@[simp] theorem Pδ_k (D : RayCoset.Data K) (δ : Finset (RayCoset.RealPlaces K)) :
    (Pδ D δ).k = 1 := rfl

@[simp] theorem Pδ_ε (D : RayCoset.Data K) (δ : Finset (RayCoset.RealPlaces K)) :
    (Pδ D δ).ε = RayParity.εδ K δ := rfl

@[simp] theorem Pδ_f₀ (D : RayCoset.Data K) (δ : Finset (RayCoset.RealPlaces K)) :
    (Pδ D δ).f₀ = f0δ D δ := rfl

@[simp] theorem Pδ_g₀ (D : RayCoset.Data K) (δ : Finset (RayCoset.RealPlaces K)) :
    (Pδ D δ).g₀ = g0δ D δ := rfl

theorem f0δ_of_nonempty (D : RayCoset.Data K)
    (δ : Finset (RayCoset.RealPlaces K)) (hδ : δ.Nonempty) :
    f0δ D δ = 0 := by
  simp [f0δ, hδ.ne_empty]

theorem g0δ_of_nonempty (D : RayCoset.Data K)
    (δ : Finset (RayCoset.RealPlaces K)) (hδ : δ.Nonempty) :
    g0δ D δ = 0 := by
  simp [g0δ, hδ.ne_empty]

end DedekindZetaZeroFree.AbelianQuotient.RayTheta

end

end

-- Begin source: DedekindZetaZeroFree.Theta.RayClasses.AggregatePoissonInversion
section







noncomputable section

open scoped NumberField
open DedekindZetaZeroFree.AbelianQuotient

namespace DedekindZetaZeroFree.Hecke.Theta

variable {F : Type} [Field F] [NumberField F]
variable {m : Ideal (𝓞 F)} {hm : m ≠ ⊥}

theorem normalizedRayTheta_one_div
    (D : RayThetaRepresentatives F m hm) (ψ : RayIdealClass F m hm →* ℂ)
    (t : ℝ) (ht : 0 < t) :
    normalizedRayTheta D ψ t = (t : ℂ)⁻¹ * normalizedRayDualTheta D ψ t⁻¹ := by
  classical
  have ha := conductorScale_pos (F := F) hm
  have heq (c : RayIdealClass F m hm) :
      RayTheta.fδ (D.coset c) ∅ (t / conductorScale F m) =
        (conductorScale F m : ℂ) * (t : ℂ)⁻¹ *
          RayTheta.gδDual (D.coset c) ∅ (conductorScale F m * t⁻¹) := by
    have h := RayTheta.fδ_one_div (D.coset c) ∅
      (conductorScale F m / t) (div_pos ha ht)
    have hid : 1 / (conductorScale F m / t) = t / conductorScale F m := by field_simp
    simpa [hid, RayParity.εδ, div_eq_mul_inv] using h
  unfold normalizedRayTheta normalizedRayDualTheta
  simp_rw [heq]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  ring

private lemma conj_fδ_empty (D : RayCoset.Data F) (t : ℝ) :
    (starRingEnd ℂ) (RayTheta.fδ D ∅ t) = RayTheta.fδ D ∅ t := by
  unfold RayTheta.fδ
  split_ifs with ht
  · rw [map_mul, map_inv₀]
    simp only [map_natCast]
    congr 1
    rw [← integral_conj]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [] with h
    rw [Complex.conj_tsum]
    apply tsum_congr
    intro l
    simp [RayParity.gδ, Theta.latticeGaussian, ← Complex.exp_conj]
  · exact map_zero _

theorem normalizedRayConjugateTheta_eq_conj
    (D : RayThetaRepresentatives F m hm) (ψ : RayIdealClass F m hm →* ℂ)
    (t : ℝ) :
    normalizedRayConjugateTheta D ψ t = (starRingEnd ℂ) (normalizedRayTheta D ψ t) := by
  classical
  unfold normalizedRayConjugateTheta normalizedRayTheta
  simp only [map_mul, map_pow, map_ofNat, map_sum, conj_fδ_empty]

end DedekindZetaZeroFree.Hecke.Theta

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.ParityOrbitSummability
section








noncomputable section

open scoped NumberField Classical

namespace DedekindZetaZeroFree.AbelianQuotient.RayCoset

variable {K : Type} [Field K] [NumberField K]

def signedOrbitWeight (D : Data K) (δ : Finset (RealPlaces K)) (s : ℂ)
    (x : X D) : ℂ :=
  (signδ D δ x : ℂ) * (normWeight D x : ℂ) ^ (-s)

def Zδ (D : Data K) (δ : Finset (RealPlaces K)) (s : ℂ) : ℂ :=
  ∑' x : X D, signedOrbitWeight D δ s x

theorem normWeight_pos (D : Data K) (x : X D) :
    0 < normWeight D x := by
  induction x using Quotient.inductionOn with
  | h α =>
    show 0 < normWeight D (orbitMk D α)
    rw [normWeight_orbitMk]
    unfold representativeNormWeight
    apply div_pos
    · rw [abs_pos]
      have hα : (α.val : K) ≠ 0 :=
        NumberField.RingOfIntegers.coe_ne_zero_iff.mpr
          ((mem_Cnonzero_iff D α.val).mp α.property).2
      exact_mod_cast (Algebra.norm_eq_zero_iff.not.mpr hα)
    · exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr D.ideal_ne_bot)

theorem norm_signδ (D : Data K) (δ : Finset (RealPlaces K)) (x : X D) :
    ‖(signδ D δ x : ℂ)‖ = 1 := by
  induction x using Quotient.inductionOn with
  | h α =>
    show ‖(signδ D δ (orbitMk D α) : ℂ)‖ = 1
    rw [signδ_orbitMk]
    have hα : (α.val : K) ≠ 0 :=
      NumberField.RingOfIntegers.coe_ne_zero_iff.mpr
        ((mem_Cnonzero_iff D α.val).mp α.property).2
    rw [Complex.norm_real, Real.norm_eq_abs]
    unfold representativeSign
    rw [Finset.abs_prod]
    apply Finset.prod_eq_one
    intro v _
    have hne : realEmbedding K v (α.val : K) ≠ 0 :=
      fun h => hα (RingHom.injective (realEmbedding K v) (by simpa using h))
    rcases Real.sign_apply_eq_of_ne_zero _ hne with h | h <;> rw [h] <;> norm_num

 def orbitSignEmbedding (D : Data K) :
    X D ↪ Ideal (𝓞 K) × RealSignVector K where
  toFun x := (orbitIdeal D x, signVector D x)
  inj' := by
    intro x y h
    have hI : orbitIdeal D x = orbitIdeal D y := congrArg Prod.fst h
    have hs : signVector D x = signVector D y := congrArg Prod.snd h
    let a : {z : X D // orbitIdeal D z = orbitIdeal D x} := ⟨x, rfl⟩
    let b : {z : X D // orbitIdeal D z = orbitIdeal D x} := ⟨y, hI.symm⟩
    have hab : a = b :=
      signVector_injective_on_fibre D (orbitIdeal D x) (by simpa [a, b] using hs)
    simpa [a, b] using congrArg Subtype.val hab

theorem summable_normWeight_rpow (D : Data K) (s : ℂ) (hs : 1 < s.re) :
    Summable (fun x : X D => (normWeight D x : ℝ) ^ (-s.re)) := by
  have hF : Summable (fun p : Ideal (𝓞 K) × RealSignVector K =>
      (Ideal.absNorm p.1 : ℝ) ^ (-s.re)) := by
    have h1 : Summable (fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ) ^ (-s.re)) :=
      DedekindZetaZeroFree.Odlyzko.summable_ideal_absNorm_rpow K hs
    have h2 : Summable (fun _ : RealSignVector K => (1 : ℝ)) := Summable.of_finite
    have h3 := h1.mul_of_nonneg h2 (fun I => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (fun _ => zero_le_one)
    simpa using h3
  apply (hF.comp_injective (orbitSignEmbedding D).injective).congr
  intro x
  show (Ideal.absNorm (orbitIdeal D x) : ℝ) ^ (-s.re) = _
  rw [orbitIdeal_absNorm]

theorem summable_norm_signedOrbitWeight (D : Data K)
    (δ : Finset (RealPlaces K)) (s : ℂ) (hs : 1 < s.re) :
    Summable (fun x : X D => ‖signedOrbitWeight D δ s x‖) := by
  apply (summable_normWeight_rpow D s hs).congr
  intro x
  rw [signedOrbitWeight, norm_mul, norm_signδ D δ x, one_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (normWeight_pos D x) (-s), Complex.neg_re]

theorem summable_signedOrbitWeight (D : Data K)
    (δ : Finset (RealPlaces K)) (s : ℂ) (hs : 1 < s.re) :
    Summable (signedOrbitWeight D δ s) :=
  (summable_norm_signedOrbitWeight D δ s hs).of_norm

theorem hasSum_signedOrbitWeight (D : Data K)
    (δ : Finset (RealPlaces K)) (s : ℂ) (hs : 1 < s.re) :
    HasSum (signedOrbitWeight D δ s) (Zδ D δ s) :=
  (summable_signedOrbitWeight D δ s hs).hasSum

end DedekindZetaZeroFree.AbelianQuotient.RayCoset

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.ParitySlabAbsoluteSummability
section







noncomputable section

open Classical NumberField MeasureTheory

namespace DedekindZetaZeroFree.AbelianQuotient.RayParity.SlabAbsoluteSummability

variable {K : Type} [Field K] [NumberField K]

theorem summable_integral_norm (D : RayCoset.Data K)
    (δ : Finset (RayCoset.RealPlaces K)) (s : ℂ) (hs : 1 < s.re) :
    Summable (fun α : RayCoset.Cx D =>
      ∫ p, ‖OrbitSlabMellin.integrand D δ α s p‖ ∂(OrbitSlabMellin.μB D)) := by
  apply (RayCoset.chosenOrbitProductEquiv D).summable_iff.mp
  change Summable (fun p : RayCoset.X D × RayCoset.U K D.m =>
    ∫ th, ‖OrbitSlabMellin.integrand D δ
      (p.2 • RayCoset.orbitRepresentative D p.1) s th‖ ∂(OrbitSlabMellin.μB D))
  apply (summable_prod_of_nonneg (fun p => integral_nonneg (fun th => norm_nonneg _))).mpr
  refine ⟨fun x => OrbitSlabMellin.summable_integral_norm D δ
    (RayCoset.orbitRepresentative D x) s (lt_trans zero_lt_one hs), ?_⟩
  have hrow (x : RayCoset.X D) := OrbitSlabMellin.hasSum_integral_norm D δ
    (RayCoset.orbitRepresentative D x) s (lt_trans zero_lt_one hs)
  simp only [RayCoset.orbitMk_orbitRepresentative] at hrow
  apply ((RayCoset.summable_normWeight_rpow D s hs).mul_left
    ((RayCoset.rayUnitTorsionCard K D.m : ℝ) * ‖κδ K δ (s.re : ℂ)‖)).congr
  exact fun x => (hrow x).tsum_eq.symm

private theorem integrable_kernel (D : RayCoset.Data K)
    (δ : Finset (RayCoset.RealPlaces K)) (s : ℂ) (hs : 1 < s.re)
    (α : RayCoset.Cx D) :
    Integrable (OrbitSlabMellin.integrand D δ α s) (OrbitSlabMellin.μB D) := by
  simpa only [one_smul] using OrbitSlabMellin.integrable D δ α s
    (lt_trans zero_lt_one hs) (1 : RayCoset.U K D.m)

private theorem l1_integrable_tsum {A I E : Type*} [MeasurableSpace A]
    {μ : Measure A} [Countable I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : I → A → E}
    (hF_int : ∀ i, Integrable (F i) μ)
    (hF_sum : Summable fun i ↦ ∫ a, ‖F i a‖ ∂μ) :
    Integrable (fun a ↦ ∑' i, F i a) μ := by
  let G : I → A →₁[μ] E := fun i ↦ (hF_int i).toL1 (F i)
  have hnorm (i : I) : ‖G i‖ = ∫ a, ‖F i a‖ ∂μ := by
    rw [show G i = (hF_int i).toL1 (F i) by rfl,
      Integrable.norm_toL1, integral_norm_eq_lintegral_enorm
        (hF_int i).aestronglyMeasurable]
    simp only [edist_zero_right]
  have hG_norm : Summable fun i ↦ ‖G i‖ := hF_sum.congr fun i ↦ (hnorm i).symm
  have hG_enorm : ∑' i, ‖G i‖ₑ ≠ ⊤ := tsum_enorm_ne_top_iff_summable_norm.mpr hG_norm
  have hcoe : (⇑(∑' i, G i) : A → E) =ᵐ[μ] fun a ↦ ∑' i, F i a := by
    filter_upwards [Lp.coeFn_tsum hG_enorm,
      ae_all_iff.mpr (fun i ↦ (hF_int i).coeFn_toL1)] with a hsum hterm
    exact hsum.trans (tsum_congr fun i ↦ hterm i)
  exact (L1.integrable_coeFn (∑' i, G i)).congr hcoe

theorem integrable_tsum (D : RayCoset.Data K)
    (δ : Finset (RayCoset.RealPlaces K)) (s : ℂ) (hs : 1 < s.re) :
    Integrable (fun p => ∑' α : RayCoset.Cx D,
      OrbitSlabMellin.integrand D δ α s p) (OrbitSlabMellin.μB D) := by
  letI := RayCoset.countable_Cx D
  exact l1_integrable_tsum (integrable_kernel D δ s hs) (summable_integral_norm D δ s hs)

theorem hasSum_integral (D : RayCoset.Data K)
    (δ : Finset (RayCoset.RealPlaces K)) (s : ℂ) (hs : 1 < s.re) :
    HasSum (fun α : RayCoset.Cx D =>
      ∫ p, OrbitSlabMellin.integrand D δ α s p ∂(OrbitSlabMellin.μB D))
      ((RayCoset.rayUnitTorsionCard K D.m : ℂ) * κδ K δ s *
        RayCoset.Zδ D δ s) := by
  have hint : Summable (fun α : RayCoset.Cx D =>
      ∫ p, OrbitSlabMellin.integrand D δ α s p ∂(OrbitSlabMellin.μB D)) :=
    (summable_integral_norm D δ s hs).of_norm_bounded
      (fun α => norm_integral_le_integral_norm _)
  apply (RayCoset.chosenOrbitProductEquiv D).hasSum_iff.mp
  have hp := (RayCoset.chosenOrbitProductEquiv D).summable_iff.mpr hint
  apply hp.hasSum_iff.mpr
  rw [hp.tsum_prod]
  have hrow (x : RayCoset.X D) := OrbitSlabMellin.hasSum_integral D δ
    (RayCoset.orbitRepresentative D x) s (lt_trans zero_lt_one hs)
  simp only [RayCoset.orbitMk_orbitRepresentative] at hrow
  change (∑' x : RayCoset.X D, ∑' u : RayCoset.U K D.m,
    ∫ p, OrbitSlabMellin.integrand D δ (u • RayCoset.orbitRepresentative D x) s p
      ∂(OrbitSlabMellin.μB D)) = _
  simp_rw [(hrow _).tsum_eq, mul_assoc]
  simpa only [RayCoset.signedOrbitWeight, mul_assoc] using
    ((RayCoset.hasSum_signedOrbitWeight D δ s hs).mul_left
      ((RayCoset.rayUnitTorsionCard K D.m : ℂ) * κδ K δ s)).tsum_eq

theorem integral_tsum (D : RayCoset.Data K)
    (δ : Finset (RayCoset.RealPlaces K)) (s : ℂ) (hs : 1 < s.re) :
    (∫ p, (∑' α : RayCoset.Cx D, OrbitSlabMellin.integrand D δ α s p)
      ∂(OrbitSlabMellin.μB D)) =
      (RayCoset.rayUnitTorsionCard K D.m : ℂ) * κδ K δ s *
        RayCoset.Zδ D δ s := by
  letI := RayCoset.countable_Cx D
  exact (MeasureTheory.hasSum_integral_of_summable_integral_norm
    (integrable_kernel D δ s hs) (summable_integral_norm D δ s hs)).unique
      (hasSum_integral D δ s hs)

end DedekindZetaZeroFree.AbelianQuotient.RayParity.SlabAbsoluteSummability

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.ParityThetaMellinIntegral
section







noncomputable section

open Classical NumberField MeasureTheory

namespace DedekindZetaZeroFree.AbelianQuotient.RayParity.ThetaMellinIntegral

variable {K : Type} [Field K] [NumberField K]

 instance radSFinite : SFinite OrbitSlabMellin.μrad := by
  change SFinite RayParity.«μ₊»
  infer_instance

 def cosetLatticeEquiv (D : RayCoset.Data K) :
    RayCoset.C D ≃ RayCoset.normalizedLattice D :=
  (RayCoset.normalizedEmbedding_bijOn D).equiv (RayCoset.normalizedEmbedding D) |>.trans
    { toFun := fun x => ⟨x.val - RayCoset.normalizedBasepoint D, x.property⟩
      invFun := fun x => ⟨RayCoset.normalizedBasepoint D + x.val, by
        change RayCoset.normalizedBasepoint D + x.val - RayCoset.normalizedBasepoint D ∈ RayCoset.normalizedLattice D
        simpa using x.property⟩
      left_inv := fun x => by apply Subtype.ext; dsimp; abel
      right_inv := fun x => by apply Subtype.ext; dsimp; abel }

private theorem cosetLatticeEquiv_apply (D : RayCoset.Data K) (α : RayCoset.C D) :
    RayCoset.normalizedBasepoint D + (cosetLatticeEquiv D α).val =
      RayCoset.normalizedEmbedding D α.val := by
  change RayCoset.normalizedBasepoint D +
    (RayCoset.normalizedEmbedding D α.val - RayCoset.normalizedBasepoint D) = _
  abel

 def nonzeroCosetEquiv (D : RayCoset.Data K) :
    RayCoset.Cx D ≃ {α : RayCoset.C D // α.val ≠ 0} where
  toFun α := ⟨⟨α.val, α.property.1⟩, by simpa using α.property.2⟩
  invFun α := ⟨α.val.val, α.val.property, by simpa using α.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem zero_mem_iff (D : RayCoset.Data K) :
    (0 : 𝓞 K) ∈ RayCoset.C D ↔
      (0 : NumberField.mixedEmbedding.euclidean.mixedSpace K) ∈
        RayCoset.normalizedAffineCoset D := by
  constructor
  · intro h
    simpa only [map_zero] using (RayCoset.normalizedEmbedding_bijOn D).1 h
  · intro h
    obtain ⟨α, hα, he⟩ := (RayCoset.normalizedEmbedding_bijOn D).2.2 h
    have hi : Function.Injective (RayCoset.normalizedEmbedding D) := by
      intro x y hxy
      apply RingOfIntegers.coe_injective
      apply NumberField.mixedEmbedding_injective K
      have hh := (smul_right_injective _ (RayCoset.normalizationScale_pos D).ne').eq_iff.mp hxy
      simpa [Theta.traceEmbedding] using congrArg (Theta.traceToMixed K) hh
    have : α = 0 := hi (he.trans (map_zero _).symm)
    simpa [this] using hα

private theorem theta_sum_split (D : RayCoset.Data K)
    (δ : Finset (RayCoset.RealPlaces K)) (t : ℝ) (ht : 0 < t)
    (h : RayCoset.logHyperplane K) :
    (∑' ℓ : RayCoset.normalizedLattice D,
      gδ K δ (Q K (RayTheta.q K t h)
        (RayCoset.normalizedBasepoint D + ℓ.val))) =
      (∑' α : RayCoset.Cx D, gδ K δ
        (Q K (RayTheta.q K t h) (RayCoset.normalizedEmbedding D α.val))) +
      (if δ = ∅ ∧ (0 : 𝓞 K) ∈ RayCoset.C D then 1 else 0) := by
  letI := RayCoset.normalizedLattice_discrete D
  letI := RayCoset.normalizedLattice_isZLattice D
  let f : RayCoset.C D → ℂ := fun α =>
    gδ K δ (Q K (RayTheta.q K t h) (RayCoset.normalizedEmbedding D α.val))
  have heq : (∑' ℓ : RayCoset.normalizedLattice D,
      gδ K δ (Q K (RayTheta.q K t h)
        (RayCoset.normalizedBasepoint D + ℓ.val))) = ∑' α, f α := by
    rw [← (cosetLatticeEquiv D).tsum_eq]
    simp only [cosetLatticeEquiv_apply, f]
  have hf : Summable f := by
    have hl := (ShiftedPoisson.poisson K (RayCoset.normalizedLattice D) δ
      (RayTheta.q K t h)
      (fun v => mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _))
      (RayCoset.normalizedBasepoint D)).2.2.summable
    have hc := (cosetLatticeEquiv D).summable_iff.mpr hl
    simpa only [Function.comp_def, cosetLatticeEquiv_apply, f] using hc
  have hnon : (∑' α : RayCoset.Cx D, gδ K δ
      (Q K (RayTheta.q K t h) (RayCoset.normalizedEmbedding D α.val))) =
      ∑' α : {α : RayCoset.C D // α.val ≠ 0}, f α.val := by
    rw [← (nonzeroCosetEquiv D).tsum_eq]
    rfl
  rw [heq, hnon]
  by_cases hz : (0 : 𝓞 K) ∈ RayCoset.C D
  · let z : RayCoset.C D := ⟨0, hz⟩
    have hn : (∑' α : {α : RayCoset.C D // α.val ≠ 0}, f α.val) =
        ∑' α : {α : RayCoset.C D // α ∉ ({z} : Finset _)}, f α.val := by
      apply tsum_congr_set_coe (f := f)
        (s := {α : RayCoset.C D | α.val ≠ 0})
        (t := {α : RayCoset.C D | α ∉ ({z} : Finset _)})
      ext α
      simp [z, Subtype.ext_iff]
    rw [hn, ← hf.sum_add_tsum_subtype_compl {z}]
    have hfz : f z = if δ = ∅ then 1 else 0 := by
      change gδ K δ (Q K (RayTheta.q K t h) (RayCoset.normalizedEmbedding D 0)) = _
      rw [map_zero]
      have hQ : Q K (RayTheta.q K t h) 0 = 0 := by simp [Q]
      rw [hQ, AffineFourier.gδ_zero]
    simp only [Finset.sum_singleton, hfz]
    by_cases hd : δ = ∅ <;> simp [hd, hz, add_comm]
  · let e : RayCoset.C D ≃ {α : RayCoset.C D // α.val ≠ 0} :=
      { toFun := fun α => ⟨α, fun hh => hz (hh ▸ α.property)⟩
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← e.tsum_eq]
    simp [hz, e]

theorem ae_weighted_tail_eq (D : RayCoset.Data K)
    (δ : Finset (RayCoset.RealPlaces K)) (s : ℂ) (hs : 1 < s.re) :
    ∀ᵐ t : ℝ ∂OrbitSlabMellin.μrad,
      (t : ℂ) ^ s * (RayTheta.fδ D δ t - RayTheta.f0δ D δ) =
        (RayCoset.rayUnitTorsionCard K D.m : ℂ)⁻¹ *
          ∫ h in RayCoset.rayUnitHalfOpenDomain K D.m D.modulus_ne_bot,
            (∑' α : RayCoset.Cx D, OrbitSlabMellin.integrand D δ α s (t, h))
            ∂Theta.normalizedLogHaar K := by
  let ν := (Theta.normalizedLogHaar K).restrict
    (RayCoset.rayUnitHalfOpenDomain K D.m D.modulus_ne_bot)
  letI : IsFiniteMeasure ν :=
    (isFiniteMeasure_restrict).mpr
      (RayCoset.measure_rayUnitHalfOpenDomain_lt_top K D.m D.modulus_ne_bot).ne
  have hi := (SlabAbsoluteSummability.integrable_tsum D δ s hs).prod_right_ae
  filter_upwards [hi, RayParity.ae_positiveHaar_pos] with t hit ht
  let G : RayCoset.logHyperplane K → ℂ := fun h =>
    ∑' α : RayCoset.Cx D, gδ K δ
      (Q K (RayTheta.q K t h) (RayCoset.normalizedEmbedding D α.val))
  let c : ℂ := if δ = ∅ ∧ (0 : 𝓞 K) ∈ RayCoset.C D then 1 else 0
  have hF (h : RayCoset.logHyperplane K) :
      (∑' α : RayCoset.Cx D, OrbitSlabMellin.integrand D δ α s (t,h)) =
      (t : ℂ)^s * G h := by
    simp only [OrbitSlabMellin.integrand, OrbitSlabMellin.q, RayTheta.q, G, one_div]
    rw [tsum_mul_left]
    congr 1
    apply tsum_congr
    intro α
    congr 2
    funext v
    simp [OrbitSlabMellin.q, RayTheta.q, one_div]
  have hp : (t : ℂ)^s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast ht.ne'))
  have hG : Integrable G ν := by
    have hii : Integrable (fun h => (t : ℂ)^s * G h) ν := by
      simpa only [hF] using hit
    convert hii.const_mul ((t : ℂ)^s)⁻¹ using 1
    ext h
    simp [← mul_assoc, hp]
  have hsum : (∫ h, (∑' ℓ : RayCoset.normalizedLattice D,
      gδ K δ (Q K (RayTheta.q K t h)
        (RayCoset.normalizedBasepoint D + ℓ.val))) ∂ν) =
        (∫ h, G h ∂ν) + (∫ h, c ∂ν) := by
    simp_rw [theta_sum_split D δ t ht]
    exact integral_add hG (integrable_const c)
  have hc : (RayCoset.rayUnitTorsionCard K D.m : ℂ)⁻¹ * (∫ h, c ∂ν) =
      RayTheta.f0δ D δ := by
    have hv : ν.real Set.univ = RayCoset.rayUnitDomainVolume K D.m D.modulus_ne_bot := by
      simp [ν, Measure.real, RayCoset.rayUnitDomainVolume]
    rw [integral_const, hv]
    simp only [RayTheta.f0δ, ← zero_mem_iff D]
    by_cases hh : δ = ∅ ∧ (0 : 𝓞 K) ∈ RayCoset.C D
    · simp [c, hh, div_eq_mul_inv, mul_comm]
    · simp [c, hh]
  simp_rw [hF]
  rw [integral_const_mul]
  rw [RayTheta.fδ, if_pos ht]
  change (t : ℂ)^s *
    ((RayCoset.rayUnitTorsionCard K D.m : ℂ)⁻¹ * _ - _) = _
  rw [hsum, ← hc]
  ring

theorem mellinConvergent (D : RayCoset.Data K)
    (δ : Finset (RayCoset.RealPlaces K)) (s : ℂ) (hs : 1 < s.re) :
    MellinConvergent (fun t : ℝ => RayTheta.fδ D δ t - RayTheta.f0δ D δ) s := by
  exact (RayTheta.Pδ D δ).hasMellin (s := s) hs |>.1

theorem mellin_eq_integral_tsum (D : RayCoset.Data K)
    (δ : Finset (RayCoset.RealPlaces K)) (s : ℂ) (hs : 1 < s.re) :
    mellin (fun t : ℝ => RayTheta.fδ D δ t - RayTheta.f0δ D δ) s =
      (RayCoset.rayUnitTorsionCard K D.m : ℂ)⁻¹ *
        ∫ p, (∑' α : RayCoset.Cx D, OrbitSlabMellin.integrand D δ α s p)
          ∂(OrbitSlabMellin.μB D) := by
  let ν := (Theta.normalizedLogHaar K).restrict
    (RayCoset.rayUnitHalfOpenDomain K D.m D.modulus_ne_bot)
  letI : IsFiniteMeasure ν :=
    (isFiniteMeasure_restrict).mpr
      (RayCoset.measure_rayUnitHalfOpenDomain_lt_top K D.m D.modulus_ne_bot).ne
  have hconvert : (∫ t : ℝ,
      (t : ℂ) ^ s * (RayTheta.fδ D δ t - RayTheta.f0δ D δ)
        ∂OrbitSlabMellin.μrad) =
      mellin (fun t : ℝ => RayTheta.fδ D δ t - RayTheta.f0δ D δ) s := by
    rw [OrbitSlabMellin.μrad, Theta.positiveRadialHaar]
    rw [integral_withDensity_eq_integral_toReal_smul (by measurability)
      (by filter_upwards with t; exact ENNReal.ofReal_lt_top)]
    unfold mellin
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
    rw [ENNReal.toReal_ofReal (le_of_lt (inv_pos.mpr ht)),
      RCLike.real_smul_eq_coe_mul, smul_eq_mul]
    rw [Complex.cpow_sub s 1 ht0, Complex.cpow_one, div_eq_mul_inv]
    rw [show RCLike.ofReal t⁻¹ = (↑t)⁻¹ from Complex.ofReal_inv t]
    ring
  rw [← hconvert]
  rw [integral_congr_ae (ae_weighted_tail_eq D δ s hs), integral_const_mul]
  congr 1
  exact (integral_prod _ (SlabAbsoluteSummability.integrable_tsum D δ s hs)).symm

theorem hasMellin (D : RayCoset.Data K)
    (δ : Finset (RayCoset.RealPlaces K)) (s : ℂ) (hs : 1 < s.re) :
    HasMellin (fun t : ℝ => RayTheta.fδ D δ t - RayTheta.f0δ D δ) s
      (κδ K δ s * RayCoset.Zδ D δ s) := by
  refine ⟨mellinConvergent D δ s hs, ?_⟩
  rw [mellin_eq_integral_tsum D δ s hs]
  rw [SlabAbsoluteSummability.integral_tsum D δ s hs]
  have hw : (RayCoset.rayUnitTorsionCard K D.m : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (RayCoset.rayUnitTorsionCard_pos K D.m))
  field_simp

end DedekindZetaZeroFree.AbelianQuotient.RayParity.ThetaMellinIntegral

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.ParitySeriesMellin
section






noncomputable section

namespace DedekindZetaZeroFree.AbelianQuotient.RayParity.SeriesMellin

variable {K : Type} [Field K] [NumberField K]

theorem completed_eq (D : RayCoset.Data K)
    (δ : Finset (RayCoset.RealPlaces K)) (s : ℂ) (hs : 1 < s.re) :
    (RayTheta.Pδ D δ).Λ s = κδ K δ s * RayCoset.Zδ D δ s := by
  have h1 := (ThetaMellinIntegral.hasMellin D δ s hs).2
  have h2 := ((RayTheta.Pδ D δ).hasMellin (s := s)
    (by simpa [RayTheta.Pδ_k] using hs)).2
  rw [RayTheta.Pδ_f, RayTheta.Pδ_f₀] at h2
  rw [h1] at h2
  exact h2.symm

theorem uncompleted_eq (D : RayCoset.Data K)
    (δ : Finset (RayCoset.RealPlaces K)) (s : ℂ) (hs : 1 < s.re) :
    hδ K δ s * (RayTheta.Pδ D δ).Λ s = RayCoset.Zδ D δ s := by
  rw [completed_eq D δ s hs, ← mul_assoc,
    mul_comm (hδ K δ s) (κδ K δ s),
    FourierMellin.mellinFactor_mul_reciprocalGamma K δ s hs, one_mul]

end DedekindZetaZeroFree.AbelianQuotient.RayParity.SeriesMellin

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.NarrowRayParityProjection
section






noncomputable section

open scoped NumberField Classical

namespace DedekindZetaZeroFree.AbelianQuotient.RayParity.Projection

variable {K : Type} [Field K] [NumberField K]

theorem sign_projection (D : RayCoset.Data K) (x : RayCoset.X D) :
    ((2 : ℂ) ^ NumberField.InfinitePlace.nrRealPlaces K)⁻¹ *
        (∑ δ ∈ (Finset.univ : Finset (RayCoset.RealPlaces K)).powerset,
          (RayCoset.signδ D δ x : ℂ)) =
      if x ∈ RayCoset.positiveOrbits D then 1 else 0 := by
  classical
  induction x using Quotient.inductionOn with
  | h α =>
    change ((2 : ℂ) ^ NumberField.InfinitePlace.nrRealPlaces K)⁻¹ *
        (∑ δ ∈ (Finset.univ : Finset (RayCoset.RealPlaces K)).powerset,
          (RayCoset.representativeSign δ α.val : ℂ)) =
        if RayCoset.TotallyPositive K α.val then 1 else 0
    simp only [RayCoset.representativeSign, Complex.ofReal_prod]
    rw [← Finset.prod_one_add]
    by_cases hp : RayCoset.TotallyPositive K α.val
    · rw [if_pos hp]
      have he : ∀ v : RayCoset.RealPlaces K,
          (1 + (Real.sign (RayCoset.realEmbedding K v (α.val : K)) : ℂ)) = 2 := by
        intro v
        rw [Real.sign_of_pos (hp (RayCoset.realEmbedding K v))]
        norm_num
      simp only [he, Finset.prod_const, Finset.card_univ]
      exact inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))
    · rw [if_neg hp]
      obtain ⟨φ, hφ⟩ : ∃ φ : K →+* ℝ, ¬ 0 < φ (α.val : K) := by
        simpa only [RayCoset.TotallyPositive, not_forall] using hp
      let ψ : K →+* ℂ := Complex.ofRealHom.comp φ
      have hψ : NumberField.ComplexEmbedding.IsReal ψ := by
        ext y
        simp [ψ, NumberField.ComplexEmbedding.conjugate]
      let v : RayCoset.RealPlaces K :=
        ⟨NumberField.InfinitePlace.mk ψ, ⟨ψ, hψ, rfl⟩⟩
      have hv : RayCoset.realEmbedding K v = φ := by
        ext y
        apply Complex.ofReal_injective
        change ((NumberField.InfinitePlace.embedding_of_isReal v.property) y : ℂ) = _
        rw [NumberField.InfinitePlace.embedding_of_isReal_apply]
        change NumberField.InfinitePlace.embedding (NumberField.InfinitePlace.mk ψ) y = _
        rw [NumberField.InfinitePlace.embedding_mk_eq_of_isReal hψ]
        rfl
      have hn : φ (α.val : K) ≠ 0 :=
        (map_ne_zero φ).mpr (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr α.property.2)
      have hz : (1 + (Real.sign (RayCoset.realEmbedding K v (α.val : K)) : ℂ)) = 0 := by
        rw [hv, Real.sign_of_neg (lt_of_le_of_ne (not_lt.mp hφ) hn)]
        norm_num
      rw [Finset.prod_eq_zero (Finset.mem_univ v) hz, mul_zero]

end DedekindZetaZeroFree.AbelianQuotient.RayParity.Projection

namespace DedekindZetaZeroFree

open AbelianQuotient

set_option maxHeartbeats 800000 in

theorem rayParityProjection {K : Type} [Field K] [NumberField K]
    (D : RayCoset.Data K)
    (c : RayIdealClass K D.m D.modulus_ne_bot)
    (hc : rayIdealClass K D.m D.modulus_ne_bot D.a = some c⁻¹)
    (s : ℂ) (hs : 1 < s.re) :
    HasSum
      (fun I : Ideal (𝓞 K) =>
        if rayIdealClass K D.m D.modulus_ne_bot I = some c then
          (Ideal.absNorm I : ℂ) ^ (-s)
        else 0)
      (((2 : ℂ) ^ NumberField.InfinitePlace.nrRealPlaces K)⁻¹ *
        ∑ δ ∈ (Finset.univ : Finset (RayCoset.RealPlaces K)).powerset,
          RayCoset.Zδ D δ s) := by
  classical
  let A : ℂ := ((2 : ℂ) ^ NumberField.InfinitePlace.nrRealPlaces K)⁻¹
  let S := (Finset.univ : Finset (RayCoset.RealPlaces K)).powerset
  let W : RayCoset.X D → ℂ := fun x => (RayCoset.normWeight D x : ℂ) ^ (-s)
  have hsum : HasSum
      (fun x => A * ∑ δ ∈ S, RayCoset.signedOrbitWeight D δ s x)
      (A * ∑ δ ∈ S, RayCoset.Zδ D δ s) :=
    (hasSum_sum (fun δ _ => RayCoset.hasSum_signedOrbitWeight D δ s hs)).mul_left A
  have hind : HasSum ((RayCoset.positiveOrbits D).indicator W)
      (A * ∑ δ ∈ S, RayCoset.Zδ D δ s) := by
    apply hsum.congr_fun
    intro x
    change (RayCoset.positiveOrbits D).indicator W x =
      A * ∑ δ ∈ S, (RayCoset.signδ D δ x : ℂ) * W x
    rw [← Finset.sum_mul, ← mul_assoc]
    rw [RayParity.Projection.sign_projection D x]
    by_cases hx : x ∈ RayCoset.positiveOrbits D <;>
      simp [Set.indicator_apply, hx]
  have hpos : HasSum (fun x : RayCoset.Xpos D => W x.val)
      (A * ∑ δ ∈ S, RayCoset.Zδ D δ s) :=
    hasSum_subtype_iff_indicator.mpr hind
  let e := RayCoset.positiveIdealEquiv D c hc
  have hclass : HasSum
      (fun I : {I : Ideal (𝓞 K) | rayIdealClass K D.m D.modulus_ne_bot I = some c} =>
        (Ideal.absNorm I.val : ℂ) ^ (-s))
      (A * ∑ δ ∈ S, RayCoset.Zδ D δ s) := by
    apply e.hasSum_iff.mp
    apply hpos.congr_fun
    intro x
    change (Ideal.absNorm (RayCoset.orbitIdeal D x.val) : ℂ) ^ (-s) = W x.val
    dsimp [W]
    rw [← RayCoset.orbitIdeal_absNorm D x.val, Complex.ofReal_natCast]
  have hall := (hasSum_subtype_iff_indicator
    (f := fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℂ) ^ (-s))
    (s := {I : Ideal (𝓞 K) | rayIdealClass K D.m D.modulus_ne_bot I = some c})).mp hclass
  apply hall.congr_fun
  intro I
  simp only [Set.indicator_apply, Set.mem_setOf_eq]

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.TracePhaseAnnihilator
section







/-
https://github.com/LeanPool/lean-pool
Revision: 68aa6ee63d20ad76bcc15f595adfc72949991f06.
-/

noncomputable section

open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.Hecke

variable {F : Type} [Field F] [NumberField F]

theorem mem_traceDualFractionalIdeal_iff_tracePhase_eq_one
    (I : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) (hI : I ≠ 0) (z : F) :
    z ∈ traceDualFractionalIdeal I ↔
      ∀ x : F, x ∈ I → rationalTracePhase (Algebra.trace ℚ F (x * z)) = 1 := by
  rw [traceDualFractionalIdeal, FractionalIdeal.mem_dual hI]
  simp only [Algebra.traceForm_apply, mul_comm z, RingHom.mem_range,
    rationalTracePhase_eq_one_iff]
  rfl

theorem tracePhase_eq_one_of_mem_dual
    (I : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) (hI : I ≠ 0)
    {x z : F} (hx : x ∈ I) (hz : z ∈ traceDualFractionalIdeal I) :
    rationalTracePhase (Algebra.trace ℚ F (x * z)) = 1 := by
  exact (mem_traceDualFractionalIdeal_iff_tracePhase_eq_one I hI z).mp hz x hx

@[simp] theorem traceDualFractionalIdeal_traceDualFractionalIdeal
    (I : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) (hI : I ≠ 0) :
    traceDualFractionalIdeal (traceDualFractionalIdeal I) = I := by
  exact FractionalIdeal.dual_dual ℤ ℚ I

theorem traceDualFractionalIdeal_ne_zero
    (I : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) (hI : I ≠ 0) :
    traceDualFractionalIdeal I ≠ 0 := by
  exact FractionalIdeal.dual_ne_zero ℤ ℚ hI

end DedekindZetaZeroFree.Hecke

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.ConductorTraceQuotientCardinalities
section







/-
https://github.com/LeanPool/lean-pool
Revision: 68aa6ee63d20ad76bcc15f595adfc72949991f06.
-/

noncomputable section

open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.Hecke

variable {F : Type} [Field F] [NumberField F]

theorem conductorScaledIdeal_ne_zero
    (m : Ideal (NumberField.RingOfIntegers F)) (hm : m ≠ ⊥)
    (a : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) (ha : a ≠ 0) :
    a * (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) ≠ 0 := by
  exact mul_ne_zero ha (FractionalIdeal.coeIdeal_ne_zero.mpr hm)

theorem conductorScaledIdeal_le
    (m : Ideal (NumberField.RingOfIntegers F)) (hm : m ≠ ⊥)
    (a : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) (ha : a ≠ 0) :
    a * (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) ≤ a := by
  simpa only [mul_one] using
    mul_le_mul_right (FractionalIdeal.coeIdeal_le_one (I := m)) a

theorem traceDualFractionalIdeal_le_conductorScaled
    (m : Ideal (NumberField.RingOfIntegers F)) (hm : m ≠ ⊥)
    (a : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) (ha : a ≠ 0) :
    traceDualFractionalIdeal a ≤
      traceDualFractionalIdeal (a * (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)) := by
  exact (FractionalIdeal.dual_le_dual ℤ ℚ ha
    (conductorScaledIdeal_ne_zero m hm a ha)).mpr (conductorScaledIdeal_le m hm a ha)

theorem traceDualFractionalIdeal_conductorScaled_mul
    (m : Ideal (NumberField.RingOfIntegers F)) (hm : m ≠ ⊥)
    (a : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) (ha : a ≠ 0) :
    traceDualFractionalIdeal (a * (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)) *
      (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) =
        traceDualFractionalIdeal a := by
  unfold traceDualFractionalIdeal
  rw [FractionalIdeal.dual_eq_mul_inv, FractionalIdeal.dual_eq_mul_inv ℤ ℚ a,
    mul_inv, mul_assoc, mul_assoc,
    inv_mul_cancel₀ (FractionalIdeal.coeIdeal_ne_zero.mpr hm), mul_one]

theorem conductorIdealQuotient_finite
    (m : Ideal (NumberField.RingOfIntegers F)) (hm : m ≠ ⊥)
    (a : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) (ha : a ≠ 0) :
    Finite (fractionalIdealQuotient a
      (a * (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F))) := by
  exact fractionalIdealQuotient_finite_of_ratio m hm a _ ha
    (conductorScaledIdeal_le m hm a ha) rfl

theorem conductorTraceQuotient_finite
    (m : Ideal (NumberField.RingOfIntegers F)) (hm : m ≠ ⊥)
    (a : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) (ha : a ≠ 0) :
    Finite (fractionalIdealQuotient
      (traceDualFractionalIdeal (a * (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)))
      (traceDualFractionalIdeal a)) := by
  exact fractionalIdealQuotient_finite_of_ratio m hm _ _
    (traceDualFractionalIdeal_ne_zero _ (conductorScaledIdeal_ne_zero m hm a ha))
    (traceDualFractionalIdeal_le_conductorScaled m hm a ha)
    (traceDualFractionalIdeal_conductorScaled_mul m hm a ha)

theorem conductorIdealQuotient_card
    (m : Ideal (NumberField.RingOfIntegers F)) (hm : m ≠ ⊥)
    (a : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) (ha : a ≠ 0) :
    Nat.card (fractionalIdealQuotient a
      (a * (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F))) = Ideal.absNorm m := by
  exact fractionalIdealQuotient_card_of_ratio m hm a _ ha
    (conductorScaledIdeal_le m hm a ha) rfl

theorem conductorTraceQuotient_card
    (m : Ideal (NumberField.RingOfIntegers F)) (hm : m ≠ ⊥)
    (a : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) (ha : a ≠ 0) :
    Nat.card (fractionalIdealQuotient
      (traceDualFractionalIdeal (a * (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)))
      (traceDualFractionalIdeal a)) = Ideal.absNorm m := by
  exact fractionalIdealQuotient_card_of_ratio m hm _ _
    (traceDualFractionalIdeal_ne_zero _ (conductorScaledIdeal_ne_zero m hm a ha))
    (traceDualFractionalIdeal_le_conductorScaled m hm a ha)
    (traceDualFractionalIdeal_conductorScaled_mul m hm a ha)

theorem traceDualFractionalIdeal_coeIdeal_eq_inv_mul_codifferent
    (m : Ideal (NumberField.RingOfIntegers F)) (hm : m ≠ ⊥) :
    traceDualFractionalIdeal (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) =
      (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)⁻¹ *
        codifferentFractionalIdeal F := by
  unfold traceDualFractionalIdeal codifferentFractionalIdeal
  rw [FractionalIdeal.dual_eq_mul_inv, mul_comm]
  rfl

end DedekindZetaZeroFree.Hecke

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.TraceQuotientPairing
section






/-
https://github.com/LeanPool/lean-pool
Revision: 68aa6ee63d20ad76bcc15f595adfc72949991f06.
-/

noncomputable section

open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.Hecke

variable {F : Type} [Field F] [NumberField F]

def quotientChar {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (p : Submodule R M) (χ : AddChar M ℂ) (h : ∀ x ∈ p, χ x = 1) :
    AddChar (M ⧸ p) ℂ :=
  AddChar.toAddMonoidHomEquiv.symm
    (QuotientAddGroup.lift p.toAddSubgroup χ.toAddMonoidHom (by
      intro x hx
      change χ x = 1
      exact h x hx))

def representativeChar
    (J : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) (x : F) :
    AddChar (traceDualFractionalIdeal J).coeToSubmodule ℂ where
  toFun y := rationalTracePhase (Algebra.trace ℚ F (x * (y : F)))
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by
    intro y z
    simp only [Submodule.coe_add, mul_add, map_add, AddChar.map_add_eq_mul]

def rightDescendedChar
    (I J : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)
    (hI : I ≠ 0) (x : I.coeToSubmodule) :
    AddChar (fractionalIdealQuotient
      (traceDualFractionalIdeal J) (traceDualFractionalIdeal I)) ℂ :=
  quotientChar
    ((traceDualFractionalIdeal I).coeToSubmodule.comap
      (traceDualFractionalIdeal J).coeToSubmodule.subtype)
    (representativeChar J (x : F)) (by
      intro y hy
      exact tracePhase_eq_one_of_mem_dual I hI x.property hy)

def representativePairing
    (I J : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) (hI : I ≠ 0) :
    I.coeToSubmodule →+ AddChar (fractionalIdealQuotient
      (traceDualFractionalIdeal J) (traceDualFractionalIdeal I)) ℂ where
  toFun := rightDescendedChar I J hI
  map_zero' := by
    apply AddChar.ext
    intro y
    obtain ⟨y, rfl⟩ := fractionalIdealQuotientMk_surjective
      (traceDualFractionalIdeal J) (traceDualFractionalIdeal I) y
    change rationalTracePhase (Algebra.trace ℚ F ((0 : F) * (y : F))) = 1
    simp
  map_add' := by
    intro x z
    apply AddChar.ext
    intro y
    obtain ⟨y, rfl⟩ := fractionalIdealQuotientMk_surjective
      (traceDualFractionalIdeal J) (traceDualFractionalIdeal I) y
    change rationalTracePhase (Algebra.trace ℚ F (((x : F) + (z : F)) * (y : F))) =
      rationalTracePhase (Algebra.trace ℚ F ((x : F) * (y : F))) *
      rationalTracePhase (Algebra.trace ℚ F ((z : F) * (y : F)))
    rw [add_mul, map_add, AddChar.map_add_eq_mul]

def traceQuotientPairing
    (I J : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)
    (hI : I ≠ 0) (hJ : J ≠ 0) (hJI : J ≤ I) :
    fractionalIdealQuotient I J →+
      AddChar (fractionalIdealQuotient
        (traceDualFractionalIdeal J) (traceDualFractionalIdeal I)) ℂ := by
  exact QuotientAddGroup.lift
    (J.coeToSubmodule.comap I.coeToSubmodule.subtype).toAddSubgroup
    (representativePairing I J hI) (by
      intro x hx
      apply AddChar.ext
      intro y
      obtain ⟨y, rfl⟩ := fractionalIdealQuotientMk_surjective
        (traceDualFractionalIdeal J) (traceDualFractionalIdeal I) y
      change rationalTracePhase (Algebra.trace ℚ F ((x : F) * (y : F))) = 1
      exact tracePhase_eq_one_of_mem_dual J hJ hx y.property)

variable (I J : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)
    (hI : I ≠ 0) (hJ : J ≠ 0) (hJI : J ≤ I)

@[simp] theorem traceQuotientPairing_mk
    (x : I.coeToSubmodule) (y : (traceDualFractionalIdeal J).coeToSubmodule) :
    traceQuotientPairing I J hI hJ hJI
      (fractionalIdealQuotientMk I J x)
      (fractionalIdealQuotientMk
        (traceDualFractionalIdeal J) (traceDualFractionalIdeal I) y) =
      rationalTracePhase (Algebra.trace ℚ F ((x : F) * (y : F))) := by
  rfl

theorem traceQuotientPairing_balance
    (r : NumberField.RingOfIntegers F) (x : fractionalIdealQuotient I J)
    (y : fractionalIdealQuotient (traceDualFractionalIdeal J) (traceDualFractionalIdeal I)) :
    traceQuotientPairing I J hI hJ hJI (r • x) y =
      traceQuotientPairing I J hI hJ hJI x (r • y) := by
  obtain ⟨x, rfl⟩ := fractionalIdealQuotientMk_surjective I J x
  obtain ⟨y, rfl⟩ := fractionalIdealQuotientMk_surjective
    (traceDualFractionalIdeal J) (traceDualFractionalIdeal I) y
  rw [← fractionalIdealQuotientMk_smul, ← fractionalIdealQuotientMk_smul,
    traceQuotientPairing_mk, traceQuotientPairing_mk]
  congr 2
  change ((r : F) * (x : F)) * (y : F) = (x : F) * ((r : F) * (y : F))
  ring

@[simp] theorem traceQuotientPairing_add_left
    (x x' : fractionalIdealQuotient I J)
    (y : fractionalIdealQuotient (traceDualFractionalIdeal J) (traceDualFractionalIdeal I)) :
    traceQuotientPairing I J hI hJ hJI (x + x') y =
      traceQuotientPairing I J hI hJ hJI x y *
        traceQuotientPairing I J hI hJ hJI x' y := by
  rw [map_add, AddChar.add_apply]

@[simp] theorem traceQuotientPairing_add_right
    (x : fractionalIdealQuotient I J)
    (y y' : fractionalIdealQuotient (traceDualFractionalIdeal J) (traceDualFractionalIdeal I)) :
    traceQuotientPairing I J hI hJ hJI x (y + y') =
      traceQuotientPairing I J hI hJ hJI x y *
        traceQuotientPairing I J hI hJ hJI x y' := by
  exact AddChar.map_add_eq_mul _ _ _

@[simp] theorem traceQuotientPairing_zero_left
    (y : fractionalIdealQuotient (traceDualFractionalIdeal J) (traceDualFractionalIdeal I)) :
    traceQuotientPairing I J hI hJ hJI 0 y = 1 := by
  rw [map_zero, AddChar.zero_apply]

@[simp] theorem traceQuotientPairing_zero_right (x : fractionalIdealQuotient I J) :
    traceQuotientPairing I J hI hJ hJI x 0 = 1 := by
  exact AddChar.map_zero_eq_one _

@[simp] theorem norm_traceQuotientPairing
    (x : fractionalIdealQuotient I J)
    (y : fractionalIdealQuotient (traceDualFractionalIdeal J) (traceDualFractionalIdeal I)) :
    ‖traceQuotientPairing I J hI hJ hJI x y‖ = 1 := by
  obtain ⟨x, rfl⟩ := fractionalIdealQuotientMk_surjective I J x
  obtain ⟨y, rfl⟩ := fractionalIdealQuotientMk_surjective
    (traceDualFractionalIdeal J) (traceDualFractionalIdeal I) y
  rw [traceQuotientPairing_mk, norm_rationalTracePhase]

end DedekindZetaZeroFree.Hecke

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.ResidueModuleTracePairing
section







/-
https://github.com/LeanPool/lean-pool
Revision: 68aa6ee63d20ad76bcc15f595adfc72949991f06.
-/

noncomputable section

open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.Hecke

variable {F : Type} [Field F] [NumberField F]

theorem fractionalIdealQuotient_isTorsionBySet
    (m : Ideal (NumberField.RingOfIntegers F))
    (I J : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)
    (hJI : J ≤ I)
    (hratio : I * (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) = J) :
    Module.IsTorsionBySet (NumberField.RingOfIntegers F)
      (fractionalIdealQuotient I J) (m : Set (NumberField.RingOfIntegers F)) := by
  apply (Module.isTorsionBySet_quotient_iff _ _).mpr
  intro x r hr
  change (r • (x : F)) ∈ J
  rw [← hratio]
  simpa only [Algebra.smul_def, mul_comm] using
    FractionalIdeal.mul_mem_mul x.property
      ((FractionalIdeal.mem_coeIdeal _).mpr ⟨r, hr, rfl⟩)

@[instance_reducible] def fractionalIdealQuotientResidueModule
    (m : Ideal (NumberField.RingOfIntegers F))
    (I J : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)
    (hJI : J ≤ I)
    (hratio : I * (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) = J) :
    Module (NumberField.RingOfIntegers F ⧸ m) (fractionalIdealQuotient I J) :=
  (fractionalIdealQuotient_isTorsionBySet m I J hJI hratio).module

@[simp] theorem fractionalIdealQuotient_mk_smul
    (m : Ideal (NumberField.RingOfIntegers F))
    (I J : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)
    (hJI : J ≤ I)
    (hratio : I * (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) = J) :
    letI := fractionalIdealQuotientResidueModule m I J hJI hratio
    ∀ (r : NumberField.RingOfIntegers F) (x : fractionalIdealQuotient I J),
      Ideal.Quotient.mk m r • x = r • x := by
  exact (fractionalIdealQuotient_isTorsionBySet m I J hJI hratio).mk_smul

def idealRatioResidueLinearEquiv
    (m : Ideal (NumberField.RingOfIntegers F)) (hm : m ≠ ⊥)
    (I J : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)
    (hI : I ≠ 0) (hJI : J ≤ I)
    (hratio : I * (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) = J) :
    letI := fractionalIdealQuotientResidueModule m I J hJI hratio
    fractionalIdealQuotient I J ≃ₗ[NumberField.RingOfIntegers F ⧸ m]
      (NumberField.RingOfIntegers F ⧸ m) :=
  letI := fractionalIdealQuotientResidueModule m I J hJI hratio
  { (idealRatioResidueEquiv m hm I J hI hJI hratio).toAddEquiv with
    map_smul' := by
      intro r x
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
      change (idealRatioResidueEquiv m hm I J hI hJI hratio) (r • x) = r • (idealRatioResidueEquiv m hm I J hI hJI hratio) x
      exact (idealRatioResidueEquiv m hm I J hI hJI hratio).map_smul r x }

@[simp] theorem idealRatioResidueLinearEquiv_apply
    (m : Ideal (NumberField.RingOfIntegers F)) (hm : m ≠ ⊥)
    (I J : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)
    (hI : I ≠ 0) (hJI : J ≤ I)
    (hratio : I * (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) = J)
    (x : fractionalIdealQuotient I J) :
    idealRatioResidueLinearEquiv m hm I J hI hJI hratio x =
      idealRatioResidueEquiv m hm I J hI hJI hratio x := rfl

@[instance_reducible] def residueTraceQuotientModule
    (m : Ideal (NumberField.RingOfIntegers F)) (hm : m ≠ ⊥) :
    Module (NumberField.RingOfIntegers F ⧸ m)
      (fractionalIdealQuotient
        (traceDualFractionalIdeal (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F))
        (traceDualFractionalIdeal (1 : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F))) :=
  fractionalIdealQuotientResidueModule m _ _
    (by simpa only [one_mul] using
      traceDualFractionalIdeal_le_conductorScaled m hm 1 one_ne_zero)
    (by simpa only [one_mul] using
      traceDualFractionalIdeal_conductorScaled_mul m hm 1 one_ne_zero)

def residueTraceQuotientPairing
    (m : Ideal (NumberField.RingOfIntegers F)) (hm : m ≠ ⊥) :
    (NumberField.RingOfIntegers F ⧸ m) →
      fractionalIdealQuotient
        (traceDualFractionalIdeal (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F))
        (traceDualFractionalIdeal (1 : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)) → ℂ :=
  fun k t => traceQuotientPairing 1 _ one_ne_zero
    ((residueFractionalIdeal_ne_zero_iff m).mpr hm)
    (residueFractionalIdeal_le_one m) (residueFractionalOneEquiv m k) t

theorem residueTraceQuotientPairing_balance
    (m : Ideal (NumberField.RingOfIntegers F)) (hm : m ≠ ⊥) :
    letI := residueTraceQuotientModule m hm
    ∀ (r k : NumberField.RingOfIntegers F ⧸ m)
      (t : fractionalIdealQuotient
        (traceDualFractionalIdeal (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F))
        (traceDualFractionalIdeal (1 : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F))),
      residueTraceQuotientPairing m hm (r * k) t =
        residueTraceQuotientPairing m hm k (r • t) := by
  intro r k t
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
  change traceQuotientPairing 1 _ one_ne_zero
      ((residueFractionalIdeal_ne_zero_iff m).mpr hm)
      (residueFractionalIdeal_le_one m) (residueFractionalOneEquiv m (r • k)) t =
    traceQuotientPairing 1 _ one_ne_zero
      ((residueFractionalIdeal_ne_zero_iff m).mpr hm)
      (residueFractionalIdeal_le_one m) (residueFractionalOneEquiv m k) (r • t)
  rw [(residueFractionalOneEquiv m).map_smul]
  exact traceQuotientPairing_balance _ _ _ _ _ r _ t

end DedekindZetaZeroFree.Hecke

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.TracePairingRadicals
section






/-
https://github.com/LeanPool/lean-pool
Revision: 68aa6ee63d20ad76bcc15f595adfc72949991f06.
-/

noncomputable section

open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.Hecke

variable {F : Type} [Field F] [NumberField F]

variable (I J : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)
    (hI : I ≠ 0) (hJ : J ≠ 0) (hJI : J ≤ I)

theorem traceQuotientPairing_left_radical
    (x : fractionalIdealQuotient I J) :
    (∀ y : fractionalIdealQuotient
        (traceDualFractionalIdeal J) (traceDualFractionalIdeal I),
      traceQuotientPairing I J hI hJ hJI x y = 1) ↔ x = 0 := by
  constructor
  · intro hx
    obtain ⟨a, rfl⟩ := fractionalIdealQuotientMk_surjective I J x
    apply (fractionalIdealQuotientMk_eq_zero_iff I J a).mpr
    rw [← traceDualFractionalIdeal_traceDualFractionalIdeal J hJ]
    apply (mem_traceDualFractionalIdeal_iff_tracePhase_eq_one
      (traceDualFractionalIdeal J) (traceDualFractionalIdeal_ne_zero J hJ) (a : F)).mpr
    intro b hb
    simpa only [traceQuotientPairing_mk, mul_comm] using
      hx (fractionalIdealQuotientMk
        (traceDualFractionalIdeal J) (traceDualFractionalIdeal I) ⟨b, hb⟩)
  · rintro rfl y
    exact traceQuotientPairing_zero_left I J hI hJ hJI y

theorem traceQuotientPairing_right_radical
    (y : fractionalIdealQuotient
      (traceDualFractionalIdeal J) (traceDualFractionalIdeal I)) :
    (∀ x : fractionalIdealQuotient I J,
      traceQuotientPairing I J hI hJ hJI x y = 1) ↔ y = 0 := by
  constructor
  · intro hy
    obtain ⟨b, rfl⟩ := fractionalIdealQuotientMk_surjective
      (traceDualFractionalIdeal J) (traceDualFractionalIdeal I) y
    apply (fractionalIdealQuotientMk_eq_zero_iff
      (traceDualFractionalIdeal J) (traceDualFractionalIdeal I) b).mpr
    apply (mem_traceDualFractionalIdeal_iff_tracePhase_eq_one I hI (b : F)).mpr
    intro a ha
    simpa only [traceQuotientPairing_mk] using
      hy (fractionalIdealQuotientMk I J ⟨a, ha⟩)
  · rintro rfl x
    exact traceQuotientPairing_zero_right I J hI hJ hJI x

theorem traceQuotientPairing_injective :
    Function.Injective (traceQuotientPairing I J hI hJ hJI) := by
  apply (traceQuotientPairing I J hI hJ hJI).ker_eq_bot_iff.mp
  apply bot_unique
  intro x hx
  apply (traceQuotientPairing_left_radical I J hI hJ hJI x).mp
  intro y
  have h : traceQuotientPairing I J hI hJ hJI x = 0 := hx
  simpa only [h, AddChar.zero_apply]

def traceQuotientPairingTranspose :
    fractionalIdealQuotient
      (traceDualFractionalIdeal J) (traceDualFractionalIdeal I) →+
        AddChar (fractionalIdealQuotient I J) ℂ where
  toFun y :=
    { toFun := fun x => traceQuotientPairing I J hI hJ hJI x y
      map_zero_eq_one' := traceQuotientPairing_zero_left I J hI hJ hJI y
      map_add_eq_mul' := fun x x' => traceQuotientPairing_add_left I J hI hJ hJI x x' y }
  map_zero' := by
    ext x
    exact traceQuotientPairing_zero_right I J hI hJ hJI x
  map_add' := by
    intro y y'
    ext x
    exact traceQuotientPairing_add_right I J hI hJ hJI x y y'

@[simp] theorem traceQuotientPairingTranspose_apply
    (y : fractionalIdealQuotient
      (traceDualFractionalIdeal J) (traceDualFractionalIdeal I))
    (x : fractionalIdealQuotient I J) :
    traceQuotientPairingTranspose I J hI hJ hJI y x =
      traceQuotientPairing I J hI hJ hJI x y := by
  rfl

theorem traceQuotientPairingTranspose_injective :
    Function.Injective (traceQuotientPairingTranspose I J hI hJ hJI) := by
  apply (traceQuotientPairingTranspose I J hI hJ hJI).ker_eq_bot_iff.mp
  apply bot_unique
  intro y hy
  apply (traceQuotientPairing_right_radical I J hI hJ hJI y).mp
  intro x
  have h : traceQuotientPairingTranspose I J hI hJ hJI y = 0 := hy
  change traceQuotientPairingTranspose I J hI hJ hJI y x = 1
  simpa only [h, AddChar.zero_apply]

end DedekindZetaZeroFree.Hecke

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.PerfectTraceQuotientPairing
section







/-
https://github.com/LeanPool/lean-pool
Revision: 68aa6ee63d20ad76bcc15f595adfc72949991f06.
-/

noncomputable section

open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.Hecke

variable {F : Type} [Field F] [NumberField F]

@[reducible] def rayTraceQuotient (m : Ideal (NumberField.RingOfIntegers F)) :=
  fractionalIdealQuotient
    ((m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)⁻¹ *
      codifferentFractionalIdeal F)
    (codifferentFractionalIdeal F)

def quotientCongr
    (I I' J : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) (h : I = I') :
    fractionalIdealQuotient I J ≃ₗ[NumberField.RingOfIntegers F]
      fractionalIdealQuotient I' J := by
  subst I'
  exact LinearEquiv.refl _ _

private theorem quotientCongr_mk
    (I I' J : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) (h : I = I')
    (x : I.coeToSubmodule) :
    quotientCongr I I' J h (fractionalIdealQuotientMk I J x) =
      fractionalIdealQuotientMk I' J ⟨(x : F), h ▸ x.property⟩ := by
  subst I'
  rfl

def rayTraceQuotientEquiv
    (m : Ideal (NumberField.RingOfIntegers F)) (hm : m ≠ ⊥) :
    rayTraceQuotient m ≃ₗ[NumberField.RingOfIntegers F]
      fractionalIdealQuotient
        (traceDualFractionalIdeal (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F))
        (traceDualFractionalIdeal (1 : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)) := by
  exact quotientCongr _ _ _
    (traceDualFractionalIdeal_coeIdeal_eq_inv_mul_codifferent m hm).symm

@[simp] theorem rayTraceQuotientEquiv_mk
    (m : Ideal (NumberField.RingOfIntegers F)) (hm : m ≠ ⊥)
    (β : ((m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)⁻¹ *
      codifferentFractionalIdeal F).coeToSubmodule) :
    rayTraceQuotientEquiv m hm
      (fractionalIdealQuotientMk _ (codifferentFractionalIdeal F) β) =
      fractionalIdealQuotientMk _ (traceDualFractionalIdeal 1)
        ⟨(β : F), by
          rw [traceDualFractionalIdeal_coeIdeal_eq_inv_mul_codifferent m hm]
          exact β.property⟩ := by
  exact quotientCongr_mk _ _ _
    (traceDualFractionalIdeal_coeIdeal_eq_inv_mul_codifferent m hm).symm β

@[instance_reducible] def rayTraceQuotientModule
    (m : Ideal (NumberField.RingOfIntegers F)) (hm : m ≠ ⊥) :
    Module (NumberField.RingOfIntegers F ⧸ m) (rayTraceQuotient m) := by
  apply fractionalIdealQuotientResidueModule m _ _
  · rw [← traceDualFractionalIdeal_coeIdeal_eq_inv_mul_codifferent m hm]
    simpa only [one_mul, codifferentFractionalIdeal] using
      traceDualFractionalIdeal_le_conductorScaled m hm 1 one_ne_zero
  · rw [← traceDualFractionalIdeal_coeIdeal_eq_inv_mul_codifferent m hm]
    simpa only [one_mul, codifferentFractionalIdeal] using
      traceDualFractionalIdeal_conductorScaled_mul m hm 1 one_ne_zero

def rayTraceQuotientPairing
    (m : Ideal (NumberField.RingOfIntegers F)) (hm : m ≠ ⊥) :
    (NumberField.RingOfIntegers F ⧸ m) → rayTraceQuotient m → ℂ :=
  fun k t => residueTraceQuotientPairing m hm k (rayTraceQuotientEquiv m hm t)

variable (m : Ideal (NumberField.RingOfIntegers F)) (hm : m ≠ ⊥)

local notation "R" => NumberField.RingOfIntegers F ⧸ m
local notation "T" => rayTraceQuotient m
local notation "B" => rayTraceQuotientPairing m hm

@[simp] theorem rayTraceQuotientPairing_mk
    (α : NumberField.RingOfIntegers F)
    (β : ((m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)⁻¹ *
      codifferentFractionalIdeal F).coeToSubmodule) :
    B (Ideal.Quotient.mk m α)
      (fractionalIdealQuotientMk _ (codifferentFractionalIdeal F) β) =
      Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) *
        (((Algebra.trace ℚ F ((α : F) * (β : F))) : ℝ) : ℂ)) := by
  simp only [rayTraceQuotientPairing, rayTraceQuotientEquiv_mk,
    residueTraceQuotientPairing, residueFractionalOneEquiv_apply_mk,
    traceQuotientPairing_mk, rationalTracePhase_apply_real]

@[simp] theorem rayTraceQuotientPairing_add_left (k k' : R) (t : T) :
    B (k + k') t = B k t * B k' t := by
  simp [rayTraceQuotientPairing, residueTraceQuotientPairing]

@[simp] theorem rayTraceQuotientPairing_add_right (k : R) (t t' : T) :
    B k (t + t') = B k t * B k t' := by
  simp [rayTraceQuotientPairing, residueTraceQuotientPairing]

@[simp] theorem rayTraceQuotientPairing_zero_left (t : T) : B 0 t = 1 := by
  simp [rayTraceQuotientPairing, residueTraceQuotientPairing]

@[simp] theorem rayTraceQuotientPairing_zero_right (k : R) : B k 0 = 1 := by
  simp [rayTraceQuotientPairing, residueTraceQuotientPairing]

theorem rayTraceQuotientPairing_balance :
    letI := rayTraceQuotientModule m hm
    ∀ (r k : R) (t : T), B (r * k) t = B k (r • t) := by
  intro r k t
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
  change residueTraceQuotientPairing m hm (r • k) (rayTraceQuotientEquiv m hm t) =
    residueTraceQuotientPairing m hm k (rayTraceQuotientEquiv m hm (r • t))
  rw [(rayTraceQuotientEquiv m hm).map_smul]
  exact residueTraceQuotientPairing_balance m hm (Ideal.Quotient.mk m r) k
    (rayTraceQuotientEquiv m hm t)

@[simp] theorem norm_rayTraceQuotientPairing (k : R) (t : T) : ‖B k t‖ = 1 := by
  exact norm_traceQuotientPairing _ _ _ _ _ _ _

theorem rayTraceQuotientPairing_left_radical (k : R) :
    (∀ t : T, B k t = 1) ↔ k = 0 := by
  constructor
  · intro h
    have h' : ∀ y, traceQuotientPairing 1 _ one_ne_zero
        ((residueFractionalIdeal_ne_zero_iff m).mpr hm)
        (residueFractionalIdeal_le_one m) (residueFractionalOneEquiv m k) y = 1 := by
      intro y
      obtain ⟨t, rfl⟩ := (rayTraceQuotientEquiv m hm).surjective y
      exact h t
    exact (residueFractionalOneEquiv m).injective
      ((traceQuotientPairing_left_radical _ _ _ _ _ _).mp h' |>.trans
        (residueFractionalOneEquiv m).map_zero.symm)
  · rintro rfl t
    exact rayTraceQuotientPairing_zero_left m hm t

def charCongr {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) : AddChar H ℂ ≃+ AddChar G ℂ where
  toFun χ := χ.compAddMonoidHom e.toAddMonoidHom
  invFun χ := χ.compAddMonoidHom e.symm.toAddMonoidHom
  left_inv χ := by ext x; simp
  right_inv χ := by ext x; simp
  map_add' χ ψ := by ext x; rfl

def oneTraceEquiv (hm : m ≠ ⊥) :
    fractionalIdealQuotient (1 : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)
      (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) ≃+
    AddChar (fractionalIdealQuotient (traceDualFractionalIdeal
      (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F))
      (traceDualFractionalIdeal 1)) ℂ := by
  exact AddEquiv.ofBijective
    (traceQuotientPairing 1 _ one_ne_zero
      ((residueFractionalIdeal_ne_zero_iff m).mpr hm) (residueFractionalIdeal_le_one m))
    (by
      letI : Finite (fractionalIdealQuotient
          (1 : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)
          (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)) := by
        simpa only [one_mul] using conductorIdealQuotient_finite m hm 1 one_ne_zero
      letI : Finite (fractionalIdealQuotient (traceDualFractionalIdeal
          (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F))
          (traceDualFractionalIdeal 1)) := by
        simpa only [one_mul] using conductorTraceQuotient_finite m hm 1 one_ne_zero
      letI := Fintype.ofFinite (fractionalIdealQuotient
        (1 : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)
        (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F))
      letI := Fintype.ofFinite (fractionalIdealQuotient (traceDualFractionalIdeal
        (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)) (traceDualFractionalIdeal 1))
      apply (Fintype.bijective_iff_injective_and_card _).mpr
      refine ⟨traceQuotientPairing_injective _ _ _ _ _, ?_⟩
      rw [AddChar.card_eq, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      have hA : Nat.card (fractionalIdealQuotient
          (1 : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)
          (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)) = Ideal.absNorm m := by
        simpa only [one_mul] using conductorIdealQuotient_card m hm 1 one_ne_zero
      have hT : Nat.card (fractionalIdealQuotient (traceDualFractionalIdeal
          (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F))
          (traceDualFractionalIdeal 1)) = Ideal.absNorm m := by
        simpa only [one_mul] using conductorTraceQuotient_card m hm 1 one_ne_zero
      exact hA.trans hT.symm)

def oneTraceTransposeEquiv (hm : m ≠ ⊥) :
    fractionalIdealQuotient (traceDualFractionalIdeal
      (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F))
      (traceDualFractionalIdeal 1) ≃+
    AddChar (fractionalIdealQuotient (1 : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)
      (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)) ℂ := by
  exact AddEquiv.ofBijective
    (traceQuotientPairingTranspose 1 _ one_ne_zero
      ((residueFractionalIdeal_ne_zero_iff m).mpr hm) (residueFractionalIdeal_le_one m))
    (by
      letI : Finite (fractionalIdealQuotient
          (1 : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)
          (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)) := by
        simpa only [one_mul] using conductorIdealQuotient_finite m hm 1 one_ne_zero
      letI : Finite (fractionalIdealQuotient (traceDualFractionalIdeal
          (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F))
          (traceDualFractionalIdeal 1)) := by
        simpa only [one_mul] using conductorTraceQuotient_finite m hm 1 one_ne_zero
      letI := Fintype.ofFinite (fractionalIdealQuotient
        (1 : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)
        (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F))
      letI := Fintype.ofFinite (fractionalIdealQuotient (traceDualFractionalIdeal
        (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)) (traceDualFractionalIdeal 1))
      apply (Fintype.bijective_iff_injective_and_card _).mpr
      refine ⟨traceQuotientPairingTranspose_injective _ _ _ _ _, ?_⟩
      rw [AddChar.card_eq, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      have hA : Nat.card (fractionalIdealQuotient
          (1 : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)
          (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)) = Ideal.absNorm m := by
        simpa only [one_mul] using conductorIdealQuotient_card m hm 1 one_ne_zero
      have hT : Nat.card (fractionalIdealQuotient (traceDualFractionalIdeal
          (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F))
          (traceDualFractionalIdeal 1)) = Ideal.absNorm m := by
        simpa only [one_mul] using conductorTraceQuotient_card m hm 1 one_ne_zero
      exact hT.trans hA.symm)

private theorem oneTraceTransposeEquiv_apply
    (x : fractionalIdealQuotient (1 : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)
      (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F))
    (y : fractionalIdealQuotient (traceDualFractionalIdeal
      (m : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F))
      (traceDualFractionalIdeal 1)) :
    oneTraceTransposeEquiv m hm y x = traceQuotientPairing 1 _ one_ne_zero
      ((residueFractionalIdeal_ne_zero_iff m).mpr hm)
      (residueFractionalIdeal_le_one m) x y := by
  rfl

def rayTraceQuotientPairingTransposeEquiv (hm : m ≠ ⊥) : T ≃+ AddChar R ℂ :=
  (rayTraceQuotientEquiv m hm).toAddEquiv |>.trans
    ((oneTraceTransposeEquiv m hm).trans (charCongr (residueFractionalOneEquiv m).toAddEquiv))

@[simp] theorem rayTraceQuotientPairingTransposeEquiv_apply (t : T) (k : R) :
    rayTraceQuotientPairingTransposeEquiv m hm t k = B k t := by
  exact oneTraceTransposeEquiv_apply m hm _ _

end DedekindZetaZeroFree.Hecke

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.RayClasses.AffineGaussianRegularity
section








section

noncomputable section
open scoped NumberField nonZeroDivisors
open Classical MeasureTheory DedekindZetaZeroFree.AbelianQuotient

namespace DedekindZetaZeroFree.Hecke.Theta
variable {F : Type} [Field F] [NumberField F]

private theorem summable_traceGaussian (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (z : NumberField.mixedEmbedding.euclidean.mixedSpace F) {a : ℝ} (ha : 0 < a) :
    Summable (fun l : {l : F // l ∈ (J : FractionalIdeal (𝓞 F)⁰ F)} =>
      Real.exp (-a * ‖z + Theta.traceEmbedding F l.val‖ ^ 2)) := by
  let f : {l : F // l ∈ (J : FractionalIdeal (𝓞 F)⁰ F)} → Theta.traceIdealLattice F J :=
    fun l => ⟨Theta.traceEmbedding F l.val,
      (Theta.traceEmbedding_mem_traceIdealLattice F J).mpr l.property⟩
  have hf : Function.Injective f := by
    intro l k h
    apply Subtype.ext
    apply NumberField.mixedEmbedding_injective F
    exact (Theta.traceToMixed F).symm.injective (congrArg Subtype.val h)
  have hs := DedekindZetaZeroFree.summable_shiftedGaussian (Theta.traceIdealLattice F J) z ha
  have hs' := hs.comp_injective (i := f) hf
  exact hs'

private theorem summable_scaledTraceGaussian (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (x : F) {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    Summable (fun l : {l : F // l ∈ (J : FractionalIdeal (𝓞 F)⁰ F)} =>
      Real.exp (-a * ‖r • Theta.traceEmbedding F (x + l.val)‖ ^ 2)) := by
  have hs := summable_traceGaussian J (Theta.traceEmbedding F x)
    (mul_pos ha (sq_pos_of_pos hr))
  convert hs using 1
  ext l
  rw [← Theta.traceEmbeddingIntLinearMap_apply, map_add]
  simp only [Theta.traceEmbeddingIntLinearMap_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos hr, mul_pow]
  congr 1
  ring

private theorem affineGaussian_residueScale_pos (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    0 < affineResidueScale I := by
  apply Real.rpow_pos_of_pos
  exact_mod_cast (show 0 < FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) from
    lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _) (Ne.symm
      (mt FractionalIdeal.absNorm_eq_zero_iff.mp (Units.ne_zero I))))

section Affine
variable (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (x : {x : F // x ∈ (I : FractionalIdeal (𝓞 F)⁰ F)})
    (u : ℝ) (hu : 0 < u)
local notation "L" => {l : F // l ∈
  ((I * rayIdealFractionalIdeal F m hm) : FractionalIdeal (𝓞 F)⁰ F)}
local notation "D" => {β : F // β ∈
  (Theta.traceDualIdealUnit F (I * rayIdealFractionalIdeal F m hm) :
    FractionalIdeal (𝓞 F)⁰ F)}
include hu

theorem affineResidueTheta_summable_norm (h : RayCoset.logHyperplane F) :
    Summable (fun l : L => ‖RayParity.gδ F ∅
      (RayParity.Q F (RayTheta.q F u h)
        (affineResidueScale I • Theta.traceEmbedding F (x.val + l.val)))‖) := by
  obtain ⟨P, c, hP, hc, hb⟩ := DedekindZetaZeroFree.thetaParityShapeBounds F ∅
    {h} (isCompact_singleton)
  have ha : 0 < c * u ^ (2 / (Module.finrank ℚ F : ℝ)) :=
    mul_pos hc (Real.rpow_pos_of_pos hu _)
  have hs := (summable_scaledTraceGaussian (I * rayIdealFractionalIdeal F m hm)
    x.val (affineGaussian_residueScale_pos I) ha).mul_left P
  apply hs.of_norm_bounded
  intro l
  unfold RayTheta.q
  simpa only [Real.norm_eq_abs, abs_norm, neg_mul, mul_assoc, one_div] using
    (hb u hu h (Set.mem_singleton h) (affineResidueScale I •
      Theta.traceEmbedding F (x.val + l.val))).1

theorem affineResidueDualTheta_summable_norm (h : RayCoset.logHyperplane F) :
    Summable (fun β : D => ‖rationalTracePhase (Algebra.trace ℚ F (x.val * β.val)) *
      RayParity.gδ F ∅ (RayParity.Q F (RayTheta.q F u (-h))
        ((affineResidueScale I)⁻¹ •
          Theta.traceConjugation F (Theta.traceEmbedding F β.val)))‖) := by
  obtain ⟨P, c, hP, hc, hb⟩ := DedekindZetaZeroFree.thetaParityShapeBounds F ∅
    {h} isCompact_singleton
  have ha : 0 < c * u ^ (2 / (Module.finrank ℚ F : ℝ)) :=
    mul_pos hc (Real.rpow_pos_of_pos hu _)
  have hs := (summable_scaledTraceGaussian
    (Theta.traceDualIdealUnit F (I * rayIdealFractionalIdeal F m hm))
    0 (inv_pos.mpr (affineGaussian_residueScale_pos I)) ha).mul_left P
  apply hs.of_norm_bounded
  intro β
  have he : ‖(affineResidueScale I)⁻¹ • Theta.traceConjugation F
      (Theta.traceEmbedding F β.val)‖ =
      ‖(affineResidueScale I)⁻¹ • Theta.traceEmbedding F (0 + β.val)‖ := by
    simp only [zero_add, norm_smul, LinearIsometryEquiv.norm_map]
  unfold RayTheta.q
  simpa only [norm_mul, norm_rationalTracePhase, one_mul, Real.norm_eq_abs,
    abs_norm, neg_mul, mul_assoc, he, one_div] using
    (hb u hu h (Set.mem_singleton h) ((affineResidueScale I)⁻¹ •
      Theta.traceConjugation F (Theta.traceEmbedding F β.val))).2

theorem affineResidueTheta_continuous : Continuous (affineResidueTheta m hm I x u) := by
  have hs : ∀ a : ℝ, 0 < a → Summable (fun l : L =>
      Real.exp (-a * ‖affineResidueScale I • Theta.traceEmbedding F (x.val + l.val)‖ ^ 2)) :=
    fun a ha => summable_scaledTraceGaussian (I * rayIdealFractionalIdeal F m hm)
      x.val (affineGaussian_residueScale_pos I) ha
  have hc := AnalyticTailHelper.continuous_tsum_thetaParityShape F ∅ u hu
    (fun l : L => affineResidueScale I • Theta.traceEmbedding F (x.val + l.val))
    hs (fun _ => (1 : ℂ)) (C := 1) (by positivity) (by intro l; simp)
  unfold affineResidueTheta
  simpa only [one_mul] using hc

theorem affineResidueDualTheta_continuous :
    Continuous (affineResidueDualTheta m hm I x u) := by
  have hs : ∀ a : ℝ, 0 < a → Summable (fun β : D => Real.exp (-a *
      ‖(affineResidueScale I)⁻¹ • Theta.traceConjugation F (Theta.traceEmbedding F β.val)‖ ^ 2)) := by
    intro a ha
    simpa only [zero_add, norm_smul, LinearIsometryEquiv.norm_map] using
      summable_scaledTraceGaussian
        (Theta.traceDualIdealUnit F (I * rayIdealFractionalIdeal F m hm))
        0 (inv_pos.mpr (affineGaussian_residueScale_pos I)) ha
  have hc := AnalyticTailHelper.continuous_tsum_thetaParityShape F ∅ u hu
    (fun β : D => (affineResidueScale I)⁻¹ •
      Theta.traceConjugation F (Theta.traceEmbedding F β.val))
    hs (fun β => rationalTracePhase (Algebra.trace ℚ F (x.val * β.val)))
    (C := 1) (by positivity) (by intro β; rw [norm_rationalTracePhase])
  exact hc.comp continuous_neg

theorem affineResidueTheta_integrableOn :
    IntegrableOn (affineResidueTheta m hm I x u)
      (RayCoset.rayUnitHalfOpenDomain F m hm) (Theta.normalizedLogHaar F) := by
  exact ((affineResidueTheta_continuous m hm I x u hu).continuousOn.integrableOn_compact
    (RayCoset.isCompact_closure_rayUnitHalfOpenDomain F m hm)).mono_set subset_closure

theorem affineResidueDualTheta_integrableOn :
    IntegrableOn (affineResidueDualTheta m hm I x u)
      (RayCoset.rayUnitHalfOpenDomain F m hm) (Theta.normalizedLogHaar F) := by
  exact ((affineResidueDualTheta_continuous m hm I x u hu).continuousOn.integrableOn_compact
    (RayCoset.isCompact_closure_rayUnitHalfOpenDomain F m hm)).mono_set subset_closure

theorem affineResidueTheta_congr
    (y : {y : F // y ∈ (I : FractionalIdeal (𝓞 F)⁰ F)})
    (hxy : x.val - y.val ∈
      ((I * rayIdealFractionalIdeal F m hm) : FractionalIdeal (𝓞 F)⁰ F))
    (h : RayCoset.logHyperplane F) :
    affineResidueTheta m hm I x u h = affineResidueTheta m hm I y u h := by
  let J := ((I * rayIdealFractionalIdeal F m hm) : FractionalIdeal (𝓞 F)⁰ F)
  let e : L ≃ L :=
    { toFun := fun l => ⟨l.val - (x.val - y.val), J.coeToSubmodule.sub_mem l.property hxy⟩
      invFun := fun l => ⟨l.val + (x.val - y.val), J.coeToSubmodule.add_mem l.property hxy⟩
      left_inv := fun l => Subtype.ext (sub_add_cancel l.val _)
      right_inv := fun l => Subtype.ext (add_sub_cancel_right l.val _) }
  unfold affineResidueTheta
  rw [← e.tsum_eq]
  apply tsum_congr
  intro l
  congr 4
  change x.val + (l.val - (x.val - y.val)) = y.val + l.val
  ring

theorem affineResidueDualTheta_congr
    (y : {y : F // y ∈ (I : FractionalIdeal (𝓞 F)⁰ F)})
    (hxy : x.val - y.val ∈
      ((I * rayIdealFractionalIdeal F m hm) : FractionalIdeal (𝓞 F)⁰ F))
    (h : RayCoset.logHyperplane F) :
    affineResidueDualTheta m hm I x u h = affineResidueDualTheta m hm I y u h := by
  unfold affineResidueDualTheta
  apply tsum_congr
  intro β
  congr 1
  have hp := tracePhase_eq_one_of_mem_dual
    ((I * rayIdealFractionalIdeal F m hm) : FractionalIdeal (𝓞 F)⁰ F)
    (Units.ne_zero (I * rayIdealFractionalIdeal F m hm)) hxy β.property
  have ht : Algebra.trace ℚ F (x.val * β.val) =
      Algebra.trace ℚ F ((x.val - y.val) * β.val) +
        Algebra.trace ℚ F (y.val * β.val) := by
    rw [← map_add]
    congr 1
    ring
  rw [ht, AddChar.map_add_eq_mul, hp, one_mul]

theorem affineResidueAverage_congr
    (y : {y : F // y ∈ (I : FractionalIdeal (𝓞 F)⁰ F)})
    (hxy : x.val - y.val ∈
      ((I * rayIdealFractionalIdeal F m hm) : FractionalIdeal (𝓞 F)⁰ F)) :
    affineResidueAverage m hm I x u = affineResidueAverage m hm I y u := by
  unfold affineResidueAverage
  exact setIntegral_congr_fun (RayCoset.measurableSet_rayUnitHalfOpenDomain F m hm)
    (fun h _ => affineResidueTheta_congr m hm I x u hu y hxy h)

theorem affineResidueDualAverage_congr
    (y : {y : F // y ∈ (I : FractionalIdeal (𝓞 F)⁰ F)})
    (hxy : x.val - y.val ∈
      ((I * rayIdealFractionalIdeal F m hm) : FractionalIdeal (𝓞 F)⁰ F)) :
    affineResidueDualAverage m hm I x u = affineResidueDualAverage m hm I y u := by
  unfold affineResidueDualAverage
  exact setIntegral_congr_fun (RayCoset.measurableSet_rayUnitHalfOpenDomain F m hm)
    (fun h _ => affineResidueDualTheta_congr m hm I x u hu y hxy h)
end Affine

section Weighted
variable (hF : NumberField.IsTotallyComplex F)
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥) (hmt : m ≠ ⊤)
    (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (u : ℝ) (hu : 0 < u)
include hF hm hmt hu

theorem weightedIdealBlock_summable_norm (h : RayCoset.logHyperplane F) :
    Summable (fun x : {x : F // x ∈ (I : FractionalIdeal (𝓞 F)⁰ F)} =>
      ‖η (integralElementIdeal I x) *
        RayParity.gδ F ∅ (RayParity.Q F (RayTheta.q F u h)
          ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℝ) ^
            (-1 / (Module.finrank ℚ F : ℝ)) • Theta.traceEmbedding F x.val))‖) := by
  have ht : (⊤ : Ideal (𝓞 F)) ≠ ⊥ := top_ne_bot
  have hz : (0 : F) ∈ (I : FractionalIdeal (𝓞 F)⁰ F) := I.val.coeToSubmodule.zero_mem
  have hs := affineResidueTheta_summable_norm (⊤ : Ideal (𝓞 F)) ht I ⟨0, hz⟩ u hu h
  have hM : (I * rayIdealFractionalIdeal F (⊤ : Ideal (𝓞 F)) ht :
      FractionalIdeal (𝓞 F)⁰ F) = I.val := by simp
  let f : {x : F // x ∈ (I : FractionalIdeal (𝓞 F)⁰ F)} →
      {x : F // x ∈ ((I * rayIdealFractionalIdeal F ⊤ ht) : FractionalIdeal (𝓞 F)⁰ F)} :=
    fun x => ⟨x.val, hM.symm ▸ x.property⟩
  have hfi : Function.Injective f := by
   intro x y h
   apply Subtype.ext
   exact congrArg (fun z => z.val) h
  have hs' := hs.comp_injective hfi
  simp only [Function.comp_def, zero_add] at hs'
  apply Summable.of_nonneg_of_le (fun x => norm_nonneg _) _ hs'
  intro x
  rw [norm_mul]
  have hc := rayCharacter_norm_le_one F m hm η (integralElementIdeal I x)
  simpa [affineResidueScale, neg_div, one_div] using
    mul_le_mul_of_nonneg_right hc (norm_nonneg (RayParity.gδ F ∅
     (RayParity.Q F (RayTheta.q F u h) (affineResidueScale I • Theta.traceEmbedding F x.val))))

end Weighted

end DedekindZetaZeroFree.Hecke.Theta

end

end

end

-- Begin source: DedekindZetaZeroFree.Theta.RayClasses.ResidueUnitAverages
section








noncomputable section

set_option maxHeartbeats 1000000
open scoped NumberField nonZeroDivisors
open DedekindZetaZeroFree.AbelianQuotient

namespace DedekindZetaZeroFree.Hecke.Theta

variable {F : Type} [Field F] [NumberField F]

def affineResidueUnitMul
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (γ : (𝓞 F)ˣ)
    (x : {x : F // x ∈ (I : FractionalIdeal (𝓞 F)⁰ F)}) :
    {x : F // x ∈ (I : FractionalIdeal (𝓞 F)⁰ F)} :=
  ⟨((γ : 𝓞 F) : F) * x.val,
    (I : FractionalIdeal (𝓞 F)⁰ F).coeToSubmodule.smul_mem (γ : 𝓞 F) x.property⟩

private theorem averaging_span_unit (γ : (𝓞 F)ˣ) :
    FractionalIdeal.spanSingleton (𝓞 F)⁰
      ((Units.map (algebraMap (𝓞 F) F) γ : Fˣ) : F) = 1 := by
  rw [← FractionalIdeal.spanSingleton_one]
  apply FractionalIdeal.spanSingleton_eq_spanSingleton.mpr
  refine ⟨γ⁻¹, ?_⟩
  change algebraMap (𝓞 F) F (↑γ⁻¹ : 𝓞 F) * algebraMap (𝓞 F) F (γ : 𝓞 F) = 1
  rw [← map_mul, Units.inv_mul, map_one]

private theorem averaging_ray_shift (hF : NumberField.IsTotallyComplex F)
    (m : Ideal (𝓞 F)) (γ : Additive (RayCoset.U F m)) :
    principalNormalizedLogShift hF (Units.map (algebraMap (𝓞 F) F) γ.toMul.val) =
      RayCoset.rayUnitLogEmbedding F m γ := by
  apply Subtype.ext
  funext v
  change Real.log (v ((γ.toMul.val : 𝓞 F) : F)) -
    Real.log |(Algebra.norm ℚ ((γ.toMul.val : 𝓞 F) : F) : ℝ)| /
      (Module.finrank ℚ F : ℝ) = _
  rw [RayCoset.abs_norm_unit, Real.log_one, zero_div, sub_zero]
  rfl

private theorem averaging_ray_lift (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (γ : RayCoset.U F m)
    (x : {x : F // x ∈ (I : FractionalIdeal (𝓞 F)⁰ F)}) :
    (affineResidueUnitMul I γ.val x).val - x.val ∈
      ((I * rayIdealFractionalIdeal F m hm) : FractionalIdeal (𝓞 F)⁰ F) := by
  have hy : algebraMap (𝓞 F) F ((γ.val : 𝓞 F) - 1) ∈
      (rayIdealFractionalIdeal F m hm : FractionalIdeal (𝓞 F)⁰ F) :=
    FractionalIdeal.mem_coeIdeal_of_mem _ γ.property.1
  have hz := FractionalIdeal.mul_mem_mul x.property hy
  convert hz using 1
  change algebraMap (𝓞 F) F (γ.val : 𝓞 F) * x.val - x.val = _
  rw [map_sub, map_one]
  ring

section Affine
variable (hF : NumberField.IsTotallyComplex F)
    (m : Ideal (𝓞 F)) (hm : m ≠ ⊥)
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (x : {x : F // x ∈ (I : FractionalIdeal (𝓞 F)⁰ F)})
    (u : ℝ) (hu : 0 < u)
include hF hu

theorem affineResidueTheta_unit_mul
    (γ : (𝓞 F)ˣ) (h : RayCoset.logHyperplane F) :
    affineResidueTheta m hm I (affineResidueUnitMul I γ x) u h =
      affineResidueTheta m hm I x u
        (h + principalNormalizedLogShift hF
          (Units.map (algebraMap (𝓞 F) F) γ)) := by
  simpa [affineResidueUnitMul, Units.coe_map] using
    affineResidueTheta_principal_mul hF m hm I I
      (Units.map (algebraMap (𝓞 F) F) γ)
      (by rw [averaging_span_unit, one_mul]) x u hu h

theorem affineResidueDualTheta_unit_mul
    (γ : (𝓞 F)ˣ) (h : RayCoset.logHyperplane F) :
    affineResidueDualTheta m hm I (affineResidueUnitMul I γ x) u h =
      affineResidueDualTheta m hm I x u
        (h + principalNormalizedLogShift hF
          (Units.map (algebraMap (𝓞 F) F) γ)) := by
  simpa [affineResidueUnitMul, Units.coe_map] using
    affineResidueDualTheta_principal_mul hF m hm I I
      (Units.map (algebraMap (𝓞 F) F) γ)
      (by rw [averaging_span_unit, one_mul]) x u hu h

theorem affineResidueTheta_rayUnit_periodic
    (v : RayCoset.rayUnitLogLattice F m) (h : RayCoset.logHyperplane F) :
    affineResidueTheta m hm I x u (h + (v : RayCoset.logHyperplane F)) =
      affineResidueTheta m hm I x u h := by
  obtain ⟨γ, hγ⟩ := v.property
  rw [← hγ, ← averaging_ray_shift hF m γ,
    ← affineResidueTheta_unit_mul hF m hm I x u hu γ.toMul.val h]
  exact affineResidueTheta_congr m hm I
    (affineResidueUnitMul I γ.toMul.val x) u hu x
    (averaging_ray_lift m hm I γ.toMul x) h

theorem affineResidueDualTheta_rayUnit_periodic
    (v : RayCoset.rayUnitLogLattice F m) (h : RayCoset.logHyperplane F) :
    affineResidueDualTheta m hm I x u (h + (v : RayCoset.logHyperplane F)) =
      affineResidueDualTheta m hm I x u h := by
  obtain ⟨γ, hγ⟩ := v.property
  rw [← hγ, ← averaging_ray_shift hF m γ,
    ← affineResidueDualTheta_unit_mul hF m hm I x u hu γ.toMul.val h]
  exact affineResidueDualTheta_congr m hm I
    (affineResidueUnitMul I γ.toMul.val x) u hu x
    (averaging_ray_lift m hm I γ.toMul x) h

end Affine

private theorem averaging_quotient_lifts
    (I J : FractionalIdeal (𝓞 F)⁰ F) (x y : I.coeToSubmodule)
    (hxy : fractionalIdealQuotientMk I J x = fractionalIdealQuotientMk I J y) :
    x.val - y.val ∈ J := by
  have hz : fractionalIdealQuotientMk I J (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  exact (fractionalIdealQuotientMk_eq_zero_iff I J (x - y)).mp hz

section Coprime
variable (hF : NumberField.IsTotallyComplex F)
    (m a : Ideal (𝓞 F)) (hm : m ≠ ⊥) (ha : a ≠ ⊥)
    (hcop : a ⊔ m = ⊤) (u : ℝ) (hu : 0 < u)
local notation "I" => rayIdealFractionalIdeal F a ha
local notation "M" => rayIdealFractionalIdeal F m hm
local notation "R" => coprimeIdealResidue F m a hm ha
local notation "X" => {x : F // x ∈ (I : FractionalIdeal (𝓞 F)⁰ F)}

def coprimeIdealResidueAverage
    (hF : NumberField.IsTotallyComplex F)
    (m a : Ideal (𝓞 F)) (hm : m ≠ ⊥) (ha : a ≠ ⊥)
    (hcop : a ⊔ m = ⊤) (u : ℝ) (hu : 0 < u) :
    coprimeIdealResidue F m a hm ha → ℂ :=
  fun q => affineResidueAverage m hm (rayIdealFractionalIdeal F a ha)
    (Classical.choose (fractionalIdealQuotientMk_surjective
      (rayIdealFractionalIdeal F a ha : FractionalIdeal (𝓞 F)⁰ F)
      ((rayIdealFractionalIdeal F a ha * rayIdealFractionalIdeal F m hm) :
        FractionalIdeal (𝓞 F)⁰ F) q)) u

def coprimeIdealResidueDualAverage
    (hF : NumberField.IsTotallyComplex F)
    (m a : Ideal (𝓞 F)) (hm : m ≠ ⊥) (ha : a ≠ ⊥)
    (hcop : a ⊔ m = ⊤) (u : ℝ) (hu : 0 < u) :
    coprimeIdealResidue F m a hm ha → ℂ :=
  fun q => affineResidueDualAverage m hm (rayIdealFractionalIdeal F a ha)
    (Classical.choose (fractionalIdealQuotientMk_surjective
      (rayIdealFractionalIdeal F a ha : FractionalIdeal (𝓞 F)⁰ F)
      ((rayIdealFractionalIdeal F a ha * rayIdealFractionalIdeal F m hm) :
        FractionalIdeal (𝓞 F)⁰ F) q)) u

theorem coprimeIdealResidueAverage_mk (x : X) :
    coprimeIdealResidueAverage hF m a hm ha hcop u hu
      (fractionalIdealQuotientMk (I : FractionalIdeal (𝓞 F)⁰ F)
        ((I * M) : FractionalIdeal (𝓞 F)⁰ F) x) =
      affineResidueAverage m hm I x u := by
  unfold coprimeIdealResidueAverage
  apply affineResidueAverage_congr m hm I _ u hu x
  apply averaging_quotient_lifts
  exact Classical.choose_spec (fractionalIdealQuotientMk_surjective
    (I : FractionalIdeal (𝓞 F)⁰ F) ((I * M) : FractionalIdeal (𝓞 F)⁰ F)
    (fractionalIdealQuotientMk (I : FractionalIdeal (𝓞 F)⁰ F)
      ((I * M) : FractionalIdeal (𝓞 F)⁰ F) x))

theorem coprimeIdealResidueDualAverage_mk (x : X) :
    coprimeIdealResidueDualAverage hF m a hm ha hcop u hu
      (fractionalIdealQuotientMk (I : FractionalIdeal (𝓞 F)⁰ F)
        ((I * M) : FractionalIdeal (𝓞 F)⁰ F) x) =
      affineResidueDualAverage m hm I x u := by
  unfold coprimeIdealResidueDualAverage
  apply affineResidueDualAverage_congr m hm I _ u hu x
  apply averaging_quotient_lifts
  exact Classical.choose_spec (fractionalIdealQuotientMk_surjective
    (I : FractionalIdeal (𝓞 F)⁰ F) ((I * M) : FractionalIdeal (𝓞 F)⁰ F)
    (fractionalIdealQuotientMk (I : FractionalIdeal (𝓞 F)⁰ F)
      ((I * M) : FractionalIdeal (𝓞 F)⁰ F) x))

theorem coprimeIdealResidueAverage_eq_lifts (lift : R → X)
    (hlift : ∀ q, fractionalIdealQuotientMk (I : FractionalIdeal (𝓞 F)⁰ F)
      ((I * M) : FractionalIdeal (𝓞 F)⁰ F) (lift q) = q) :
    coprimeIdealResidueAverage hF m a hm ha hcop u hu =
      fun q => affineResidueAverage m hm I (lift q) u := by
  funext q
  conv_lhs => rw [← hlift q]
  exact coprimeIdealResidueAverage_mk hF m a hm ha hcop u hu (lift q)

end Coprime

end DedekindZetaZeroFree.Hecke.Theta

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.RayClasses.DualLatticePacketAverages
section






noncomputable section

open scoped NumberField nonZeroDivisors
open MeasureTheory DedekindZetaZeroFree.AbelianQuotient

namespace DedekindZetaZeroFree.Hecke.Theta

variable {F : Type} [Field F] [NumberField F]

section Coprime
variable (hF : NumberField.IsTotallyComplex F)
    (m a : Ideal (𝓞 F)) (hm : m ≠ ⊥) (ha : a ≠ ⊥)
    (hcop : a ⊔ m = ⊤) (hmt : m ≠ ⊤)
    (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (E : RayCharacterData F m hm η) (u : ℝ) (hu : 0 < u)
local notation "I" => rayIdealFractionalIdeal F a ha
local notation "M" => rayIdealFractionalIdeal F m hm
local notation "R" => coprimeIdealResidue F m a hm ha
local notation "X" => {x : F // x ∈ (I : FractionalIdeal (𝓞 F)⁰ F)}
local notation "J" => {β : F // β ∈
  (Theta.traceDualIdealUnit F (I * M) : FractionalIdeal (𝓞 F)⁰ F)}
include hu

theorem coprimeIdealResidue_dual_common_packet
    (lift : R → X)
    (hlift : ∀ q, fractionalIdealQuotientMk (I : FractionalIdeal (𝓞 F)⁰ F)
      ((I * M) : FractionalIdeal (𝓞 F)⁰ F) (lift q) = q)
    (h : RayCoset.logHyperplane F) :
    letI := coprimeIdealResidue_finite m a hm ha hcop
    letI := Fintype.ofFinite R
    (∑ q : R, coprimeIdealResidueCoefficient hF m a hm ha hcop hmt η E q *
      affineResidueDualTheta m hm I (lift q) u h) =
      ∑' β : J, coprimeIdealResiduePacket hF m a hm ha hcop hmt η E β *
        RayParity.gδ F ∅ (RayParity.Q F (RayTheta.q F u (-h))
          ((affineResidueScale I)⁻¹ •
            Theta.traceConjugation F (Theta.traceEmbedding F β.val))) := by
  classical
  letI := coprimeIdealResidue_finite m a hm ha hcop
  letI := Fintype.ofFinite R
  unfold affineResidueDualTheta
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun q _ =>
    (affineResidueDualTheta_summable_norm m hm I (lift q) u hu h).of_norm.mul_left
      (coprimeIdealResidueCoefficient hF m a hm ha hcop hmt η E q))]
  apply tsum_congr
  intro β
  rw [coprimeIdealResiduePacket, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro q hq
  rw [← hlift q, coprimeIdealResiduePhase_mk, hlift q]
  simp only [mul_assoc]

theorem coprimeIdealResidue_dual_common_averages :
    letI := coprimeIdealResidue_finite m a hm ha hcop
    letI := Fintype.ofFinite R
    (∑ q : R, coprimeIdealResidueCoefficient hF m a hm ha hcop hmt η E q *
      coprimeIdealResidueDualAverage hF m a hm ha hcop u hu q) =
      ∫ h in RayCoset.rayUnitHalfOpenDomain F m hm,
        ∑' β : J, coprimeIdealResiduePacket hF m a hm ha hcop hmt η E β *
          RayParity.gδ F ∅ (RayParity.Q F (RayTheta.q F u (-h))
            ((affineResidueScale I)⁻¹ •
              Theta.traceConjugation F (Theta.traceEmbedding F β.val)))
        ∂Theta.normalizedLogHaar F := by
  classical
  letI := coprimeIdealResidue_finite m a hm ha hcop
  letI := Fintype.ofFinite R
  let lift : R → X := fun q => Classical.choose
    (fractionalIdealQuotientMk_surjective (I : FractionalIdeal (𝓞 F)⁰ F)
      ((I * M) : FractionalIdeal (𝓞 F)⁰ F) q)
  have hlift : ∀ q, fractionalIdealQuotientMk (I : FractionalIdeal (𝓞 F)⁰ F)
      ((I * M) : FractionalIdeal (𝓞 F)⁰ F) (lift q) = q := fun q =>
    Classical.choose_spec (fractionalIdealQuotientMk_surjective
      (I : FractionalIdeal (𝓞 F)⁰ F) ((I * M) : FractionalIdeal (𝓞 F)⁰ F) q)
  change (∑ q : R, coprimeIdealResidueCoefficient hF m a hm ha hcop hmt η E q *
    affineResidueDualAverage m hm I (lift q) u) = _
  unfold affineResidueDualAverage
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum Finset.univ (fun q _ =>
    (affineResidueDualTheta_integrableOn m hm I (lift q) u hu).const_mul
      (coprimeIdealResidueCoefficient hF m a hm ha hcop hmt η E q))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun h =>
    coprimeIdealResidue_dual_common_packet hF m a hm ha hcop hmt η E u hu lift hlift h)

end Coprime

end DedekindZetaZeroFree.Hecke.Theta

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Unfolding.RayClasses.PrimalResiduePartition
section






noncomputable section

open scoped NumberField nonZeroDivisors
open DedekindZetaZeroFree.AbelianQuotient

namespace DedekindZetaZeroFree.Hecke.Theta

variable {F : Type} [Field F] [NumberField F]

 def residueLiftEquiv
    (I J : FractionalIdeal (𝓞 F)⁰ F) (hJI : J ≤ I)
    (lift : fractionalIdealQuotient I J → I.coeToSubmodule)
    (hlift : ∀ q, fractionalIdealQuotientMk I J (lift q) = q) :
    (fractionalIdealQuotient I J × J.coeToSubmodule) ≃ I.coeToSubmodule := by
  let f : fractionalIdealQuotient I J × J.coeToSubmodule → I.coeToSubmodule :=
    fun z => ⟨(lift z.1).val + z.2.val, I.coeToSubmodule.add_mem (lift z.1).property (hJI z.2.property)⟩
  have hf : ∀ z, fractionalIdealQuotientMk I J (f z) = z.1 := by
    intro z
    let l : I.coeToSubmodule := ⟨z.2.val, hJI z.2.property⟩
    change fractionalIdealQuotientMk I J (lift z.1 + l) = z.1
    rw [map_add, hlift, (fractionalIdealQuotientMk_eq_zero_iff I J l).mpr z.2.property,
      add_zero]
  exact Equiv.ofBijective f ⟨by
    intro z w h
    have hq : z.1 = w.1 := (hf z).symm.trans ((congrArg (fractionalIdealQuotientMk I J) h).trans (hf w))
    apply Prod.ext hq
    apply Subtype.ext
    have hv := congrArg Subtype.val h
    change (lift z.1).val + z.2.val = (lift w.1).val + w.2.val at hv
    rw [hq] at hv
    exact add_left_cancel hv,
    by
    intro x
    let q := fractionalIdealQuotientMk I J x
    have hd : x.val - (lift q).val ∈ J := by
      have hh : fractionalIdealQuotientMk I J (x - lift q) = 0 := by
        rw [map_sub, hlift, sub_self]
      exact (fractionalIdealQuotientMk_eq_zero_iff I J (x - lift q)).mp hh
    refine ⟨(q, ⟨x.val - (lift q).val, hd⟩), ?_⟩
    apply Subtype.ext
    change (lift q).val + (x.val - (lift q).val) = x.val
    abel⟩

private theorem residueLiftEquiv_mk
    (I J : FractionalIdeal (𝓞 F)⁰ F) (hJI : J ≤ I)
    (lift : fractionalIdealQuotient I J → I.coeToSubmodule)
    (hlift : ∀ q, fractionalIdealQuotientMk I J (lift q) = q)
    (z : fractionalIdealQuotient I J × J.coeToSubmodule) :
    fractionalIdealQuotientMk I J (residueLiftEquiv I J hJI lift hlift z) = z.1 := by
  let l : I.coeToSubmodule := ⟨z.2.val, hJI z.2.property⟩
  change fractionalIdealQuotientMk I J (lift z.1 + l) = z.1
  rw [map_add, hlift, (fractionalIdealQuotientMk_eq_zero_iff I J l).mpr z.2.property,
    add_zero]

private theorem tsum_residue_partition
    (I J : FractionalIdeal (𝓞 F)⁰ F) (hJI : J ≤ I)
    [Fintype (fractionalIdealQuotient I J)]
    (lift : fractionalIdealQuotient I J → I.coeToSubmodule)
    (hlift : ∀ q, fractionalIdealQuotientMk I J (lift q) = q)
    (κ : fractionalIdealQuotient I J → ℂ) (g : F → ℂ)
    (hs : Summable (fun x : I.coeToSubmodule =>
      κ (fractionalIdealQuotientMk I J x) * g x.val)) :
    (∑' x : I.coeToSubmodule, κ (fractionalIdealQuotientMk I J x) * g x.val) =
    ∑ q : fractionalIdealQuotient I J, κ q *
      ∑' l : J.coeToSubmodule, g ((lift q).val + l.val) := by
  let e := residueLiftEquiv I J hJI lift hlift
  have he : (fun z : fractionalIdealQuotient I J × J.coeToSubmodule =>
      κ (fractionalIdealQuotientMk I J (e z)) * g (e z).val) =
      (fun z => κ z.1 * g ((lift z.1).val + z.2.val)) := by
    funext z
    rw [residueLiftEquiv_mk]
    rfl
  have hp := e.summable_iff.mpr hs
  change Summable (fun z => κ (fractionalIdealQuotientMk I J (e z)) * g (e z).val) at hp
  rw [he] at hp
  calc
    _ = ∑' z : fractionalIdealQuotient I J × J.coeToSubmodule,
        κ (fractionalIdealQuotientMk I J (e z)) * g (e z).val :=
      (e.tsum_eq _).symm
    _ = ∑' z : fractionalIdealQuotient I J × J.coeToSubmodule,
        κ z.1 * g ((lift z.1).val + z.2.val) := by
      apply tsum_congr
      intro z
      rw [residueLiftEquiv_mk]
      rfl
    _ = ∑' q : fractionalIdealQuotient I J, ∑' l : J.coeToSubmodule,
        κ q * g ((lift q).val + l.val) := hp.tsum_prod
    _ = _ := by
      rw [tsum_fintype]
      apply Finset.sum_congr rfl
      intro q hq
      exact tsum_mul_left

section Coprime
variable (hF : NumberField.IsTotallyComplex F)
    (m a : Ideal (𝓞 F)) (hm : m ≠ ⊥) (ha : a ≠ ⊥)
    (hcop : a ⊔ m = ⊤) (hmt : m ≠ ⊤)
    (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (E : RayCharacterData F m hm η) (u : ℝ) (hu : 0 < u)
local notation "I" => rayIdealFractionalIdeal F a ha
local notation "M" => rayIdealFractionalIdeal F m hm
local notation "R" => coprimeIdealResidue F m a hm ha
local notation "X" => {x : F // x ∈ (I : FractionalIdeal (𝓞 F)⁰ F)}
include hu

set_option maxHeartbeats 1000000 in

theorem weightedIdealTheta_eq_sum_residue_lifts
    (lift : R → X)
    (hlift : ∀ q, fractionalIdealQuotientMk (I : FractionalIdeal (𝓞 F)⁰ F)
      ((I * M) : FractionalIdeal (𝓞 F)⁰ F) (lift q) = q)
    (h : RayCoset.logHyperplane F) :
    letI := coprimeIdealResidue_finite m a hm ha hcop
    letI := Fintype.ofFinite R
    (∑' x : X, η (integralElementIdeal I x) *
      RayParity.gδ F ∅ (RayParity.Q F (RayTheta.q F u h)
        (affineResidueScale I • Theta.traceEmbedding F x.val))) =
      ∑ q : R, coprimeIdealResidueCoefficient hF m a hm ha hcop hmt η E q *
        affineResidueTheta m hm I (lift q) u h := by
  classical
  letI := coprimeIdealResidue_finite m a hm ha hcop
  letI := Fintype.ofFinite R
  have hJI : ((I * M) : FractionalIdeal (𝓞 F)⁰ F) ≤
      (I : FractionalIdeal (𝓞 F)⁰ F) := by
    change (a : FractionalIdeal (𝓞 F)⁰ F) * (m : FractionalIdeal (𝓞 F)⁰ F) ≤ _
    rw [← FractionalIdeal.coeIdeal_mul]
    exact (FractionalIdeal.coeIdeal_le_coeIdeal F).mpr Ideal.mul_le_left
  let κ := coprimeIdealResidueCoefficient hF m a hm ha hcop hmt η E
  let g := fun x : F => RayParity.gδ F ∅ (RayParity.Q F (RayTheta.q F u h)
    (affineResidueScale I • Theta.traceEmbedding F x))
  have hc (x : X) : κ (fractionalIdealQuotientMk
      (I : FractionalIdeal (𝓞 F)⁰ F) ((I * M) : FractionalIdeal (𝓞 F)⁰ F) x) =
      η (integralElementIdeal I x) :=
    coprimeIdealResidueCoefficient_mk hF m a hm ha hcop hmt η E x
  have hs : Summable (fun x : (I : FractionalIdeal (𝓞 F)⁰ F).coeToSubmodule =>
      κ (fractionalIdealQuotientMk _ _ x) * g x.val) := by
    have hw := (weightedIdealBlock_summable_norm hF m hm hmt η I u hu h).of_norm
    convert hw using 1
    funext x
    rw [hc]
    simp only [g, affineResidueScale, neg_div, one_div]
  calc
    _ = ∑' x : X, κ (fractionalIdealQuotientMk
        (I : FractionalIdeal (𝓞 F)⁰ F) ((I * M) : FractionalIdeal (𝓞 F)⁰ F) x) * g x.val := by
      apply tsum_congr
      intro x
      rw [hc]
    _ = _ := tsum_residue_partition _ _ hJI lift hlift κ g hs

theorem weightedIdealBlock_eq_sum_residue_averages :
    letI := coprimeIdealResidue_finite m a hm ha hcop
    letI := Fintype.ofFinite R
    weightedIdealBlock hF hm hmt η I u =
      ((residueUnitImageCard F m * RayCoset.rayUnitTorsionCard F m : ℕ) : ℂ)⁻¹ *
        ∑ q : R, coprimeIdealResidueCoefficient hF m a hm ha hcop hmt η E q *
          coprimeIdealResidueAverage hF m a hm ha hcop u hu q := by
  classical
  letI := coprimeIdealResidue_finite m a hm ha hcop
  letI := Fintype.ofFinite R
  let lift : R → X := fun q => (fractionalIdealQuotientMk_surjective
    (I : FractionalIdeal (𝓞 F)⁰ F) ((I * M) : FractionalIdeal (𝓞 F)⁰ F) q).choose
  have hlift : ∀ q, fractionalIdealQuotientMk (I : FractionalIdeal (𝓞 F)⁰ F)
      ((I * M) : FractionalIdeal (𝓞 F)⁰ F) (lift q) = q := by
    intro q
    exact (fractionalIdealQuotientMk_surjective _ _ q).choose_spec
  rw [weightedIdealBlock, if_pos hu]
  apply congrArg (fun z : ℂ =>
    ((residueUnitImageCard F m * RayCoset.rayUnitTorsionCard F m : ℕ) : ℂ)⁻¹ * z)
  have ht := weightedIdealTheta_eq_sum_residue_lifts hF m a hm ha hcop hmt η E u hu lift hlift
  have hav := coprimeIdealResidueAverage_eq_lifts hF m a hm ha hcop u hu lift hlift
  calc
    _ = ∫ h in RayCoset.rayUnitHalfOpenDomain F m hm,
        ∑ q : R, coprimeIdealResidueCoefficient hF m a hm ha hcop hmt η E q *
          affineResidueTheta m hm I (lift q) u h ∂Theta.normalizedLogHaar F := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [] with h
      simpa only [affineResidueScale, neg_div, one_div] using ht h
    _ = ∑ q : R, ∫ h in RayCoset.rayUnitHalfOpenDomain F m hm,
        coprimeIdealResidueCoefficient hF m a hm ha hcop hmt η E q *
          affineResidueTheta m hm I (lift q) u h ∂Theta.normalizedLogHaar F := by
      apply MeasureTheory.integral_finsetSum
      intro q hq
      exact (affineResidueTheta_integrableOn m hm I (lift q) u hu).const_mul _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [MeasureTheory.integral_const_mul, hav]
      rfl

end Coprime

end DedekindZetaZeroFree.Hecke.Theta

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Characters.CharacterConjugation
section






namespace DedekindZetaZeroFree.Hecke

noncomputable section

open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {m : Ideal (𝓞 F)}

def conjugateRayCharacter (η : DedekindZetaZeroFree.RayClassCharacter F m) :
    DedekindZetaZeroFree.RayClassCharacter F m where
  toFun I := (starRingEnd ℂ) (η I)
  map_mul' := by
    intro I J
    simp only [η.map_mul', map_mul]
  map_top' := by
    simp only [η.map_top', map_one]
  eq_zero_iff' := by
    intro I
    simpa using η.eq_zero_iff' I
  map_span' := by
    intro α hα hm hpos
    simp only [η.map_span' α hα hm hpos, map_one]

@[simp] theorem conjugateRayCharacter_apply
    (η : DedekindZetaZeroFree.RayClassCharacter F m) (I : Ideal (𝓞 F)) :
    conjugateRayCharacter η I = (starRingEnd ℂ) (η I) := by
  rfl

@[simp] theorem conjugateRayCharacter_isPrimitive_iff
    (η : DedekindZetaZeroFree.RayClassCharacter F m) :
    (conjugateRayCharacter η).IsPrimitive ↔ η.IsPrimitive := by
  simp [DedekindZetaZeroFree.RayClassCharacter.IsPrimitive,
    map_eq_one_iff (starRingEnd ℂ) (star_injective)]

@[simp] theorem conjugateRayCharacter_isPrincipal_iff
    (η : DedekindZetaZeroFree.RayClassCharacter F m) :
    (conjugateRayCharacter η).IsPrincipal ↔ η.IsPrincipal := by
  simp [DedekindZetaZeroFree.RayClassCharacter.IsPrincipal,
    map_eq_one_iff (starRingEnd ℂ) (star_injective)]

@[simp] theorem rayClassCharacter_apply_bot
    (η : DedekindZetaZeroFree.RayClassCharacter F m) : η ⊥ = 0 := by
  exact (η.eq_zero_iff' ⊥).mpr (Or.inl rfl)

end

end DedekindZetaZeroFree.Hecke

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Conductors.PrimitivePrincipalCharacters
section






namespace DedekindZetaZeroFree.Hecke

noncomputable section

open scoped NumberField Classical

variable {F : Type} [Field F] [NumberField F] {m : Ideal (𝓞 F)}

theorem primitivePrincipal_modulus_eq_top
    (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (hprimitive : η.IsPrimitive) (hprincipal : η.IsPrincipal) :
    m = ⊤ := by
  by_contra hm
  have hlt : m < ⊤ := lt_top_iff_ne_top.mpr hm
  obtain ⟨α, hα0, _hα1, _hpos, hspan, hne⟩ := hprimitive ⊤ hlt
  have hspanne : Ideal.span {α} ≠ ⊥ := by
    simpa [Ideal.span_singleton_eq_bot] using hα0
  exact hne (hprincipal _ hspanne hspan)

theorem primitivePrincipal_apply_nonzero
    (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (hprimitive : η.IsPrimitive) (hprincipal : η.IsPrincipal)
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) : η I = 1 := by
  have hm : m = ⊤ := primitivePrincipal_modulus_eq_top η hprimitive hprincipal
  exact hprincipal I hI (by rw [hm, sup_top_eq])

theorem primitivePrincipal_apply_eq_ite
    (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (hprimitive : η.IsPrimitive) (hprincipal : η.IsPrincipal)
    (I : Ideal (𝓞 F)) : η I = if I = ⊥ then 0 else 1 := by
  by_cases hI : I = ⊥
  · rw [if_pos hI, hI]
    exact (η.eq_zero_iff' ⊥).mpr (Or.inl rfl)
  · rw [if_neg hI]
    exact primitivePrincipal_apply_nonzero η hprimitive hprincipal I hI

end

end DedekindZetaZeroFree.Hecke

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.RayClasses.Characters.CharacterOperations
section






namespace DedekindZetaZeroFree.LargeSieve.RayOperations

open scoped NumberField Classical
open DedekindZetaZeroFree

variable {F : Type} [Field F] [NumberField F]

def conjugate {m : Ideal (𝓞 F)} (η : RayClassCharacter F m) : RayClassCharacter F m where
  toFun I := (starRingEnd ℂ) (η I)
  map_mul' := fun I J => by simp only [η.map_mul' I J, map_mul]
  map_top' := by simp only [η.map_top', map_one]
  eq_zero_iff' := fun I => by simp only [starRingEnd_apply, star_eq_zero, η.eq_zero_iff' I]
  map_span' := fun α hα hmem hpos => by simp only [η.map_span' α hα hmem hpos, map_one]

def mul {m f : Ideal (𝓞 F)} (η : RayClassCharacter F m)
    (θ : RayClassCharacter F f) : RayClassCharacter F (m * f) where
  toFun I := η I * θ I
  map_mul' := fun I J => by rw [η.map_mul' I J, θ.map_mul' I J]; ring
  map_top' := by rw [η.map_top', θ.map_top', mul_one]
  eq_zero_iff' := fun I => by
    have h : I ⊔ (m * f) = ⊤ ↔ I ⊔ m = ⊤ ∧ I ⊔ f = ⊤ := by
      constructor
      · intro h
        exact ⟨top_unique (le_trans (le_of_eq h.symm) (sup_le_sup_left Ideal.mul_le_left I)),
          top_unique (le_trans (le_of_eq h.symm) (sup_le_sup_left Ideal.mul_le_right I))⟩
      · rintro ⟨h1, h2⟩; rw [Ideal.sup_mul_eq_of_coprime_left h1, h2]
    have hor : ((I = ⊥ ∨ ¬ I ⊔ m = ⊤) ∨ (I = ⊥ ∨ ¬ I ⊔ f = ⊤)) ↔
        (I = ⊥ ∨ ¬ I ⊔ (m * f) = ⊤) := by rw [h]; tauto
    simp only [mul_eq_zero, η.eq_zero_iff' I, θ.eq_zero_iff' I, ne_eq]
    exact hor
  map_span' := fun α hα hmem hpos => by
    rw [η.map_span' α hα (Ideal.mul_le_left (I := m) (J := f) hmem) hpos,
      θ.map_span' α hα (Ideal.mul_le_right (I := m) (J := f) hmem) hpos, mul_one]

@[simp] theorem conjugate_apply {m : Ideal (𝓞 F)} (η : RayClassCharacter F m)
    (I : Ideal (𝓞 F)) : conjugate η I = (starRingEnd ℂ) (η I) := rfl

@[simp] theorem mul_apply {m f : Ideal (𝓞 F)} (η : RayClassCharacter F m)
    (θ : RayClassCharacter F f) (I : Ideal (𝓞 F)) :
    mul η θ I = η I * θ I := rfl

theorem modulus_eq_top_of_primitive_principal {m : Ideal (𝓞 F)}
    (η : RayClassCharacter F m) (hprim : η.IsPrimitive) (hprincipal : η.IsPrincipal) :
    m = ⊤ := by
  by_contra hm
  have hlt : m < ⊤ := lt_of_le_of_ne le_top hm
  obtain ⟨α, hα, _hmem, _hpos, hspan, hne⟩ := hprim ⊤ hlt
  exact hne (hprincipal _ (fun hbot => hα (Ideal.span_singleton_eq_bot.mp hbot)) hspan)

theorem map_mul {m : Ideal (𝓞 F)} (η : RayClassCharacter F m)
    (I J : Ideal (𝓞 F)) : η (I * J) = η I * η J := η.map_mul' I J

theorem map_top {m : Ideal (𝓞 F)} (η : RayClassCharacter F m) : η ⊤ = 1 := η.map_top'

theorem eq_zero_iff {m : Ideal (𝓞 F)} (η : RayClassCharacter F m)
    (I : Ideal (𝓞 F)) : η I = 0 ↔ I = ⊥ ∨ I ⊔ m ≠ ⊤ := η.eq_zero_iff' I

theorem map_bot {m : Ideal (𝓞 F)} (η : RayClassCharacter F m) : η ⊥ = 0 := by
  rw [eq_zero_iff]; exact Or.inl rfl

theorem ne_zero_iff {m : Ideal (𝓞 F)} (η : RayClassCharacter F m)
    (I : Ideal (𝓞 F)) : η I ≠ 0 ↔ I ≠ ⊥ ∧ I ⊔ m = ⊤ := by
  rw [ne_eq, eq_zero_iff]; tauto

end DedekindZetaZeroFree.LargeSieve.RayOperations

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.Ideals.MultiplicativeCharacterPrimeAgreement
section






namespace DedekindZetaZeroFree.LargeSieve.RootNumber

open scoped NumberField
open IsDedekindDomain

theorem prime_agreement {F : Type} [Field F] [NumberField F]
    {m n r : Ideal (𝓞 F)} (hm : m ≠ ⊥) (hn : n ≠ ⊥) (hr : r ≠ ⊥)
    (η : DedekindZetaZeroFree.RayClassCharacter F m)
    (θ : DedekindZetaZeroFree.RayClassCharacter F n)
    (hprime : ∀ p : HeightOneSpectrum (𝓞 F),
      p.asIdeal ⊔ r = ⊤ → η p.asIdeal = θ p.asIdeal) :
    ∀ I : Ideal (𝓞 F), I ≠ ⊥ → I ⊔ r = ⊤ → η I = θ I := by
  classical
  intro I hI hrI
  have hI0 : I ≠ 0 := by simpa using hI
  have hfac : ∏ᶠ v : HeightOneSpectrum (𝓞 F), v.maxPowDividing I = I :=
    Ideal.finprod_heightOneSpectrum_factorization hI0
  have hfin : Function.HasFiniteMulSupport fun v : HeightOneSpectrum (𝓞 F) =>
      v.maxPowDividing I :=
    Ideal.hasFiniteMulSupport hI0

  have hpow : ∀ {M : Ideal (𝓞 F)} (ψ : DedekindZetaZeroFree.RayClassCharacter F M)
      (a : Ideal (𝓞 F)) (k : ℕ), ψ (a ^ k) = ψ a ^ k := by
    intro M ψ a k
    induction k with
    | zero => simp [RayOperations.map_top]
    | succ k ih => rw [pow_succ, pow_succ, RayOperations.map_mul, ih]

  have hprod : ∀ {M : Ideal (𝓞 F)} (ψ : DedekindZetaZeroFree.RayClassCharacter F M)
      (s : Finset (HeightOneSpectrum (𝓞 F))),
      ψ (∏ v ∈ s, v.maxPowDividing I) = ∏ v ∈ s, ψ (v.maxPowDividing I) := by
    intro M ψ s
    induction s using Finset.induction_on with
    | empty => simp [RayOperations.map_top]
    | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, RayOperations.map_mul, ih]

  have hpt : ∀ v ∈ hfin.toFinset, η (v.maxPowDividing I) = θ (v.maxPowDividing I) := by
    intro v hv
    have hne1 : v.maxPowDividing I ≠ 1 :=
      Function.mem_mulSupport.mp ((hfin.mem_toFinset).1 hv)
    have hk : (Associates.mk v.asIdeal).count (Associates.mk I).factors ≠ 0 := by
      intro h0
      exact hne1 (by rw [IsDedekindDomain.HeightOneSpectrum.maxPowDividing, h0, pow_zero])
    have hdvd : v.asIdeal ∣ I := by
      have h1 : v.maxPowDividing I ∣ I := by
        have h2 := finprod_mem_dvd (f := fun w : HeightOneSpectrum (𝓞 F) => w.maxPowDividing I)
          v hfin
        rwa [hfac] at h2
      rw [IsDedekindDomain.HeightOneSpectrum.maxPowDividing] at h1
      exact dvd_trans (dvd_pow_self _ hk) h1
    have hsup : v.asIdeal ⊔ r = ⊤ := by
      have hle : I ≤ v.asIdeal := Ideal.dvd_iff_le.1 hdvd
      have h : (⊤ : Ideal (𝓞 F)) ≤ v.asIdeal ⊔ r := by
        rw [← hrI]
        exact sup_le_sup_right hle r
      exact le_antisymm le_top h
    rw [IsDedekindDomain.HeightOneSpectrum.maxPowDividing,
      hpow (ψ := η) v.asIdeal _, hpow (ψ := θ) v.asIdeal _, hprime v hsup]
  rw [← hfac]
  rw [finprod_eq_prod _ hfin]
  rw [hprod η hfin.toFinset, hprod θ hfin.toFinset]
  exact Finset.prod_congr rfl hpt

end DedekindZetaZeroFree.LargeSieve.RootNumber

end
