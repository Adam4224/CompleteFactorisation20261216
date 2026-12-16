-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Algebra.Module.ZLattice.Summable
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

@[expose] public section

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Fourier.Lattices.DualBasisCoordinates
section








noncomputable section
open scoped Classical FourierTransform
open Module
namespace DedekindZetaZeroFree.PoissonArch

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem innerₗ_nondegenerate : (innerₗ V).Nondegenerate := by
  constructor
  · intro x hx
    exact inner_self_eq_zero.mp (hx x)
  · intro x hx
    exact inner_self_eq_zero.mp (hx x)

def dualLattice {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (L : Submodule ℤ V) : Submodule ℤ V :=
  LinearMap.BilinForm.dualSubmodule (innerₗ V) L

variable {V}

theorem dualLattice_span [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type*} [Finite ι] (b : Basis ι ℤ L) :
    dualLattice L = Submodule.span ℤ (Set.range
      (LinearMap.BilinForm.dualBasis (innerₗ V) (innerₗ_nondegenerate V)
        (b.ofZLatticeBasis ℝ L))) := by
  classical
  unfold dualLattice
  conv_lhs => rw [← b.ofZLatticeBasis_span ℝ]
  exact LinearMap.BilinForm.dualSubmodule_span_of_basis _ (innerₗ_nondegenerate V) _

instance dualLattice_discreteTopology [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] :
    DiscreteTopology (dualLattice L) := by
  letI := ZLattice.module_free ℝ L
  letI := ZLattice.module_finite ℝ L
  rw [dualLattice_span L (Module.Free.chooseBasis ℤ L)]
  infer_instance

instance dualLattice_isZLattice [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] :
    IsZLattice ℝ (dualLattice L) := by
  letI := ZLattice.module_free ℝ L
  letI := ZLattice.module_finite ℝ L
  constructor
  rw [dualLattice_span L (Module.Free.chooseBasis ℤ L)]
  exact ZSpan.span_top _

variable [FiniteDimensional ℝ V]
variable (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
variable {ι : Type*} [Fintype ι] (b : Basis ι ℤ L)

theorem dualLattice_eq_span_dualBasis :
    dualLattice L = Submodule.span ℤ (Set.range
      (LinearMap.BilinForm.dualBasis (innerₗ V) (innerₗ_nondegenerate V) (b.ofZLatticeBasis ℝ L))) := by
  exact dualLattice_span L b

def dualVector_b : (ι → ℤ) ≃+ dualLattice L :=
  AddEquiv.ofBijective
    ({ toFun := fun n => ⟨∑ i, (n i : ℝ) •
          LinearMap.BilinForm.dualBasis (innerₗ V) (innerₗ_nondegenerate V) (b.ofZLatticeBasis ℝ L) i,
          by
            rw [dualLattice_eq_span_dualBasis L b]
            apply Submodule.sum_mem
            intro i _
            rw [Int.cast_smul_eq_zsmul]
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩
       map_zero' := by
         apply Subtype.ext
         simp
       map_add' := by
         intro n m
         apply Subtype.ext
         simp [add_smul, Finset.sum_add_distrib] } : (ι → ℤ) →+ dualLattice L)
    (by
      constructor
      · intro n m h
        have heq := congrArg Subtype.val h
        funext i
        apply Int.cast_injective (α := ℝ)
        have hi := congrArg (fun x : V =>
          (LinearMap.BilinForm.dualBasis (innerₗ V) (innerₗ_nondegenerate V)
            (b.ofZLatticeBasis ℝ L)).repr x i) heq
        simpa [Finsupp.single_apply] using hi
      · intro x
        have hx := x.property
        simp only [dualLattice_eq_span_dualBasis L b] at hx
        obtain ⟨n, hn⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hx
        refine ⟨n, Subtype.ext ?_⟩
        change (∑ i, (n i : ℝ) •
          LinearMap.BilinForm.dualBasis (innerₗ V) (innerₗ_nondegenerate V)
            (b.ofZLatticeBasis ℝ L) i) = (x : V)
        simpa only [Int.cast_smul_eq_zsmul] using hn)

theorem dualVector_b_coe (n : ι → ℤ) :
    (dualVector_b L b n : V) = ∑ i, (n i : ℝ) •
      LinearMap.BilinForm.dualBasis (innerₗ V) (innerₗ_nondegenerate V) (b.ofZLatticeBasis ℝ L) i := by
  rfl

theorem dualVector_b_inner_basis (n : ι → ℤ) (j : ι) :
    inner ℝ (dualVector_b L b n : V) (b j : V) = (n j : ℝ) := by
  rw [dualVector_b_coe, ← b.ofZLatticeBasis_apply ℝ L j]
  change (innerₗ V) (∑ i, (n i : ℝ) •
    LinearMap.BilinForm.dualBasis (innerₗ V) (innerₗ_nondegenerate V)
      (b.ofZLatticeBasis ℝ L) i) ((b.ofZLatticeBasis ℝ L) j) = _
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.BilinForm.apply_dualBasis_left]
  simp

theorem dualVector_b_fourierChar (x : V) (n : ι → ℤ) :
    (𝐞 (-inner ℝ x (dualVector_b L b n : V)) : ℂ) =
      UnitAddTorus.mFourier (-n)
        (fun i => ((b.ofZLatticeBasis ℝ L).repr x i : UnitAddCircle)) := by
  have hi : inner ℝ x (dualVector_b L b n : V) =
      ∑ i, (b.ofZLatticeBasis ℝ L).repr x i * (n i : ℝ) := by
    conv_lhs => rw [← (b.ofZLatticeBasis ℝ L).sum_repr x]
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_smul_left, Basis.ofZLatticeBasis_apply, real_inner_comm,
      dualVector_b_inner_basis]
  rw [hi, Real.fourierChar_apply]
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply,
    fourier_coe_apply, Complex.ofReal_one, div_one]
  rw [← Complex.exp_sum]
  congr 1
  simp only [Complex.ofReal_neg, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_intCast, Int.cast_neg, Complex.ofReal_ofNat]
  simp only [← Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

end DedekindZetaZeroFree.PoissonArch

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Schwartz.Lattices.TranslateSummability
section








noncomputable section
open scoped FourierTransform SchwartzMap
open Filter

namespace DedekindZetaZeroFree.PoissonArch

theorem summable_norm_schwartz_translate
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (f : 𝓢(V, ℂ)) (a : V) :
    Summable (fun v : L => ‖f (a + (v : V))‖) := by
  classical
  set s : ℝ := -(Module.finrank ℤ L : ℝ) - 1 with hs_def
  have hs : s < -Module.finrank ℤ L := by
    rw [hs_def]; linarith
  have hclosed : IsClosed (L : Set V) := L.toAddSubgroup.isClosed_of_discreteTopology
  have hdiscrete : IsDiscrete (L : Set V) :=
    SetLike.isDiscrete_iff_discreteTopology.mpr inferInstance
  have hincl : Tendsto (fun v : L => (v : V)) cofinite (cocompact V) :=
    hclosed.tendsto_coe_cofinite_of_isDiscrete hdiscrete
  have htrans : Tendsto (fun v : L => a + (v : V)) cofinite (cocompact V) := by
    have hE : Tendsto (Homeomorph.addLeft a) (cocompact V) (cocompact V) :=
      (Homeomorph.addLeft a).map_cocompact.le
    have h := hE.comp hincl
    simpa [Function.comp_def, Homeomorph.coe_addLeft] using h
  have hbigO : (fun v : L => f (a + (v : V))) =O[cofinite]
      (fun v : L => ‖a + (v : V)‖ ^ s) :=
    (f.isBigO_cocompact_rpow s).comp_tendsto htrans
  obtain ⟨c, hc⟩ := hbigO.isBigOWith
  have hg : Summable (fun v : L => max c 0 * ‖(v : V) - (-a)‖ ^ s) :=
    (ZLattice.summable_norm_sub_rpow L s hs (-a)).mul_left (max c 0)
  refine Summable.of_norm_bounded_eventually hg ?_
  filter_upwards [hc.bound] with v hv
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (f (a + (v : V))))]
  have h1 : ‖f (a + (v : V))‖ ≤ c * ‖a + (v : V)‖ ^ s := by
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg (a + (v : V))) s)] using hv
  have h2 : (0 : ℝ) ≤ ‖a + (v : V)‖ ^ s := Real.rpow_nonneg (norm_nonneg _) s
  calc ‖f (a + (v : V))‖ ≤ c * ‖a + (v : V)‖ ^ s := h1
    _ ≤ max c 0 * ‖a + (v : V)‖ ^ s :=
        mul_le_mul_of_nonneg_right (le_max_left c 0) h2
    _ = max c 0 * ‖(v : V) - (-a)‖ ^ s := by
        have : a + (v : V) = (v : V) - (-a) := by rw [sub_neg_eq_add, add_comm]
        rw [this]

theorem summable_norm_fourier_schwartz_translate
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (f : 𝓢(V, ℂ)) (b : V) :
    Summable (fun w : dualLattice L => ‖(𝓕 (f : V → ℂ)) (b + (w : V))‖) := by
  have h := summable_norm_schwartz_translate (dualLattice L) (𝓕 f) b
  simpa only [SchwartzMap.fourier_coe] using h

end DedekindZetaZeroFree.PoissonArch

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Fourier.Lattices.PeriodisationUnfolding
section







noncomputable section
open scoped FourierTransform SchwartzMap
open MeasureTheory

namespace DedekindZetaZeroFree.PoissonArch

theorem periodisation_fourierCoefficient_eq_fourier
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (f : SchwartzMap V ℂ) (D : Set V) (hDmeas : MeasurableSet D)
    (hD : IsAddFundamentalDomain L D volume) (hDfinite : volume D < ⊤)
    (w : dualLattice L) :
    (∫ x in D, 𝐞 (-inner ℝ x (w : V)) •
      (∑' v : L, f (x + (v : V)))) =
      𝓕 (f : V → ℂ) (w : V) := by
  classical
  letI : VAddInvariantMeasure L V (volume : Measure V) := ⟨fun v s hs => by
    change volume ((fun x : V => (v : V) + x) ⁻¹' s) = volume s
    exact measure_preimage_add volume (v : V) s⟩
  have hc : Countable L := inferInstance
  let F : L → V → ℂ := fun v x => 𝐞 (-inner ℝ x (w : V)) • f (x + (v : V))
  have hmeas (v : L) : AEStronglyMeasurable (F v) (volume.restrict D) := by
    apply Continuous.aestronglyMeasurable
    dsimp [F]
    fun_prop
  have hnorm : (∑' v : L, ∫⁻ x in D, ‖F v x‖ₑ) ≠ ⊤ := by
    simp only [F, Circle.enorm_smul]
    have hh := hD.lintegral_eq_tsum'' (fun x : V => ‖f x‖ₑ)
    simpa only [Submodule.vadd_def, vadd_eq_add, add_comm] using hh.symm.trans_ne f.integrable.2.ne
  have hchar (v : L) (x : V) :
      𝐞 (-inner ℝ (x + (v : V)) (w : V)) = 𝐞 (-inner ℝ x (w : V)) := by
    have hv := (LinearMap.BilinForm.mem_dualSubmodule (innerₗ V)).mp w.property (v : V) v.property
    obtain ⟨n, hn⟩ := Submodule.mem_one.mp hv
    have hi : inner ℝ (v : V) (w : V) = (n : ℝ) := by
      change (n : ℝ) = inner ℝ (w : V) (v : V) at hn
      rw [real_inner_comm]
      exact hn.symm
    rw [inner_add_left, hi, neg_add, AddChar.map_add_eq_mul]
    have he : 𝐞 (-(n : ℝ)) = 1 := by
      rw [Real.fourierChar_apply']
      rw [show 2 * Real.pi * -(n : ℝ) = (-n : ℤ) * (2 * Real.pi) by push_cast; ring]
      simp
    rw [he, mul_one]
  rw [Real.fourier_eq]
  calc
    _ = ∫ x in D, ∑' v : L, F v x := by
      apply integral_congr_ae
      filter_upwards [] with x
      exact (tsum_const_smul' (𝐞 (-inner ℝ x (w : V)))).symm
    _ = ∑' v : L, ∫ x in D, F v x := integral_tsum hmeas hnorm
    _ = ∫ x : V, 𝐞 (-inner ℝ x (w : V)) • f x := by
      rw [hD.integral_eq_tsum'' _ ((Real.fourierIntegral_convergent_iff (w : V)).mpr f.integrable)]
      apply tsum_congr
      intro v
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [Submodule.vadd_def, vadd_eq_add, add_comm (v : V) x, hchar, F]

end DedekindZetaZeroFree.PoissonArch

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.Lattices.BasisCoordinateVolumes
section







noncomputable section
open scoped Classical
open Module MeasureTheory

namespace DedekindZetaZeroFree.PoissonArch

def coordinateBoxIco (ι : Type*) : Set (ι → ℝ) := {x | ∀ i, x i ∈ Set.Ico 0 1}

def coordinateBoxIoc (ι : Type*) : Set (ι → ℝ) := {x | ∀ i, x i ∈ Set.Ioc 0 1}

def basisDomain
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type*} [Fintype ι] (b : Basis ι ℤ L) : Set V :=
  (b.ofZLatticeBasis ℝ L).equivFun.symm '' coordinateBoxIco ι

theorem coordinate_covolume_pos
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] :
    0 < ZLattice.covolume L volume := by
  exact ZLattice.covolume_pos L volume

theorem basisDomain_isAddFundamentalDomain
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type*} [Fintype ι] (b : Basis ι ℤ L) :
    IsAddFundamentalDomain L (basisDomain L b) volume := by
  have hd : basisDomain L b = ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L) := by
    rw [basisDomain, LinearEquiv.image_eq_preimage_symm]
    ext v
    simp [coordinateBoxIco, ZSpan.fundamentalDomain, Basis.equivFun_apply]
  rw [hd]
  exact ZLattice.isAddFundamentalDomain b volume

theorem basis_coordinates_map_volume
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type*} [Fintype ι] (b : Basis ι ℤ L) :
    Measure.map (b.ofZLatticeBasis ℝ L).equivFun volume =
      ENNReal.ofReal (ZLattice.covolume L volume) • (volume : Measure (ι → ℝ)) := by
  let e := (b.ofZLatticeBasis ℝ L).equivFun.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hc : ENNReal.ofReal (ZLattice.covolume L volume) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (coordinate_covolume_pos L))
  change Measure.map e volume = _
  ext s hs
  rw [Measure.map_apply e.measurable hs, Measure.smul_apply, smul_eq_mul]
  have h := ZLattice.volume_image_eq_volume_div_covolume' L b
    (e.measurable hs).nullMeasurableSet
  have he : (b.ofZLatticeBasis ℝ L).equivFun '' (e ⁻¹' s) = s :=
    Set.image_preimage_eq _ e.surjective
  rw [he] at h
  exact ((ENNReal.eq_div_iff hc ENNReal.ofReal_ne_top).mp h).symm

private theorem coordinate_restricted_map
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type*} [Fintype ι] (b : Basis ι ℤ L) :
    Measure.map (b.ofZLatticeBasis ℝ L).equivFun (volume.restrict (basisDomain L b)) =
      ENNReal.ofReal (ZLattice.covolume L volume) • volume.restrict (coordinateBoxIco ι) := by
  let e := (b.ofZLatticeBasis ℝ L).equivFun.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hd : basisDomain L b = e ⁻¹' coordinateBoxIco ι := by
    rw [basisDomain, LinearEquiv.image_eq_preimage_symm]
    rfl
  change Measure.map e (volume.restrict (basisDomain L b)) = _
  rw [hd, ← e.restrict_map]
  change (Measure.map (b.ofZLatticeBasis ℝ L).equivFun volume).restrict _ = _
  rw [basis_coordinates_map_volume, Measure.restrict_smul]

theorem integral_basis_coordinates_Ico
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type*} [Fintype ι] (b : Basis ι ℤ L)
    (g : V → ℂ) (hg : IntegrableOn g (basisDomain L b) volume) :
    (∫ x in coordinateBoxIco ι, g ((b.ofZLatticeBasis ℝ L).equivFun.symm x)) =
      (ZLattice.covolume L volume : ℂ)⁻¹ * ∫ v in basisDomain L b, g v := by
  let e := (b.ofZLatticeBasis ℝ L).equivFun.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have h : (ZLattice.covolume L volume : ℂ) *
      (∫ x in coordinateBoxIco ι, g (e.symm x)) = ∫ v in basisDomain L b, g v := by
    have hm := e.measurableEmbedding.integral_map (g ∘ e.symm)
      (μ := volume.restrict (basisDomain L b))
    change (∫ x, (g ∘ e.symm) x ∂Measure.map (b.ofZLatticeBasis ℝ L).equivFun
      (volume.restrict (basisDomain L b))) = _ at hm
    rw [coordinate_restricted_map, integral_smul_measure,
      ENNReal.toReal_ofReal (coordinate_covolume_pos L).le] at hm
    simpa [Function.comp_def, Complex.real_smul] using hm
  have hc : (ZLattice.covolume L volume : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (coordinate_covolume_pos L))
  change (∫ x in coordinateBoxIco ι, g (e.symm x)) = _
  rw [← h]
  rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]

private theorem coordinate_boxes_ae_eq (ι : Type*) [Fintype ι] :
    coordinateBoxIco ι =ᵐ[volume] coordinateBoxIoc ι := by
  have h := Measure.ae_eq_set_pi (I := Set.univ)
    (μ := fun _ : ι => (volume : Measure ℝ))
    (s := fun _ => Set.Ico (0 : ℝ) 1) (t := fun _ => Set.Ioc (0 : ℝ) 1)
    (fun _ _ => Ico_ae_eq_Ioc)
  simpa [coordinateBoxIco, coordinateBoxIoc, Set.pi, volume_pi] using h

theorem integral_basis_coordinates_Ioc
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type*} [Fintype ι] (b : Basis ι ℤ L)
    (g : V → ℂ) (hg : IntegrableOn g (basisDomain L b) volume) :
    (∫ x in coordinateBoxIoc ι, g ((b.ofZLatticeBasis ℝ L).equivFun.symm x)) =
      (ZLattice.covolume L volume : ℂ)⁻¹ * ∫ v in basisDomain L b, g v := by
  rw [setIntegral_congr_set (coordinate_boxes_ae_eq ι).symm]
  exact integral_basis_coordinates_Ico L b g hg

end DedekindZetaZeroFree.PoissonArch

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Schwartz.Lattices.UniformPeriodisation
section






noncomputable section
open scoped SchwartzMap

namespace DedekindZetaZeroFree.PoissonArch

def periodisation
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (L : Submodule ℤ V) (f : 𝓢(V, ℂ)) (x : V) : ℂ :=
  ∑' v : L, f (x + (v : V))

theorem summable_norm_schwartz_translate_restrict
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (f : 𝓢(V, ℂ)) (K : TopologicalSpace.Compacts V) :
    Summable (fun v : L =>
      ‖(f.toContinuousMap.comp (ContinuousMap.addRight (v : V))).restrict K‖) := by
  classical
  let n := Module.finrank ℤ L + 1
  obtain ⟨C, hC, hdecay⟩ := f.decay n 0
  have hdecay' (y : V) : ‖y‖ ^ n * ‖f y‖ ≤ C := by
    simpa only [iteratedFDeriv_zero_apply, norm_iteratedFDeriv_zero] using hdecay y
  obtain ⟨R, hR⟩ := K.isCompact.isBounded.exists_norm_le
  have hclosed : IsClosed (L : Set V) := L.toAddSubgroup.isClosed_of_discreteTopology
  have hdiscrete : IsDiscrete (L : Set V) :=
    SetLike.isDiscrete_iff_discreteTopology.mpr inferInstance
  have hincl : Filter.Tendsto (fun v : L => (v : V)) Filter.cofinite
      (Filter.cocompact V) := hclosed.tendsto_coe_cofinite_of_isDiscrete hdiscrete
  have htail : ∀ᶠ v : L in Filter.cofinite, max (2 * R) 1 ≤ ‖(v : V)‖ :=
    (tendsto_norm_cocompact_atTop.comp hincl).eventually
      (Filter.eventually_ge_atTop _)
  have hg : Summable (fun v : L => (C * 2 ^ n) * ‖(v : V)‖⁻¹ ^ n) := by
    simpa only [Submodule.norm_coe] using
      (ZLattice.summable_norm_pow_inv L n (by dsimp [n]; omega)).mul_left (C * 2 ^ n)
  refine Summable.of_norm_bounded_eventually hg ?_
  filter_upwards [htail] with v hv
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  change ‖f ((x : V) + (v : V))‖ ≤ C * 2 ^ n * ‖(v : V)‖⁻¹ ^ n
  have hvpos : 0 < ‖(v : V)‖ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
    ((le_max_right _ _).trans hv)
  have htriangle : ‖(v : V)‖ ≤ 2 * ‖(x : V) + (v : V)‖ := by
    have ht := norm_add_le ((x : V) + (v : V)) (-(x : V))
    have hx := hR (x : V) x.property
    have hr := (le_max_left _ _).trans hv
    have hid : (x : V) + (v : V) + -(x : V) = (v : V) := by abel
    rw [hid, norm_neg] at ht
    linarith
  have hp : ‖(v : V)‖ ^ n * ‖f ((x : V) + (v : V))‖ ≤ C * 2 ^ n := by
    calc
      _ ≤ (2 * ‖(x : V) + (v : V)‖) ^ n * ‖f ((x : V) + (v : V))‖ := by
        gcongr
      _ = 2 ^ n * (‖(x : V) + (v : V)‖ ^ n * ‖f ((x : V) + (v : V))‖) := by
        rw [mul_pow]; ring
      _ ≤ 2 ^ n * C := mul_le_mul_of_nonneg_left (hdecay' _) (by positivity)
      _ = C * 2 ^ n := mul_comm _ _
  have hh : ‖f ((x : V) + (v : V))‖ ≤ (C * 2 ^ n) / ‖(v : V)‖ ^ n :=
    (le_div_iff₀ (pow_pos hvpos n)).mpr (by simpa only [mul_comm] using hp)
  simpa only [div_eq_mul_inv, inv_pow] using hh

theorem continuous_periodisation
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (f : 𝓢(V, ℂ)) : Continuous (periodisation L f) := by
  let F : L → C(V, ℂ) := fun v => f.toContinuousMap.comp (ContinuousMap.addRight (v : V))
  have hF : Summable F := ContinuousMap.summable_of_locally_summable_norm
    (summable_norm_schwartz_translate_restrict L f)
  have heq : periodisation L f = ⇑(∑' v, F v) := by
    funext x
    rw [← ContinuousMap.tsum_apply hF]
    rfl
  rw [heq]
  exact (∑' v, F v).continuous

theorem periodisation_add_lattice
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (f : 𝓢(V, ℂ)) (x : V) (v : L) :
    periodisation L f (x + (v : V)) = periodisation L f x := by
  unfold periodisation
  have he := (Equiv.addLeft v).tsum_eq (fun w : L => f (x + (w : V)))
  simpa only [Equiv.coe_addLeft, Submodule.coe_add, add_assoc] using he

end DedekindZetaZeroFree.PoissonArch

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Fourier.Torus.Periodisation
section






noncomputable section
open scoped SchwartzMap
open Module

namespace DedekindZetaZeroFree.PoissonArch

def torusPeriodisation
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type*} [Fintype ι] (b : Basis ι ℤ L) (f : 𝓢(V, ℂ)) :
    C(UnitAddTorus ι, ℂ) where
  toFun t := periodisation L f
    ((b.ofZLatticeBasis ℝ L).equivFun.symm
      (fun i => ((AddCircle.equivIco (1 : ℝ) (0 : ℝ)) (t i) : ℝ)))
  continuous_toFun := by
    classical
    let B := b.ofZLatticeBasis ℝ L
    have hquot : Topology.IsQuotientMap
        (fun x : ι → ℝ => (fun i => (x i : UnitAddCircle))) :=
      (IsOpenQuotientMap.piMap
        (fun _ : ι => (QuotientAddGroup.isOpenQuotientMap_mk :
          IsOpenQuotientMap (fun x : ℝ => (x : UnitAddCircle))))).isQuotientMap
    apply hquot.continuous_iff.mpr
    have hperiod (x : ι → ℝ) :
        periodisation L f (B.equivFun.symm
          (fun i => ((AddCircle.equivIco (1 : ℝ) (0 : ℝ)) (x i : UnitAddCircle) : ℝ))) =
        periodisation L f (B.equivFun.symm x) := by
      let v : L := ∑ i, (-⌊x i⌋) • b i
      have heq : B.equivFun.symm
          (fun i => ((AddCircle.equivIco (1 : ℝ) (0 : ℝ)) (x i : UnitAddCircle) : ℝ)) =
          B.equivFun.symm x + (v : V) := by
        simp only [AddCircle.coe_equivIco_mk_apply, div_one, mul_one,
          Basis.equivFun_symm_apply, Int.fract]
        simp only [v, Submodule.coe_sum, Submodule.coe_smul_of_tower,
          Int.cast_neg, zsmul_eq_mul]
        simp only [B, Basis.ofZLatticeBasis_apply, sub_smul, Finset.sum_sub_distrib]
        rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        simp [neg_smul, Int.cast_smul_eq_zsmul]
      rw [heq, periodisation_add_lattice]
    have hfun : (fun x : ι → ℝ => periodisation L f
        (B.equivFun.symm
          (fun i => ((AddCircle.equivIco (1 : ℝ) (0 : ℝ)) (x i : UnitAddCircle) : ℝ)))) =
        (fun x => periodisation L f (B.equivFun.symm x)) := funext hperiod
    change Continuous (fun x : ι → ℝ => periodisation L f
      (B.equivFun.symm
        (fun i => ((AddCircle.equivIco (1 : ℝ) (0 : ℝ)) (x i : UnitAddCircle) : ℝ))))
    rw [hfun]
    exact (continuous_periodisation L f).comp
      B.equivFun.toContinuousLinearEquiv.symm.continuous

theorem torusPeriodisation_coe
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type*} [Fintype ι] (b : Basis ι ℤ L) (f : 𝓢(V, ℂ))
    (x : ι → ℝ) :
    torusPeriodisation b f (fun i => (x i : UnitAddCircle)) =
      periodisation L f ((b.ofZLatticeBasis ℝ L).equivFun.symm x) := by
  classical
  let B := b.ofZLatticeBasis ℝ L
  let v : L := ∑ i, (-⌊x i⌋) • b i
  change periodisation L f (B.equivFun.symm
    (fun i => ((AddCircle.equivIco (1 : ℝ) (0 : ℝ)) (x i : UnitAddCircle) : ℝ))) = _
  have heq : B.equivFun.symm
      (fun i => ((AddCircle.equivIco (1 : ℝ) (0 : ℝ)) (x i : UnitAddCircle) : ℝ)) =
      B.equivFun.symm x + (v : V) := by
    simp only [AddCircle.coe_equivIco_mk_apply, div_one, mul_one,
      Basis.equivFun_symm_apply, Int.fract]
    simp only [v, Submodule.coe_sum, Submodule.coe_smul_of_tower,
      Int.cast_neg, zsmul_eq_mul]
    simp only [B, Basis.ofZLatticeBasis_apply, sub_smul, Finset.sum_sub_distrib]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp [neg_smul, Int.cast_smul_eq_zsmul]
  rw [heq, periodisation_add_lattice]

end DedekindZetaZeroFree.PoissonArch

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Fourier.Torus.PeriodisationCoefficients
section








noncomputable section
open scoped FourierTransform SchwartzMap
open Module MeasureTheory

namespace DedekindZetaZeroFree.PoissonArch

private theorem integrableOn_character_periodisation
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type*} [Fintype ι] (b : Basis ι ℤ L) (f : 𝓢(V, ℂ)) (w : V) :
    IntegrableOn (fun v : V => (𝐞 (-inner ℝ v w) : ℂ) • periodisation L f v)
      (basisDomain L b) volume := by
  classical
  have hboxmeas : MeasurableSet (coordinateBoxIco ι) := by
    rw [coordinateBoxIco]
    exact MeasurableSet.univ_pi' (fun _ => measurableSet_Ico)
  have hDmeas : MeasurableSet (basisDomain L b) := by
    rw [basisDomain]
    rw [Set.image_eq_preimage_of_inverse
      (fun x => (b.ofZLatticeBasis ℝ L).equivFun.apply_symm_apply x)
      (fun x => (b.ofZLatticeBasis ℝ L).equivFun.symm_apply_apply x)]
    exact hboxmeas.preimage (continuous_equivFun_basis (b.ofZLatticeBasis ℝ L)).measurable
  have hsub : basisDomain L b ⊆ (b.ofZLatticeBasis ℝ L).equivFun.symm ''
      (Set.pi Set.univ (fun _ : ι => Set.Icc (0:ℝ) 1)) := by
    intro x hx
    simp only [basisDomain, coordinateBoxIco] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨y, by
      rw [Set.mem_univ_pi]
      intro i
      exact ⟨(hy i).1, le_of_lt (hy i).2⟩, rfl⟩
  have hKc : IsCompact ((b.ofZLatticeBasis ℝ L).equivFun.symm ''
      (Set.pi Set.univ (fun _ : ι => Set.Icc (0:ℝ) 1))) :=
    (isCompact_univ_pi (fun _ => isCompact_Icc)).image
      ((b.ofZLatticeBasis ℝ L).equivFun.symm.toLinearMap.continuous_of_finiteDimensional)
  have hDfin : volume (basisDomain L b) < ⊤ :=
    lt_of_le_of_lt (measure_mono hsub) hKc.measure_lt_top
  have hchar : Continuous (fun v : V => (𝐞 (-inner ℝ v w) : ℂ)) := by fun_prop
  have hcont : Continuous (fun v : V => (𝐞 (-inner ℝ v w) : ℂ) • periodisation L f v) :=
    hchar.smul (continuous_periodisation L f)
  have hgmeas : AEStronglyMeasurable
      (fun v : V => (𝐞 (-inner ℝ v w) : ℂ) • periodisation L f v)
      (volume.restrict (basisDomain L b)) := hcont.aestronglyMeasurable
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn (continuous_periodisation L f).continuousOn
  refine IntegrableOn.of_bound hDfin hgmeas C ?_
  filter_upwards [self_mem_ae_restrict hDmeas] with x hx
  calc ‖(𝐞 (-inner ℝ x w) : ℂ) • periodisation L f x‖ = ‖periodisation L f x‖ := by
        rw [norm_smul, Circle.norm_coe, one_mul]
    _ ≤ C := hC x (hsub hx)

theorem torusPeriodisation_mFourierCoeff
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type*} [Fintype ι] (b : Basis ι ℤ L) (f : 𝓢(V, ℂ))
    (n : ι → ℤ) :
    UnitAddTorus.mFourierCoeff (torusPeriodisation b f : UnitAddTorus ι → ℂ) n =
      (ZLattice.covolume L volume : ℂ)⁻¹ *
        (𝓕 (f : V → ℂ)) (dualVector_b L b n : V) := by
  classical
  rw [UnitAddTorus.mFourierCoeff_eq_integral (torusPeriodisation b f) n (fun _ => (0 : ℝ))]
  have hbox : ({x : ι → ℝ | ∀ i, x i ∈ Set.Ioc (0:ℝ) (0 + 1)} : Set (ι → ℝ)) =
      coordinateBoxIoc ι := by
    simp [coordinateBoxIoc]
  rw [hbox]
  have hfun : (fun x : ι → ℝ =>
        (UnitAddTorus.mFourier (-n)) (fun i => (x i : UnitAddCircle)) •
          torusPeriodisation b f (fun i => (x i : UnitAddCircle)))
      = (fun x : ι → ℝ =>
          (𝐞 (-inner ℝ ((b.ofZLatticeBasis ℝ L).equivFun.symm x)
            ((dualVector_b L b n : dualLattice L) : V)) : ℂ) •
          periodisation L f ((b.ofZLatticeBasis ℝ L).equivFun.symm x)) := by
    funext x
    rw [torusPeriodisation_coe b f x]
    congr 1
    rw [dualVector_b_fourierChar L b ((b.ofZLatticeBasis ℝ L).equivFun.symm x) n]
    congr 1
    funext i
    rw [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  rw [hfun]
  trans (ZLattice.covolume L volume : ℂ)⁻¹ * ∫ v in basisDomain L b,
      (𝐞 (-inner ℝ v ((dualVector_b L b n : dualLattice L) : V)) : ℂ) • periodisation L f v
  · exact integral_basis_coordinates_Ioc L b
      (fun v : V => (𝐞 (-inner ℝ v ((dualVector_b L b n : dualLattice L) : V)) : ℂ) •
        periodisation L f v)
      (integrableOn_character_periodisation L b f ((dualVector_b L b n : dualLattice L) : V))
  · congr 1
    exact periodisation_fourierCoefficient_eq_fourier L f (basisDomain L b)
      (by
        rw [basisDomain]
        rw [Set.image_eq_preimage_of_inverse
          (fun x => (b.ofZLatticeBasis ℝ L).equivFun.apply_symm_apply x)
          (fun x => (b.ofZLatticeBasis ℝ L).equivFun.symm_apply_apply x)]
        rw [coordinateBoxIco]
        exact (MeasurableSet.univ_pi' (fun _ => measurableSet_Ico)).preimage
          (continuous_equivFun_basis (b.ofZLatticeBasis ℝ L)).measurable)
      (basisDomain_isAddFundamentalDomain L b)
      (by
        have hsub : basisDomain L b ⊆ (b.ofZLatticeBasis ℝ L).equivFun.symm ''
            (Set.pi Set.univ (fun _ : ι => Set.Icc (0:ℝ) 1)) := by
          intro x hx
          simp only [basisDomain, coordinateBoxIco] at hx
          obtain ⟨y, hy, rfl⟩ := hx
          exact ⟨y, by
            rw [Set.mem_univ_pi]
            intro i
            exact ⟨(hy i).1, le_of_lt (hy i).2⟩, rfl⟩
        exact lt_of_le_of_lt (measure_mono hsub)
          ((isCompact_univ_pi (fun _ => isCompact_Icc)).image
            ((b.ofZLatticeBasis ℝ L).equivFun.symm.toLinearMap.continuous_of_finiteDimensional)).measure_lt_top)
      (dualVector_b L b n)

end DedekindZetaZeroFree.PoissonArch

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Poisson.Lattices.ShiftedSummation
section






set_option maxHeartbeats 800000

noncomputable section
open scoped FourierTransform SchwartzMap
open MeasureTheory
open Module

namespace DedekindZetaZeroFree.PoissonArch

theorem poisson_summation_lattice_shift
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (f : 𝓢(V, ℂ)) (a : V) :
    (∑' v : L, f (a + (v : V))) =
      (ZLattice.covolume L volume : ℂ)⁻¹ *
        ∑' w : dualLattice L,
          𝐞 (inner ℝ a (w : V)) • (𝓕 (f : V → ℂ)) (w : V) := by
  classical
  let ι := Fin (Module.finrank ℤ L)
  let b : Basis ι ℤ L := Module.finBasis ℤ L
  let e : (ι → ℤ) ≃ dualLattice L := (dualVector_b L b : (ι → ℤ) ≃+ dualLattice L)
  set x : ι → UnitAddCircle := fun i => (((b.ofZLatticeBasis ℝ L).repr a) i : UnitAddCircle) with hx
  have hconjgen : ∀ z : ℝ, (starRingEnd ℂ) (((𝐞 z : Circle)) : ℂ) = (((𝐞 (-z) : Circle)) : ℂ) := by
    intro z
    rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  have hchar : ∀ n : ι → ℤ, UnitAddTorus.mFourier n x =
      ((𝐞 (inner ℝ a (((dualVector_b L b n : dualLattice L) : V))) : Circle) : ℂ) := by
    intro n
    have h2 : UnitAddTorus.mFourier (-n) x =
        ((𝐞 (-inner ℝ a (((dualVector_b L b n : dualLattice L) : V))) : Circle) : ℂ) := by
      rw [hx]; exact (dualVector_b_fourierChar L b a n).symm
    have h3 : (starRingEnd ℂ) (UnitAddTorus.mFourier n x) =
        ((𝐞 (-inner ℝ a (((dualVector_b L b n : dualLattice L) : V))) : Circle) : ℂ) := by
      rw [← UnitAddTorus.mFourier_neg]
      exact h2
    rw [show UnitAddTorus.mFourier n x
          = (starRingEnd ℂ) ((starRingEnd ℂ) (UnitAddTorus.mFourier n x)) from by simp, h3]
    simpa using hconjgen (-inner ℝ a (((dualVector_b L b n : dualLattice L) : V)))
  have hxval : (torusPeriodisation b f) x = ∑' v : L, f (a + (v : V)) := by
    rw [hx]
    rw [torusPeriodisation_coe b f ((b.ofZLatticeBasis ℝ L).repr a)]
    have hsymm : (b.ofZLatticeBasis ℝ L).equivFun.symm ((b.ofZLatticeBasis ℝ L).repr a) = a := by
      rw [← Basis.equivFun_apply]
      exact LinearEquiv.symm_apply_apply _ _
    rw [hsymm]
    rfl
  have hnorm : Summable (fun w : dualLattice L => ‖(𝓕 (f : V → ℂ)) (w : V)‖) := by
    have h := summable_norm_fourier_schwartz_translate L f 0
    simpa using h
  have hcov : Summable (fun w : dualLattice L =>
      (ZLattice.covolume L volume : ℂ)⁻¹ * (𝓕 (f : V → ℂ)) (w : V)) :=
    (Summable.of_norm hnorm).mul_left _
  have hreindex_norm : Summable (fun n : ι → ℤ =>
      ‖(𝓕 (f : V → ℂ)) (((dualVector_b L b n : dualLattice L) : V))‖) := by
    refine (Function.Injective.summable_iff (dualVector_b L b).injective ?_).mpr hnorm
    intro x hx
    exact absurd (Set.mem_range.mpr ((dualVector_b L b).surjective x)) hx
  have hreindex_c : Summable (fun n : ι → ℤ =>
      (𝓕 (f : V → ℂ)) (((dualVector_b L b n : dualLattice L) : V))) :=
    Summable.of_norm hreindex_norm
  have hreindex : Summable (fun n : ι → ℤ =>
      (ZLattice.covolume L volume : ℂ)⁻¹ *
        (𝓕 (f : V → ℂ)) (((dualVector_b L b n : dualLattice L) : V))) :=
    hreindex_c.mul_left _
  have hsumm : Summable (UnitAddTorus.mFourierCoeff (torusPeriodisation b f : UnitAddTorus ι → ℂ)) :=
    hreindex.congr (fun n => (torusPeriodisation_mFourierCoeff L b f n).symm)
  have hs := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsumm x
  have hterm : ∀ n : ι → ℤ,
      UnitAddTorus.mFourierCoeff (torusPeriodisation b f : UnitAddTorus ι → ℂ) n •
          UnitAddTorus.mFourier n x
      = (ZLattice.covolume L volume : ℂ)⁻¹ *
        (𝐞 (inner ℝ a (((dualVector_b L b n : dualLattice L) : V))) •
          (𝓕 (f : V → ℂ)) (((dualVector_b L b n : dualLattice L) : V))) := by
    intro n
    rw [torusPeriodisation_mFourierCoeff L b f n, hchar n, smul_eq_mul, Circle.smul_def]
    ring
  rw [← hxval, ← hs.tsum_eq]
  rw [tsum_congr hterm]
  rw [tsum_mul_left]
  congr 1
  exact Equiv.tsum_eq e
    (fun w : dualLattice L => 𝐞 (inner ℝ a (w : V)) • (𝓕 (f : V → ℂ)) (w : V))

end DedekindZetaZeroFree.PoissonArch

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Poisson.Lattices.TranslationAndModulation
section






noncomputable section
open scoped FourierTransform SchwartzMap
open MeasureTheory

namespace DedekindZetaZeroFree.PoissonArch

theorem temperateGrowth_fourierChar_inner
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (b : V) :
    (fun x : V => (𝐞 (inner ℝ x b) : ℂ)).HasTemperateGrowth := by
  have h1 : (fun y : ℝ => Complex.exp (y * Complex.I)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_exp_mul_I
  have h2 : (fun x : V => (2 * Real.pi * inner ℝ x b : ℝ)).HasTemperateGrowth := by fun_prop
  have h3 := h1.comp h2
  convert h3 using 1
  ext x
  rw [Function.comp_apply, Real.fourierChar_apply]

theorem fourier_smul_fourierChar
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (f : 𝓢(V, ℂ)) (b : V) :
    ∀ w : V, 𝓕 ((SchwartzMap.smulLeftCLM ℂ (fun x : V => (𝐞 (inner ℝ x b) : ℂ)) f :
        V → ℂ)) w = 𝓕 (f : V → ℂ) (w - b) := by
  have hb := temperateGrowth_fourierChar_inner (V := V) b
  intro w
  rw [Real.fourier_eq, Real.fourier_eq]
  apply integral_congr_ae
  filter_upwards with v
  have hgv : (SchwartzMap.smulLeftCLM ℂ (fun x : V => (𝐞 (inner ℝ x b) : ℂ)) f : V → ℂ) v
      = (𝐞 (inner ℝ v b) : ℂ) • (f : V → ℂ) v :=
    SchwartzMap.smulLeftCLM_apply_apply hb f v
  rw [hgv]
  rw [Circle.smul_def, smul_smul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul]
  congr 1
  rw [inner_sub_right]
  ring_nf

theorem summable_norm_modulated_schwartz_translate
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (f : 𝓢(V, ℂ)) (a b : V) :
    Summable (fun v : L =>
      ‖𝐞 (inner ℝ (a + (v : V)) b) • f (a + (v : V))‖) := by
  simpa using summable_norm_schwartz_translate L f a

theorem summable_norm_shifted_fourier_schwartz_dual_lattice
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (f : 𝓢(V, ℂ)) (a b : V) :
    Summable (fun w : dualLattice L =>
      ‖𝐞 (inner ℝ a (w : V)) • (𝓕 (f : V → ℂ)) ((w : V) - b)‖) := by
  have h := summable_norm_fourier_schwartz_translate L f (-b)
  simpa only [Circle.norm_smul, neg_add_eq_sub] using h

theorem poisson_shift_modulation
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (f : 𝓢(V, ℂ)) (a b : V) :
    (∑' v : L, 𝐞 (inner ℝ (a + (v : V)) b) • f (a + (v : V))) =
      (ZLattice.covolume L volume : ℂ)⁻¹ *
        ∑' w : dualLattice L,
          𝐞 (inner ℝ a (w : V)) • (𝓕 (f : V → ℂ)) ((w : V) - b) := by
  have hb := temperateGrowth_fourierChar_inner (V := V) b
  set g := SchwartzMap.smulLeftCLM ℂ (fun x : V => (𝐞 (inner ℝ x b) : ℂ)) f with hg
  trans ∑' v : L, g (a + (v : V))
  · apply tsum_congr
    intro v
    exact (SchwartzMap.smulLeftCLM_apply_apply hb f (a + (v : V))).symm
  · rw [poisson_summation_lattice_shift L g a]
    congr 1
    apply tsum_congr
    intro w
    rw [fourier_smul_fourierChar f b (w : V)]

end DedekindZetaZeroFree.PoissonArch

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Poisson.Lattices.EuclideanSummation
section






noncomputable section
open scoped FourierTransform SchwartzMap
open MeasureTheory

namespace DedekindZetaZeroFree.PoissonArch

theorem summable_norm_poisson_lattice_shift_modulation
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (f : 𝓢(V, ℂ)) (a b : V) :
    Summable (fun v : L =>
      ‖𝐞 (inner ℝ (a + (v : V)) b) • f (a + (v : V))‖) ∧
    Summable (fun w : dualLattice L =>
      ‖𝐞 (inner ℝ a (w : V)) • (𝓕 (f : V → ℂ)) ((w : V) - b)‖) := by
  exact ⟨summable_norm_modulated_schwartz_translate L f a b,
    summable_norm_shifted_fourier_schwartz_dual_lattice L f a b⟩

theorem poisson_summation_lattice_shift_modulation
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (f : 𝓢(V, ℂ)) (a b : V) :
    (∑' v : L, 𝐞 (inner ℝ (a + (v : V)) b) • f (a + (v : V))) =
      (ZLattice.covolume L volume : ℂ)⁻¹ *
        ∑' w : dualLattice L,
          𝐞 (inner ℝ a (w : V)) • (𝓕 (f : V → ℂ)) ((w : V) - b) := by
  exact poisson_shift_modulation L f a b

end DedekindZetaZeroFree.PoissonArch

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Schwartz.LatticeDecay
section







noncomputable section

open Module

namespace DedekindZetaZeroFree

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def schwartzLatticeTranslate (L : Submodule ℤ E) (f : SchwartzMap E ℂ)
    (ℓ : L) : C(E, ℂ) :=
  ⟨fun x => f (x + (ℓ : E)),
    f.continuous.comp (continuous_id.add continuous_const)⟩

theorem schwartzLatticeDecay (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (f : SchwartzMap E ℂ)
    (C : TopologicalSpace.Compacts E) :
    Summable (fun ℓ : L => ‖(schwartzLatticeTranslate L f ℓ).restrict C‖) := by
  classical
  let k := Module.finrank ℤ L + 1
  obtain ⟨D, hD, hdecay⟩ := f.decay k 0
  have hdecay' (y : E) : ‖y‖ ^ k * ‖f y‖ ≤ D := by
    simpa only [norm_iteratedFDeriv_zero] using hdecay y
  let R := ‖(ContinuousMap.id E).restrict C‖
  have hR : 0 ≤ R := norm_nonneg _
  have hx (x : C) : ‖(x : E)‖ ≤ R :=
    ContinuousMap.norm_coe_le_norm ((ContinuousMap.id E).restrict C) x
  have hfinite : {ℓ : L | ‖(ℓ : E)‖ ≤ 2 * R + 1}.Finite := by
    have hclosed : IsClosed (L : Set E) := L.toAddSubgroup.isClosed_of_discreteTopology
    have hf := (Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      (Metric.isBounded_closedBall (x := (0 : E)) (r := 2 * R + 1)) hclosed).preimage_embedding
        (Function.Embedding.subtype (fun x : E => x ∈ L))
    convert hf using 1
    ext ℓ
    simp [Metric.mem_closedBall, dist_zero_right]
  have hbase := ZLattice.summable_norm_pow_inv L k (by dsimp [k]; omega)
  refine (hbase.mul_left (D * 2 ^ k)).of_norm_bounded_eventually ?_
  refine hfinite.subset ?_
  intro ℓ hℓ
  by_contra hnot
  have hl : 2 * R + 1 < ‖(ℓ : E)‖ := lt_of_not_ge hnot
  have hlpos : 0 < ‖(ℓ : E)‖ := by linarith
  have hbound : ‖(schwartzLatticeTranslate L f ℓ).restrict C‖ ≤
      D * 2 ^ k * (‖(ℓ : E)‖⁻¹ ^ k) := by
    apply (ContinuousMap.norm_le _ (by positivity)).2
    intro x
    change ‖f ((x : E) + (ℓ : E))‖ ≤ _
    have hnorm : ‖(ℓ : E)‖ ≤ 2 * ‖(x : E) + (ℓ : E)‖ := by
      have ht := norm_add_le (-(x : E)) ((x : E) + (ℓ : E))
      simp only [neg_add_cancel_left, norm_neg] at ht
      have := hx x
      linarith
    have hpow : ‖(ℓ : E)‖ ^ k ≤ 2 ^ k * ‖(x : E) + (ℓ : E)‖ ^ k := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hnorm k
    have hh := mul_le_mul_of_nonneg_right hpow (norm_nonneg (f ((x : E) + (ℓ : E))))
    have hh' := mul_le_mul_of_nonneg_left (hdecay' ((x : E) + (ℓ : E)))
      (show (0 : ℝ) ≤ 2 ^ k by positivity)
    have hprod : ‖(ℓ : E)‖ ^ k * ‖f ((x : E) + (ℓ : E))‖ ≤ D * 2 ^ k := by
      calc
        _ ≤ (2 ^ k * ‖(x : E) + (ℓ : E)‖ ^ k) * ‖f ((x : E) + (ℓ : E))‖ := hh
        _ ≤ D * 2 ^ k := by nlinarith [hh']
    calc
      ‖f ((x : E) + (ℓ : E))‖ =
          (‖(ℓ : E)‖ ^ k * ‖f ((x : E) + (ℓ : E))‖) * (‖(ℓ : E)‖⁻¹ ^ k) := by
            rw [inv_pow]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hprod (by positivity)
  apply hℓ
  change ‖‖(schwartzLatticeTranslate L f ℓ).restrict C‖‖ ≤ D * 2 ^ k * ‖ℓ‖⁻¹ ^ k
  simpa only [Real.norm_of_nonneg (norm_nonneg _), Submodule.norm_coe] using hbound

theorem schwartzLatticeDecay_pointwise (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (f : SchwartzMap E ℂ) (z : E) :
    Summable (fun ℓ : L => ‖f (z + (ℓ : E))‖) := by
  let C : TopologicalSpace.Compacts E := ⟨{z}, isCompact_singleton⟩
  apply (schwartzLatticeDecay L f C).of_norm_bounded
  intro ℓ
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact ContinuousMap.norm_coe_le_norm ((schwartzLatticeTranslate L f ℓ).restrict C)
    ⟨z, Set.mem_singleton z⟩

variable {ι : Type*} [Fintype ι]

def coordinateSchwartzTranslate (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (b : Basis ι ℤ L)
    (f : SchwartzMap E ℂ) (n : ι → ℤ) : C(ι → ℝ, ℂ) := by
  let B := LinearEquiv.toContinuousLinearEquiv
    (b.ofZLatticeBasis ℝ L).equivFun.symm
  exact ⟨fun x => f (B (x + fun i => (n i : ℝ))),
    f.continuous.comp (B.continuous.comp (continuous_id.add continuous_const))⟩

theorem schwartzLatticeDecay_coordinates (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (b : Basis ι ℤ L)
    (f : SchwartzMap E ℂ) (C : TopologicalSpace.Compacts (ι → ℝ)) :
    Summable (fun n : ι → ℤ => ‖(coordinateSchwartzTranslate L b f n).restrict C‖) := by
  classical
  let B := LinearEquiv.toContinuousLinearEquiv
    (b.ofZLatticeBasis ℝ L).equivFun.symm
  let K : TopologicalSpace.Compacts E := C.map B B.continuous
  have hcast (n : ι → ℤ) : B (fun i => (n i : ℝ)) = (b.equivFun.symm n : E) := by
    apply (b.ofZLatticeBasis ℝ L).equivFun.injective
    ext i
    change (b.ofZLatticeBasis ℝ L).equivFun
      ((b.ofZLatticeBasis ℝ L).equivFun.symm (fun i => (n i : ℝ))) i = _
    rw [LinearEquiv.apply_symm_apply]
    change (n i : ℝ) = (b.ofZLatticeBasis ℝ L).repr (b.equivFun.symm n) i
    rw [Basis.ofZLatticeBasis_repr_apply]
    change (n i : ℝ) = ((b.equivFun (b.equivFun.symm n)) i : ℝ)
    rw [LinearEquiv.apply_symm_apply]
  have hs := (Equiv.summable_iff (e := b.equivFun.toEquiv.symm)).mpr
    (schwartzLatticeDecay L f K)
  apply hs.of_norm_bounded
  intro n
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
  intro x
  have hx : B (x : ι → ℝ) ∈ (K : Set E) :=
    ⟨(x : ι → ℝ), x.property, rfl⟩
  have ht := ContinuousMap.norm_coe_le_norm
    ((schwartzLatticeTranslate L f (b.equivFun.symm n)).restrict K) ⟨B x, hx⟩
  change ‖f (B ((x : ι → ℝ) + fun i => (n i : ℝ)))‖ ≤ _
  rw [map_add, hcast]
  exact ht

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Fourier.AffineCovariance
section







noncomputable section

open MeasureTheory
open scoped FourierTransform

namespace DedekindZetaZeroFree.AbelianQuotient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def affineSchwartz (f : SchwartzMap E ℂ) (A : E ≃L[ℝ] E) (z : E) :
    SchwartzMap E ℂ :=
  SchwartzMap.compCLMOfAntilipschitz ℂ
    ((Function.HasTemperateGrowth.const z).add Function.HasTemperateGrowth.id')
    (IsometryEquiv.addLeft z).isometry.antilipschitz
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A f)

@[simp] theorem affineSchwartz_apply (f : SchwartzMap E ℂ)
    (A : E ≃L[ℝ] E) (z x : E) :
    affineSchwartz f A z x = f (A (z + x)) := rfl

private theorem affineFourier_linear_covariance (f : SchwartzMap E ℂ) (A : E ≃L[ℝ] E) (ξ : E) :
    FourierTransform.fourier ((f : E → ℂ) ∘ A) ξ =
      ((|LinearMap.det A.toLinearEquiv.toLinearMap| : ℝ) : ℂ)⁻¹ *
      (FourierTransform.fourier f) (A.symm.toContinuousLinearMap.adjoint ξ) := by
  have hm : Measure.map A volume =
      ENNReal.ofReal |(LinearMap.det A.toLinearEquiv.toLinearMap)⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume A.toLinearEquiv.isUnit_det'.ne_zero
  have hi := A.toHomeomorph.measurableEmbedding.integral_map
    (fun y : E ↦ Real.fourierChar (-inner ℝ y (A.symm.toContinuousLinearMap.adjoint ξ)) • f y)
    (μ := volume)
  change (∫ y : E, Real.fourierChar (-inner ℝ y (A.symm.toContinuousLinearMap.adjoint ξ)) • f y ∂Measure.map A volume) =
    ∫ x : E, Real.fourierChar (-inner ℝ (A x) (A.symm.toContinuousLinearMap.adjoint ξ)) • f (A x) at hi
  rw [hm, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _)] at hi
  simp only [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply] at hi
  rw [SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
  simp only [Function.comp_apply]
  rw [← hi]
  simp only [abs_inv, Complex.real_smul, Complex.ofReal_inv,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearEquiv.coe_coe]

theorem affineFourierCovariance (f : SchwartzMap E ℂ)
    (A : E ≃L[ℝ] E) (z ξ : E) :
    (FourierTransform.fourier (affineSchwartz f A z)) ξ =
      Complex.exp (2 * Real.pi * Complex.I * (inner ℝ ξ z : ℂ)) *
      ((|LinearMap.det A.toLinearEquiv.toLinearMap| : ℝ) : ℂ)⁻¹ *
      (FourierTransform.fourier f) (A.symm.toContinuousLinearMap.adjoint ξ) := by
  rw [SchwartzMap.fourier_coe]
  have ht := congrFun (VectorFourier.fourierIntegral_comp_add_right
    Real.fourierChar volume (innerₗ E) ((f : E → ℂ) ∘ A) z) ξ
  change FourierTransform.fourier (((f : E → ℂ) ∘ A) ∘ (fun x : E ↦ x + z)) ξ =
    Real.fourierChar (inner ℝ z ξ) • FourierTransform.fourier ((f : E → ℂ) ∘ A) ξ at ht
  have hc : (affineSchwartz f A z : E → ℂ) =
      ((f : E → ℂ) ∘ A) ∘ (fun x : E ↦ x + z) := by
    ext x
    simp only [affineSchwartz_apply, Function.comp_apply, add_comm]
  rw [hc, ht, affineFourier_linear_covariance]
  simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
  rw [real_inner_comm z ξ]
  push_cast
  rw [show (2 * (Real.pi : ℂ) * (inner ℝ z ξ : ℂ) * Complex.I) =
    (2 * (Real.pi : ℂ) * Complex.I * (inner ℝ z ξ : ℂ)) by ring]
  simp only [mul_assoc]

end DedekindZetaZeroFree.AbelianQuotient

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Schwartz.UniformGaussianTail
section






namespace DedekindZetaZeroFree

theorem thetaUniformGaussianTail
    {ι : Type*} [Countable ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} (x : ι → E) (S : Set H) (F : ℝ → H → ι → ℂ)
    (P c p η : ℝ) (hP : 0 < P) (hc : 0 < c) (hp : 0 < p) (hη : 0 < η)
    (hgap : ∀ i, η ≤ ‖x i‖)
    (hsum : Summable (fun i => Real.exp (-(c / 2) * ‖x i‖ ^ 2)))
    (hbound : ∀ t : ℝ, 1 ≤ t → ∀ h ∈ S, ∀ i,
      ‖F t h i‖ ≤ P * Real.exp (-c * t ^ p * ‖x i‖ ^ 2)) :
    ∃ A : ℝ, 0 < A ∧ ∀ t : ℝ, 1 ≤ t → ∀ h ∈ S,
      Summable (F t h) ∧
        ‖∑' i, F t h i‖ ≤ A * Real.exp (-(c * η ^ 2 / 2) * t ^ p) := by
  set G : ι → ℝ := fun i => Real.exp (-(c / 2) * ‖x i‖ ^ 2) with hG
  have hGsum : Summable G := by simpa only [hG] using hsum
  have hGnonneg : ∀ i, 0 ≤ G i := fun i => by rw [hG]; exact Real.exp_nonneg _
  have hGtsum : 0 ≤ ∑' i, G i := tsum_nonneg hGnonneg
  have hc2 : 0 ≤ c / 2 := by positivity
  refine ⟨P * (1 + ∑' i, G i), mul_pos hP (by linarith), ?_⟩
  intro t ht h hh
  have htp : 1 ≤ t ^ p := Real.one_le_rpow ht hp.le
  set E' : ℝ := Real.exp (-(c * η ^ 2 / 2) * t ^ p) with hE'
  have hE'pos : 0 < E' := Real.exp_pos _
  have hpoint : ∀ i, ‖F t h i‖ ≤ (P * E') * G i := by
    intro i
    have hxnonneg : 0 ≤ ‖x i‖ := norm_nonneg _
    have hη2 : η ^ 2 ≤ ‖x i‖ ^ 2 := by nlinarith [hη.le, hgap i, hxnonneg]
    have hexp_eq : Real.exp (-c * t ^ p * ‖x i‖ ^ 2)
        = Real.exp (-(c / 2) * t ^ p * ‖x i‖ ^ 2)
          * Real.exp (-(c / 2) * t ^ p * ‖x i‖ ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hle1 : Real.exp (-(c / 2) * t ^ p * ‖x i‖ ^ 2) ≤ E' := by
      rw [hE', Real.exp_le_exp]
      have hmul : (c / 2) * t ^ p * η ^ 2 ≤ (c / 2) * t ^ p * ‖x i‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hη2 (by positivity)
      have heq : (c * η ^ 2 / 2) * t ^ p = (c / 2) * t ^ p * η ^ 2 := by ring
      linarith [hmul, heq]
    have hle2 : Real.exp (-(c / 2) * t ^ p * ‖x i‖ ^ 2) ≤ G i := by
      rw [hG, Real.exp_le_exp]
      have hA : 0 ≤ (c / 2) * ‖x i‖ ^ 2 := mul_nonneg hc2 (sq_nonneg _)
      have h1 : (c / 2) * ‖x i‖ ^ 2 * (t ^ p - 1) ≥ 0 :=
        mul_nonneg hA (by linarith)
      nlinarith [h1]
    have hprod : Real.exp (-c * t ^ p * ‖x i‖ ^ 2) ≤ E' * G i := by
      rw [hexp_eq]
      exact mul_le_mul hle1 hle2 (Real.exp_nonneg _) hE'pos.le
    calc ‖F t h i‖ ≤ P * Real.exp (-c * t ^ p * ‖x i‖ ^ 2) := hbound t ht h hh i
      _ ≤ P * (E' * G i) := mul_le_mul_of_nonneg_left hprod hP.le
      _ = (P * E') * G i := by ring
  have hsumPE : Summable (fun i => (P * E') * G i) := hGsum.mul_left (P * E')
  have hnormsum : Summable (fun i => ‖F t h i‖) :=
    Summable.of_norm_bounded hsumPE fun i => by simpa using hpoint i
  have hFsum : Summable (F t h) := hnormsum.of_norm
  refine ⟨hFsum, ?_⟩
  have step1 : ‖∑' i, F t h i‖ ≤ ∑' i, ‖F t h i‖ := norm_tsum_le_tsum_norm hnormsum
  have step2 : ∑' i, ‖F t h i‖ ≤ ∑' i, (P * E') * G i :=
    hnormsum.tsum_le_tsum hpoint hsumPE
  have step3 : ∑' i, (P * E') * G i = (P * E') * ∑' i, G i := tsum_mul_left
  have step4 : (P * E') * ∑' i, G i ≤ (P * (1 + ∑' i, G i)) * E' := by
    have hPE : 0 ≤ P * E' := mul_nonneg hP.le hE'pos.le
    nlinarith [hPE]
  calc ‖∑' i, F t h i‖ ≤ ∑' i, ‖F t h i‖ := step1
    _ ≤ ∑' i, (P * E') * G i := step2
    _ = (P * E') * ∑' i, G i := step3
    _ ≤ (P * (1 + ∑' i, G i)) * E' := step4
    _ = (P * (1 + ∑' i, G i)) * Real.exp (-(c * η ^ 2 / 2) * t ^ p) := by rw [hE']

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Fourier.FiniteRings.Orthogonality
section






namespace DedekindZetaZeroFree.Hecke

noncomputable section

open scoped BigOperators Classical

variable {R : Type*} [CommRing R] [Fintype R] [hR : Nontrivial R]

def IsPrimitiveRingAddChar (e : AddChar R ℂ) : Prop :=
  ∀ J : Ideal R, (∀ x ∈ J, e x = 1) → J = ⊥

def finiteRingFourier (e : AddChar R ℂ) (f : R → ℂ) (k : R) : ℂ :=
  ∑ x : R, f x * e (k * x)

include hR in

theorem finiteRingFourier_orthogonality (e : AddChar R ℂ)
    (he : IsPrimitiveRingAddChar e) (y : R) :
    ∑ k : R, e (k * y) = if y = 0 then (Fintype.card R : ℂ) else 0 := by
  by_cases hy : y = 0
  · simp [hy]
  · rw [if_neg hy]
    have hn : e.mulShift y ≠ 1 := by
      intro h
      have hJ : Ideal.span ({y} : Set R) = ⊥ := he _ (by
        intro x hx
        obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx
        have ha := congrArg (fun c : AddChar R ℂ => c a) h
        simpa [AddChar.mulShift_apply, mul_comm] using ha)
      have hyJ := Ideal.mem_span_singleton_self y
      rw [hJ, Ideal.mem_bot] at hyJ
      exact hy hyJ
    simpa [AddChar.mulShift_apply, mul_comm] using
      (AddChar.sum_eq_zero_of_ne_one hn)

include hR in

theorem finiteRingFourier_parseval (e : AddChar R ℂ)
    (he : IsPrimitiveRingAddChar e) (f : R → ℂ) :
    ∑ k : R, ‖finiteRingFourier e f k‖ ^ 2 =
      (Fintype.card R : ℝ) * ∑ x : R, ‖f x‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj']
  calc
    ∑ k : R, finiteRingFourier e f k * starRingEnd ℂ (finiteRingFourier e f k) =
        ∑ k : R, ∑ x : R, ∑ z : R,
          (f x * starRingEnd ℂ (f z)) * e (k * (x - z)) := by
      simp only [finiteRingFourier, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro z hz
      calc
        (f x * e (k * x)) * (starRingEnd ℂ (f z) * starRingEnd ℂ (e (k * z))) =
            (f x * starRingEnd ℂ (f z)) * (e (k * x) * starRingEnd ℂ (e (k * z))) := by ring
        _ = _ := by
          rw [← e.map_neg_eq_conj, ← e.map_add_eq_mul]
          congr 2
          ring
    _ = ∑ x : R, ∑ z : R, ∑ k : R,
          (f x * starRingEnd ℂ (f z)) * e (k * (x - z)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.sum_comm]
    _ = ∑ x : R, ∑ z : R, (f x * starRingEnd ℂ (f z)) *
          (if x - z = 0 then (Fintype.card R : ℂ) else 0) := by
      simp_rw [← Finset.mul_sum, finiteRingFourier_orthogonality e he]
    _ = (Fintype.card R : ℂ) * ∑ x : R, f x * starRingEnd ℂ (f x) := by
      simp [sub_eq_zero, Finset.mul_sum, mul_comm]

end

end DedekindZetaZeroFree.Hecke

end
