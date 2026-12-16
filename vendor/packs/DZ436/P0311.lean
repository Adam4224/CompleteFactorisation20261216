-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
public import DZ436.P0219
public import DZ436.P0249
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.Complex
public import Mathlib.MeasureTheory.Group.GeometryOfNumbers
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
public import Mathlib.Order.Filter.AtTopBot.Finset

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Adeles.Approximation.FiniteDenominatorClearing
section






namespace DedekindZetaZeroFree
open IsDedekindDomain

set_option backward.isDefEq.respectTransparency false in

theorem finiteAdele_exists_integral_denominator
    (F : Type*) [Field F] [NumberField F]
    (z : FiniteAdeleRing (NumberField.RingOfIntegers F) F) :
    ∃ d : NumberField.RingOfIntegers F, d ≠ 0 ∧
      ∀ v : HeightOneSpectrum (NumberField.RingOfIntegers F),
        (algebraMap (NumberField.RingOfIntegers F)
          (FiniteAdeleRing (NumberField.RingOfIntegers F) F) d * z) v ∈
          v.adicCompletionIntegers F := by
  classical
  let R := NumberField.RingOfIntegers F
  have hfinite : {v : HeightOneSpectrum R | z v ∉ v.adicCompletionIntegers F}.Finite :=
    z.cofinite_mem_adicCompletionIntegers
  let T := hfinite.toFinset
  have hclear : ∀ s : Finset (HeightOneSpectrum R),
      ∃ d : R, d ≠ 0 ∧ ∀ v ∈ s,
        algebraMap R (v.adicCompletion F) d * z v ∈ v.adicCompletionIntegers F := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_ne_zero, by simp⟩
    | @insert v s hv ih =>
      obtain ⟨d, hd, hds⟩ := ih
      obtain ⟨b, hb, hzb⟩ :=
        HeightOneSpectrum.adicCompletion.mul_nonZeroDivisor_mem_adicCompletionIntegers v (z v)
      refine ⟨b * d, mul_ne_zero (nonZeroDivisors.ne_zero hb) hd, ?_⟩
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · have hi := (w.adicCompletionIntegers F).toSubring.mul_mem
          (w.coe_mem_adicCompletionIntegers (K := F) d) hzb
        simpa only [Algebra.cast, map_mul, mul_comm, mul_left_comm, mul_assoc,
          ValuationSubring.mem_toSubring] using hi
      · have hi := (w.adicCompletionIntegers F).mul_mem _ _
          (w.coe_mem_adicCompletionIntegers (K := F) b) (hds w hw)
        simpa only [Algebra.cast, map_mul, mul_assoc] using hi
  obtain ⟨d, hd, hds⟩ := hclear T
  refine ⟨d, hd, ?_⟩
  intro v
  change algebraMap R (v.adicCompletion F) d * z v ∈ v.adicCompletionIntegers F
  by_cases hv : v ∈ T
  · exact hds v hv
  · have hz : z v ∈ v.adicCompletionIntegers F := by
      by_contra hn
      exact hv (hfinite.mem_toFinset.mpr hn)
    exact (v.adicCompletionIntegers F).mul_mem _ _
      (v.coe_mem_adicCompletionIntegers (K := F) d) hz

theorem finiteAdele_exists_integral_denominator_mem_range
    (F : Type*) [Field F] [NumberField F]
    (z : FiniteAdeleRing (NumberField.RingOfIntegers F) F) :
    ∃ d : NumberField.RingOfIntegers F, d ≠ 0 ∧
      algebraMap (NumberField.RingOfIntegers F)
          (FiniteAdeleRing (NumberField.RingOfIntegers F) F) d * z ∈
        Set.range (RestrictedProduct.structureMap
          (fun v : HeightOneSpectrum (NumberField.RingOfIntegers F) => v.adicCompletion F)
          (fun v : HeightOneSpectrum (NumberField.RingOfIntegers F) => v.adicCompletionIntegers F)
          Filter.cofinite) := by
  obtain ⟨d, hd, hcoords⟩ := finiteAdele_exists_integral_denominator F z
  refine ⟨d, hd, ?_⟩
  rw [RestrictedProduct.range_structureMap]
  exact hcoords
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Adeles.Approximation.IntegralProductCRTDensity
section






namespace DedekindZetaZeroFree
open IsDedekindDomain

noncomputable def ringOfIntegers_integralDiagonal
    (F : Type*) [Field F] [NumberField F] :
    NumberField.RingOfIntegers F →
      ((v : HeightOneSpectrum (NumberField.RingOfIntegers F)) → v.adicCompletionIntegers F) :=
  fun a v => algebraMap (NumberField.RingOfIntegers F) (v.adicCompletionIntegers F) a

private theorem integral_congruence_neighborhood
    (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (NumberField.RingOfIntegers F))
    (U : Set (v.adicCompletionIntegers F)) (hU : IsOpen U)
    (x : v.adicCompletionIntegers F) (hx : x ∈ U) :
    ∃ (a : NumberField.RingOfIntegers F) (n : ℕ),
      ∀ b : NumberField.RingOfIntegers F, b - a ∈ v.asIdeal ^ n →
        algebraMap (NumberField.RingOfIntegers F) (v.adicCompletionIntegers F) b ∈ U := by
  obtain ⟨a, ha⟩ := (denseRange_ringOfIntegers_adicCompletionIntegers F v).mem_nhds
    (hU.mem_nhds hx)
  obtain ⟨u, hu, huU⟩ := (mem_nhds_subtype _
    (algebraMap (NumberField.RingOfIntegers F) (v.adicCompletionIntegers F) a) U).mp
      (hU.mem_nhds ha)
  obtain ⟨ε, hε⟩ := Valued.mem_nhds.mp hu
  let γ : (WithZero (Multiplicative ℤ))ˣ :=
    Units.map MonoidWithZeroHom.ValueGroup₀.embedding.toMonoidHom ε
  obtain ⟨n, hn⟩ := WithZero.exists_exp_neg_natCast_lt (Units.ne_zero γ)
  refine ⟨a, n, fun b hb => huU ?_⟩
  apply hε
  apply Valued.v.restrict_lt_iff_lt_embedding.mpr
  change Valued.v
    ((algebraMap (NumberField.RingOfIntegers F) (v.adicCompletion F) b) -
      (algebraMap (NumberField.RingOfIntegers F) (v.adicCompletion F) a)) < _
  rw [← map_sub]
  have heq : Valued.v ((algebraMap (NumberField.RingOfIntegers F)
      (v.adicCompletion F)) (b - a)) = v.intValuation (b - a) :=
    (v.valuedAdicCompletion_eq_valuation (K := F) (b - a)).trans
      (v.valuation_of_algebraMap (K := F) (b - a))
  rw [heq]
  exact ((v.intValuation_le_pow_iff_mem (b - a) n).mpr hb).trans_lt hn

theorem exists_ringOfIntegers_integralDiagonal_mem_finite_open
    (F : Type*) [Field F] [NumberField F]
    (T : Finset (HeightOneSpectrum (NumberField.RingOfIntegers F)))
    (x : (v : HeightOneSpectrum (NumberField.RingOfIntegers F)) → v.adicCompletionIntegers F)
    (U : (v : HeightOneSpectrum (NumberField.RingOfIntegers F)) →
      Set (v.adicCompletionIntegers F))
    (hU : ∀ v ∈ T, IsOpen (U v) ∧ x v ∈ U v) :
    ∃ a : NumberField.RingOfIntegers F,
      ∀ v ∈ T, algebraMap (NumberField.RingOfIntegers F)
        (v.adicCompletionIntegers F) a ∈ U v := by
  classical
  have hlocal (v : T) := integral_congruence_neighborhood F v (U v)
    (hU v v.property).1 (x v) (hU v v.property).2
  choose a n hn using hlocal
  let e (v : HeightOneSpectrum (NumberField.RingOfIntegers F)) : ℕ :=
    if hv : v ∈ T then n ⟨v, hv⟩ else 0
  obtain ⟨b, hb⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal
    (s := T) (fun v => v.asIdeal) e (fun v _ => v.prime)
    (fun v _ w _ hvw => HeightOneSpectrum.asIdeal_injective.ne hvw) a
  refine ⟨b, fun v hv => hn ⟨v, hv⟩ b ?_⟩
  simpa only [e, dif_pos hv] using hb v hv

theorem denseRange_ringOfIntegers_integralDiagonal
    (F : Type*) [Field F] [NumberField F] :
    DenseRange (ringOfIntegers_integralDiagonal F) := by
  intro x
  rw [mem_closure_iff]
  intro U hU hx
  obtain ⟨T, u, hu, huU⟩ := isOpen_pi_iff.mp hU x hx
  obtain ⟨a, ha⟩ := exists_ringOfIntegers_integralDiagonal_mem_finite_open F T x u hu
  exact ⟨ringOfIntegers_integralDiagonal F a, huU (fun v hv => ha v hv), ⟨a, rfl⟩⟩

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Adeles.Approximation.IntegralLocalCongruences
section







noncomputable section

namespace DedekindZetaZeroFree

open NumberField IsDedekindDomain

theorem sIntegral_crt
    (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F)))
    (y : (v : S) → v.val.adicCompletionIntegers F)
    (n : S → ℕ) :
    ∃ a : RingOfIntegers F, ∀ v : S,
      (Valued.v (y v - algebraMap F (v.val.adicCompletion F) (a : F)) :
        WithZero (Multiplicative ℤ)) ≤ WithZero.exp (-(n v : ℤ)) := by
  classical

  set x : (w : HeightOneSpectrum (𝓞 F)) → w.adicCompletionIntegers F :=
    fun w => if hw : w ∈ S then y ⟨w, hw⟩ else 0 with hx
  set m : HeightOneSpectrum (𝓞 F) → ℕ :=
    fun w => if hw : w ∈ S then n ⟨w, hw⟩ else 0 with hm

  set U : (w : HeightOneSpectrum (𝓞 F)) → Set (w.adicCompletionIntegers F) :=
    fun w => {z | ((z : w.adicCompletion F) -
      ((x w : w.adicCompletionIntegers F) : w.adicCompletion F)) ∈
        PoissonSLocalBalls.ball F w (m w)} with hU
  obtain ⟨a, ha⟩ := exists_ringOfIntegers_integralDiagonal_mem_finite_open F S x U
    (fun w _ => ⟨by
        have hcont : Continuous (fun z : w.adicCompletionIntegers F =>
            (z : w.adicCompletion F) -
              ((x w : w.adicCompletionIntegers F) : w.adicCompletion F)) :=
          continuous_subtype_val.sub continuous_const
        have hopen := (PoissonSLocalBalls.ball_isOpen F w (m w)).preimage hcont
        rw [hU]
        exact hopen
      , by
        rw [hU]
        simp only [Set.mem_setOf_eq, sub_self]
        exact (PoissonSLocalBalls.ball F w (m w)).zero_mem⟩)
  refine ⟨a, fun v => ?_⟩
  have hv := ha (v : HeightOneSpectrum (𝓞 F)) v.property
  rw [hU] at hv
  simp only [Set.mem_setOf_eq] at hv
  rw [PoissonSLocalBalls.mem_ball] at hv

  have hxv : x (v : HeightOneSpectrum (𝓞 F)) = y v := by
    rw [hx]
    simp only [dif_pos v.property]
  have hmv : m (v : HeightOneSpectrum (𝓞 F)) = n v := by
    rw [hm]
    simp only [dif_pos v.property]

  have hB : (algebraMap (𝓞 F) (v.val.adicCompletionIntegers F) a :
        v.val.adicCompletion F) =
      algebraMap F (v.val.adicCompletion F) (a : F) := by
    rw [HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply]
    exact congrFun (HeightOneSpectrum.algebraMap_adicCompletion (𝓞 F) F (S := 𝓞 F) v.val) a
  rw [hB, hxv, hmv] at hv
  rw [Valuation.map_sub_swap]
  exact hv

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Lattices.MinkowskiShortRowsAndIwasawaHeight
section










noncomputable section

open Module MeasureTheory

open scoped ENNReal

namespace DedekindZetaZeroFree

namespace CuspShortRows

abbrev Space (d : ℕ) := EuclideanSpace ℂ (Fin d × Fin 2)

end CuspShortRows

end DedekindZetaZeroFree

end

section

noncomputable section

open Module MeasureTheory
open scoped ENNReal

namespace DedekindZetaZeroFree
namespace CuspShortRows

def row (d : ℕ) (r : Space d) (i : Fin d) : Fin 2 → ℂ :=
  fun j => r (i, j)

def rowNormSq (d : ℕ) (r : Space d)
    (T : Fin d → Matrix.SpecialLinearGroup (Fin 2) ℂ) (i : Fin d) : ℝ :=
  ‖WithLp.toLp 2 (Matrix.vecMul (row d r i) (T i : Matrix (Fin 2) (Fin 2) ℂ))‖ ^ 2

def iwasawaMatrix (z : ℂ × ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((Real.sqrt z.2 : ℝ) : ℂ), z.1 / (Real.sqrt z.2 : ℝ);
      0, 1 / (Real.sqrt z.2 : ℝ)]

theorem iwasawaMatrix_det (z : ℂ × ℝ) (hz : 0 < z.2) :
    (iwasawaMatrix z).det = 1 := by
  have hs : (Real.sqrt z.2 : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr hz))
  simp [iwasawaMatrix, Matrix.det_fin_two, hs]

def iwasawa (z : ℂ × ℝ) (hz : 0 < z.2) :
    Matrix.SpecialLinearGroup (Fin 2) ℂ := ⟨iwasawaMatrix z, iwasawaMatrix_det z hz⟩

def height (d : ℕ) (r : Space d)
    (T : Fin d → Matrix.SpecialLinearGroup (Fin 2) ℂ) : ℝ :=
  (∏ i : Fin d, rowNormSq d r T i)⁻¹

private def linT (d : ℕ) (T : Fin d → Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    (Fin d × Fin 2 → ℂ) →ₗ[ℂ] (Fin d × Fin 2 → ℂ) where
  toFun r := fun ij => ∑ k, r (ij.1, k) * (T ij.1 : Matrix (Fin 2) (Fin 2) ℂ) k ij.2
  map_add' r s := by
    funext ij
    simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c r := by
    funext ij
    simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    ring

private def curT (d : ℕ) (T : Fin d → Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    (Fin d → Fin 2 → ℂ) →ₗ[ℂ] (Fin d → Fin 2 → ℂ) :=
  (LinearEquiv.curry ℂ ℂ (Fin d) (Fin 2)).conj (linT d T)

private theorem curT_eq (d : ℕ) (T : Fin d → Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    curT d T = LinearMap.pi
      (fun i => (Matrix.toLin' ((T i : Matrix (Fin 2) (Fin 2) ℂ).transpose)).comp
        (LinearMap.proj i)) := by
  apply LinearMap.ext
  intro r
  funext i j
  simp only [curT, LinearEquiv.conj_apply_apply, LinearEquiv.coe_curry, LinearEquiv.coe_curry_symm,
    LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply, linT,
    LinearMap.pi_apply, LinearMap.proj_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

private theorem det_curT (d : ℕ) (T : Fin d → Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    LinearMap.det (curT d T) = 1 := by
  rw [curT_eq, LinearMap.det_pi]
  simp [LinearMap.det_toLin', Matrix.det_transpose, Matrix.SpecialLinearGroup.det_coe]

private def transform (d : ℕ) (T : Fin d → Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    Space d →ₗ[ℂ] Space d :=
  (WithLp.linearEquiv 2 ℂ (Fin d × Fin 2 → ℂ)).symm.conj (linT d T)

private theorem transform_apply (d : ℕ) (T : Fin d → Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (r : Space d) :
    transform d T r = WithLp.toLp 2
      (fun ij => ∑ k, WithLp.ofLp r (ij.1, k) *
        (T ij.1 : Matrix (Fin 2) (Fin 2) ℂ) k ij.2) := rfl

private theorem transform_det (d : ℕ) (T : Fin d → Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    LinearMap.det (transform d T) = 1 := by
  have h1 : LinearMap.det
      ((WithLp.linearEquiv 2 ℂ (Fin d × Fin 2 → ℂ)).symm.conj (linT d T)) =
        LinearMap.det (linT d T) :=
    LinearMap.det_conj (linT d T) (WithLp.linearEquiv 2 ℂ (Fin d × Fin 2 → ℂ)).symm
  rw [transform, h1]
  exact (LinearMap.det_conj (linT d T) (LinearEquiv.curry ℂ ℂ (Fin d) (Fin 2))).symm.trans
    (det_curT d T)

private theorem transform_det_real (d : ℕ) (T : Fin d → Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    LinearMap.det ((transform d T).restrictScalars ℝ) = 1 := by
  rw [LinearMap.det_restrictScalars, transform_det]
  simp

private theorem sum_rowNormSq_eq (d : ℕ) (r : Space d)
    (T : Fin d → Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    ∑ i, rowNormSq d r T i = ‖transform d T r‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rowNormSq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [transform_apply, row, Matrix.vecMul, WithLp.ofLp_toLp]

private theorem rowNormSq_nonneg (d : ℕ) (r : Space d)
    (T : Fin d → Matrix.SpecialLinearGroup (Fin 2) ℂ) (i : Fin d) :
    0 ≤ rowNormSq d r T i := by
  rw [rowNormSq]; exact sq_nonneg _

private theorem prod_le_mean_pow {ι : Type*} [Fintype ι] [Nonempty ι] (z : ι → ℝ)
    (hz : ∀ i, 0 ≤ z i) :
    ∏ i, z i ≤ ((∑ i, z i) / (Fintype.card ι : ℝ)) ^ Fintype.card ι := by
  have hn : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hw : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ (1 / (Fintype.card ι : ℝ) : ℝ) :=
    fun i _ => by positivity
  have hw' : ∑ i ∈ (Finset.univ : Finset ι), (1 / (Fintype.card ι : ℝ) : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have key := Real.geom_mean_le_arith_mean_weighted (s := (Finset.univ : Finset ι))
    (fun _ : ι => (1 / (Fintype.card ι : ℝ) : ℝ)) z hw hw' (fun i _ => hz i)
  rw [Real.finsetProd_rpow (Finset.univ : Finset ι) z (fun i _ => hz i), ← Finset.mul_sum] at key
  have key2 : (∏ i, z i) ^ (1 / (Fintype.card ι : ℝ)) ≤ (∑ i, z i) / (Fintype.card ι : ℝ) := by
    simpa [div_eq_mul_inv, mul_comm] using key
  have hnn : 0 ≤ ∏ i, z i := Finset.prod_nonneg fun i _ => hz i
  have hstep : ((∏ i, z i) ^ (1 / (Fintype.card ι : ℝ))) ^ (Fintype.card ι : ℝ) ≤
      ((∑ i, z i) / (Fintype.card ι : ℝ)) ^ (Fintype.card ι : ℝ) :=
    Real.rpow_le_rpow (Real.rpow_nonneg hnn _) key2 (by positivity)
  simpa only [← Real.rpow_mul hnn, one_div_mul_cancel (ne_of_gt hn), Real.rpow_one,
    Real.rpow_natCast] using hstep

end CuspShortRows

theorem kp_cusp_minkowski_short_rows (d : ℕ) (hd : 1 ≤ d)
    (Λ : Submodule ℤ (CuspShortRows.Space d)) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] :
    ∃ C : ℝ, 0 < C ∧
      ∀ T : Fin d → Matrix.SpecialLinearGroup (Fin 2) ℂ,
        ∃ r : CuspShortRows.Space d, r ∈ Λ ∧ r ≠ 0 ∧
          (∑ i : Fin d, CuspShortRows.rowNormSq d r T i) ≤ C ∧
          (∏ i : Fin d, CuspShortRows.rowNormSq d r T i) ≤ (C / d) ^ d := by
  classical
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  haveI : Nontrivial (CuspShortRows.Space d) := inferInstance
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = Module.finrank ℝ (CuspShortRows.Space d) := ⟨_, rfl⟩
  have hn1 : 1 ≤ n := by rw [hn]; exact Module.finrank_pos
  obtain ⟨k, hk⟩ : ∃ k : ℝ,
      k = Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1) := ⟨_, rfl⟩
  have hkpos : 0 < k := by
    rw [hk]
    exact div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) n)
      (Real.Gamma_pos_of_pos (by positivity))

  let b := Module.Free.chooseBasis ℤ Λ
  let F := ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)
  have hF : IsAddFundamentalDomain Λ F volume := ZLattice.isAddFundamentalDomain b volume
  have hFfin : volume F ≠ ⊤ := by
    intro htop
    have hzero : volume.real F = 0 := by
      show (volume F).toReal = 0
      rw [htop]; simp
    rw [← ZLattice.covolume_eq_measure_fundamentalDomain Λ volume hF] at hzero
    exact ZLattice.covolume_ne_zero Λ volume hzero
  have hFvol : volume F = ENNReal.ofReal (volume.real F) :=
    (ENNReal.ofReal_toReal hFfin).symm

  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = max 1 (volume.real F * 2 ^ n / k + 1) := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by rw [hR]; exact le_max_left _ _
  have hRpos : 0 < R := lt_of_lt_of_le one_pos hR1
  have hRle : R ≤ R ^ n := by
    simpa using pow_le_pow_right₀ hR1 hn1
  have hRk : volume.real F * 2 ^ n < R ^ n * k := by
    have h1 : volume.real F * 2 ^ n / k + 1 ≤ R := by rw [hR]; exact le_max_right _ _
    have h2 : (volume.real F * 2 ^ n / k + 1) * k ≤ R * k :=
      mul_le_mul_of_nonneg_right h1 hkpos.le
    rw [add_mul, div_mul_cancel₀ _ hkpos.ne', one_mul] at h2
    have h3 : R * k ≤ R ^ n * k := mul_le_mul_of_nonneg_right hRle hkpos.le
    exact lt_of_lt_of_le (lt_add_of_pos_right _ hkpos) (le_trans h2 h3)
  have hball : volume (Metric.ball (0 : CuspShortRows.Space d) R) =
      ENNReal.ofReal (R ^ n * k) := by
    rw [InnerProductSpace.volume_ball]
    simp only [hn, hk]
    rw [← ENNReal.ofReal_pow hRpos.le, ← ENNReal.ofReal_mul (by positivity)]
  refine ⟨R ^ 2, by positivity, fun T => ?_⟩
  have hdet : LinearMap.det ((CuspShortRows.transform d T).restrictScalars ℝ) = 1 :=
    CuspShortRows.transform_det_real d T
  have hdetne : LinearMap.det ((CuspShortRows.transform d T).restrictScalars ℝ) ≠ 0 := by
    rw [hdet]; norm_num
  let s : Set (CuspShortRows.Space d) :=
    ((CuspShortRows.transform d T).restrictScalars ℝ) ⁻¹' Metric.ball 0 R
  have hconv : Convex ℝ s := (convex_ball (0 : CuspShortRows.Space d) R).linear_preimage _
  have hsymm : ∀ x ∈ s, -x ∈ s := by
    intro x hx
    simp only [s, Set.mem_preimage, Metric.mem_ball, dist_zero_right, map_neg, norm_neg] at hx ⊢
    exact hx
  have hvol : volume s = volume (Metric.ball (0 : CuspShortRows.Space d) R) := by
    rw [Measure.addHaar_preimage_linearMap volume hdetne, hdet]
    norm_num
  have hpow2 : ENNReal.ofReal ((2 : ℝ) ^ n) = (2 : ℝ≥0∞) ^ n := by
    rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  have hlt : volume F * 2 ^ Module.finrank ℝ (CuspShortRows.Space d) < volume s := by
    rw [← hn, hFvol, hvol, hball, ← hpow2, ← ENNReal.ofReal_mul (by positivity)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hRk
  haveI : Countable ↥(Λ.toAddSubgroup) := inferInstanceAs (Countable ↥Λ)
  obtain ⟨x, hx0, hxs⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (L := Λ.toAddSubgroup) (μ := volume) hF hsymm hconv hlt
  have hxs' : ‖(CuspShortRows.transform d T) (x : CuspShortRows.Space d)‖ < R := by
    simpa only [s, Set.mem_preimage, Metric.mem_ball, dist_zero_right,
      LinearMap.coe_restrictScalars] using hxs
  have hsum : (∑ i : Fin d, CuspShortRows.rowNormSq d (x : CuspShortRows.Space d) T i) ≤ R ^ 2 := by
    rw [CuspShortRows.sum_rowNormSq_eq]
    nlinarith [hxs', norm_nonneg ((CuspShortRows.transform d T) (x : CuspShortRows.Space d))]
  refine ⟨(x : CuspShortRows.Space d), x.2, ?_, hsum, ?_⟩
  · intro h
    exact hx0 (Subtype.ext h)
  · refine le_trans (CuspShortRows.prod_le_mean_pow (z := fun i =>
      CuspShortRows.rowNormSq d (x : CuspShortRows.Space d) T i)
      (fun i => CuspShortRows.rowNormSq_nonneg d _ T i)) ?_
    simp only [Fintype.card_fin]
    refine pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun i _ =>
      CuspShortRows.rowNormSq_nonneg d (x : CuspShortRows.Space d) T i)
      (Nat.cast_nonneg d)) ?_ d
    exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg d)

theorem kp_cusp_minkowski_iwasawa_height (d : ℕ) (hd : 1 ≤ d)
    (Λ : Submodule ℤ (CuspShortRows.Space d)) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ]
    (hnonzero : ∀ r : CuspShortRows.Space d, r ∈ Λ → r ≠ 0 →
      ∀ i : Fin d, CuspShortRows.row d r i ≠ 0) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (z : Fin d → ℂ × ℝ) (hz : ∀ i, 0 < (z i).2),
        ∃ r : CuspShortRows.Space d, r ∈ Λ ∧ r ≠ 0 ∧
          c ≤ CuspShortRows.height d r (fun i => CuspShortRows.iwasawa (z i) (hz i)) := by
  obtain ⟨C, hCpos, hC⟩ := kp_cusp_minkowski_short_rows d hd Λ
  refine ⟨(d / C) ^ d, by positivity, fun z hz => ?_⟩
  obtain ⟨r, hrΛ, hr0, hsum, hprod⟩ := hC fun i => CuspShortRows.iwasawa (z i) (hz i)
  refine ⟨r, hrΛ, hr0, ?_⟩
  have hrow : ∀ i : Fin d, CuspShortRows.row d r i ≠ 0 := hnonzero r hrΛ hr0
  have hpos : 0 < ∏ i : Fin d,
      CuspShortRows.rowNormSq d r (fun i => CuspShortRows.iwasawa (z i) (hz i)) i := by
    refine Finset.prod_pos fun i _ => ?_
    rw [CuspShortRows.rowNormSq]
    refine pow_pos (norm_pos_iff.mpr ?_) 2
    intro hzero
    have hdet : ((CuspShortRows.iwasawa (z i) (hz i) :
        Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det = 1 :=
      Matrix.SpecialLinearGroup.det_coe _
    have hsingle : Matrix.vecMul (CuspShortRows.row d r i)
        ((CuspShortRows.iwasawa (z i) (hz i) : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
      have := congrArg WithLp.ofLp hzero
      simpa [WithLp.ofLp_toLp] using this
    have hdet0 : ((CuspShortRows.iwasawa (z i) (hz i) :
        Matrix.SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det = 0 :=
      Matrix.exists_vecMul_eq_zero_iff.mp ⟨CuspShortRows.row d r i, hrow i, hsingle⟩
    rw [hdet] at hdet0
    exact one_ne_zero hdet0
  have hmain : ((C / d) ^ d)⁻¹ ≤ (∏ i : Fin d,
      CuspShortRows.rowNormSq d r (fun i => CuspShortRows.iwasawa (z i) (hz i)) i)⁻¹ :=
    inv_anti₀ hpos hprod
  have heq : ((C / d) ^ d)⁻¹ = (d / C) ^ d := by
    rw [← inv_pow, inv_div]
  rw [CuspShortRows.height, ← heq]
  exact hmain

end DedekindZetaZeroFree

end
end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.CuspEnds.CompactHeightBounds
section






open Topology
noncomputable section
namespace DedekindZetaZeroFree.KPRadialTail

theorem compact_embedding_height_bounds
    {Y B : Type*} [TopologicalSpace Y] [TopologicalSpace B]
    (T : ℝ) (e : Y × Set.Ioi T → B) (he : Topology.IsEmbedding e)
    (K : Set B) (hK : IsCompact K) (hKr : K ⊆ Set.range e) :
    ∃ a b : ℝ, T < a ∧
      ∀ z, e z ∈ K → a ≤ z.2.val ∧ z.2.val ≤ b := by
  have himage : e '' (e ⁻¹' K) = K := Set.image_preimage_eq_of_subset hKr
  have hc : IsCompact (e ⁻¹' K) := he.isCompact_iff.mpr (by rw [himage]; exact hK)
  have hcont : Continuous (fun z : Y × Set.Ioi T => z.2.val) :=
    continuous_subtype_val.comp continuous_snd
  by_cases hn : (e ⁻¹' K).Nonempty
  · obtain ⟨zmin, hzmin, hmin⟩ := hc.exists_isMinOn hn hcont.continuousOn
    obtain ⟨zmax, hzmax, hmax⟩ := hc.exists_isMaxOn hn hcont.continuousOn
    refine ⟨zmin.2.val, zmax.2.val, zmin.2.property, ?_⟩
    intro z hz
    exact ⟨hmin hz, hmax hz⟩
  · refine ⟨T + 1, T + 1, by linarith, ?_⟩
    intro z hz
    exact (hn ⟨z, hz⟩).elim

end DedekindZetaZeroFree.KPRadialTail

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Approximation.RestrictedProductTruncation
section







noncomputable section
open Filter Topology
namespace DedekindZetaZeroFree.WildRestrictedTruncation
variable {I : Type*} (G : I → Type*) [∀ i, Group (G i)]
  [∀ i, TopologicalSpace (G i)] (K : ∀ i, Subgroup (G i))
local instance : DecidableEq I := Classical.decEq _

abbrev Product := RestrictedProduct G (fun i ↦ (K i : Set (G i))) Filter.cofinite

def truncate (x : Product G K) (s : Finset I) : Product G K :=
  ⟨fun i ↦ if i ∈ s then x i else 1, by
    apply Filter.eventually_cofinite.mpr
    apply s.finite_toSet.subset
    intro i hi
    by_contra hn
    apply hi
    change (if i ∈ s then x i else 1) ∈ K i
    rw [ite_eq_right (show i ∉ s from hn)]
    exact (K i).one_mem⟩

theorem tendsto_truncate (x : Product G K) :
    Tendsto (truncate G K x) atTop (𝓝 x) := by
  let S : Set I := {i | x i ∈ K i}
  have hS : Filter.cofinite ≤ Filter.principal S := Filter.le_principal_iff.mpr x.property
  let y : RestrictedProduct G (fun i ↦ (K i : Set (G i))) (Filter.principal S) :=
    ⟨x, by exact Filter.eventually_principal.mpr (fun i hi ↦ hi)⟩
  let f (s : Finset I) :
      RestrictedProduct G (fun i ↦ (K i : Set (G i))) (Filter.principal S) :=
    ⟨truncate G K x s, by
      apply Filter.eventually_principal.mpr
      intro i hi
      change (if i ∈ s then x i else 1) ∈ K i
      split_ifs
      · exact hi
      · exact (K i).one_mem⟩
  have hf : Tendsto f atTop (𝓝 y) := by
    apply (RestrictedProduct.isEmbedding_coe_of_principal (R := G)
      (A := fun i ↦ (K i : Set (G i))) (S := S)).tendsto_nhds_iff.mpr
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({i} : Finset I)] with s hs
    have hi : i ∈ s := hs (Finset.mem_singleton_self i)
    change x i = (if i ∈ s then x i else 1)
    rw [ite_eq_left hi]
  exact (RestrictedProduct.continuous_inclusion (R := G)
    (A := fun i ↦ (K i : Set (G i))) hS).continuousAt.tendsto.comp hf

theorem truncate_insert (x : Product G K) (s : Finset I) (i : I) (hi : i ∉ s) :
    truncate G K x (insert i s) = RestrictedProduct.mulSingle K i (x i) * truncate G K x s := by
  apply RestrictedProduct.ext
  intro j
  by_cases hj : j = i
  · subst j
    change (if i ∈ insert i s then x i else 1) =
      RestrictedProduct.mulSingle K i (x i) i * (if i ∈ s then x i else 1)
    rw [ite_eq_left (Finset.mem_insert_self i s), ite_eq_right hi,
      RestrictedProduct.mulSingle_eq_same, mul_one]
  · change (if j ∈ insert i s then x j else 1) =
      RestrictedProduct.mulSingle K i (x i) j * (if j ∈ s then x j else 1)
    rw [RestrictedProduct.mulSingle_eq_of_ne K _ hj, one_mul]
    simp only [Finset.mem_insert, hj, false_or]

def word (x : Product G K) : List I → Product G K
  | [] => 1
  | i :: l => RestrictedProduct.mulSingle K i (x i) * word x l

theorem truncate_list (x : Product G K) (l : List I) (hl : l.Nodup) :
    truncate G K x l.toFinset = word G K x l := by
  induction l with
  | nil =>
    apply RestrictedProduct.ext
    intro i
    change (if i ∈ ([] : List I).toFinset then x i else 1) = 1
    simp
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    rw [List.toFinset_cons, truncate_insert G K x l.toFinset i (by simpa using hl.1),
      ih hl.2]
    rfl

theorem continuous_zero_of_words {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (f : Product G K → Y) (hf : Continuous f) (c : Y)
    (hz : ∀ x l, l.Nodup → f (word G K x l) = c) : ∀ x, f x = c := by
  intro x
  have hlim := hf.continuousAt.tendsto.comp (tendsto_truncate G K x)
  have he : (fun s : Finset I ↦ f (truncate G K x s)) = fun _ ↦ c := by
    funext s
    have hword := truncate_list G K x s.toList s.nodup_toList
    rw [Finset.toList_toFinset] at hword
    rw [hword]
    exact hz x s.toList s.nodup_toList
  change Tendsto (fun s : Finset I ↦ f (truncate G K x s)) atTop (𝓝 (f x)) at hlim
  rw [he] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds
end DedekindZetaZeroFree.WildRestrictedTruncation

end

end
