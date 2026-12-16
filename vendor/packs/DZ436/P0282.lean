-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0272
public import DZ436.P0287
public import DZ436.P0258
public import DZ436.P0219
public import DZ436.P0279
public import DZ436.P0280

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.DiagonalJacobiansAndUnitWeights
section







noncomputable section
namespace DedekindZetaZeroFree.KPTameTransposeUnitNumeratorSteps

open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneRootParameter KPTameJacquetTestDuality
open KPTameTransposeKernelUnfolding KPTameValuationCoordinates
open KPTameTransposeLiteral KPRankOneShellContinuation

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
  (hP : IsTamePolarization F ζ hζ q S P)
  (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
  (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)

theorem fullDiagonal_inner_increment_abs
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (u w : (KPTameCompact.O F q)ˣ) (i : Fin 3) :
    localAbs (LocalField F q)
      (π ^ ((i.val : ℤ) + 2) /
        (KPTameCompact.unitInclusion F q u * KPTameCompact.unitInclusion F q w)) =
      (residueCardinality (LocalField F q) : ℝ) ^ (-(i.val : ℤ) - 2) := by
  let A : (LocalField F q)ˣ →* ℝ :=
    { toFun := localAbs (LocalField F q)
      map_one' := localAbs_one (LocalField F q)
      map_mul' := localAbs_mul (LocalField F q) }
  have hu (x : (KPTameCompact.O F q)ˣ) :
      A (KPTameCompact.unitInclusion F q x) = 1 := by
    have hv : valuation (LocalField F q)
        (KPTameCompact.unitInclusion F q x : LocalField F q) = 1 :=
      (Valuation.integer.integers (valuation (LocalField F q))).valuation_unit x
    simp [A, localAbs, hv]
  have hp : A π = (residueCardinality (LocalField F q) : ℝ)⁻¹ := by
    simp [A, localAbs, hπ, Real.rpow_neg_one]
  change A _ = _
  rw [map_div, map_mul, hu, hu, one_mul, div_one, map_zpow, hp,
    inv_zpow, ← zpow_neg]
  congr 1
  omega

theorem normalizedExtension_unit_sheet_value
    (hnormalized : RawNormalizedExtension F ζ hζ q S P)
    (h : HL F ζ hζ q S P) (e : rootsOfUnity 3 F)
    (u : (KPTameCompact.O F q)ˣ)
    (he : (h.val : ActualCover F ζ hζ q) =
      KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) e *
        KPPGLLocalCover.A F ζ hζ (Sum.inr q) (KPTameCompact.unitInclusion F q u)) :
    (P.ωL h : ℂ) = (ordinaryIota F ζ hζ e : ℂ) := by
  have hAone : KPPGLLocalCover.A F ζ hζ (Sum.inr q) 1 = 1 := by
    have hc := S.cube_actual (1 : (LocalField F q)ˣ)
    simp only [one_pow, map_one] at hc
    exact hc.symm
  have he' : (h.val : ActualCover F ζ hζ q) =
      KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) e *
        KPPGLLocalCover.A F ζ hζ (Sum.inr q) (KPTameCompact.unitInclusion F q u) *
          KPPGLLocalCover.A F ζ hζ (Sum.inr q) ((1 : (LocalField F q)ˣ) ^ 3) := by
    simpa only [one_pow, hAone, mul_one] using he
  have hv := hnormalized h e u 1 he'
  simpa [normPower, localAbs_one] using hv

theorem normalizedExtension_unit_sheet_chiH
    (hnormalized : RawNormalizedExtension F ζ hζ q S P)
    (ε : Sign) (h : HL F ζ hζ q S P) (e : rootsOfUnity 3 F)
    (u : (KPTameCompact.O F q)ˣ)
    (he : (h.val : ActualCover F ζ hζ q) =
      KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) e *
        KPPGLLocalCover.A F ζ hζ (Sum.inr q) (KPTameCompact.unitInclusion F q u)) :
    chiH F ζ hζ q S P hP ε h = (ordinaryIota F ζ hζ e : ℂ) := by
  let c : actualTorus F ζ hζ q := (S.openCell P).centralTorus e
  have hc : (c : ActualCover F ζ hζ q) =
      KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) e := by
    rw [← S.torus_full]
    exact (S.openCell P).central_eq e
  have ha : ((c⁻¹ * h.val : actualTorus F ζ hζ q) : ActualCover F ζ hζ q) =
      KPPGLLocalCover.A F ζ hζ (Sum.inr q) (KPTameCompact.unitInclusion F q u) := by
    change (c : ActualCover F ζ hζ q)⁻¹ * (h.val : ActualCover F ζ hζ q) = _
    rw [hc, he, inv_mul_cancel_left]
  have hcoord : S.borel.coordinate h.val = KPTameCompact.unitInclusion F q u := by
    have hh := S.coordinate_lift (c⁻¹ * h.val) _ ha
    simpa only [map_mul, map_inv, c, (S.openCell P).central_coordinate e,
      inv_one, one_mul] using hh
  have hweyl : ((weylHL F ζ hζ q S P hP h).val : ActualCover F ζ hζ q) =
      KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) e *
        KPPGLLocalCover.A F ζ hζ (Sum.inr q) (KPTameCompact.unitInclusion F q u⁻¹) := by
    rw [weylHL]
    change (S.borel.weyl h.val : ActualCover F ζ hζ q) = _
    rw [← S.torus_full, S.borel.weyl_from_lift, S.torus_full,
      (S.openCell P).weyl_eq, he]
    simpa only [KPRankOneOpenCellKernel.signedWeyl,
      KPRankOneOpenCellKernel.signedWeyl_eq_prescribed_signed, KPPGLLocalCover.signedW,
      map_inv, ActualFiniteTorus.normalWord] using
      ActualFiniteBorel.Geometry.signedW_conjugates_normalWord F ζ hζ q e
        (KPTameCompact.unitInclusion F q u)
  have hv := normalizedExtension_unit_sheet_value F ζ hζ q S P hnormalized
    (weylHL F ζ hζ q S P hP h) e u⁻¹ hweyl
  have hu : localAbs (LocalField F q) (KPTameCompact.unitInclusion F q u) = 1 := by
    have hh : valuation (LocalField F q)
        (KPTameCompact.unitInclusion F q u : LocalField F q) = 1 :=
      (Valuation.integer.integers (valuation (LocalField F q))).valuation_unit u
    simp [localAbs, hh]
  cases ε with
  | plus =>
    have hp := normalizedExtension_unit_sheet_value F ζ hζ q S P hnormalized h e u he
    simp only [chiH, hp, hcoord, normPower, hu, Real.log_one, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, mul_one]
  | minus =>
    simp only [chiH, hv, hcoord, normPower, hu, Real.log_one, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, mul_one]

theorem normalizedExtension_unit_sheet_chiH_norm
    (hnormalized : RawNormalizedExtension F ζ hζ q S P)
    (ε : Sign) (h : HL F ζ hζ q S P) (e : rootsOfUnity 3 F)
    (u : (KPTameCompact.O F q)ˣ)
    (he : (h.val : ActualCover F ζ hζ q) =
      KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) e *
        KPPGLLocalCover.A F ζ hζ (Sum.inr q) (KPTameCompact.unitInclusion F q u)) :
    ‖chiH F ζ hζ q S P hP ε h‖ = 1 := by
  rw [normalizedExtension_unit_sheet_chiH F ζ hζ q S P hP hnormalized ε h e u he]
  apply Complex.norm_eq_one_of_pow_eq_one (n := 3) _ (by decide)
  have hp : e ^ 3 = 1 := Subtype.ext e.property
  have hi := congrArg (fun z : ℂˣ => (z : ℂ))
    (congrArg (ordinaryIota F ζ hζ) hp)
  simpa only [map_pow, map_one, Units.val_pow_eq_pow_val, Units.val_one] using hi

end DedekindZetaZeroFree.KPTameTransposeUnitNumeratorSteps

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.DiagonalInverseRootSupport
section






noncomputable section
namespace DedekindZetaZeroFree.KPTameTransposeUnitNumeratorSteps

open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneRootParameter KPTameJacquetTestDuality
open KPTameTransposeKernelUnfolding KPTameValuationCoordinates KPRankOneShellContinuation

theorem fullDiagonal_lower_row_constraint {K : Type*} [Field K]
    (B k : GL (Fin 2) K) (a p₁ p₂ : Kˣ) (v x : K)
    (hB10 : B 1 0 = 0) (hB11 : B 1 1 ≠ 0) (hk11 : k 1 1 ≠ 0)
    (h : Matrix.ProjGenLinGroup.mk
      (KubotaRankTwo.w K * KubotaRankTwo.n K v * KubotaRankTwo.d K a 1 *
        KPStandardLocalRootLifts.weylSwap K * KubotaRankTwo.n K x) =
      Matrix.ProjGenLinGroup.mk
        (B * KubotaRankTwo.d K p₁ p₂ * k * KPStandardLocalRootLifts.weylSwap K)) :
    v ≠ 0 ∧ x + (a : K) / v = k 1 0 / k 1 1 := by
  obtain ⟨c, hc⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp h
  have h10 := congrArg (fun g : GL (Fin 2) K => g 1 0) hc
  have h11 := congrArg (fun g : GL (Fin 2) K => g 1 1) hc
  simp [Matrix.mul_apply, Fin.sum_univ_two, KubotaRankTwo.w,
    KubotaRankTwo.n, KubotaRankTwo.d, KPStandardLocalRootLifts.weylSwap,
    Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar, Matrix.diagonal_apply,
    hB10] at h10 h11
  have hv : v ≠ 0 := by
    intro hv
    rw [hv, zero_mul] at h10
    exact mul_ne_zero (mul_ne_zero hB11 p₂.ne_zero) hk11 h10.symm
  refine ⟨hv, ?_⟩
  have he : ((a : K) + v * x) * k 1 1 = v * k 1 0 := by
    apply mul_left_cancel₀ (mul_ne_zero hB11 p₂.ne_zero)
    calc
      _ = ((a : K) + v * x) * (B 1 1 * (p₂ : K) * k 1 1) := by ring
      _ = ((a : K) + v * x) * (v * (c : K)) := by rw [h10]
      _ = v * (((a : K) + v * x) * (c : K)) := by ring
      _ = _ := by rw [add_comm (a : K) (v * x), h11]; ring
  apply (eq_div_iff hk11).mpr
  apply mul_left_cancel₀ hv
  calc
    _ = ((a : K) + v * x) * k 1 1 := by field_simp; ring
    _ = _ := he

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)

theorem fullDiagonal_actual_support_lower_row
    (π : (LocalField F q)ˣ) (i : Fin 3) (m : ℕ)
    (hm : KPLocalChartTopology.MatrixChartDepth F q m) (v x : LocalField F q)
    (hg : kernelW (LocalField F q) S.borel .minus *
      KPPGLLocalCover.N F ζ hζ (Sum.inr q) v *
      (eta F ζ hζ q π i * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) x) ∈
      testSupport F ζ hζ q S P (diagonalLift F ζ hζ q π (-1, (i.val : ℤ) + 1)) m) :
    v ≠ 0 ∧ ∃ k : KPLocalCube.Gamma F q m,
      x + (π ^ i.val : (LocalField F q)ˣ) / v = k.val 1 0 / k.val 1 1 := by
  obtain ⟨b, k, hk, hg⟩ := hg
  obtain ⟨k, rfl⟩ := hk
  obtain ⟨t, ht⟩ := S.borel.borel_decomposition (inBorel F ζ hζ q S P b)
  let B : GL (Fin 2) (LocalField F q) :=
    KubotaRankTwo.d (LocalField F q) (S.borel.coordinate (retractL F ζ hζ q S P b)) 1 *
      KubotaRankTwo.n (LocalField F q) t.toAdd
  have pb : S.borel.projection b.val = Matrix.ProjGenLinGroup.mk B := by
    have he : (inBorel F ζ hζ q S P b).val =
        (S.borel.torus (S.borel.retract (inBorel F ζ hζ q S P b)) : ActualCover F ζ hζ q) *
          (S.borel.upperRoot t : ActualCover F ζ hζ q) := congrArg Subtype.val ht
    change S.borel.projection ((inBorel F ζ hζ q S P b).val) = _
    rw [he, map_mul, S.borel.torus_projection, S.borel.upperRoot_projection, map_mul]
    rfl
  have pa : S.borel.projection (diagonalLift F ζ hζ q π (-1, (i.val : ℤ) + 1)) =
      Matrix.ProjGenLinGroup.mk
        (KubotaRankTwo.d (LocalField F q) (π ^ (-1 : ℤ)) (π ^ ((i.val : ℤ) + 1))) :=
    (S.openCell P).projection_eq _
  have pe : S.borel.projection (eta F ζ hζ q π i) =
      Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d (LocalField F q) (π ^ i.val) 1) :=
    (S.openCell P).projection_eq _
  have pw : S.borel.projection (KPPGLLocalCover.W F ζ hζ (Sum.inr q)) =
      Matrix.ProjGenLinGroup.mk (KPStandardLocalRootLifts.weylSwap (LocalField F q)) :=
    (S.openCell P).projection_eq _
  have pn (z : LocalField F q) : S.borel.projection (KPPGLLocalCover.N F ζ hζ (Sum.inr q) z) =
      Matrix.ProjGenLinGroup.mk (KubotaRankTwo.n (LocalField F q) z) :=
    (S.openCell P).projection_eq _
  have pk : S.borel.projection (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
      (KPLocalCover.sectionMap F ζ hζ (Sum.inr q) k.val)) = Matrix.ProjGenLinGroup.mk k.val :=
    (S.openCell P).projection_eq _
  have pkw : S.borel.projection (kernelW (LocalField F q) S.borel .minus) =
      Matrix.ProjGenLinGroup.mk (KubotaRankTwo.w (LocalField F q)) := by
    rw [kernelW, (S.openCell P).weyl_eq, KPRankOneOpenCellKernel.signedWeyl,
      (S.openCell P).projection_eq, KPRankOneOpenCellKernel.signedWeyl_matrix]
  have hp := congrArg S.borel.projection hg
  simp only [map_mul, pb, pa, pe, pw, pn, pk, pkw] at hp
  have hp' : Matrix.ProjGenLinGroup.mk
      (KubotaRankTwo.w (LocalField F q) * KubotaRankTwo.n (LocalField F q) v *
        KubotaRankTwo.d (LocalField F q) (π ^ i.val) 1 *
        KPStandardLocalRootLifts.weylSwap (LocalField F q) * KubotaRankTwo.n (LocalField F q) x) =
      Matrix.ProjGenLinGroup.mk
        (B * KubotaRankTwo.d (LocalField F q) (π ^ (-1 : ℤ)) (π ^ ((i.val : ℤ) + 1)) *
          k.val * KPStandardLocalRootLifts.weylSwap (LocalField F q)) := by
    simpa only [map_mul, mul_assoc] using hp
  have hB10 : B 1 0 = 0 := by simp [B, Matrix.mul_apply, Fin.sum_univ_two]
  have hB11 : B 1 1 ≠ 0 := by simp [B, Matrix.mul_apply, Fin.sum_univ_two]
  have hk11 : k.val 1 1 ≠ 0 := by
    obtain ⟨r, hr⟩ := (hm.2 k.val k.property).1 1
    rw [← hr]
    exact pow_ne_zero _ r.ne_zero
  obtain ⟨hv, he⟩ := fullDiagonal_lower_row_constraint B k.val (π ^ i.val)
    (π ^ (-1 : ℤ)) (π ^ ((i.val : ℤ) + 1)) v x hB10 hB11 hk11 hp'
  exact ⟨hv, k, he⟩

theorem fullDiagonal_actual_support_residual
    (π : (LocalField F q)ˣ) (i : Fin 3) (m : ℕ)
    (hm : KPLocalChartTopology.MatrixChartDepth F q m) (v x : LocalField F q)
    (hg : kernelW (LocalField F q) S.borel .minus *
      KPPGLLocalCover.N F ζ hζ (Sum.inr q) v *
      (eta F ζ hζ q π i * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) x) ∈
      testSupport F ζ hζ q S P (diagonalLift F ζ hζ q π (-1, (i.val : ℤ) + 1)) m) :
    v ≠ 0 ∧
      (∃ y : KPLocalCube.LocalIntegers F q,
        y ∈ KPLocalCube.maximalIdeal F q ^ m ∧
          (y : LocalField F q) = x + (π ^ i.val : (LocalField F q)ˣ) / v) ∧
      x + (π ^ i.val : (LocalField F q)ˣ) / v ∈ rootLevelSet F ζ hζ q m := by
  obtain ⟨hv, k, hk⟩ := fullDiagonal_actual_support_lower_row F ζ hζ q S P π i m hm v x hg
  obtain ⟨k₀, hk₀, he₀⟩ := k.property
  have hentries := (KPLocalCube.mem_integerCongruence_iff F q m k₀).mp hk₀
  have h11ideal : k₀ 1 1 - 1 ∈ KPLocalCube.maximalIdeal F q ^ m := by
    simpa using hentries 1 1
  have h10ideal : k₀ 1 0 ∈ KPLocalCube.maximalIdeal F q ^ m := by
    simpa using hentries 1 0
  have hisunit : IsUnit (k₀ 1 1) := by
    apply IsLocalRing.isUnit_of_mem_nonunits_one_sub_self
    have hmem : k₀ 1 1 - 1 ∈ KPLocalCube.maximalIdeal F q :=
      Ideal.pow_le_self (by have := hm.1; omega) h11ideal
    change 1 - k₀ 1 1 ∈ KPLocalCube.maximalIdeal F q
    simpa only [neg_sub] using (KPLocalCube.maximalIdeal F q).neg_mem hmem
  obtain ⟨u, hu⟩ := hisunit
  let y : KPLocalCube.LocalIntegers F q := k₀ 1 0 * (↑u⁻¹)
  have hyideal : y ∈ KPLocalCube.maximalIdeal F q ^ m :=
    (KPLocalCube.maximalIdeal F q ^ m).mul_mem_right _ h10ideal
  have hy : (y : LocalField F q) = x + (π ^ i.val : (LocalField F q)ˣ) / v := by
    rw [hk]
    have hratio : k.val 1 0 / k.val 1 1 =
        (k₀ 1 0 : LocalField F q) / (k₀ 1 1 : LocalField F q) := by
      rw [← he₀]
      rfl
    rw [hratio, ← hu]
    change (k₀ 1 0 : LocalField F q) * ((↑u⁻¹ : KPLocalCube.LocalIntegers F q) : LocalField F q) = _
    have huinv : ((↑u⁻¹ : KPLocalCube.LocalIntegers F q) : LocalField F q) =
        ((u : KPLocalCube.LocalIntegers F q) : LocalField F q)⁻¹ :=
      Units.val_inv_eq_inv_val (Units.map (KPLocalCube.LocalIntegers F q).subtype.toMonoidHom u)
    rw [huinv, div_eq_mul_inv]
  refine ⟨hv, ⟨y, hyideal, hy⟩, ?_⟩
  let n₀ : KPLocalCube.IntegerGL2 F q :=
    ⟨!![1,y;0,1], !![1,-y;0,1], by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply], by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩
  have hn₀ : n₀ ∈ KPLocalCube.integerCongruence F q m := by
    rw [KPLocalCube.mem_integerCongruence_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [n₀, hyideal]
  have hn : KubotaRankTwo.n (LocalField F q)
      (x + (π ^ i.val : (LocalField F q)ˣ) / v) ∈ KPLocalCube.Gamma F q m := by
    refine ⟨n₀, hn₀, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [n₀, KPLocalCube.integerInclusion, Matrix.GeneralLinearGroup.map_apply,
        KubotaRankTwo.n, hy]
  exact ⟨⟨_, hn⟩, rfl⟩

theorem fullDiagonal_shifted_unit
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (u : (KPTameCompact.O F q)ˣ) (t : KPLocalCube.LocalIntegers F q) :
    ∃ w : (KPTameCompact.O F q)ˣ,
      (KPTameCompact.unitInclusion F q w : LocalField F q) =
        (KPTameCompact.unitInclusion F q u : LocalField F q) +
          (π : LocalField F q) * t := by
  have hp : valuation (LocalField F q) (π : LocalField F q) < 1 := by
    apply (map_lt_map_iff (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt
      (LocalField F q))).mp
    rw [hπ, map_one, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  have hpt : valuation (LocalField F q) ((π : LocalField F q) * t) < 1 := by
    rw [map_mul]
    have ht : valuation (LocalField F q) (t : LocalField F q) ≤ 1 := t.property
    exact (mul_le_mul_right ht _).trans_lt (by simpa using hp)
  have hu : valuation (LocalField F q)
      (KPTameCompact.unitInclusion F q u : LocalField F q) = 1 :=
    (Valuation.integer.integers (valuation (LocalField F q))).valuation_unit u
  have hw : valuation (LocalField F q)
      ((KPTameCompact.unitInclusion F q u : LocalField F q) +
        (π : LocalField F q) * t) = 1 := by
    rw [(valuation (LocalField F q)).map_add_eq_of_lt_left (hu ▸ hpt), hu]
  let z : KPTameCompact.O F q := ⟨_, hw.le⟩
  have hz : IsUnit z :=
    (Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.integer.integers (valuation (LocalField F q)))).mpr hw
  obtain ⟨w, hw⟩ := hz
  exact ⟨w, congrArg (fun z : KPTameCompact.O F q => (z : LocalField F q)) hw⟩

theorem fullDiagonal_actual_support_inverse_root_chart
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (i : Fin 3) (m : ℕ) (hm : KPLocalChartTopology.MatrixChartDepth F q m)
    (u : (KPTameCompact.O F q)ˣ) (v : LocalField F q)
    (hg : kernelW (LocalField F q) S.borel .minus *
      KPPGLLocalCover.N F ζ hζ (Sum.inr q) v *
      (eta F ζ hζ q π i * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q)
          (-(KPTameCompact.unitInclusion F q u : LocalField F q) / π)) ∈
      testSupport F ζ hζ q S P (diagonalLift F ζ hζ q π (-1, (i.val : ℤ) + 1)) m) :
    ∃ (t : KPLocalCube.LocalIntegers F q) (w : (KPTameCompact.O F q)ˣ),
      (t : LocalField F q) ∈ rootLevelSet F ζ hζ q m ∧
      (KPTameCompact.unitInclusion F q w : LocalField F q) =
        (KPTameCompact.unitInclusion F q u : LocalField F q) + (π : LocalField F q) * t ∧
      v = ((π ^ ((i.val : ℤ) + 1) / KPTameCompact.unitInclusion F q w :
        (LocalField F q)ˣ) : LocalField F q) := by
  obtain ⟨hv, ⟨t, _, ht⟩, hr⟩ := fullDiagonal_actual_support_residual
    F ζ hζ q S P π i m hm v _ hg
  obtain ⟨w, hw⟩ := fullDiagonal_shifted_unit F q π hπ u t
  refine ⟨t, w, ht ▸ hr, hw, ?_⟩
  rw [Units.val_div_eq_div_val, hw, zpow_add, zpow_one, zpow_natCast, Units.val_mul]
  have hd : (KPTameCompact.unitInclusion F q u : LocalField F q) +
      (π : LocalField F q) * t ≠ 0 := by
    rw [← hw]
    exact (KPTameCompact.unitInclusion F q w).ne_zero
  apply (eq_div_iff (by simpa only [mul_comm] using hd)).mpr
  field_simp at ht
  linear_combination ht

end DedekindZetaZeroFree.KPTameTransposeUnitNumeratorSteps

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.InverseRootSupportHaarMass
section






noncomputable section
namespace DedekindZetaZeroFree.KPTameTransposeUnitNumeratorSteps
open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalPrincipalSeries

variable (F : Type) [Field F] [NumberField F]
  (q : HeightOneSpectrum (𝓞 F))

theorem rootLevelSet_eq_congruence_ideal
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (S : CanonicalFiniteInducingData F ζ hζ q) (P : KPLocalStoneVonNeumann.Polarization S.heisenberg)
    (m : ℕ) (hm : 0 < m) :
    KPTameJacquetTestDuality.rootLevelSet F ζ hζ q m =
      (KPLocalCube.LocalIntegers F q).subtype ''
        ((KPLocalCube.maximalIdeal F q ^ m : Ideal (KPLocalCube.LocalIntegers F q)) : Set (KPLocalCube.LocalIntegers F q)) := by
  apply Set.Subset.antisymm
  · rintro x ⟨k, hk⟩
    have hp := congrArg S.borel.projection hk
    have hp' : Matrix.ProjGenLinGroup.mk k.val =
        Matrix.ProjGenLinGroup.mk (KubotaRankTwo.n (LocalField F q) x) := by
      change S.borel.projection
        (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
          (KPLocalCover.sectionMap F ζ hζ (Sum.inr q) k.val)) =
        S.borel.projection (KPPGLLocalCover.N F ζ hζ (Sum.inr q) x) at hp
      have pn : S.borel.projection (KPPGLLocalCover.N F ζ hζ (Sum.inr q) x) =
          Matrix.ProjGenLinGroup.mk (KubotaRankTwo.n (LocalField F q) x) :=
        (S.openCell P).projection_eq _
      rw [(S.openCell P).projection_eq, pn] at hp
      exact hp
    obtain ⟨c, hc⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hp'
    have h01 := congrArg (fun g : GL (Fin 2) (LocalField F q) => g 0 1) hc
    have h11 := congrArg (fun g : GL (Fin 2) (LocalField F q) => g 1 1) hc
    simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar, Matrix.diagonal_apply,
      KubotaRankTwo.n, Matrix.mul_apply, Fin.sum_univ_two] at h01 h11
    obtain ⟨k₀, hk₀, he₀⟩ := k.property
    have hent := (KPLocalCube.mem_integerCongruence_iff F q m k₀).mp hk₀
    have h11ideal : k₀ 1 1 - 1 ∈ KPLocalCube.maximalIdeal F q ^ m := by simpa using hent 1 1
    have h01ideal : k₀ 0 1 ∈ KPLocalCube.maximalIdeal F q ^ m := by simpa using hent 0 1
    have hu : IsUnit (k₀ 1 1) := by
      apply IsLocalRing.isUnit_of_mem_nonunits_one_sub_self
      have hmem := Ideal.pow_le_self (Nat.ne_of_gt hm) h11ideal
      change 1 - k₀ 1 1 ∈ KPLocalCube.maximalIdeal F q
      simpa only [neg_sub] using (KPLocalCube.maximalIdeal F q).neg_mem hmem
    obtain ⟨u, hu⟩ := hu
    let y : KPLocalCube.LocalIntegers F q := k₀ 0 1 * (↑u⁻¹)
    refine ⟨y, (KPLocalCube.maximalIdeal F q ^ m).mul_mem_right _ h01ideal, ?_⟩
    have hk01 : (k₀ 0 1 : LocalField F q) = k.val 0 1 := by rw [← he₀]; rfl
    have hk11 : (k₀ 1 1 : LocalField F q) = k.val 1 1 := by rw [← he₀]; rfl
    have hui : ((↑u⁻¹ : KPLocalCube.LocalIntegers F q) : LocalField F q) =
        ((u : KPLocalCube.LocalIntegers F q) : LocalField F q)⁻¹ :=
      Units.val_inv_eq_inv_val (Units.map (KPLocalCube.LocalIntegers F q).subtype.toMonoidHom u)
    change (k₀ 0 1 : LocalField F q) * ((↑u⁻¹ : KPLocalCube.LocalIntegers F q) : LocalField F q) = x
    rw [hui, hu, hk01, hk11]
    have hinv : (k.val 1 1)⁻¹ = (c : LocalField F q) := by
      exact inv_eq_of_mul_eq_one_right h11
    rw [hinv, h01]
  · rintro _ ⟨y, hy, rfl⟩
    let n₀ : KPLocalCube.IntegerGL2 F q :=
      ⟨!![1,y;0,1], !![1,-y;0,1], by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply], by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩
    have hn₀ : n₀ ∈ KPLocalCube.integerCongruence F q m := by
      rw [KPLocalCube.mem_integerCongruence_iff]
      intro i j
      fin_cases i <;> fin_cases j <;> simp [n₀]
      exact hy
    have hn : KubotaRankTwo.n (LocalField F q) y ∈ KPLocalCube.Gamma F q m := by
      refine ⟨n₀, hn₀, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [n₀, KPLocalCube.integerInclusion, Matrix.GeneralLinearGroup.map_apply,
          KubotaRankTwo.n]
    exact ⟨⟨_, hn⟩, rfl⟩

theorem fullDiagonal_residual_ideal_image
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (u : (KPTameCompact.O F q)ˣ) (I : Ideal (KPLocalCube.LocalIntegers F q)) :
    (fun t : LocalField F q =>
      (KPTameCompact.unitInclusion F q u : LocalField F q) * t /
        ((KPTameCompact.unitInclusion F q u : LocalField F q) + π * t)) ''
      ((KPLocalCube.LocalIntegers F q).subtype '' (I : Set (KPLocalCube.LocalIntegers F q))) =
      (KPLocalCube.LocalIntegers F q).subtype '' (I : Set (KPLocalCube.LocalIntegers F q)) := by
  let U := KPTameCompact.unitInclusion F q u
  apply Set.Subset.antisymm
  · rintro y ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    obtain ⟨w, hw⟩ := fullDiagonal_shifted_unit F q π hπ u t
    refine ⟨(u * w⁻¹ : (KPTameCompact.O F q)ˣ) * t, I.mul_mem_left _ ht, ?_⟩
    change ((u * w⁻¹ : (KPTameCompact.O F q)ˣ) : LocalField F q) * t = _
    have hw' : (KPTameCompact.unitInclusion F q w : LocalField F q) = (U : LocalField F q) + π * t := hw
    have hc : ((u * w⁻¹ : (KPTameCompact.O F q)ˣ) : LocalField F q) =
        (U : LocalField F q) * (KPTameCompact.unitInclusion F q w : LocalField F q)⁻¹ := by
      change (KPTameCompact.unitInclusion F q (u * w⁻¹) : LocalField F q) = _
      simp only [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, U]
    rw [hc, hw']
    dsimp
    ring
  · rintro y ⟨y, hy, rfl⟩
    obtain ⟨w, hw⟩ := fullDiagonal_shifted_unit F q π hπ u (-y)
    have hw' : (KPTameCompact.unitInclusion F q w : LocalField F q) = (U : LocalField F q) - π * y := by
      simpa only [Subring.coe_neg, mul_neg, ← sub_eq_add_neg] using hw
    let t : KPLocalCube.LocalIntegers F q := (u * w⁻¹ : (KPTameCompact.O F q)ˣ) * y
    have ht : t ∈ I := I.mul_mem_left _ hy
    refine ⟨t, ⟨t, ht, rfl⟩, ?_⟩
    have ht' : (t : LocalField F q) = (U : LocalField F q) * y /
        (KPTameCompact.unitInclusion F q w : LocalField F q) := by
      change ((u * w⁻¹ : (KPTameCompact.O F q)ˣ) : LocalField F q) * y = _
      have hc : ((u * w⁻¹ : (KPTameCompact.O F q)ˣ) : LocalField F q) =
          (U : LocalField F q) * (KPTameCompact.unitInclusion F q w : LocalField F q)⁻¹ := by
        change (KPTameCompact.unitInclusion F q (u * w⁻¹) : LocalField F q) = _
        simp only [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, U]
      rw [hc]
      ring
    change (U : LocalField F q) * t / ((U : LocalField F q) + π * t) = y
    rw [ht']
    have hU := U.ne_zero
    have hW := (KPTameCompact.unitInclusion F q w).ne_zero
    have hden : (U : LocalField F q) + π * ((U : LocalField F q) * y /
        (KPTameCompact.unitInclusion F q w : LocalField F q)) =
        (U : LocalField F q)^2 / (KPTameCompact.unitInclusion F q w : LocalField F q) := by
      apply (eq_div_iff hW).mpr
      field_simp
      rw [hw']
      ring
    rw [hden]
    field_simp

theorem fullDiagonal_inverse_root_ideal_image
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (u : (KPTameCompact.O F q)ˣ) (i : Fin 3)
    (I : Ideal (KPLocalCube.LocalIntegers F q)) :
    (fun t : LocalField F q =>
      (π ^ ((i.val : ℤ) + 1) : (LocalField F q)ˣ) /
        ((KPTameCompact.unitInclusion F q u : LocalField F q) + π * t)) ''
      ((KPLocalCube.LocalIntegers F q).subtype '' (I : Set (KPLocalCube.LocalIntegers F q))) =
    (fun t : LocalField F q =>
      ((π ^ ((i.val : ℤ) + 1) / KPTameCompact.unitInclusion F q u : (LocalField F q)ˣ) : LocalField F q) -
      ((π ^ ((i.val : ℤ) + 2) / (KPTameCompact.unitInclusion F q u)^2 : (LocalField F q)ˣ) : LocalField F q) * t) ''
      ((KPLocalCube.LocalIntegers F q).subtype '' (I : Set (KPLocalCube.LocalIntegers F q))) := by
  let A := (KPLocalCube.LocalIntegers F q).subtype '' (I : Set (KPLocalCube.LocalIntegers F q))
  let U := KPTameCompact.unitInclusion F q u
  let T := fun t : LocalField F q => (U : LocalField F q) * t / ((U : LocalField F q) + π * t)
  let L := fun t : LocalField F q =>
    ((π ^ ((i.val : ℤ) + 1) / U : (LocalField F q)ˣ) : LocalField F q) -
      ((π ^ ((i.val : ℤ) + 2) / U^2 : (LocalField F q)ˣ) : LocalField F q) * t
  have hT : T '' A = A := fullDiagonal_residual_ideal_image F q π hπ u I
  change _ '' A = L '' A
  conv_rhs => rw [← hT, Set.image_image]
  apply Set.image_congr
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨w, hw⟩ := fullDiagonal_shifted_unit F q π hπ u t
  have hd : (U : LocalField F q) + π * t ≠ 0 := by
    rw [← hw]
    exact (KPTameCompact.unitInclusion F q w).ne_zero
  change (π ^ ((i.val : ℤ) + 1) : (LocalField F q)ˣ) / ((U : LocalField F q) + π * t) =
    ((π ^ ((i.val : ℤ) + 1) / U : (LocalField F q)ˣ) : LocalField F q) -
      ((π ^ ((i.val : ℤ) + 2) / U^2 : (LocalField F q)ˣ) : LocalField F q) *
        ((U : LocalField F q) * t / ((U : LocalField F q) + π * t))
  rw [show (i.val : ℤ) + 2 = ((i.val : ℤ) + 1) + 1 by omega,
    zpow_add, zpow_one]
  simp only [Units.val_mul, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val]
  simp only [zpow_add, zpow_one, zpow_ofNat, Units.val_mul, Units.val_pow_eq_pow_val]
  field_simp
  <;> ring

theorem affine_dilation_haar_mass
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (a : LocalField F q) (c : (LocalField F q)ˣ) (A : Set (LocalField F q)) :
    μ ((fun t : LocalField F q => a - (c : LocalField F q) * t) '' A) =
      ENNReal.ofReal (IntrinsicHaarScaling.abs (LocalField F q) (c : LocalField F q)) * μ A := by
  let E := MeasurableEquiv.mulLeft₀ (-(c : LocalField F q)) (neg_ne_zero.mpr c.ne_zero)
  have hm := IntrinsicHaarScaling.map_mul (LocalField F q) μ
    (-(c : LocalField F q)) (neg_ne_zero.mpr c.ne_zero)
  have he : (fun t : LocalField F q => a - (c : LocalField F q) * t) '' A =
      (fun t => a + t) '' (E '' A) := by
    rw [Set.image_image]
    congr 1
    funext t
    simp [E, sub_eq_add_neg]
  rw [he]
  have htrans : μ ((fun t => a + t) '' (E '' A)) = μ (E '' A) := by
    have hp := measure_preimage_add μ (-a) (E '' A)
    have hs : (fun t => a + t) '' (E '' A) = (fun t => -a + t) ⁻¹' (E '' A) := by
      ext t
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa using hx
      · intro hx
        exact ⟨-a + t, hx, by simp⟩
    rw [hs, hp]
  rw [htrans]
  have hh := congrArg (fun ν : Measure (LocalField F q) => ν (E '' A)) hm
  change (Measure.map E μ) (E '' A) = _ at hh
  rw [E.measurableEmbedding.map_apply, E.injective.preimage_image,
    Measure.smul_apply, smul_eq_mul] at hh
  have habs : IntrinsicHaarScaling.abs (LocalField F q) (-(c : LocalField F q)) =
      IntrinsicHaarScaling.abs (LocalField F q) (c : LocalField F q) := by
    simp [IntrinsicHaarScaling.abs, c.ne_zero]
  rw [habs] at hh
  have hpos : 0 < IntrinsicHaarScaling.abs (LocalField F q) (c : LocalField F q) := by
    simp only [IntrinsicHaarScaling.abs, if_neg c.ne_zero]
    exact zpow_pos (by exact_mod_cast Nat.card_pos) _
  have hn : ENNReal.ofReal (IntrinsicHaarScaling.abs (LocalField F q) (c : LocalField F q)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hpos).ne'
  rw [hh, ← mul_assoc, ENNReal.mul_inv_cancel hn ENNReal.ofReal_ne_top, one_mul]

theorem fullDiagonal_inverse_root_haar_mass
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (S : CanonicalFiniteInducingData F ζ hζ q) (P : KPLocalStoneVonNeumann.Polarization S.heisenberg)
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (u : (KPTameCompact.O F q)ˣ) (i : Fin 3) (m : ℕ) (hm : 0 < m) :
    μ ((fun t : LocalField F q =>
      (π ^ ((i.val : ℤ) + 1) : (LocalField F q)ˣ) /
        ((KPTameCompact.unitInclusion F q u : LocalField F q) + π * t)) ''
      KPTameJacquetTestDuality.rootLevelSet F ζ hζ q m) =
    ENNReal.ofReal ((residueCardinality (LocalField F q) : ℝ) ^ (-(i.val : ℤ) - 2)) *
      μ (KPTameJacquetTestDuality.rootLevelSet F ζ hζ q m) := by
  rw [rootLevelSet_eq_congruence_ideal F q ζ hζ S P m hm,
    fullDiagonal_inverse_root_ideal_image F q π hπ u i,
    affine_dilation_haar_mass]
  congr 2
  have habs : IntrinsicHaarScaling.abs (LocalField F q)
      ((π ^ ((i.val : ℤ) + 2) / (KPTameCompact.unitInclusion F q u)^2 : (LocalField F q)ˣ) : LocalField F q) =
      localAbs (LocalField F q)
        (π ^ ((i.val : ℤ) + 2) / (KPTameCompact.unitInclusion F q u)^2) := by
    simp only [IntrinsicHaarScaling.abs, if_neg (Units.ne_zero _)]
    unfold localAbs
    rw [Real.rpow_intCast]
    rfl
  rw [habs]
  simpa only [pow_two] using fullDiagonal_inner_increment_abs F q π hπ u u i

theorem fullDiagonal_inverse_root_real_mass
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (S : CanonicalFiniteInducingData F ζ hζ q) (P : KPLocalStoneVonNeumann.Polarization S.heisenberg)
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (u : (KPTameCompact.O F q)ˣ) (i : Fin 3) (m : ℕ) (hm : 0 < m) :
    (μ ((fun t : LocalField F q =>
      (π ^ ((i.val : ℤ) + 1) : (LocalField F q)ˣ) /
        ((KPTameCompact.unitInclusion F q u : LocalField F q) + π * t)) ''
      KPTameJacquetTestDuality.rootLevelSet F ζ hζ q m)).toReal =
    (residueCardinality (LocalField F q) : ℝ) ^ (-(i.val : ℤ) - 2) *
      KPTameJacquetTestDuality.rootMass F ζ hζ q μ m := by
  rw [fullDiagonal_inverse_root_haar_mass F q ζ hζ S P μ π hπ u i m hm,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal]
  · rfl
  · exact le_of_lt (zpow_pos (by exact_mod_cast Nat.card_pos) _)

end DedekindZetaZeroFree.KPTameTransposeUnitNumeratorSteps

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.DiagonalBorelCoordinatesAndCoefficientNorms
section






noncomputable section
namespace DedekindZetaZeroFree.KPTameTransposeUnitNumeratorSteps
open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPTameJacquetTestDuality KPTameTransposeLiteral
open KPTameTransposeKernelUnfolding KPTameValuationCoordinates KPRankOneShellContinuation
variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
  (hP : IsTamePolarization F ζ hζ q S P)

theorem fullDiagonal_torus_sheet_at_coordinate (h : HL F ζ hζ q S P) :
    ∃ e : rootsOfUnity 3 F, (h.val : ActualCover F ζ hζ q) =
      KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) e *
        KPPGLLocalCover.A F ζ hζ (Sum.inr q) (S.borel.coordinate h.val) := by
  obtain ⟨⟨e, y⟩, he, _⟩ := (ActualFiniteTorus.actual_torus_normal_form F ζ hζ q).2.1 h.val
  dsimp only at he
  have he' : (h.val : ActualCover F ζ hζ q) =
      KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) e *
        KPPGLLocalCover.A F ζ hζ (Sum.inr q) y := he
  let c : actualTorus F ζ hζ q := (S.openCell P).centralTorus e
  have hc : (c : ActualCover F ζ hζ q) =
      KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) e := by
    rw [← S.torus_full]
    exact (S.openCell P).central_eq e
  have ha : ((c⁻¹ * h.val : actualTorus F ζ hζ q) : ActualCover F ζ hζ q) =
      KPPGLLocalCover.A F ζ hζ (Sum.inr q) y := by
    change (c : ActualCover F ζ hζ q)⁻¹ * (h.val : ActualCover F ζ hζ q) = _
    rw [hc, he', inv_mul_cancel_left]
  have hcoord : S.borel.coordinate h.val = y := by
    have hh := S.coordinate_lift (c⁻¹ * h.val) y ha
    simpa only [map_mul, map_inv, c, (S.openCell P).central_coordinate e,
      inv_one, one_mul] using hh
  exact ⟨e, hcoord ▸ he'⟩

theorem fullDiagonal_coordinate_unit_sheet
    (h : HL F ζ hζ q S P)
    (hu : valuation (LocalField F q) (S.borel.coordinate h.val : LocalField F q) = 1) :
    ∃ (e : rootsOfUnity 3 F) (u : (KPTameCompact.O F q)ˣ),
      (h.val : ActualCover F ζ hζ q) =
        KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) e *
          KPPGLLocalCover.A F ζ hζ (Sum.inr q) (KPTameCompact.unitInclusion F q u) := by
  let z : KPTameCompact.O F q := ⟨(S.borel.coordinate h.val : LocalField F q), hu.le⟩
  have hz : IsUnit z :=
    (Valuation.integer.integers (valuation (LocalField F q))).isUnit_iff_valuation_eq_one.mpr hu
  obtain ⟨u, hu⟩ := hz
  have hui : KPTameCompact.unitInclusion F q u = S.borel.coordinate h.val := by
    apply Units.ext
    exact congrArg (fun z : KPTameCompact.O F q => (z : LocalField F q)) hu
  obtain ⟨e, he⟩ := fullDiagonal_torus_sheet_at_coordinate F ζ hζ q S P h
  exact ⟨e, u, hui ▸ he⟩

theorem normalizedExtension_coordinate_unit_chiH_norm
    (hnormalized : RawNormalizedExtension F ζ hζ q S P)
    (ε : Sign) (h : HL F ζ hζ q S P)
    (hu : valuation (LocalField F q) (S.borel.coordinate h.val : LocalField F q) = 1) :
    ‖chiH F ζ hζ q S P hP ε h‖ = 1 := by
  obtain ⟨e, u, he⟩ := fullDiagonal_coordinate_unit_sheet F ζ hζ q S P h hu
  exact normalizedExtension_unit_sheet_chiH_norm F ζ hζ q S P hP hnormalized ε h e u he

end DedekindZetaZeroFree.KPTameTransposeUnitNumeratorSteps

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.Tame.InverseRootCubeRatios
section






noncomputable section
namespace DedekindZetaZeroFree.TameInverseRootValueAudit

open scoped NumberField Classical
open NumberField IsDedekindDomain ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann
open KPTameJacquetTestDuality

theorem eventual_inverse_root_chart_ratio_cube
    (F : Type) [Field F] [NumberField F]
    (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
    (S : CanonicalFiniteInducingData F ζ hζ q)
    (P : Polarization S.heisenberg)
    (hP : IsTamePolarization F ζ hζ q S P)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ)) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ u w : (KPTameCompact.O F q)ˣ,
      ∀ t : LocalField F q,
      t ∈ rootLevelSet F ζ hζ q m →
      (KPTameCompact.unitInclusion F q w : LocalField F q) =
        (KPTameCompact.unitInclusion F q u : LocalField F q) +
          (π : LocalField F q) * t →
      ∃ y : (LocalField F q)ˣ,
        KPTameCompact.unitInclusion F q w =
          KPTameCompact.unitInclusion F q u * y ^ 3 := by
  obtain ⟨M, hM, hcubes⟩ := KPLocalCube.principal_units_eventually_cubes F q
  refine ⟨M, ?_⟩
  intro m hm u w t ht hw
  have hmpos : 0 < m := lt_of_lt_of_le (by omega : 0 < M) hm
  rw [KPTameTransposeUnitNumeratorSteps.rootLevelSet_eq_congruence_ideal
    F q ζ hζ S P m hmpos] at ht
  obtain ⟨t₀, ht₀, rfl⟩ := ht
  have hp : valuation (LocalField F q) (π : LocalField F q) ≤ 1 := by
    apply (map_le_map_iff (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt
      (LocalField F q))).mp
    rw [hπ, map_one, ← WithZero.exp_zero, WithZero.exp_le_exp]
    norm_num
  let p : KPLocalCube.LocalIntegers F q := ⟨(π : LocalField F q), hp⟩
  let x : KPLocalCube.LocalIntegers F q := p * t₀ * (↑u⁻¹)
  have hx : x ∈ KPLocalCube.maximalIdeal F q ^ m :=
    (KPLocalCube.maximalIdeal F q ^ m).mul_mem_right _
      ((KPLocalCube.maximalIdeal F q ^ m).mul_mem_left _ ht₀)
  obtain ⟨y, hy⟩ := hcubes m hm (1 + (x : LocalField F q)) ⟨x, hx, rfl⟩
  refine ⟨y, ?_⟩
  apply Units.ext
  rw [Units.val_mul, hy]
  have huinv : ((↑u⁻¹ : KPTameCompact.O F q) : LocalField F q) =
      (KPTameCompact.unitInclusion F q u : LocalField F q)⁻¹ :=
    Units.val_inv_eq_inv_val (KPTameCompact.unitInclusion F q u)
  have hu0 : (KPTameCompact.unitInclusion F q u : LocalField F q) ≠ 0 :=
    Units.ne_zero _
  change (KPTameCompact.unitInclusion F q w : LocalField F q) =
    (KPTameCompact.unitInclusion F q u : LocalField F q) *
      (1 + (π : LocalField F q) * (t₀ : LocalField F q) *
        ((↑u⁻¹ : KPTameCompact.O F q) : LocalField F q))
  rw [huinv, hw]
  field_simp
  rfl

end DedekindZetaZeroFree.TameInverseRootValueAudit

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.RootLevelMassPositivity
section






noncomputable section
namespace DedekindZetaZeroFree.KPTameTransposeUnitNumeratorSteps
open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPTameJacquetTestDuality

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q)
  (P : KPLocalStoneVonNeumann.Polarization S.heisenberg)
include S P

theorem rootLevelSet_isOpen (m : ℕ) (hm : 0 < m) :
    IsOpen (rootLevelSet F ζ hζ q m) := by
  rw [rootLevelSet_eq_congruence_ideal F q ζ hζ S P m hm]
  have hi : IsOpen ((valuation (LocalField F q)).integer : Set (LocalField F q)) :=
    Valuation.isOpen_integer (v := valuation (LocalField F q))
  apply hi.isOpenMap_subtype_val
  exact IsLocalRing.isOpen_maximalIdeal_pow (KPLocalCube.LocalIntegers F q) m

theorem zero_mem_rootLevelSet (m : ℕ) (hm : 0 < m) :
    (0 : LocalField F q) ∈ rootLevelSet F ζ hζ q m := by
  rw [rootLevelSet_eq_congruence_ideal F q ζ hζ S P m hm]
  exact ⟨0, Ideal.zero_mem _, by simp⟩

theorem rootMass_pos (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
    (m : ℕ) (hm : 0 < m) :
    0 < rootMass F ζ hζ q μ m := by
  have hpos : 0 < μ (rootLevelSet F ζ hζ q m) :=
    (rootLevelSet_isOpen F ζ hζ q S P m hm).measure_pos μ
      ⟨0, zero_mem_rootLevelSet F ζ hζ q S P m hm⟩
  have hfin : μ (rootLevelSet F ζ hζ q m) < ⊤ := by
    apply lt_of_le_of_lt (b := μ ((valuation (LocalField F q)).integer : Set (LocalField F q)))
    · apply measure_mono
      rw [rootLevelSet_eq_congruence_ideal F q ζ hζ S P m hm]
      rintro _ ⟨x, _, rfl⟩
      exact x.property
    · rw [hμ]
      simp
  exact ENNReal.toReal_pos hpos.ne' hfin.ne

end DedekindZetaZeroFree.KPTameTransposeUnitNumeratorSteps

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.JointMellinBetaIntegrability
section







section

noncomputable section

namespace DedekindZetaZeroFree.KPJointRegulator.MellinBetaIntegrability

open MeasureTheory

theorem multiplicativeHaar_sigmaFinite
    (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [MeasurableSpace K] [BorelSpace K]
    (dx : Measure K) [dx.IsAddHaarMeasure] :
    SigmaFinite (KPCubicHaar.multiplicativeHaar K dx) := by
  classical
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
  letI : SigmaCompactSpace K := by
    apply SigmaCompactSpace_iff_exists_compact_covering.mpr
    refine ⟨fun n => {x | ValuativeRel.valuation K x ≤ e.symm (WithZero.exp (n : ℤ))},
      fun n => IsNonarchimedeanLocalField.isCompact_closedBall K _, ?_⟩
    apply Set.eq_univ_of_forall
    intro x
    by_cases hx : x = 0
    · subst x; simp
    have hv : e (ValuativeRel.valuation K x) ≠ 0 := by simpa [e] using hx
    let l := WithZero.log (e (ValuativeRel.valuation K x))
    refine Set.mem_iUnion.mpr ⟨l.toNat, ?_⟩
    change ValuativeRel.valuation K x ≤ e.symm (WithZero.exp (l.toNat : ℤ))
    rw [← e.toOrderIso.le_iff_le]
    change e (ValuativeRel.valuation K x) ≤ e (e.symm (WithZero.exp (l.toNat : ℤ)))
    rw [e.apply_symm_apply, ← WithZero.exp_log hv, WithZero.exp_le_exp]
    change l ≤ (l.toNat : ℤ)
    omega
  letI : T2Space K := CubicUnitCharacters.t2Space_of_isValuativeTopology K
  letI : BorelSpace Kˣ := ⟨by
    change MeasurableSpace.comap Units.val ‹MeasurableSpace K› = borel Kˣ
    rw [(Units.isEmbedding_val₀ (G₀ := K)).eq_induced, borel_comap]
    congr 1
    exact BorelSpace.measurable_eq⟩
  have hf : MeasurableEmbedding (fun x : Kˣ => (x : K)) :=
    IsOpenUnits.isOpenEmbedding_unitsVal.measurableEmbedding
  unfold KPCubicHaar.multiplicativeHaar
  apply SigmaFinite.of_map _ hf.measurable.aemeasurable
  rw [hf.map_comap]
  infer_instance

end DedekindZetaZeroFree.KPJointRegulator.MellinBetaIntegrability

end

end

section

noncomputable section

namespace DedekindZetaZeroFree.KPJointRegulator.MellinBetaIntegrability

open MeasureTheory

theorem mellin_integrable
    (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [MeasurableSpace K] [BorelSpace K]
    (dx : Measure K) [dx.IsAddHaarMeasure]
    (φ : K → ℂ) (hφlc : IsLocallyConstant φ) (hφcs : HasCompactSupport φ)
    (s : ℂ) (hs : 0 < s.re) :
    Integrable (fun x : Kˣ => φ (x : K) *
      Complex.exp (s * (Real.log (KPCubicHaar.abs K (x : K)) : ℂ)))
      (KPCubicHaar.multiplicativeHaar K dx) := by
  classical
  letI : T2Space K := CubicUnitCharacters.t2Space_of_isValuativeTopology K
  letI : BorelSpace Kˣ := ⟨by
    change MeasurableSpace.comap Units.val ‹MeasurableSpace K› = borel Kˣ
    rw [(Units.isEmbedding_val₀ (G₀ := K)).eq_induced, borel_comap]
    congr 1
    exact BorelSpace.measurable_eq⟩
  let A := KPCubicHaar.abs K
  let q : ℝ := KPCubicUnitIndices.residueCard K
  let ν := KPCubicHaar.multiplicativeHaar K dx
  let f : Kˣ → ℂ := fun x => φ (x : K) * Complex.exp (s * (Real.log (A (x : K)) : ℂ))
  have hq : 1 < q := by
    have hh : 1 < KPCubicUnitIndices.residueCard K := lt_of_lt_of_le (by decide : 1 < 2) (KPCubicUnitIndices.two_le_residueCard K)
    dsimp [q]
    exact_mod_cast hh
  have hqc : 0 < q := zero_lt_one.trans hq
  have hA : Measurable A := KPRamifiedBetaConductorSeries.normalizedAbs_measurable K
  have he : MeasurableEmbedding (fun x : Kˣ => (x : K)) := by
    apply Units.isEmbedding_val₀.measurableEmbedding
    have hr : Set.range (fun x : Kˣ => (x : K)) = {0}ᶜ := by
      ext x
      simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨u, hu⟩ => hu ▸ u.ne_zero, fun hx => ⟨Units.mk0 x hx, rfl⟩⟩
    rw [hr]
    exact (measurableSet_singleton 0).compl
  obtain ⟨B, hB⟩ := hφlc.continuous.bounded_above_of_compact_support hφcs
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
  open scoped WithZeroTopology in
    obtain ⟨γ, hγ⟩ := hφcs.bddAbove_image
      (IsValuativeTopology.continuous_valuation (R := K)).continuousOn
  let M : ℤ := WithZero.log (e (max γ 1))
  have hmax : e (max γ 1) ≠ 0 := by
    have hh : (0 : ValuativeRel.ValueGroupWithZero K) < max γ 1 :=
      lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    simpa using (e.toOrderIso.strictMono hh).ne'
  let shell : ℕ → Set Kˣ := fun n => {x | A (x : K) = q ^ (M - (n : ℤ))}
  have hm (n : ℕ) : MeasurableSet (shell n) :=
    (hA.comp he.measurable) (measurableSet_singleton _)
  have hO : dx ((ValuativeRel.valuation K).integer : Set K) ≠ ⊤ :=
    (IsNonarchimedeanLocalField.isCompact_closedBall K 1).measure_lt_top.ne
  have hmass (n : ℕ) : ν (shell n) ≤ dx ((ValuativeRel.valuation K).integer : Set K) := by
    dsimp [ν, KPCubicHaar.multiplicativeHaar]
    rw [Measure.comap_apply _ he.injective (fun t ht => he.measurableSet_image.mpr ht) _ (hm n)]
    apply le_trans (measure_mono ?_) (KPRamifiedBetaConductorSeries.multiplicative_shell_mass_le K dx (M - (n : ℤ)))
    rintro x ⟨u, hu, rfl⟩
    exact hu
  have hfinite (n : ℕ) : ν (shell n) ≠ ⊤ := ne_top_of_le_ne_top hO (hmass n)
  let w : ℕ → ℂ := fun n => Complex.exp (s * (Real.log (q ^ (M - (n : ℤ)))) )
  have hi (n : ℕ) : IntegrableOn f (shell n) ν := by
    have hc : IntegrableOn (fun _ : Kˣ => w n) (shell n) ν := integrableOn_const (hfinite n)
    have hd : IntegrableOn (fun x : Kˣ => φ (x : K) * w n) (shell n) ν := hc.bdd_mul (hφlc.continuous.comp Units.continuous_val).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x : Kˣ => hB (x : K)))
    exact hd.congr_fun (fun x hx => by simp only [f, shell, Set.mem_setOf_eq] at *; rw [hx]) (hm n)
  let r := Real.exp (-s.re * Real.log q)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hs) (Real.log_pos hq))
  have hw (n : ℕ) : ‖w n‖ = Real.exp (s.re * ((M : ℝ) * Real.log q)) * r ^ n := by
    rw [Complex.norm_exp]
    simp only [w, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Real.log_zpow, Int.cast_sub, Int.cast_natCast]
    rw [show s.re * (((M : ℝ) - (n : ℝ)) * Real.log q) =
      s.re * ((M : ℝ) * Real.log q) + (n : ℝ) * (-s.re * Real.log q) by ring,
      Real.exp_add, Real.exp_nat_mul]
  have hb (n : ℕ) : (∫ x in shell n, ‖f x‖ ∂ν) ≤
      (B * Real.exp (s.re * ((M : ℝ) * Real.log q)) * dx.real ((ValuativeRel.valuation K).integer : Set K)) * r ^ n := by
    have hk : ∀ x ∈ shell n, ‖f x‖ ≤ B * ‖w n‖ := by
      intro x hx
      have hf : f x = φ (x : K) * w n := by dsimp [f, w]; rw [show A (x : K) = _ from hx]
      rw [hf, norm_mul]
      exact mul_le_mul_of_nonneg_right (hB (x : K)) (norm_nonneg _)
    calc
      _ ≤ ∫ _ in shell n, B * ‖w n‖ ∂ν :=
        setIntegral_mono_on (hi n).norm (integrableOn_const (hfinite n)) (hm n) hk
      _ = (B * ‖w n‖) * ν.real (shell n) := by simp [mul_comm]
      _ ≤ (B * ‖w n‖) * dx.real ((ValuativeRel.valuation K).integer : Set K) :=
        mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hO (hmass n)) (mul_nonneg (le_trans (norm_nonneg (φ 0)) (hB 0)) (norm_nonneg _))
      _ = _ := by rw [hw]; ring
  have hint : IntegrableOn f (⋃ n, shell n) ν :=
    integrableOn_iUnion_of_summable_integral_norm hi
      (Summable.of_nonneg_of_le (fun n => integral_nonneg (fun x => norm_nonneg _)) hb
        ((summable_geometric_of_lt_one hr0 hr1).mul_left _))
  apply (integrableOn_iff_integrable_of_support_subset ?_).mp hint
  intro x hx
  have hxφ : (x : K) ∈ tsupport φ := subset_tsupport φ (by
    intro hh
    exact hx (by simp [f, hh]))
  let k : ℤ := WithZero.log (e (ValuativeRel.valuation K (x : K)))
  have hek : e (ValuativeRel.valuation K (x : K)) ≠ 0 := by
    simpa [e] using (Valuation.ne_zero_iff _).mpr x.ne_zero
  have hk : k ≤ M := (WithZero.log_le_log hek hmax).mpr
    (e.toOrderIso.monotone ((hγ ⟨(x : K), hxφ, rfl⟩).trans (le_max_left _ _)))
  refine Set.mem_iUnion.mpr ⟨(M - k).toNat, ?_⟩
  have hnk : M - (((M - k).toNat : ℕ) : ℤ) = k := by rw [Int.toNat_of_nonneg (sub_nonneg.mpr hk)]; omega
  change A (x : K) = q ^ (M - (((M - k).toNat : ℕ) : ℤ))
  rw [hnk]
  simp only [A, KPCubicHaar.abs, if_neg x.ne_zero]
  rfl

end DedekindZetaZeroFree.KPJointRegulator.MellinBetaIntegrability

end

end

section

noncomputable section
open scoped Classical

namespace DedekindZetaZeroFree.KPJointRegulator.MellinBetaIntegrability

open MeasureTheory
open scoped Topology ValuativeRel

variable (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
  [TopologicalSpace K] [IsNonarchimedeanLocalField K]

theorem exists_uniformizer_units :
    ∃ π : Kˣ, ValuativeRel.valuation K (π : K) = ValuativeRel.uniformizer K := by
  obtain ⟨x, hx⟩ := ValuativeRel.valuation_surjective
    (K := K) (ValuativeRel.uniformizer K)
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx
    exact (ValuativeRel.uniformizer_ne_zero (R := K)) hx.symm
  exact ⟨Units.mk0 x hx0, by simpa using hx⟩

theorem abs_eq_rpow_valuationExponent (y : Kˣ) :
    KPCubicHaar.abs K (y : K) =
      (KPCubicUnitIndices.residueCard K : ℝ) ^ (-KPCubicExpansion.valuationExponent K y) := by
  rw [KPCubicHaar.abs, if_neg (Units.ne_zero y)]
  congr 1
  simp only [KPCubicExpansion.valuationExponent, neg_neg]

end DedekindZetaZeroFree.KPJointRegulator.MellinBetaIntegrability

end

end

section

noncomputable section

namespace DedekindZetaZeroFree
namespace KPJointRegulator

open MeasureTheory

def cone (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (t : ℂˣ) (s : ℂ) : Prop :=
  0 < s.re ∧ s.re < 1 ∧
    (KPCubicUnitIndices.residueCard K : ℝ).rpow (-3 * s.re) < ‖(t : ℂ)‖ ∧
    ‖(t : ℂ)‖ < 1

def mellinIntegrand (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (φ : K → ℂ) (s : ℂ) (x : Kˣ) : ℂ :=
  φ (x : K) * Complex.exp (s * (Real.log (KPCubicHaar.abs K (x : K)) : ℂ))

end KPJointRegulator

open MeasureTheory KPJointRegulator

namespace KPJointRegulator
open MeasureTheory
variable (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
  [TopologicalSpace K] [IsNonarchimedeanLocalField K]

lemma abs_pos (x : K) (hx : x ≠ 0) : 0 < KPCubicHaar.abs K x := by
  have hq : 0 < (KPCubicUnitIndices.residueCard K : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2)
      (KPCubicUnitIndices.two_le_residueCard K))
  simp only [KPCubicHaar.abs, if_neg hx]
  exact zpow_pos hq _

lemma abs_continuousAt (x : K) (hx : x ≠ 0) : ContinuousAt (KPCubicHaar.abs K) x := by
  have hv := (ValuativeRel.valuation K).locally_const
    ((Valuation.ne_zero_iff (ValuativeRel.valuation K)).mpr hx)
  apply Filter.EventuallyEq.continuousAt (y := KPCubicHaar.abs K x)
  filter_upwards [hv] with y hy
  have hy0 : y ≠ 0 := by
    intro hy0
    have : ValuativeRel.valuation K x = 0 := by simpa [hy0] using hy.symm
    exact hx ((Valuation.zero_iff (ValuativeRel.valuation K)).mp this)
  simp only [KPCubicHaar.abs, if_neg hx, if_neg hy0, hy]

variable [MeasurableSpace K] [BorelSpace K]

open scoped Classical

lemma mellin_continuous (φ : K → ℂ) (hφ : IsLocallyConstant φ) (s : ℂ) :
    Continuous (mellinIntegrand K φ s) := by
  have hab : Continuous (fun x : Kˣ => KPCubicHaar.abs K (x : K)) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (abs_continuousAt K _ (Units.ne_zero x)).comp Units.continuous_val.continuousAt
  unfold mellinIntegrand
  exact (hφ.continuous.comp Units.continuous_val).mul
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (hab.log (fun x =>
        ne_of_gt (abs_pos K _ (Units.ne_zero x)))))))

end KPJointRegulator

end DedekindZetaZeroFree

end

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.ShiftedCubicBetaIntegrability
section






namespace DedekindZetaZeroFree.KPActualFullKernelArithmetic

open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open KPCubicExpansion KPCubicHaarTransport KPCubicUnitIndices ValuativeRel Filter Topology

section Generic
variable (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
  [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K]

private theorem shifted_cube_proper : IsProperMap (fun x : Kˣ => x^3) := by
 letI := IsTopologicalAddGroup.rightUniformSpace K
 haveI := isUniformAddGroup_of_addCommGroup (G := K)
 letI : (Valued.v (R := K)).RankOne :=
  { hom' := IsRankLeOne.nonempty.some.emb (R := K).comp MonoidWithZeroHom.ValueGroup₀.embedding
    strictMono' := IsRankLeOne.nonempty.some.strictMono.comp MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
 letI := Valued.toNontriviallyNormedField K (ValueGroupWithZero K)
 haveI : ProperSpace K := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K
 have hp : IsProperMap (fun x : K => x^3) := by
   convert (Polynomial.X ^ 3 : Polynomial K).isProperMap_eval (by simp) using 1
   funext x
   simp
 have hprod : IsProperMap (fun p : K × Kᵐᵒᵖ => (p.1^3, p.2^3)) := hp.prodMap (by
   simpa only [MulOpposite.op_pow] using
     (MulOpposite.opHomeomorph.isProperMap.comp hp).comp MulOpposite.opHomeomorph.symm.isProperMap)
 have hcomm : (fun p : K × Kᵐᵒᵖ => (p.1^3, p.2^3)) ∘ Units.embedProduct K =
     Units.embedProduct K ∘ (fun x : Kˣ => x^3) := by funext x; ext <;> simp [Units.embedProduct]
 apply isProperMap_of_comp_of_inj (by fun_prop) Units.continuous_embedProduct
   (by rw [← hcomm]; exact hprod.comp Units.isClosedEmbedding_embedProduct.isProperMap)
 exact Units.embedProduct_injective K

private theorem integrable_comp_cube
    (dx : Measure K) [dx.IsAddHaarMeasure] (f : Kˣ → ℂ)
    (hf : Integrable f (KPCubicHaar.multiplicativeHaar K dx)) :
    Integrable (fun y : Kˣ => f (y^3)) (KPCubicHaar.multiplicativeHaar K dx) := by
  classical
  letI := IsTopologicalAddGroup.rightUniformSpace K
  letI := isUniformAddGroup_of_addCommGroup (G := K)
  letI : BorelSpace Kˣ := ⟨by
    change MeasurableSpace.comap Units.val ‹MeasurableSpace K› = borel Kˣ
    rw [@BorelSpace.measurable_eq K _ _ _,
      Units.isEmbedding_val₀.isInducing.eq_induced, borel_comap]⟩
  letI := KPJointRegulator.MellinBetaIntegrability.localField_secondCountable K
  letI : SecondCountableTopology Kˣ := Units.isEmbedding_val₀.secondCountableTopology
  let μ := KPCubicHaar.multiplicativeHaar K dx
  have hcompact : IsCompact (Integers K : Set K) :=
    IsNonarchimedeanLocalField.isCompact_closedBall K 1
  have hopen : IsOpen (Integers K : Set K) := Valued.isOpen_integer K
  have hpos : 0 < dx (Integers K : Set K) := hopen.measure_pos (μ := dx) ⟨0, by simp⟩
  letI : μ.IsHaarMeasure := (haar_structure_and_unit_mass K dx _
    (ENNReal.toReal_pos hpos.ne' hcompact.measure_lt_top.ne)
    (ENNReal.ofReal_toReal hcompact.measure_lt_top.ne).symm).1
  let p := powMonoidHom (α := Kˣ) 3
  let H := p.range
  haveI : H.FiniteIndex := by
    haveI : Finite (Kˣ ⧸ H) := ClassFieldTheory.powerClassGroup_finite K ⟨3, by decide⟩ (by norm_num)
    exact Subgroup.finiteIndex_of_finite_quotient
  have hp : Continuous p := continuous_id.pow 3
  have hproper : IsProperMap p := shifted_cube_proper K
  have hHc : IsClosed (H : Set Kˣ) := hproper.isClosed_range
  have hHo : IsOpen (H : Set Kˣ) := H.isOpen_of_isClosed_of_finiteIndex hHc
  letI : LocallyCompactSpace H := hHo.locallyCompactSpace
  letI : SecondCountableTopology H := hHo.isOpenEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  let ν := μ.comap H.subtype
  have hi : IsOpenEmbedding H.subtype := hHo.isOpenEmbedding_subtypeVal
  letI : ν.IsHaarMeasure := Measure.IsHaarMeasure.comap (mH := inferInstance) μ hi
  let g := p.rangeRestrict
  have hg : Continuous g := hp.subtype_mk _
  have hgp : IsProperMap g := isProperMap_of_comp_of_inj hg continuous_subtype_val hproper Subtype.val_injective
  let ρ := μ.map g
  letI : ρ.IsHaarMeasure := Measure.isHaarMeasure_map μ g hg p.rangeRestrict_surjective
    (isProperMap_iff_tendsto_cocompact.mp hgp).2
  let c := Measure.haarScalarFactor ρ ν
  have heq : ρ = c • ν := Measure.isMulLeftInvariant_eq_smul ρ ν
  have hmap := congrArg (Measure.map H.subtype) heq
  rw [Measure.map_map hi.continuous.measurable hg.measurable,
    Measure.map_smul _ hi.continuous.measurable.aemeasurable,
    hi.measurableEmbedding.map_comap] at hmap
  have hr : Set.range H.subtype = (H : Set Kˣ) := by ext x; simp
  rw [hr] at hmap
  have hfi : Integrable f (μ.map p) := by
    rw [show μ.map p = c • μ.restrict (H : Set Kˣ) from hmap]
    exact hf.integrableOn.smul_measure_nnreal
  exact hfi.comp_measurable hp.measurable

open scoped Classical in
private theorem shifted_linear_integrable
    (dx : Measure K) [dx.IsAddHaarMeasure] (c : Kˣ) (b : ℂˣ)
    (s : ℂ) (hs0 : 0 < s.re) (hs1 : s.re < 1)
    (hbs : (CubicUnitCharacters.residueCard K : ℝ).rpow (-s.re) < ‖(b : ℂ)‖)
    (hb1 : ‖(b : ℂ)‖ < 1) :
    Integrable (fun v : Kˣ => if (v : K) + (c : K) = 0 then 0 else
      omega K b v * Complex.exp (-s *
        (Real.log (KPCubicHaar.abs K ((v : K) + (c : K))) : ℂ)))
      (KPCubicHaar.multiplicativeHaar K dx) := by
  classical
  letI := IsTopologicalAddGroup.rightUniformSpace K
  letI := isUniformAddGroup_of_addCommGroup (G := K)
  letI : BorelSpace Kˣ := ⟨by
    change MeasurableSpace.comap Units.val ‹MeasurableSpace K› = borel Kˣ
    rw [@BorelSpace.measurable_eq K _ _ _,
      Units.isEmbedding_val₀.isInducing.eq_induced, borel_comap]⟩
  let χ : Kˣ →ₜ* ℂˣ :=
    { toFun := fun v => b ^ valuationExponent K v
      map_one' := by simp [valuationExponent]
      map_mul' := by intro x y; rw [valuationExponent_mul, zpow_add]
      continuous_toFun := by
        apply continuous_iff_continuousAt.mpr
        intro x
        have hv := (valuation K).locally_const
          ((Valuation.ne_zero_iff (valuation K)).mpr x.ne_zero)
        apply Filter.EventuallyEq.continuousAt (y := b ^ valuationExponent K x)
        filter_upwards [Units.continuous_val.continuousAt.eventually hv] with y hy
        simp only [valuationExponent, hy] }
  obtain ⟨π, hπ⟩ := KPJointRegulator.MellinBetaIntegrability.exists_uniformizer_units K
  have hχ : ∀ u : ((valuation K).integer)ˣ,
      χ (Units.map ((valuation K).integer).subtype.toMonoidHom u) = ((1 : CubicUnitCharacters.Character K) u : ℂˣ) := by
    intro u
    change b ^ valuationExponent K (Units.map (valuation K).integer.subtype.toMonoidHom u) = 1
    rw [valuationExponent_unit, zpow_zero]
  have hb : χ π = b := by
    change b ^ valuationExponent K π = b
    rw [valuationExponent_uniformizer π hπ, zpow_one]
  have hi := integrable_character_beta K dx π hπ 1 χ hχ b hb s hs0 hs1 hbs hb1
  let μ := KPCubicHaar.multiplicativeHaar K dx
  have hcpt : IsCompact (Integers K : Set K) := IsNonarchimedeanLocalField.isCompact_closedBall K 1
  have hop : IsOpen (Integers K : Set K) := Valued.isOpen_integer K
  have hpos : 0 < dx (Integers K : Set K) := hop.measure_pos (μ := dx) ⟨0, by simp⟩
  letI : μ.IsHaarMeasure := (haar_structure_and_unit_mass K dx _
    (ENNReal.toReal_pos hpos.ne' hcpt.measure_lt_top.ne)
    (ENNReal.ofReal_toReal hcpt.measure_lt_top.ne).symm).1
  let a : Kˣ := -c
  let z : ℂ := omega K b a * Complex.exp (-s * (Real.log (KPCubicHaar.abs K (c : K)) : ℂ))
  have hj := (measurePreserving_mul_left μ a⁻¹).integrable_comp_of_integrable (hi.const_mul z)
  apply hj.congr
  filter_upwards [] with v
  let u : Kˣ := a⁻¹ * v
  have hv : v = a * u := by simp [u]
  have hr : (v : K) + (c : K) = (c : K) * (1 - (u : K)) := by
    rw [hv]
    simp only [Units.val_mul, a, Units.val_neg]
    ring
  have hu : (v : K) + (c : K) = 0 ↔ u = 1 := by
    rw [hr, mul_eq_zero, or_iff_right c.ne_zero, sub_eq_zero]
    exact ⟨fun h => Units.ext h.symm, fun h => by simp [h]⟩
  by_cases h : u = 1
  · change z * ((χ u : ℂ) * betaFunction K s u) = _
    rw [ite_eq_left (hu.mpr h)]
    simp [betaFunction, h]
  · have hn : 1 - (u : K) ≠ 0 := by
      intro he
      exact h (Units.ext (sub_eq_zero.mp he).symm)
    have hp := KPCubicHaar.abs_pos K hn
    have hcp := KPCubicHaar.abs_pos K c.ne_zero
    have he : (KPCubicHaar.abs K (1 - (u : K)) : ℂ) ^ (-s) =
        Complex.exp (-s * (Real.log (KPCubicHaar.abs K (1 - (u : K))) : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hp.ne'), ← Complex.ofReal_log hp.le]
      congr 1
      ring
    change z * ((χ u : ℂ) * betaFunction K s u) = _
    rw [ite_eq_right (fun hv0 => h (hu.mp hv0)), hr, KPCubicHaar.abs_mul,
      Real.log_mul hcp.ne' hp.ne', Complex.ofReal_add, mul_add, Complex.exp_add,
      betaFunction, ite_eq_right h, he, hv, omega_mul]
    change (omega K b a * Complex.exp _) * (omega K b u * Complex.exp _) = _
    ring

end Generic

variable (F : Type) [Field F] [NumberField F]
variable (q : HeightOneSpectrum (𝓞 F))
local instance shiftedBetaValuativeRel : ValuativeRel (q.adicCompletion F) :=
  ClassFieldTheory.finitePlaceCompletionValuativeRel F q
local instance shiftedBetaLocalField : IsNonarchimedeanLocalField (q.adicCompletion F) :=
  ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField F q
local instance shiftedBetaMeasurable : MeasurableSpace (q.adicCompletion F) :=
  borel (q.adicCompletion F)
local instance shiftedBetaBorel : BorelSpace (q.adicCompletion F) := ⟨rfl⟩

open scoped Classical in

theorem actual_shifted_beta_integrable
    (dx : Measure (q.adicCompletion F)) [dx.IsAddHaarMeasure]
    (c : (q.adicCompletion F)ˣ) (t : ℂˣ)
    (ρ : ℂ) (hcone : KPJointRegulator.cone (q.adicCompletion F) t ρ) :
    Integrable (fun y : (q.adicCompletion F)ˣ =>
      if (y : q.adicCompletion F) ^ 3 + (c : q.adicCompletion F) = 0 then 0 else
        KPCubicExpansion.omega (q.adicCompletion F) t y *
          Complex.exp (-ρ * (Real.log (KPCubicHaar.abs (q.adicCompletion F)
            ((y : q.adicCompletion F) ^ 3 + (c : q.adicCompletion F))) : ℂ)))
      (KPCubicHaar.multiplicativeHaar (q.adicCompletion F) dx) := by
  classical
  let K := q.adicCompletion F
  obtain ⟨b₀, hb₀⟩ := IsAlgClosed.exists_pow_nat_eq (t : ℂ) (by decide : 0 < 3)
  have hb0 : b₀ ≠ 0 := by
    intro h
    apply t.ne_zero
    rw [← hb₀, h]
    simp
  let b : ℂˣ := Units.mk0 b₀ hb0
  have hb : b ^ 3 = t := Units.ext hb₀
  have hnorm : ‖(b : ℂ)‖ ^ 3 = ‖(t : ℂ)‖ := by
    rw [← norm_pow, ← hb₀]
    rfl
  have hcone' := hcone
  change 0 < ρ.re ∧ ρ.re < 1 ∧
    (residueCard K : ℝ).rpow (-3 * ρ.re) < ‖(t : ℂ)‖ ∧
    ‖(t : ℂ)‖ < 1 at hcone'
  have hb1 : ‖(b : ℂ)‖ < 1 :=
    lt_of_pow_lt_pow_left₀ 3 (by positivity) (by simpa only [hnorm, one_pow] using hcone'.2.2.2)
  have hqpos : (0 : ℝ) < residueCard K := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (two_le_residueCard K)
  have hbs : (CubicUnitCharacters.residueCard K : ℝ).rpow (-ρ.re) < ‖(b : ℂ)‖ := by
    have hx : ((residueCard K : ℝ).rpow (-ρ.re)) ^ (3 : ℕ) < ‖(b : ℂ)‖ ^ (3 : ℕ) := by
      change ((residueCard K : ℝ) ^ (-ρ.re)) ^ (3 : ℕ) < ‖(b : ℂ)‖ ^ (3 : ℕ)
      rw [← Real.rpow_mul_natCast hqpos.le (-ρ.re) 3, hnorm]
      convert hcone'.2.2.1 using 1
      congr 1
      ring
    change (residueCard K : ℝ).rpow (-ρ.re) < ‖(b : ℂ)‖
    exact lt_of_pow_lt_pow_left₀ 3 (norm_nonneg _) hx
  have hi := shifted_linear_integrable K dx c b ρ hcone'.1 hcone'.2.1 hbs hb1
  have hc := integrable_comp_cube K dx _ hi
  apply hc.congr
  filter_upwards [] with y
  rw [omega_cube K t b hb]
  rfl

end
end DedekindZetaZeroFree.KPActualFullKernelArithmetic

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.Cubic.FullCenterReverseChart
section







namespace DedekindZetaZeroFree.KPActualResidueSources
open scoped NumberField Valued ValuativeRel
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalStoneVonNeumann KPLocalPrincipalSeries KPRankOneShellContinuation
open KPRankOneOpenCellKernel KPRankOneCenterInducedDiagonalComparison
open KPRankOneReverseRegulatorShellsRaw KPActualScalarBinding
noncomputable section
set_option maxHeartbeats 1000000
variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
variable (S : ActualKPBinding F ζ hζ q)
local notation "H₀" => KPExceptionalRaw.actualTorus F ζ hζ q

private theorem weyl_sheet (e : rootsOfUnity 3 F) :
    S.borel.weylCenter (S.central e) = S.central e := by
  apply Subtype.ext
  apply Subtype.ext
  rw [S.borel.weylCenter_coe, ← S.torus_full, S.borel.weyl_from_lift,
    S.torus_full, S.central_actual]
  have hc := Subgroup.mem_center_iff.mp
    (KPPGLLocalCover.centralInjection_range_le_center F ζ hζ (Sum.inr q) ⟨e,rfl⟩)
    S.borel.liftedW
  rw [mul_assoc, ← hc, ← mul_assoc, inv_mul_cancel, one_mul]

private theorem center_sheet (ε : Sign) (e : rootsOfUnity 3 F)
    (V : CenterModule S.heisenberg) :
    centerTorus F ζ hζ q S.heisenberg S.borel ε (S.central e) V =
      (KPExceptionalRaw.ordinaryIota F ζ hζ e : ℂ) • V := by
  apply Subtype.ext
  funext h
  have hc : (h * (S.central e : H₀)) = (S.central e : H₀) * h := by
    exact Subgroup.mem_center_iff.mp (S.heisenberg.central (S.central e).property) h
  cases ε
  · change V.val (h * (S.central e : H₀)) = _
    rw [hc, V.property]
    change (S.heisenberg.ω (S.central e) : ℂ) * V.val h = _
    rw [S.central_character]
    rfl
  · change V.val (h * S.borel.weyl (S.central e)) = _
    rw [← S.borel.weylCenter_coe, weyl_sheet, hc, V.property]
    change (S.heisenberg.ω (S.central e) : ℂ) * V.val h = _
    rw [S.central_character]
    rfl

variable (P : Polarization S.heisenberg)
private theorem centralTorus_eq (e : rootsOfUnity 3 F) :
    (S.openCell P).centralTorus e = (S.central e : H₀) := by
  apply Subtype.ext
  rw [← S.torus_full, (S.openCell P).central_eq, S.central_actual]

private theorem center_genuine (ε : Sign) (e : rootsOfUnity 3 F)
    (V : CenterModule S.heisenberg) :
    centerTorus F ζ hζ q S.heisenberg S.borel ε ((S.openCell P).centralTorus e) V =
      ((S.openCell P).eta e : ℂ) • V := by
  rw [centralTorus_eq, S.openCell_ordinary]
  exact center_sheet F ζ hζ q S ε e V

private theorem modulus_sq (v : (LocalField F q)ˣ) :
    normPower (LocalField F q) (v ^ 2) (1 / 2) =
      (localAbs (LocalField F q) v : ℂ) := by
  rw [normPower, show localAbs (LocalField F q) (v ^ 2) =
    localAbs (LocalField F q) v ^ 2 by simp [pow_two, localAbs_mul], Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  rw [show (1 / 2 : ℂ) * ((2 : ℝ) * Real.log (localAbs (LocalField F q) v) : ℝ) =
    (Real.log (localAbs (LocalField F q) v) : ℂ) by push_cast; ring]
  rw [← Complex.ofReal_exp, Real.exp_log (localAbs_pos _ _)]

private theorem weyl_inv : (signedWeyl F ζ hζ q)⁻¹ = signedWeyl F ζ hζ q := by
  have hs : signedWeyl F ζ hζ q ^ 2 = 1 := by
    simpa only [signedWeyl, signedWeyl_eq_prescribed_signed, KPPGLLocalCover.signedW]
      using KPPGLLocalCover.signedW_sq F ζ hζ (Sum.inr q)
  exact inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using hs)

theorem actual_reverse_chart (r : ℂˣ)
    (f : centerSectionSpace F ζ hζ q S.heisenberg S.borel .minus (-additiveParameter F q r))
    (v : (LocalField F q)ˣ) :
    f.val (signedWeyl F ζ hζ q * nLift F ζ hζ q (-(v⁻¹ : (LocalField F q)ˣ) : LocalField F q) *
      openCoordinate F ζ hζ q 0) =
    (localAbs (LocalField F q) v : ℂ) •
      ((KPExceptionalRaw.ordinaryIota F ζ hζ (kappa F ζ hζ q v 0) : ℂ) •
        reverseRoot F ζ hζ q S.heisenberg S.borel P (S.openCell P) r v
          (f.val (openCoordinate F ζ hζ q (v : LocalField F q)))) := by
  rw [← S.openCell_ordinary P]
  rw [← weyl_inv F ζ hζ q]
  change f.val ((signedWeyl F ζ hζ q)⁻¹ * nLift F ζ hζ q _ *
    ((signedWeyl F ζ hζ q)⁻¹ * nLift F ζ hζ q 0)) = _
  rw [← mul_assoc, lifted_bruhat_identity]
  rw [← (S.openCell P).central_eq, ← (S.openCell P).torus_eq, ← (S.openCell P).upper_eq]
  simp only [mul_assoc]
  rw [f.property.1, f.property.1, f.property.1]
  have hu (x : LocalField F q) (V : CenterModule S.heisenberg) :
      centerInducingAction F ζ hζ q S.heisenberg S.borel .minus (-additiveParameter F q r)
        (S.borel.upperRoot (Multiplicative.ofAdd x)) V = V := by
    simp [centerInducingAction, inducingScalar, deltaHalf, S.borel.retract_upperRoot,
      normPower, localAbs_one]
  rw [hu]
  change inducingScalar S.borel (-additiveParameter F q r) (S.borel.torus ((S.openCell P).centralTorus _)) •
    centerTorus F ζ hζ q S.heisenberg S.borel .minus (S.borel.retract (S.borel.torus ((S.openCell P).centralTorus _)))
      (inducingScalar S.borel (-additiveParameter F q r) (S.borel.torus ((S.openCell P).rootTorus v)) •
        centerTorus F ζ hζ q S.heisenberg S.borel .minus (S.borel.retract (S.borel.torus ((S.openCell P).rootTorus v)))
          (f.val (openCoordinate F ζ hζ q (0 + (v : LocalField F q))))) = _
  simp only [S.borel.retract_torus, zero_add]
  rw [center_genuine F ζ hζ q S P]
  simp only [inducingScalar, deltaHalf, S.borel.retract_torus, (S.openCell P).central_coordinate,
    (S.openCell P).coordinate_eq, normPower, localAbs_one, Real.log_one, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, one_mul, one_smul]
  change ((S.openCell P).eta (kappa F ζ hζ q v 0) : ℂ) •
    ((normPower (LocalField F q) (v ^ 2) (1 / 2) *
      normPower (LocalField F q) (v ^ 2) (-additiveParameter F q r)) • _) = _
  rw [modulus_sq]
  simp only [reverseRoot, smul_smul]
  rw [mul_left_comm]
  simp only [LinearMap.smul_apply, smul_smul, mul_assoc]

end
end DedekindZetaZeroFree.KPActualResidueSources

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.UniformLaurentInfinityGerms
section








namespace DedekindZetaZeroFree.KPActualResidueSources
open scoped NumberField Valued ValuativeRel
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalStoneVonNeumann KPLocalPrincipalSeries KPRankOneShellContinuation
open KPRankOneOpenCellKernel KPRankOneCenterInducedDiagonalComparison
open KPRankOneReverseRegulatorShellsRaw KPActualScalarBinding
noncomputable section
set_option maxHeartbeats 1000000
variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
variable (S : ActualKPBinding F ζ hζ q)
local notation "H₀" => KPExceptionalRaw.actualTorus F ζ hζ q

variable (P : Polarization S.heisenberg) [DecidableEq S.D]

theorem actual_forward_uniform_infinity_data
    (I : IwasawaData S.borel) (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (J : CenterStandardFamily F ζ hζ q S.heisenberg S.borel I μ)
    (rep : S.D → H₀) (hrep : ∀ d, S.heisenberg.π (rep d) = d) (d : S.D)
    (φ : LocalField F q → ℂ) (hφ : IsLocallyConstant φ) (hcφ : HasCompactSupport φ) :
    ∃ (L : CompactOpenLevel (Cover F ζ hζ q))
      (χ : ℤ →₀ centerCompactLevel F ζ hζ q S.heisenberg S.borel I .minus L)
      (N : ℕ),
      (L.toOpenSubgroup : Subgroup (Cover F ζ hζ q)) ≤ I.compact.toOpenSubgroup ∧
      (∀ r : ℂˣ, IsRegular F q r →
        forwardSection F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P)
          rep hrep d φ hφ hcφ r =
        centerCompactTrivialization F ζ hζ q S.heisenberg S.borel I .minus
          (-additiveParameter F q r)
          ((1 - t F q (r : ℂ))⁻¹ • χ.sum (fun n f => (r : ℂ) ^ n • f)).val) ∧
      (∀ v : (LocalField F q)ˣ, (N : ℤ) < valuationIndex F q v →
        signedWeyl F ζ hζ q * nLift F ζ hζ q (-((v⁻¹ : (LocalField F q)ˣ) : LocalField F q)) *
          openCoordinate F ζ hζ q 0 ∈ L.toOpenSubgroup) := by
  classical
  obtain ⟨L, hL, ψ, hψ⟩ := KPRankOneReverseLaurentShellExpansion.FiniteAnnulusSteps.compact_profile_uniform_laurent
    F ζ hζ q S.heisenberg S.borel P I (S.openCell P) rep hrep d φ hφ hcφ
  obtain ⟨χ, hχ⟩ := KPRankOneReverseLaurentShellExpansion.FiniteAnnulusSteps.forward_uniform_laurent_numerator
    F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P) rep hrep d φ hφ hcφ L hL ψ hψ
  have hn : Continuous (nLift F ζ hζ q) := by
    have he : nLift F ζ hζ q = fun x => (S.borel.upperRoot (Multiplicative.ofAdd x) : Cover F ζ hζ q) :=
      funext (fun x => ((S.openCell P).upper_eq x).symm)
    rw [he]
    exact continuous_subtype_val.comp (S.borel.upperRoot_continuous.comp continuous_ofAdd)
  have hn0 : nLift F ζ hζ q 0 = 1 := by
    rw [← (S.openCell P).upper_eq]
    change (S.borel.upperRoot 1 : Cover F ζ hζ q) = 1
    simp
  have ht : Continuous (fun x : LocalField F q =>
      signedWeyl F ζ hζ q * nLift F ζ hζ q (-x) * openCoordinate F ζ hζ q 0) :=
    (continuous_const.mul (hn.comp continuous_neg)).mul continuous_const
  have ht0 : signedWeyl F ζ hζ q * nLift F ζ hζ q (-(0 : LocalField F q)) *
      openCoordinate F ζ hζ q 0 = 1 := by
    simp [openCoordinate, hn0]
  have hU : {x : LocalField F q | signedWeyl F ζ hζ q * nLift F ζ hζ q (-x) *
      openCoordinate F ζ hζ q 0 ∈ L.toOpenSubgroup} ∈ nhds (0 : LocalField F q) :=
    ht.continuousAt.preimage_mem_nhds
      (L.toOpenSubgroup.isOpen.mem_nhds (by rw [ht0]; exact L.toOpenSubgroup.one_mem))
  obtain ⟨γ, hγ, hγU⟩ := (IsValuativeTopology.hasBasis_nhds_zero' (LocalField F q)).mem_iff.mp hU
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
  let m : ℤ := WithZero.log (e γ)
  refine ⟨L, χ, m.natAbs, hL, hχ, ?_⟩
  intro v hv
  have hval : valuation (LocalField F q) ((v⁻¹ : (LocalField F q)ˣ) : LocalField F q) < γ := by
    apply e.toOrderIso.lt_iff_lt.mp
    have hv0 : e (valuation (LocalField F q) (v : LocalField F q)) ≠ 0 :=
      (map_ne_zero e).2 (by simpa using v.ne_zero)
    have hγ0 : e γ ≠ 0 := (map_ne_zero e).2 hγ
    apply (WithZero.log_lt_log (by
      change e (valuation (LocalField F q) ((v⁻¹ : (LocalField F q)ˣ) : LocalField F q)) ≠ 0
      exact (map_ne_zero e).2 (by simpa using v⁻¹.ne_zero)) hγ0).mp
    change valuationIndex F q v⁻¹ < m
    have hi : valuationIndex F q v⁻¹ = -valuationIndex F q v := by
      simp [valuationIndex, Units.val_inv_eq_inv_val, map_inv₀, WithZero.log_inv]
    rw [hi]
    omega
  exact hγU hval

end
end DedekindZetaZeroFree.KPActualResidueSources

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.Cubic.InfinityIntegrandScalar
section






namespace DedekindZetaZeroFree.KPActualResidueSources
open scoped NumberField Valued ValuativeRel
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalStoneVonNeumann KPLocalPrincipalSeries KPRankOneShellContinuation
open KPRankOneOpenCellKernel KPRankOneCenterInducedDiagonalComparison
open KPRankOneReverseRegulatorShellsRaw KPActualScalarBinding
noncomputable section
set_option maxHeartbeats 1000000

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
variable (S : ActualKPBinding F ζ hζ q)
local notation "H₀" => KPExceptionalRaw.actualTorus F ζ hζ q
variable (P : Polarization S.heisenberg) [DecidableEq S.D]

omit [DecidableEq S.D] in
private theorem compact_right_invariant
    (I : IwasawaData S.borel) (L : CompactOpenLevel (Cover F ζ hζ q))
    (hL : (L.toOpenSubgroup : Subgroup (Cover F ζ hζ q)) ≤ I.compact.toOpenSubgroup)
    (ε : Sign) (z : ℂ) (ψ : centerCompactLevel F ζ hζ q S.heisenberg S.borel I ε L)
    (g j : Cover F ζ hζ q) (hj : j ∈ L.toOpenSubgroup) :
    (centerCompactTrivialization F ζ hζ q S.heisenberg S.borel I ε z ψ.val).val (g * j) =
      (centerCompactTrivialization F ζ hζ q S.heisenberg S.borel I ε z ψ.val).val g := by
  let f := centerCompactTrivialization F ζ hζ q S.heisenberg S.borel I ε z ψ.val
  let k := I.compactPart g
  let k' : I.compact.toOpenSubgroup := ⟨(k : Cover F ζ hζ q) * j,
    I.compact.toOpenSubgroup.mul_mem k.property (hL hj)⟩
  have hk : f.val (k : Cover F ζ hζ q) = ψ.val.val k := by
    change centerInducingAction F ζ hζ q S.heisenberg S.borel ε z (I.borelPart (k : Cover F ζ hζ q))
      (ψ.val.val (I.compactPart (k : Cover F ζ hζ q))) = _
    rw [I.borelPart_compact, I.compactPart_compact, map_one]
    rfl
  have hk' : f.val (k' : Cover F ζ hζ q) = ψ.val.val k' := by
    change centerInducingAction F ζ hζ q S.heisenberg S.borel ε z (I.borelPart (k' : Cover F ζ hζ q))
      (ψ.val.val (I.compactPart (k' : Cover F ζ hζ q))) = _
    rw [I.borelPart_compact, I.compactPart_compact, map_one]
    rfl
  have he : ψ.val.val k' = ψ.val.val k := ψ.property ⟨j, hj⟩ k k' rfl
  change f.val (g * j) = f.val g
  conv_lhs => rw [I.decomposition g, mul_assoc]
  change f.val ((I.borelPart g : Cover F ζ hζ q) * (k' : Cover F ζ hζ q)) = _
  rw [f.property.1, hk', he, ← hk, ← f.property.1, ← I.decomposition g]

private theorem infinity_integrand_formula
    (I : IwasawaData S.borel) (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (J : CenterStandardFamily F ζ hζ q S.heisenberg S.borel I μ)
    (rep : S.D → H₀) (hrep : ∀ d, S.heisenberg.π (rep d) = d) (d : S.D)
    (φ : LocalField F q → ℂ) (hφ : IsLocallyConstant φ) (hcφ : HasCompactSupport φ)
    (r : ℂˣ) (lam : ℂ) (h : H₀) (v : (LocalField F q)ˣ)
    (hgerm : (forwardSection F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P) rep hrep d φ hφ hcφ r).val
        (signedWeyl F ζ hζ q * nLift F ζ hζ q (-((v⁻¹ : (LocalField F q)ˣ) : LocalField F q)) *
          openCoordinate F ζ hζ q 0) =
      (forwardSection F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P) rep hrep d φ hφ hcφ r).val 1) :
    reverseIntegrand F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P) rep hrep d φ hφ hcφ r lam h v =
      ((forwardSection F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P) rep hrep d φ hφ hcφ r).val 1).val h *
        (localAbs (LocalField F q) v : ℂ)⁻¹ * normPower (LocalField F q) v lam := by
  have hb := congrArg (fun V : CenterModule S.heisenberg => V.val h)
    (actual_reverse_chart F ζ hζ q S P r
      (forwardSection F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P) rep hrep d φ hφ hcφ r) v)
  rw [hgerm] at hb
  change _ = (localAbs (LocalField F q) v : ℂ) *
    ((KPExceptionalRaw.ordinaryIota F ζ hζ (kappa F ζ hζ q v 0) : ℂ) * _) at hb
  have hp : (localAbs (LocalField F q) v : ℂ) ≠ 0 := by
    exact_mod_cast (localAbs_pos _ _).ne'
  unfold reverseIntegrand
  rw [S.openCell_ordinary P, hb]
  field_simp

private theorem forward_germ
    (I : IwasawaData S.borel) (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (J : CenterStandardFamily F ζ hζ q S.heisenberg S.borel I μ)
    (rep : S.D → H₀) (hrep : ∀ d, S.heisenberg.π (rep d) = d) (d : S.D)
    (φ : LocalField F q → ℂ) (hφ : IsLocallyConstant φ) (hcφ : HasCompactSupport φ) :
    ∃ N : ℕ, ∀ r : ℂˣ, IsRegular F q r → ∀ v : (LocalField F q)ˣ,
      (N : ℤ) < valuationIndex F q v →
      (forwardSection F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P)
        rep hrep d φ hφ hcφ r).val
        (signedWeyl F ζ hζ q * nLift F ζ hζ q (-((v⁻¹ : (LocalField F q)ˣ) : LocalField F q)) *
          openCoordinate F ζ hζ q 0) =
      (forwardSection F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P)
        rep hrep d φ hφ hcφ r).val 1 := by
  obtain ⟨L, χ, N, hL, hχ, hN⟩ := actual_forward_uniform_infinity_data F ζ hζ q S P
    I μ J rep hrep d φ hφ hcφ
  refine ⟨N, ?_⟩
  intro r hr v hv
  rw [hχ r hr]
  have hh := compact_right_invariant F ζ hζ q S I L hL .minus
    (-additiveParameter F q r)
    ((1 - t F q (r : ℂ))⁻¹ • χ.sum (fun n f => (r : ℂ) ^ n • f))
    1 _ (hN v hv)
  simpa only [one_mul] using hh

theorem actual_infinity_eventual_scalar
    (I : IwasawaData S.borel) (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (J : CenterStandardFamily F ζ hζ q S.heisenberg S.borel I μ)
    (rep : S.D → H₀) (hrep : ∀ d, S.heisenberg.π (rep d) = d) (d : S.D)
    (φ : LocalField F q → ℂ) (hφ : IsLocallyConstant φ) (hcφ : HasCompactSupport φ) :
    ∃ N : ℕ, ∀ r : ℂˣ, IsRegular F q r → ∀ (lam : ℂ) (h : H₀)
      (v : (LocalField F q)ˣ), (N : ℤ) < valuationIndex F q v →
      reverseIntegrand F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P)
        rep hrep d φ hφ hcφ r lam h v =
      ((forwardSection F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P)
        rep hrep d φ hφ hcφ r).val 1).val h *
        (localAbs (LocalField F q) v : ℂ)⁻¹ * normPower (LocalField F q) v lam := by
  obtain ⟨N, hN⟩ := forward_germ F ζ hζ q S P I μ J
    rep hrep d φ hφ hcφ
  refine ⟨N, ?_⟩
  intro r hr lam h v hv
  exact infinity_integrand_formula F ζ hζ q S P I μ J rep hrep d φ hφ hcφ
    r lam h v (hN r hr v hv)

end
end DedekindZetaZeroFree.KPActualResidueSources

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.Cubic.InfinityTailContinuation
section








namespace DedekindZetaZeroFree.KPActualResidueSources
open scoped NumberField Valued ValuativeRel
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalStoneVonNeumann KPLocalPrincipalSeries KPRankOneShellContinuation
open KPRankOneOpenCellKernel KPRankOneCenterInducedDiagonalComparison
open KPRankOneReverseRegulatorShellsRaw KPActualScalarBinding KPActualResidueSources
open KPRankOneReverseLaurentShellExpansion.InfinityTailNumeratorSteps
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
variable (S : ActualKPBinding F ζ hζ q)
local notation "H₀" => KPExceptionalRaw.actualTorus F ζ hζ q

variable (P : Polarization S.heisenberg) [DecidableEq S.D]

private theorem units_borel (K : Type*) [Field K] [TopologicalSpace K]
    [IsTopologicalDivisionRing K] [MeasurableSpace K] [BorelSpace K] : BorelSpace Kˣ := by
  constructor
  change MeasurableSpace.comap Units.val ‹MeasurableSpace K› = borel Kˣ
  rw [BorelSpace.measurable_eq (α := K),
    (Units.isEmbedding_val₀ (G₀ := K)).isInducing.eq_induced, borel_comap]

private theorem valuation_mul (u v : (LocalField F q)ˣ) :
    valuationIndex F q (u * v) = valuationIndex F q u + valuationIndex F q v := by
  simp only [valuationIndex, Units.val_mul, map_mul]
  rw [WithZero.log_mul]
  all_goals simp

private theorem exists_valuation (m : ℤ) : ∃ u : (LocalField F q)ˣ, valuationIndex F q u = m := by
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
  obtain ⟨a, ha⟩ := valuation_surjective (e.symm (WithZero.exp m))
  have ha0 : a ≠ 0 := by
    intro hh
    simp only [hh, map_zero] at ha
    have hne : e.symm (WithZero.exp m) ≠ 0 := (map_ne_zero e.symm).2 (by simp)
    exact hne ha.symm
  refine ⟨Units.mk0 a ha0, ?_⟩
  change WithZero.log (e (valuation (LocalField F q) a)) = m
  rw [ha, e.apply_symm_apply]
  simp

private theorem block_measurable (N n : ℕ) : MeasurableSet (infinityBlock F q N n) := by
  letI := units_borel (LocalField F q)
  have hc : Continuous (valuationIndex F q) := by
    apply IsLocallyConstant.continuous
    rw [IsLocallyConstant.iff_eventually_eq]
    intro v
    have hv : valuation (LocalField F q) (v : LocalField F q) ≠ 0 := by simpa using v.ne_zero
    have hh := Units.continuous_val.continuousAt.preimage_mem_nhds
      ((valuation (LocalField F q)).locally_const hv)
    filter_upwards [hh] with w hw
    exact congrArg (fun a => WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt
      (LocalField F q) a)) hw
  exact (isOpen_lt continuous_const hc).measurableSet.inter
    (isClosed_le hc continuous_const).measurableSet

private theorem haar (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [μ.IsAddHaarMeasure] : (KPCubicHaar.multiplicativeHaar K μ).IsHaarMeasure := by
  letI := IsTopologicalAddGroup.rightUniformSpace K
  haveI := isUniformAddGroup_of_addCommGroup (G := K)
  have hc : IsCompact (KPCubicUnitIndices.Integers K : Set K) :=
    IsNonarchimedeanLocalField.isCompact_closedBall K 1
  have ho : IsOpen (KPCubicUnitIndices.Integers K : Set K) := Valued.isOpen_integer K
  have hp : 0 < μ (KPCubicUnitIndices.Integers K : Set K) :=
    ho.measure_pos (μ := μ) ⟨0, by simp⟩
  exact (kp_rankone_cubic_haar_power_measure K μ _
    (ENNReal.toReal_pos hp.ne' hc.measure_lt_top.ne)
    (ENNReal.ofReal_toReal hc.measure_lt_top.ne).symm).1

private theorem weight_formula (v : (LocalField F q)ˣ) (lam : ℂ) :
    (localAbs (LocalField F q) v : ℂ)⁻¹ * normPower (LocalField F q) v lam =
    ((residueCardinality (LocalField F q) : ℂ) * Q F q lam) ^ (-valuationIndex F q v) := by
  have hq : 0 < (residueCardinality (LocalField F q) : ℝ) := by
    exact_mod_cast (Nat.card_pos (α := IsLocalRing.ResidueField
      (Valuation.integer (valuation (LocalField F q)))))
  have hn : normPower (LocalField F q) v lam = Q F q lam ^ (-valuationIndex F q v) := by
    rw [normPower, localAbs, Real.log_rpow hq, Q, ← Complex.exp_int_mul]
    congr 1
    simp only [valuationIndex]
    push_cast
    ring
  rw [hn, mul_zpow]
  congr 1
  simp only [localAbs, Real.rpow_intCast, Complex.ofReal_zpow,
    valuationIndex, zpow_neg, zpow_natCast]
  simp only [Complex.ofReal_natCast]

private theorem coefficient_expansion
    (I : IwasawaData S.borel) (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (J : CenterStandardFamily F ζ hζ q S.heisenberg S.borel I μ)
    (rep : S.D → H₀) (hrep : ∀ d, S.heisenberg.π (rep d) = d) (d : S.D)
    (φ : LocalField F q → ℂ) (hφ : IsLocallyConstant φ) (hcφ : HasCompactSupport φ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ (E₀ : Finset (ℤ × ℤ))
      (c : H₀ → ℕ → (ℤ × ℤ) → (LocalField F q)ˣ → ℂ),
      (∀ h n ij, ij ∈ E₀ → IntegrableOn (c h n ij) (infinityBlock F q N n)
        (multiplicativeMeasure F q μ)) ∧
      (∀ h n ij, ij ∈ E₀ →
        (∫ v in infinityBlock F q N n, c h n ij v ∂multiplicativeMeasure F q μ) =
          (∫ v in infinityBlock F q N 0, c h 0 ij v ∂multiplicativeMeasure F q μ) *
            ((residueCardinality (LocalField F q) : ℂ) ^ (-3 : ℤ)) ^ n) ∧
      (∀ r : ℂˣ, IsRegular F q r → ∀ lam : ℂ,
        ∀ h n v, v ∈ infinityBlock F q N n →
        reverseIntegrand F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P) rep hrep d φ hφ hcφ r lam h v =
          ((∑ ij ∈ E₀, c h n ij v * (r : ℂ) ^ ij.1 * Q F q lam ^ ij.2) /
            (1 - t F q (r : ℂ))) * (Q F q lam ^ (-3 : ℤ)) ^ n) := by
  classical
  letI := units_borel (LocalField F q)
  letI := haar (LocalField F q) μ
  obtain ⟨L, χ, N₀, hL, hχ, _⟩ := actual_forward_uniform_infinity_data
    F ζ hζ q S P I μ J rep hrep d φ hφ hcφ
  let a : H₀ → ℤ → ℂ := fun h i => ((χ i).val.val (1 : I.compact.toOpenSubgroup)).val h
  have hforward (r : ℂˣ) (hr : IsRegular F q r) (h : H₀) :
      ((forwardSection F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P) rep hrep d φ hφ hcφ r).val 1).val h =
        (∑ i ∈ χ.support, a h i * (r : ℂ) ^ i) / (1 - t F q (r : ℂ)) := by
    rw [hχ r hr]
    change (centerInducingAction F ζ hζ q S.heisenberg S.borel .minus (-additiveParameter F q r)
      (I.borelPart 1) (((1 - t F q (r : ℂ))⁻¹ •
        χ.sum (fun i f => (r : ℂ) ^ i • f)).val.val (I.compactPart 1))).val h = _
    have hb : I.borelPart 1 = 1 := by simpa using I.borelPart_compact 1
    have hk : I.compactPart 1 = 1 := by simpa using I.compactPart_compact 1
    rw [hb, hk, map_one]
    simp [Finsupp.sum, a, div_eq_mul_inv, Finset.sum_mul, mul_comm]
  obtain ⟨N₁, hscalar⟩ := actual_infinity_eventual_scalar F ζ hζ q S P I μ J
    rep hrep d φ hφ hcφ
  let cutoff := max N₀ N₁
  refine ⟨cutoff, ?_⟩
  intro N hN
  let E : Finset ℤ := Finset.Icc (-(N : ℤ) - 3) (-(N : ℤ) - 1)
  let qc : ℂ := residueCardinality (LocalField F q)
  have hq : qc ≠ 0 := by
    dsimp [qc]
    have hpos : 0 < residueCardinality (LocalField F q) := Nat.card_pos
    exact_mod_cast hpos.ne'
  let c : H₀ → ℕ → (ℤ × ℤ) → (LocalField F q)ˣ → ℂ := fun h n ij v =>
    if ij.2 = -valuationIndex F q v + 3 * (n : ℤ) then
      a h ij.1 * qc ^ (-valuationIndex F q v) else 0
  have hcscale (h : H₀) (n : ℕ) (ij : ℤ × ℤ)
      (u : (LocalField F q)ˣ) (hu : valuationIndex F q u = 3 * (n : ℤ))
      (v : (LocalField F q)ˣ) :
      c h n ij (u * v) = c h 0 ij v * (qc ^ (-3 : ℤ)) ^ n := by
    dsimp [c]
    rw [valuation_mul, hu]
    have hexp : -(3 * (n : ℤ) + valuationIndex F q v) =
        -valuationIndex F q v + (-3) * (n : ℤ) := by ring
    have htest : - (3 * (n : ℤ) + valuationIndex F q v) + 3 * (n : ℤ) =
        -valuationIndex F q v := by ring
    simp only [htest, Nat.cast_zero, mul_zero, add_zero]
    split_ifs
    · rw [hexp, zpow_add₀ hq, zpow_mul, zpow_natCast]
      ring
    · simp
  refine ⟨χ.support ×ˢ E, c, ?_, ?_, ?_⟩
  · intro h n ij _hij
    have hl : IsLocallyConstant (c h n ij) :=
      (KPRankOneReverseLaurentShellExpansion.FiniteAnnulusSteps.reverse_compact_valuationIndex_locallyConstant F q).comp
        (fun k : ℤ => if ij.2 = -k + 3 * (n : ℤ) then a h ij.1 * qc ^ (-k) else 0)
    apply (hl.continuous.continuousOn.integrableOn_compact
      (KPRankOneReverseLaurentShellExpansion.FiniteAnnulusSteps.reverse_compact_annulus_isCompact F q (N + 3 * (n + 1)))).mono_set
    intro v hv
    change -(↑(N + 3 * (n + 1)) : ℤ) ≤ valuationIndex F q v ∧
      valuationIndex F q v ≤ (↑(N + 3 * (n + 1)) : ℤ)
    change (N : ℤ) + 3 * (n : ℤ) < valuationIndex F q v ∧
      valuationIndex F q v ≤ (N : ℤ) + 3 * ((n : ℤ) + 1) at hv
    push_cast at *
    omega
  · intro h n ij _hij
    obtain ⟨u, hu⟩ := exists_valuation F q (3 * (n : ℤ))
    have htrans (v : (LocalField F q)ˣ) : u * v ∈ infinityBlock F q N n ↔
        v ∈ infinityBlock F q N 0 := by
      simp only [infinityBlock, Set.mem_setOf_eq, valuation_mul, hu]
      omega
    have hind (v : (LocalField F q)ˣ) :
        (infinityBlock F q N n).indicator (c h n ij) (u * v) =
          (infinityBlock F q N 0).indicator (c h 0 ij) v * (qc ^ (-3 : ℤ)) ^ n := by
      by_cases hv : v ∈ infinityBlock F q N 0
      · rw [Set.indicator_of_mem ((htrans v).mpr hv), Set.indicator_of_mem hv,
          hcscale h n ij u hu v]
      · rw [Set.indicator_of_notMem (fun hh => hv ((htrans v).mp hh)),
          Set.indicator_of_notMem hv, zero_mul]
    have hi := integral_mul_left_eq_self (μ := multiplicativeMeasure F q μ)
      ((infinityBlock F q N n).indicator (c h n ij)) u
    simp only [hind, integral_mul_const] at hi
    rw [integral_indicator (block_measurable F q N 0),
      integral_indicator (block_measurable F q N n)] at hi
    exact hi.symm
  · intro r hr lam h n v hv
    have hmin : N₁ ≤ N := le_trans (Nat.le_max_right _ _) hN
    have htail : (N₁ : ℤ) < valuationIndex F q v := by
      have hh : (N₁ : ℤ) ≤ N := by exact_mod_cast hmin
      have hv1 := hv.1
      change (N : ℤ) + 3 * (n : ℤ) < valuationIndex F q v at hv1
      omega
    rw [hscalar r hr lam h v htail, mul_assoc, weight_formula, hforward r hr h]
    have hk : -valuationIndex F q v + 3 * (n : ℤ) ∈ E := by
      change (N : ℤ) + 3 * (n : ℤ) < valuationIndex F q v ∧
        valuationIndex F q v ≤ (N : ℤ) + 3 * ((n : ℤ) + 1) at hv
      simp only [E, Finset.mem_Icc]
      omega
    have hsum : (∑ ij ∈ χ.support ×ˢ E,
        c h n ij v * (r : ℂ) ^ ij.1 * Q F q lam ^ ij.2) =
        (∑ i ∈ χ.support, a h i * (r : ℂ) ^ i) *
          qc ^ (-valuationIndex F q v) *
          Q F q lam ^ (-valuationIndex F q v + 3 * (n : ℤ)) := by
      rw [Finset.sum_product]
      simp only [c]
      have hs (i : ℤ) : (∑ j ∈ E,
          (if j = -valuationIndex F q v + 3 * (n : ℤ) then
            a h i * qc ^ (-valuationIndex F q v) else 0) *
              (r : ℂ) ^ i * Q F q lam ^ j) =
          a h i * qc ^ (-valuationIndex F q v) * (r : ℂ) ^ i *
            Q F q lam ^ (-valuationIndex F q v + 3 * (n : ℤ)) := by
        rw [Finset.sum_eq_single (-valuationIndex F q v + 3 * (n : ℤ))]
        · simp
        · intro j _hj hj
          simp [hj]
        · exact fun hh => (hh hk).elim
      simp only [hs, Finset.sum_mul]
      congr 2
      funext i
      ring
    rw [hsum, mul_zpow]
    have hQ : Q F q lam ≠ 0 := Complex.exp_ne_zero _
    rw [zpow_add₀ hQ, zpow_mul, zpow_natCast]
    have hcanc : (Q F q lam ^ (3 : ℤ)) ^ n * (Q F q lam ^ (-3 : ℤ)) ^ n = 1 := by
      rw [← mul_pow, ← zpow_add₀ hQ]
      norm_num
    dsimp [qc]
    simp only [div_eq_mul_inv]
    calc
      _ = ((∑ i ∈ χ.support, a h i * (r : ℂ) ^ i) *
          (1 - t F q (r : ℂ))⁻¹ *
          (residueCardinality (LocalField F q) : ℂ) ^ (-valuationIndex F q v) *
          Q F q lam ^ (-valuationIndex F q v)) *
            ((Q F q lam ^ (3 : ℤ)) ^ n * (Q F q lam ^ (-3 : ℤ)) ^ n) := by rw [hcanc]; ring
      _ = _ := by ring

variable {X : Type*} [MeasurableSpace X]

 def integratedShellNumerator (ν : Measure X) (S : Finset (ℤ × ℤ))
    (c : (ℤ × ℤ) → X → ℂ) : ShellNumerator :=
  ∑ ij ∈ S, Finsupp.single ij (∫ x, c ij x ∂ν)

private theorem evaluate_integratedShellNumerator (ν : Measure X) (S : Finset (ℤ × ℤ))
    (c : (ℤ × ℤ) → X → ℂ) (r Q : ℂ) :
    evaluateNumerator (integratedShellNumerator ν S c) r Q =
      ∑ ij ∈ S, (∫ x, c ij x ∂ν) * r ^ ij.1 * Q ^ ij.2 := by
  unfold integratedShellNumerator
  induction S using Finset.induction_on with
  | empty => simp [evaluateNumerator]
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    rw [evaluateNumerator, Finsupp.sum_add_index]
    · simp only [Finsupp.sum_single_index, mul_zero, zero_mul, add_zero]
      exact congrArg (_ + ·) ih
    · intro ij; simp
    · intro ij hij b d; ring

private theorem integral_finite_shell_expansion (ν : Measure X) (S : Finset (ℤ × ℤ))
    (c : (ℤ × ℤ) → X → ℂ) (hc : ∀ ij ∈ S, Integrable (c ij) ν)
    (r Q den : ℂ) (f : X → ℂ)
    (hf : ∀ x, f x = (∑ ij ∈ S, c ij x * r ^ ij.1 * Q ^ ij.2) / den) :
    Integrable f ν ∧ (∫ x, f x ∂ν) =
      evaluateNumerator (integratedShellNumerator ν S c) r Q / den := by
  have hi : ∀ ij ∈ S, Integrable (fun x => c ij x * r ^ ij.1 * Q ^ ij.2) ν := by
    intro ij hij
    exact ((hc ij hij).mul_const _).mul_const _
  have hs := integrable_finsetSum S hi
  have hfun : f = fun x => (∑ ij ∈ S, c ij x * r ^ ij.1 * Q ^ ij.2) / den := funext hf
  rw [hfun]
  refine ⟨hs.div_const den, ?_⟩
  simp only [div_eq_mul_inv]
  rw [integral_mul_const, integral_finsetSum S hi, evaluate_integratedShellNumerator]
  congr 1
  apply Finset.sum_congr rfl
  intro ij hij
  rw [integral_mul_const, integral_mul_const]

private theorem setIntegral_finite_shell_expansion (ν : Measure X) (E : Set X)
    (hE : MeasurableSet E) (S : Finset (ℤ × ℤ))
    (c : (ℤ × ℤ) → X → ℂ) (hc : ∀ ij ∈ S, IntegrableOn (c ij) E ν)
    (r Q den : ℂ) (f : X → ℂ)
    (hf : ∀ x ∈ E, f x = (∑ ij ∈ S, c ij x * r ^ ij.1 * Q ^ ij.2) / den) :
    IntegrableOn f E ν ∧ (∫ x in E, f x ∂ν) =
      evaluateNumerator (integratedShellNumerator (ν.restrict E) S c) r Q / den := by
  let g : X → ℂ := fun x => (∑ ij ∈ S, c ij x * r ^ ij.1 * Q ^ ij.2) / den
  obtain ⟨hi, he⟩ := integral_finite_shell_expansion (ν.restrict E) S c hc r Q den g
    (fun _ => rfl)
  exact ⟨IntegrableOn.congr_fun hi (fun x hx => (hf x hx).symm) hE,
    (setIntegral_congr_fun hE hf).trans he⟩

private theorem block_numerators
    (I : IwasawaData S.borel) (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (J : CenterStandardFamily F ζ hζ q S.heisenberg S.borel I μ)
    (rep : S.D → H₀) (hrep : ∀ d, S.heisenberg.π (rep d) = d) (d : S.D)
    (φ : LocalField F q → ℂ) (hφ : IsLocallyConstant φ) (hcφ : HasCompactSupport φ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ p : H₀ → ShellNumerator,
      ∀ r : ℂˣ, IsRegular F q r → ∀ (lam : ℂ) (h : H₀) (n : ℕ),
        IntegrableOn
          (reverseIntegrand F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P)
            rep hrep d φ hφ hcφ r lam h)
          (infinityBlock F q N n) (multiplicativeMeasure F q μ) ∧
        (∫ v in infinityBlock F q N n,
          reverseIntegrand F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P)
            rep hrep d φ hφ hcφ r lam h v ∂multiplicativeMeasure F q μ) =
          (evaluateNumerator (p h) r (Q F q lam) / (1 - t F q r)) *
            ((residueCardinality (LocalField F q) : ℂ) ^ (-3 : ℤ) *
              Q F q lam ^ (-3 : ℤ)) ^ n := by
  obtain ⟨N₀, hN₀⟩ := coefficient_expansion F ζ hζ q S P I μ J rep hrep d φ hφ hcφ
  refine ⟨N₀, ?_⟩
  intro N hN
  obtain ⟨E₀, c, hc, hscale, hexp⟩ := hN₀ N hN
  let ν := multiplicativeMeasure F q μ
  let p : H₀ → ShellNumerator := fun h =>
    integratedShellNumerator (ν.restrict (infinityBlock F q N 0)) E₀ (c h 0)
  refine ⟨p, ?_⟩
  intro r hr lam h n
  let g : (LocalField F q)ˣ → ℂ := fun v =>
    (∑ ij ∈ E₀, c h n ij v * (r : ℂ) ^ ij.1 * Q F q lam ^ ij.2) /
      (1 - t F q (r : ℂ))
  obtain ⟨hi, he⟩ := setIntegral_finite_shell_expansion ν
    (infinityBlock F q N n) (block_measurable F q N n) E₀
    (c h n) (hc h n) (r : ℂ) (Q F q lam) (1 - t F q (r : ℂ)) g
    (fun _ _ => rfl)
  have hfg := hexp r hr lam h n
  refine ⟨IntegrableOn.congr_fun (hi.mul_const ((Q F q lam ^ (-3 : ℤ)) ^ n))
    (fun v hv => (hfg v hv).symm) (block_measurable F q N n), ?_⟩
  rw [setIntegral_congr_fun (block_measurable F q N n) hfg,
    integral_mul_const, he]
  have hp : evaluateNumerator
      (integratedShellNumerator (ν.restrict (infinityBlock F q N n)) E₀ (c h n))
        r (Q F q lam) =
      evaluateNumerator (p h) r (Q F q lam) *
        ((residueCardinality (LocalField F q) : ℂ) ^ (-3 : ℤ)) ^ n := by
    rw [evaluate_integratedShellNumerator]
    change _ = evaluateNumerator
      (integratedShellNumerator (ν.restrict (infinityBlock F q N 0)) E₀ (c h 0))
      r (Q F q lam) * _
    rw [evaluate_integratedShellNumerator, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro ij hij
    rw [hscale h n ij hij]
    ring
  rw [hp, mul_pow]
  ring

private theorem norm_blocks_geometric
    (I : IwasawaData S.borel) (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (J : CenterStandardFamily F ζ hζ q S.heisenberg S.borel I μ)
    (rep : S.D → H₀) (hrep : ∀ d, S.heisenberg.π (rep d) = d) (d : S.D)
    (φ : LocalField F q → ℂ) (hφ : IsLocallyConstant φ) (hcφ : HasCompactSupport φ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ r : ℂˣ, IsRegular F q r →
      ∀ (lam : ℂ) (h : H₀) (n : ℕ),
        (∫ v in infinityBlock F q N n,
          ‖reverseIntegrand F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P)
            rep hrep d φ hφ hcφ r lam h v‖ ∂multiplicativeMeasure F q μ) =
        (∫ v in infinityBlock F q N 0,
          ‖reverseIntegrand F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P)
            rep hrep d φ hφ hcφ r lam h v‖ ∂multiplicativeMeasure F q μ) *
          ‖(residueCardinality (LocalField F q) : ℂ) ^ (-3 : ℤ) *
            Q F q lam ^ (-3 : ℤ)‖ ^ n := by
  obtain ⟨N₀, hscalar⟩ := actual_infinity_eventual_scalar F ζ hζ q S P I μ J
    rep hrep d φ hφ hcφ
  refine ⟨N₀, ?_⟩
  intro N hN r hr lam h n
  letI := units_borel (LocalField F q)
  letI := haar (LocalField F q) μ
  let b : ℂ := (residueCardinality (LocalField F q) : ℂ) * Q F q lam
  have hb : b ≠ 0 := mul_ne_zero (by
    have hq : 0 < residueCardinality (LocalField F q) := Nat.card_pos
    exact_mod_cast hq.ne') (Complex.exp_ne_zero _)
  let c : ℂ := ((forwardSection F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P) rep hrep d φ hφ hcφ r).val 1).val h
  let f : (LocalField F q)ˣ → ℂ := fun v => c * b ^ (-valuationIndex F q v)
  have he (k : ℕ) (v : (LocalField F q)ˣ) (hv : v ∈ infinityBlock F q N k) :
      reverseIntegrand F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P) rep hrep d φ hφ hcφ r lam h v = f v := by
    rw [hscalar r hr lam h v (by
      have hv1 := hv.1
      change (N : ℤ) + 3 * (k : ℤ) < valuationIndex F q v at hv1
      have hh : (N₀ : ℤ) ≤ N := by exact_mod_cast hN
      omega), mul_assoc, weight_formula]
  rw [setIntegral_congr_fun (block_measurable F q N n) (fun v hv => congrArg norm (he n v hv)),
    setIntegral_congr_fun (block_measurable F q N 0) (fun v hv => congrArg norm (he 0 v hv))]
  obtain ⟨u, hu⟩ := exists_valuation F q (3 * (n : ℤ))
  have htrans (v : (LocalField F q)ˣ) : u * v ∈ infinityBlock F q N n ↔
      v ∈ infinityBlock F q N 0 := by
    simp only [infinityBlock, Set.mem_setOf_eq, valuation_mul, hu]
    omega
  have hscale (v : (LocalField F q)ˣ) : f (u * v) = f v * (b ^ (-3 : ℤ)) ^ n := by
    dsimp [f]
    rw [valuation_mul, hu, neg_add, zpow_add₀ hb]
    have hh : b ^ (-(3 * (n : ℤ))) = (b ^ (-3 : ℤ)) ^ n := by
      rw [← zpow_natCast, ← zpow_mul]
      congr 1
    rw [hh]
    ring
  have hind (v : (LocalField F q)ˣ) :
      (infinityBlock F q N n).indicator (fun v => ‖f v‖) (u * v) =
      (infinityBlock F q N 0).indicator (fun v => ‖f v‖) v * ‖(b ^ (-3 : ℤ)) ^ n‖ := by
    by_cases hv : v ∈ infinityBlock F q N 0
    · rw [Set.indicator_of_mem ((htrans v).mpr hv), Set.indicator_of_mem hv, hscale, norm_mul]
    · rw [Set.indicator_of_notMem (fun hh => hv ((htrans v).mp hh)),
        Set.indicator_of_notMem hv, zero_mul]
  have hi := integral_mul_left_eq_self (μ := multiplicativeMeasure F q μ)
    ((infinityBlock F q N n).indicator (fun v => ‖f v‖)) u
  simp only [hind, integral_mul_const] at hi
  rw [integral_indicator (block_measurable F q N 0),
    integral_indicator (block_measurable F q N n)] at hi
  rw [← hi]
  congr 1
  dsimp [b]
  rw [mul_zpow, norm_pow]

private theorem infinityTail_norm_Q (lam : ℂ) :
    ‖Q F q lam‖ = (residueCardinality (LocalField F q) : ℝ).rpow (-lam.re) := by
  have hq : 0 < (residueCardinality (LocalField F q) : ℝ) := by
    have h : 1 < residueCardinality (LocalField F q) := Finite.one_lt_card
    exact_mod_cast (lt_trans Nat.zero_lt_one h)
  simp only [Q, Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
    Complex.neg_im, Complex.ofReal_im, mul_zero, sub_zero, Real.rpow_eq_pow,
    Real.rpow_def_of_pos hq]
  congr 1
  ring

private theorem infinityTail_ratio_norm (lam : ℂ) :
    ‖(residueCardinality (LocalField F q) : ℂ) ^ (-3 : ℤ) * Q F q lam ^ (-3 : ℤ)‖ =
      (residueCardinality (LocalField F q) : ℝ).rpow (3 * lam.re - 3) := by
  have hq : 0 < (residueCardinality (LocalField F q) : ℝ) := by
    have h : 1 < residueCardinality (LocalField F q) := Finite.one_lt_card
    exact_mod_cast (lt_trans Nat.zero_lt_one h)
  rw [norm_mul, norm_zpow, norm_zpow, infinityTail_norm_Q F q]
  have hn : ‖(residueCardinality (LocalField F q) : ℂ)‖ =
      (residueCardinality (LocalField F q) : ℝ) := by simp
  rw [hn, Real.rpow_eq_pow, ← Real.rpow_intCast, ← Real.rpow_intCast,
    ← Real.rpow_mul hq.le, ← Real.rpow_add hq, Real.rpow_eq_pow]
  congr 1
  norm_num
  ring

private theorem infinityTail_ratio_norm_lt_one (lam : ℂ) (hlam : lam.re < 1) :
    ‖(residueCardinality (LocalField F q) : ℂ) ^ (-3 : ℤ) * Q F q lam ^ (-3 : ℤ)‖ < 1 := by
  rw [infinityTail_ratio_norm F q, Real.rpow_eq_pow]
  have hq : 1 < (residueCardinality (LocalField F q) : ℝ) := by
    have h : 1 < residueCardinality (LocalField F q) := Finite.one_lt_card
    exact_mod_cast h
  exact Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)

private theorem infinityBlock_pairwise_disjoint (N : ℕ) :
    Pairwise (fun n m : ℕ => Disjoint (infinityBlock F q N n)
      (infinityBlock F q N m)) := by
  intro n m hnm
  rw [Set.disjoint_left]
  intro v hv hw
  simp only [infinityBlock, Set.mem_setOf_eq] at hv hw
  rcases lt_or_gt_of_ne hnm with h | h
  · have : (n : ℤ) + 1 ≤ (m : ℤ) := by exact_mod_cast h
    omega
  · have : (m : ℤ) + 1 ≤ (n : ℤ) := by exact_mod_cast h
    omega

private theorem infinityBlock_iUnion (N : ℕ) :
    (⋃ n : ℕ, infinityBlock F q N n) = infinityRegion F q N := by
  ext v
  simp only [infinityBlock, infinityRegion, Set.mem_iUnion, Set.mem_setOf_eq]
  constructor
  · rintro ⟨n, h1, h2⟩
    push_cast
    omega
  · intro hv
    push_cast at hv
    let k : ℕ := (valuationIndex F q v - (N : ℤ) - 1).toNat
    have hk : (k : ℤ) = valuationIndex F q v - (N : ℤ) - 1 := by
      dsimp [k]
      exact Int.toNat_of_nonneg (by omega)
    refine ⟨k / 3, ?_⟩
    have hmod := Nat.mod_lt k (by decide : 0 < 3)
    have hdiv := Nat.mod_add_div k 3
    push_cast
    omega

theorem actual_infinity_tail_specialization
    (I : IwasawaData S.borel) (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (J : CenterStandardFamily F ζ hζ q S.heisenberg S.borel I μ)
    (rep : S.D → H₀) (hrep : ∀ d, S.heisenberg.π (rep d) = d) (d : S.D)
    (φ : LocalField F q → ℂ) (hφ : IsLocallyConstant φ) (hcφ : HasCompactSupport φ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ p : H₀ → ShellNumerator,
      ∀ r : ℂˣ, IsRegular F q r → ∀ lam : ℂ, lam.re < 1 → ∀ h : H₀,
        IntegrableOn
          (reverseIntegrand F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P)
            rep hrep d φ hφ hcφ r lam h)
          (infinityRegion F q N) (multiplicativeMeasure F q μ) ∧
        Summable (fun n : ℕ => ∫ v in infinityBlock F q N n,
          ‖reverseIntegrand F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P)
            rep hrep d φ hφ hcφ r lam h v‖ ∂multiplicativeMeasure F q μ) ∧
        (∀ n : ℕ,
          IntegrableOn
            (reverseIntegrand F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P)
              rep hrep d φ hφ hcφ r lam h)
            (infinityBlock F q N n) (multiplicativeMeasure F q μ) ∧
          (∫ v in infinityBlock F q N n,
            reverseIntegrand F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P)
              rep hrep d φ hφ hcφ r lam h v ∂multiplicativeMeasure F q μ) =
            (evaluateNumerator (p h) r (Q F q lam) / (1 - t F q r)) *
              ((residueCardinality (LocalField F q) : ℂ) ^ (-3 : ℤ) *
                Q F q lam ^ (-3 : ℤ)) ^ n) ∧
        (∫ v in infinityRegion F q N,
          reverseIntegrand F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P)
            rep hrep d φ hφ hcφ r lam h v ∂multiplicativeMeasure F q μ) =
          evaluateNumerator (p h) r (Q F q lam) /
            ((1 - t F q r) * infinityFactor F q (Q F q lam)) := by
  obtain ⟨N₁, h₁⟩ := block_numerators F ζ hζ q S P I μ J rep hrep d φ hφ hcφ
  obtain ⟨N₂, h₂⟩ := norm_blocks_geometric F ζ hζ q S P I μ J rep hrep d φ hφ hcφ
  refine ⟨max N₁ N₂, ?_⟩
  intro N hN
  have hn₁ : N₁ ≤ N := le_trans (Nat.le_max_left _ _) hN
  have hn₂ : N₂ ≤ N := le_trans (Nat.le_max_right _ _) hN
  obtain ⟨p, hp⟩ := h₁ N hn₁
  refine ⟨p, ?_⟩
  intro r hr lam hlam h
  have hratio := infinityTail_ratio_norm_lt_one F q lam hlam
  have hs : Summable (fun n : ℕ => ∫ v in infinityBlock F q N n,
      ‖reverseIntegrand F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P)
        rep hrep d φ hφ hcφ r lam h v‖ ∂multiplicativeMeasure F q μ) := by
    have hefun : (fun n : ℕ => ∫ v in infinityBlock F q N n,
        ‖reverseIntegrand F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P)
          rep hrep d φ hφ hcφ r lam h v‖ ∂multiplicativeMeasure F q μ) =
        (fun n : ℕ => (∫ v in infinityBlock F q N 0,
          ‖reverseIntegrand F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P)
            rep hrep d φ hφ hcφ r lam h v‖ ∂multiplicativeMeasure F q μ) *
          ‖(residueCardinality (LocalField F q) : ℂ) ^ (-3 : ℤ) *
            Q F q lam ^ (-3 : ℤ)‖ ^ n) := funext (h₂ N hn₂ r hr lam h)
    rw [hefun]
    exact (summable_geometric_of_lt_one (norm_nonneg _) hratio).mul_left _
  have hi : IntegrableOn
      (reverseIntegrand F ζ hζ q S.heisenberg S.borel P I μ J (S.openCell P)
        rep hrep d φ hφ hcφ r lam h)
      (⋃ n : ℕ, infinityBlock F q N n) (multiplicativeMeasure F q μ) :=
    integrableOn_iUnion_of_summable_integral_norm (fun n => (hp r hr lam h n).1) hs
  have hsum := hasSum_integral_iUnion (block_measurable F q N)
    (infinityBlock_pairwise_disjoint F q N) hi
  rw [infinityBlock_iUnion F q N] at hi hsum
  refine ⟨hi, hs, hp r hr lam h, ?_⟩
  simp_rw [(hp r hr lam h _).2] at hsum
  have hg := (hasSum_geometric_of_norm_lt_one hratio).mul_left
    (evaluateNumerator (p h) r (Q F q lam) / (1 - t F q r))
  have he := hsum.unique hg
  simpa only [infinityFactor, div_eq_mul_inv, mul_inv_rev, mul_assoc,
    mul_left_comm, mul_comm] using he

end
end DedekindZetaZeroFree.KPActualResidueSources

end
