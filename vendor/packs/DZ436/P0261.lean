-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0260
public import DedekindZetaZeroFree.Arithmetic.RayClasses.Character

@[expose] public section

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.LocalFields.ValuationShellMeasure
section






noncomputable section
namespace DedekindZetaZeroFree.KPRankOneShellRepair
open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalPrincipalSeries
variable (F : Type) [Field F] [NumberField F] (q : HeightOneSpectrum (𝓞 F))

def actualShell (m : ℤ) : Set (LocalField F q) :=
  {x | (residueCardinality (LocalField F q) : ℝ) ^ (m - 1) <
      KPCubicHaar.abs (LocalField F q) x ∧
    KPCubicHaar.abs (LocalField F q) x ≤ (residueCardinality (LocalField F q) : ℝ) ^ m}

theorem actualAbs_units (v : (LocalField F q)ˣ) :
    localAbs (LocalField F q) v = KPCubicHaar.abs (LocalField F q) (v : LocalField F q) := by
  simp only [localAbs, KPCubicHaar.abs, if_neg v.ne_zero]
  rw [Real.rpow_intCast]
  rfl

end DedekindZetaZeroFree.KPRankOneShellRepair

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.LocalFields.CompactCoreShellPartition
section






noncomputable section
namespace DedekindZetaZeroFree.KPRankOneShellRepair
open scoped NumberField Valued
open NumberField IsDedekindDomain ValuativeRel
open KPLocalExceptionalConstruction KPLocalPrincipalSeries
variable (F : Type) [Field F] [NumberField F] (q : HeightOneSpectrum (𝓞 F))

private theorem abs_bound (m : ℤ) (x : LocalField F q) :
    KPCubicHaar.abs (LocalField F q) x ≤ (residueCardinality (LocalField F q) : ℝ) ^ m ↔
    valuation (LocalField F q) x ≤
      (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)).symm (WithZero.exp m) := by
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
  have hq : (1 : ℝ) < residueCardinality (LocalField F q) := by
    exact_mod_cast (Finite.one_lt_card (α := IsLocalRing.ResidueField (valuation (LocalField F q)).integer))
  by_cases hx : x = 0
  · simp [hx, (zpow_pos (lt_trans zero_lt_one hq) m).le]
  have hv : e (valuation (LocalField F q) x) ≠ 0 := by
    exact (map_ne_zero e).mpr ((valuation (LocalField F q)).ne_zero_iff.mpr hx)
  simp only [KPCubicHaar.abs, if_neg hx]
  change (residueCardinality (LocalField F q) : ℝ) ^ WithZero.log (e (valuation (LocalField F q) x)) ≤
    (residueCardinality (LocalField F q) : ℝ) ^ m ↔ _
  rw [zpow_le_zpow_iff_right₀ hq]
  rw [← e.toOrderIso.le_iff_le]
  change _ ↔ e (valuation (LocalField F q) x) ≤ e (e.symm (WithZero.exp m))
  rw [e.apply_symm_apply]
  conv_rhs => rw [← WithZero.exp_log hv]
  exact WithZero.exp_le_exp.symm

private theorem core_compact (m : ℤ) : IsCompact {x : LocalField F q | KPCubicHaar.abs (LocalField F q) x ≤
    (residueCardinality (LocalField F q) : ℝ) ^ m} := by
  simp_rw [abs_bound]
  exact IsNonarchimedeanLocalField.isCompact_closedBall _ _

private theorem outer_closed (m : ℤ) : IsClosed {x : LocalField F q | (residueCardinality (LocalField F q) : ℝ) ^ (m - 1) < KPCubicHaar.abs (LocalField F q) x} := by
  have he : {x : LocalField F q | (residueCardinality (LocalField F q) : ℝ) ^ (m - 1) < KPCubicHaar.abs (LocalField F q) x} =
      {x : LocalField F q | valuation (LocalField F q) x ≤
        (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)).symm (WithZero.exp (m - 1))}ᶜ := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_compl_iff, not_le, ← abs_bound F q]
  rw [he]
  apply IsOpen.isClosed_compl
  obtain ⟨a, ha⟩ := valuation_surjective
    ((IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)).symm (WithZero.exp (m - 1)))
  rw [← ha]
  simp_rw [← (valuation (LocalField F q)).restrict_le_iff]
  apply Valuation.isOpen_closedBall
  have hnon : valuation (LocalField F q) a ≠ 0 := by rw [ha]; simp
  exact (map_ne_zero (valuation (LocalField F q)).restrict).mpr
    ((valuation (LocalField F q)).ne_zero_iff.mp hnon)

theorem actual_shell_compact_partition (M : ℕ) :
    let B : Set (LocalField F q) :=
      {x | KPCubicHaar.abs (LocalField F q) x ≤
        (residueCardinality (LocalField F q) : ℝ) ^ ((M : ℤ) - 1)}
    IsCompact B ∧ MeasurableSet B ∧
      (∀ m : ℤ, IsCompact (actualShell F q m) ∧ MeasurableSet (actualShell F q m)) ∧
      Disjoint B (⋃ n : ℕ, actualShell F q ((M + n : ℕ) : ℤ)) ∧
      B ∪ (⋃ n : ℕ, actualShell F q ((M + n : ℕ) : ℤ)) = Set.univ := by
  dsimp only
  have hq : (1 : ℝ) < residueCardinality (LocalField F q) := by
    exact_mod_cast (Finite.one_lt_card (α := IsLocalRing.ResidueField (valuation (LocalField F q)).integer))
  have hB := core_compact F q ((M : ℤ) - 1)
  refine ⟨hB, hB.measurableSet, ?_, ?_, ?_⟩
  · intro m
    have hc : IsCompact (actualShell F q m) := by
      simpa only [actualShell, Set.setOf_and, Set.inter_comm] using
        (core_compact F q m).inter_right (outer_closed F q m)
    exact ⟨hc, hc.measurableSet⟩
  · rw [Set.disjoint_left]
    intro x hx ht
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ht
    have hm : (M : ℤ) - 1 ≤ ((M + n : ℕ) : ℤ) - 1 := by omega
    have hh := (zpow_le_zpow_right₀ hq.le hm)
    exact (not_lt_of_ge (hx.trans hh)) hn.1
  · apply Set.eq_univ_of_forall
    intro x
    by_cases hx : KPCubicHaar.abs (LocalField F q) x ≤
        (residueCardinality (LocalField F q) : ℝ) ^ ((M : ℤ) - 1)
    · exact Or.inl hx
    · apply Or.inr
      have hx0 : x ≠ 0 := by
        intro he
        apply hx
        simp [he, (zpow_pos (lt_trans zero_lt_one hq) ((M : ℤ) - 1)).le]
      let j : ℤ := WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
        (valuation (LocalField F q) x))
      have habs : KPCubicHaar.abs (LocalField F q) x =
          (residueCardinality (LocalField F q) : ℝ) ^ j := by
        simp only [KPCubicHaar.abs, if_neg hx0]
        rfl
      have hj : (M : ℤ) ≤ j := by
        rw [habs, zpow_le_zpow_iff_right₀ hq] at hx
        omega
      let n : ℕ := (j - M).toNat
      have hn : ((M + n : ℕ) : ℤ) = j := by
        dsimp [n]
        rw [Int.toNat_of_nonneg (by omega)]
        omega
      apply Set.mem_iUnion.mpr
      refine ⟨n, ?_⟩
      change _ < KPCubicHaar.abs (LocalField F q) x ∧ KPCubicHaar.abs (LocalField F q) x ≤ _
      rw [hn, habs]
      exact ⟨(zpow_lt_zpow_iff_right₀ hq).mpr (by omega), le_rfl⟩

end DedekindZetaZeroFree.KPRankOneShellRepair

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.AffineInvariance
section






noncomputable section
namespace DedekindZetaZeroFree.KPRankOneShellRepair.CompactBorel
open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalPrincipalSeries
variable (F : Type) [Field F] [NumberField F] (q : HeightOneSpectrum (𝓞 F))

theorem integral_affine (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (a : (LocalField F q)ˣ) (ha : localAbs (LocalField F q) a = 1)
    (t : LocalField F q) (f : LocalField F q → ℂ) :
    (∫ x, f ((a : LocalField F q) * x + t) ∂μ) = ∫ x, f x ∂μ := by
  have hm : Measure.map (fun x : LocalField F q => (a : LocalField F q) * x) μ = μ := by
    have HH := NonarchimedeanHaarScaling.map_mul (LocalField F q) μ (a : LocalField F q) a.ne_zero
    rw [← actualAbs_units F q a, ha] at HH
    simpa using HH
  have he : MeasurableEmbedding (fun x : LocalField F q => (a : LocalField F q) * x) :=
    (Homeomorph.mulLeft₀ (a : LocalField F q) a.ne_zero).isClosedEmbedding.measurableEmbedding
  have HH := he.integral_map (μ := μ) (fun x => f (x + t))
  rw [hm] at HH
  exact HH.symm.trans (integral_add_right_eq_self f t)

end DedekindZetaZeroFree.KPRankOneShellRepair.CompactBorel

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.StandardIntegralBorelCovariance
section







noncomputable section
namespace DedekindZetaZeroFree.KPRankOneShellActualBorel
open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation KPRankOneShellRepair
variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)

private theorem localAbs_inv (a : (LocalField F q)ˣ) :
    localAbs (LocalField F q) a⁻¹ = (localAbs (LocalField F q) a)⁻¹ := by
  have hh := localAbs_mul (LocalField F q) a a⁻¹
  rw [mul_inv_cancel, localAbs_one] at hh
  exact eq_inv_of_mul_eq_one_left (by simpa [mul_comm] using hh.symm)

private theorem scalar_weyl (s : ℂ) (b : S.borel.B) :
    (localAbs (LocalField F q) (S.borel.coordinate (S.borel.retract b)) : ℂ) *
      inducingScalar S.borel s (S.borel.torus (S.borel.weyl (S.borel.retract b))) =
        inducingScalar S.borel (-s) b := by
  let a := S.borel.coordinate (S.borel.retract b)
  have ha := localAbs_pos (LocalField F q) a
  have hc : (localAbs (LocalField F q) a : ℂ) =
      Complex.exp (Real.log (localAbs (LocalField F q) a) : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log ha]
  simp only [inducingScalar, deltaHalf, normPower, S.borel.retract_torus,
    KPRankOneReversePairGeneric.GraphTwist.coordinate_weyl_inverse,
    localAbs_inv, Real.log_inv, Complex.ofReal_neg]
  change (localAbs (LocalField F q) a : ℂ) *
    (Complex.exp ((1 / 2 : ℂ) * -(Real.log (localAbs (LocalField F q) a) : ℂ)) *
      Complex.exp (s * -(Real.log (localAbs (LocalField F q) a) : ℂ))) = _
  rw [hc, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

theorem source_weyl_action_jacobian (ε : Sign) (s : ℂ) (b : S.borel.B)
    (v : InducedModule P) :
    (localAbs (LocalField F q) (S.borel.coordinate (S.borel.retract b)) : ℂ) •
      inducingAction S.borel P (sourceSign ε) s
        (S.borel.torus (S.borel.weyl (S.borel.retract b))) v =
      inducingAction S.borel P (targetSign ε) (-s) b v := by
  have hs := scalar_weyl F ζ hζ q S s b
  change (localAbs (LocalField F q) (S.borel.coordinate (S.borel.retract b)) : ℂ) •
    (inducingScalar S.borel s (S.borel.torus (S.borel.weyl (S.borel.retract b))) •
      borelAction S.borel P (sourceSign ε)
        (S.borel.torus (S.borel.weyl (S.borel.retract b))) v) =
    inducingScalar S.borel (-s) b • borelAction S.borel P (targetSign ε) b v
  rw [smul_smul, hs]
  congr 1
  cases ε with
  | plus =>
    change tau P (S.borel.retract (S.borel.torus (S.borel.weyl (S.borel.retract b)))) v =
      tau P (S.borel.weyl (S.borel.retract b)) v
    rw [S.borel.retract_torus]
  | minus =>
    change tau P (S.borel.weyl (S.borel.retract
      (S.borel.torus (S.borel.weyl (S.borel.retract b))))) v = tau P (S.borel.retract b) v
    rw [S.borel.retract_torus, CompactBorel.weyl_involutive F ζ hζ q S P]

theorem integral_affine_jacobian (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (a : (LocalField F q)ˣ) (t : LocalField F q) (f : LocalField F q → ℂ) :
    (∫ x, f ((a : LocalField F q) * x + t) ∂μ) =
      ((localAbs (LocalField F q) a)⁻¹ : ℂ) * ∫ x, f x ∂μ := by
  have he : MeasurableEmbedding (fun x : LocalField F q => (a : LocalField F q) * x) :=
    (Homeomorph.mulLeft₀ (a : LocalField F q) a.ne_zero).isClosedEmbedding.measurableEmbedding
  have hh := he.integral_map (μ := μ) (fun x => f (x + t))
  rw [NonarchimedeanHaarScaling.map_mul (LocalField F q) μ (a : LocalField F q) a.ne_zero,
    ← actualAbs_units F q a, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (localAbs_pos (LocalField F q) a).le,
    integral_add_right_eq_self f t] at hh
  simpa [Complex.real_smul] using hh.symm

theorem standardIntegral_borel_covariance
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (ε : Sign) (s : ℂ)
    (φ : compactPicture S.borel P S.iwasawa (sourceSign ε))
    (b : S.borel.B) (g : ActualCover F ζ hζ q) (h : actualTorus F ζ hζ q) :
    standardIntegralCoordinate (LocalField F q) S.borel P S.iwasawa μ ε s φ (b * g) h =
      ∫ x : LocalField F q,
        (inducingAction S.borel P (targetSign ε) (targetParameter ε s) b
          ((compactTrivialization S.borel P S.iwasawa (sourceSign ε) (sourceParameter ε s) φ).val
            (kernelW (LocalField F q) S.borel ε * S.borel.upperRoot (Multiplicative.ofAdd x) * g))).val h ∂μ := by
  let f := compactTrivialization S.borel P S.iwasawa (sourceSign ε) (sourceParameter ε s) φ
  obtain ⟨t, ht⟩ := S.borel.borel_decomposition b
  let a := (S.borel.coordinate (S.borel.retract b))⁻¹
  let T : LocalField F q → ℂ := fun x =>
    (inducingAction S.borel P (sourceSign ε) (sourceParameter ε s)
      (S.borel.torus (S.borel.weyl (S.borel.retract b)))
      (f.val (kernelW (LocalField F q) S.borel ε * S.borel.upperRoot (Multiplicative.ofAdd x) * g))).val h
  have hp (x : LocalField F q) :
      (f.val (kernelW (LocalField F q) S.borel ε * S.borel.upperRoot (Multiplicative.ofAdd x) * (b * g))).val h =
        T ((a : LocalField F q) * x + Multiplicative.toAdd t) := by
    have hh := congrArg (fun z : ActualCover F ζ hζ q => z * g)
      (CompactBorel.kernel_borel F ζ hζ q S P ε b t ht x)
    simp only [mul_assoc] at hh ⊢
    rw [hh, f.property.1]
    simp only [T, a, mul_assoc]
  change (∫ x, (f.val (kernelW (LocalField F q) S.borel ε *
    S.borel.upperRoot (Multiplicative.ofAdd x) * (b * g))).val h ∂μ) = _
  simp_rw [hp]
  rw [integral_affine_jacobian F q μ a (Multiplicative.toAdd t) T,
    localAbs_inv]
  simp only [Complex.ofReal_inv, inv_inv]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  exact congrArg (fun v : InducedModule P => v.val h)
    (source_weyl_action_jacobian F ζ hζ q S P ε (sourceParameter ε s) b
      (f.val (kernelW (LocalField F q) S.borel ε * S.borel.upperRoot (Multiplicative.ofAdd x) * g)))

theorem standardIntegral_borel_coordinate
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (ε : Sign) (s : ℂ)
    (φ : compactPicture S.borel P S.iwasawa (sourceSign ε))
    (b : S.borel.B) (g : ActualCover F ζ hζ q) (h : actualTorus F ζ hζ q) :
    standardIntegralCoordinate (LocalField F q) S.borel P S.iwasawa μ ε s φ (b * g) h =
      inducingScalar S.borel (targetParameter ε s) b *
        standardIntegralCoordinate (LocalField F q) S.borel P S.iwasawa μ ε s φ g
          (h * (if targetSign ε = .plus then S.borel.retract b else S.borel.weyl (S.borel.retract b))) := by
  rw [standardIntegral_borel_covariance F ζ hζ q S P μ ε s φ b g h]
  unfold standardIntegralCoordinate
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  cases ε <;> rfl

end DedekindZetaZeroFree.KPRankOneShellActualBorel

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Poisson.GaussianLattice
section






/-
Copyright (c) 2026 The FLT Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FLT Project
-/

/-
Vendored from https://github.com/LeanPool/lean-pool,
commit 68aa6ee63d20ad76bcc15f595adfc72949991f06.
Original source: LeanPool/Odlyzko/Theta/PoissonSummation.lean (1,335 lines).
Port to Lean 4.35.0-rc2: namespace and local imports renamed;
upstream module visibility syntax removed. Original proofs retained.
The full upstream Apache-2.0 license is included in the repository root LICENSE.
-/

noncomputable section

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable {ι : Type*}

def torusQuotientMap (x : ι → ℝ) : UnitAddTorus ι :=
  fun i ↦ (x i : UnitAddCircle)

theorem isOpenQuotientMap_torusQuotientMap :
    IsOpenQuotientMap (torusQuotientMap : (ι → ℝ) → UnitAddTorus ι) := by
  change IsOpenQuotientMap
    (Pi.map fun _ : ι ↦ ((↑) : ℝ → UnitAddCircle))
  exact IsOpenQuotientMap.piMap fun _ ↦
    QuotientAddGroup.isOpenQuotientMap_mk

theorem surjective_torusQuotientMap :
    Function.Surjective
      (torusQuotientMap : (ι → ℝ) → UnitAddTorus ι) :=
  isOpenQuotientMap_torusQuotientMap.surjective

theorem exists_intPi_add_of_torusQuotientMap_eq
    {x y : ι → ℝ} (h : torusQuotientMap x = torusQuotientMap y) :
    ∃ n : ι → ℤ, y = x + fun i ↦ (n i : ℝ) := by
  classical
  have hi (i : ι) :
      ∃ n : ℤ, y i = x i + (n : ℝ) := by
    have hz : ((y i - x i : ℝ) : UnitAddCircle) = 0 := by
      change (y i : UnitAddCircle) - (x i : UnitAddCircle) = 0
      rw [sub_eq_zero]
      exact (congrFun h i).symm
    obtain ⟨n, hn⟩ :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
    grind
  choose n hn using hi
  exact ⟨n, funext hn⟩

theorem torusQuotientMap_add_intPi
    (x : ι → ℝ) (n : ι → ℤ) :
    torusQuotientMap (x + fun i ↦ (n i : ℝ)) =
      torusQuotientMap x := by
  ext i
  simp [torusQuotientMap]

noncomputable def intPeriodization (f : (ι → ℝ) → ℂ) (x : ι → ℝ) : ℂ :=
  ∑' n : ι → ℤ, f (x + fun i ↦ (n i : ℝ))

theorem intPeriodization_add_intPi
    (f : (ι → ℝ) → ℂ) (x : ι → ℝ) (k : ι → ℤ) :
    intPeriodization f (x + fun i ↦ (k i : ℝ)) =
      intPeriodization f x := by
  unfold intPeriodization
  calc
    (∑' n : ι → ℤ,
        f ((x + fun i ↦ (k i : ℝ)) + fun i ↦ (n i : ℝ))) =
        ∑' n : ι → ℤ,
          f (x + fun i ↦ ((k + n) i : ℝ)) := by
      apply tsum_congr
      intro n
      congr 1
      funext i
      simp [add_assoc]
    _ = ∑' n : ι → ℤ, f (x + fun i ↦ (n i : ℝ)) :=
      Equiv.tsum_eq (Equiv.addLeft k)
        (fun n : ι → ℤ ↦ f (x + fun i ↦ (n i : ℝ)))

theorem intPeriodization_eq_of_torusQuotientMap_eq
    (f : (ι → ℝ) → ℂ) {x y : ι → ℝ}
    (h : torusQuotientMap x = torusQuotientMap y) :
    intPeriodization f x = intPeriodization f y := by
  obtain ⟨n, rfl⟩ := exists_intPi_add_of_torusQuotientMap_eq h
  exact (intPeriodization_add_intPi f x n).symm

noncomputable def torusLift {A : Type*} (f : (ι → ℝ) → A) :
    UnitAddTorus ι → A :=
  fun x ↦ f (Function.surjInv surjective_torusQuotientMap x)

theorem torusLift_comp_torusQuotientMap {A : Type*}
    (f : (ι → ℝ) → A)
    (hf : ∀ x y, torusQuotientMap x = torusQuotientMap y → f x = f y) :
    torusLift f ∘ torusQuotientMap = f := by
  funext x
  apply hf
  exact Function.rightInverse_surjInv
    surjective_torusQuotientMap (torusQuotientMap x)

theorem continuous_torusLift {A : Type*} [TopologicalSpace A]
    (f : (ι → ℝ) → A) (hfc : Continuous f)
    (hf : ∀ x y, torusQuotientMap x = torusQuotientMap y → f x = f y) :
    Continuous (torusLift f) := by
  apply isOpenQuotientMap_torusQuotientMap.continuous_comp_iff.mp
  simpa [torusLift_comp_torusQuotientMap f hf] using hfc

noncomputable def torusContinuousMap {A : Type*} [TopologicalSpace A]
    (f : (ι → ℝ) → A) (hfc : Continuous f)
    (hf : ∀ x y, torusQuotientMap x = torusQuotientMap y → f x = f y) :
    C(UnitAddTorus ι, A) :=
  ⟨torusLift f, continuous_torusLift f hfc hf⟩

@[simp]
theorem torusContinuousMap_comp_torusQuotientMap
    {A : Type*} [TopologicalSpace A]
    (f : (ι → ℝ) → A) (hfc : Continuous f)
    (hf : ∀ x y, torusQuotientMap x = torusQuotientMap y → f x = f y)
    (x : ι → ℝ) :
    torusContinuousMap f hfc hf (torusQuotientMap x) = f x :=
  congrFun (torusLift_comp_torusQuotientMap f hf) x

noncomputable def torusPeriodization
    (f : (ι → ℝ) → ℂ) (hf : Continuous (intPeriodization f)) :
    C(UnitAddTorus ι, ℂ) :=
  torusContinuousMap (intPeriodization f) hf
    (fun _x _y h ↦ intPeriodization_eq_of_torusQuotientMap_eq f h)

@[simp]
theorem torusPeriodization_apply_quotient
    (f : (ι → ℝ) → ℂ) (hf : Continuous (intPeriodization f))
    (x : ι → ℝ) :
    torusPeriodization f hf (torusQuotientMap x) =
      intPeriodization f x :=
  torusContinuousMap_comp_torusQuotientMap _ _ _ x

end DedekindZetaZeroFree.AbelianQuotient.Theta

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable {ι : Type*} [Fintype ι]

theorem mFourier_torusQuotientMap
    (n : ι → ℤ) (x : ι → ℝ) :
    UnitAddTorus.mFourier n (torusQuotientMap x) =
      Complex.exp (2 * Real.pi * Complex.I *
        ∑ i, (n i : ℂ) * (x i : ℂ)) := by
  simp only [UnitAddTorus.mFourier, torusQuotientMap,
    ContinuousMap.coe_mk, fourier_coe_apply]
  rw [← Complex.exp_sum]
  push_cast
  rw [Finset.mul_sum]
  ring_nf

theorem mFourier_neg_torusQuotientMap
    (n : ι → ℤ) (x : ι → ℝ) :
    UnitAddTorus.mFourier (-n) (torusQuotientMap x) =
      Complex.exp (-2 * Real.pi * Complex.I *
        ∑ i, (n i : ℂ) * (x i : ℂ)) := by
  rw [mFourier_torusQuotientMap]
  simp

@[simp]
theorem norm_mFourier_torusQuotientMap
    (n : ι → ℤ) (x : ι → ℝ) :
    ‖UnitAddTorus.mFourier n (torusQuotientMap x)‖ = 1 := by
  simp only [UnitAddTorus.mFourier, torusQuotientMap,
    ContinuousMap.coe_mk, norm_prod, fourier_coe_apply]
  apply Finset.prod_eq_one
  intro i _
  rw [Complex.norm_exp]
  simp

end DedekindZetaZeroFree.AbelianQuotient.Theta

section

open Module Submodule
open scoped RealInnerProductSpace

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable {E : Type*} [NormedAddCommGroup E]

theorem innerBilin_nondegenerate [InnerProductSpace ℝ E] :
    (innerₗ E).Nondegenerate := by
  constructor
  · intro x hx
    exact inner_self_eq_zero.mp (hx x)
  · intro x hx
    exact inner_self_eq_zero.mp (hx x)

noncomputable def dualRealBasis [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type*} [Finite ι] [DecidableEq ι] (b : Basis ι ℤ L) :
    Basis ι ℝ E :=
  LinearMap.BilinForm.dualBasis (innerₗ E) innerBilin_nondegenerate
    (b.ofZLatticeBasis ℝ L)

theorem inner_dualRealBasis_apply [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type*} [Finite ι] [DecidableEq ι] (b : Basis ι ℤ L)
    (i : ι) (x : E) :
    inner ℝ (dualRealBasis L b i) x =
      (b.ofZLatticeBasis ℝ L).repr x i := by
  change (innerₗ E) (dualRealBasis L b i) x = _
  simp [dualRealBasis, LinearMap.BilinForm.dualBasis,
    Basis.coe_dualBasis]

noncomputable def dualLattice [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) : Submodule ℤ E :=
  LinearMap.BilinForm.dualSubmodule (innerₗ E) L

theorem mem_dualLattice_iff [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) (y : E) :
    y ∈ dualLattice L ↔ ∀ x : L, ∃ n : ℤ, inner ℝ y (x : E) = n := by
  constructor
  · intro hy x
    obtain ⟨n, hn⟩ := Submodule.mem_one.mp (hy x x.2)
    exact ⟨n, hn.symm⟩
  · intro hy x hx
    obtain ⟨n, hn⟩ := hy ⟨x, hx⟩
    simp_all

theorem span_range_dualRealBasis [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type*} [Finite ι] [DecidableEq ι] (b : Basis ι ℤ L) :
    span ℤ (Set.range (dualRealBasis L b)) = dualLattice L := by
  unfold dualLattice dualRealBasis
  calc
    span ℤ (Set.range (LinearMap.BilinForm.dualBasis (innerₗ E)
      innerBilin_nondegenerate (b.ofZLatticeBasis ℝ L))) =
        LinearMap.BilinForm.dualSubmodule (innerₗ E)
          (span ℤ (Set.range (b.ofZLatticeBasis ℝ L))) :=
      (LinearMap.BilinForm.dualSubmodule_span_of_basis
        (innerₗ E) innerBilin_nondegenerate (b.ofZLatticeBasis ℝ L)).symm
    _ = LinearMap.BilinForm.dualSubmodule (innerₗ E) L := by
      rw [b.ofZLatticeBasis_span ℝ]

instance dualLattice.instDiscreteTopology [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    DiscreteTopology (dualLattice L) := by
  classical
  rw [← span_range_dualRealBasis L (Free.chooseBasis ℤ L)]
  infer_instance

noncomputable def dualLatticeBasis [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type*} [Finite ι] [DecidableEq ι] (b : Basis ι ℤ L) :
    Basis ι ℤ (dualLattice L) :=
  ((dualRealBasis L b).restrictScalars ℤ).map
    (LinearEquiv.ofEq _ _ (span_range_dualRealBasis L b))

@[simp]
theorem dualLatticeBasis_apply_coe [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type*} [Finite ι] [DecidableEq ι] (b : Basis ι ℤ L)
    (i : ι) :
    ((dualLatticeBasis L b i : dualLattice L) : E) =
      dualRealBasis L b i := by
  rw [dualLatticeBasis, Basis.map_apply]
  simp

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

section

open Filter Asymptotics
open scoped Topology

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable {E : Type*} [NormedAddCommGroup E]

noncomputable def latticeGaussian (a : ℝ) (x : E) : ℂ :=
  Complex.exp (-(a : ℂ) * (‖x‖ : ℂ) ^ 2)

theorem norm_latticeGaussian (a : ℝ) (x : E) :
    ‖latticeGaussian a x‖ = Real.exp (-a * ‖x‖ ^ 2) := by
  have hvalue :
      latticeGaussian a x =
        ((Real.exp (-a * ‖x‖ ^ 2) : ℝ) : ℂ) := by
    unfold latticeGaussian
    simp
  rw [hvalue, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

theorem norm_latticeGaussian_add_le
    {a : ℝ} (ha : 0 ≤ a) (y z : E) :
    ‖latticeGaussian a (y + z)‖ ≤
      Real.exp (a * ‖y‖ ^ 2) * ‖latticeGaussian (a / 2) z‖ := by
  rw [norm_latticeGaussian, norm_latticeGaussian, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have htri : ‖z‖ ≤ ‖y + z‖ + ‖y‖ := by
    calc
      ‖z‖ = ‖(y + z) - y‖ := by simp
      _ ≤ ‖y + z‖ + ‖y‖ := norm_sub_le _ _
  have hsquare :
      ‖z‖ ^ 2 ≤ 2 * ‖y + z‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    nlinarith [sq_nonneg (‖y + z‖ - ‖y‖),
      norm_nonneg z, norm_nonneg (y + z), norm_nonneg y]
  nlinarith

theorem summable_latticeGaussian [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] {a : ℝ} (ha : 0 < a) :
    Summable (fun x : L ↦ latticeGaussian a (x : E)) := by
  let r : ℝ := -(Module.finrank ℤ L + 1)
  have hr : r < -(Module.finrank ℤ L : ℝ) := by grind
  have hclosed : IsClosed (L : Set E) :=
    by
      change IsClosed (L.toAddSubgroup : Set E)
      exact AddSubgroup.isClosed_of_discreteTopology
  have htend :
      Tendsto (norm ∘ ((↑) : L → E)) cofinite atTop :=
    tendsto_norm_comp_cofinite_atTop_of_isClosedEmbedding
      hclosed.isClosedEmbedding_subtypeVal
  have hdecay :=
    (rexp_neg_quadratic_isLittleO_rpow_atTop
      (a := -a) (b := 0) (by grind) r).isBigO.comp_tendsto htend
  have hreal :
      Summable (fun x : L ↦ Real.exp (-a * ‖(x : E)‖ ^ 2)) := by
    obtain ⟨c, hc, hbound⟩ := hdecay.exists_pos
    apply ((ZLattice.summable_norm_rpow L r hr).mul_left c).of_norm_bounded_eventually
    filter_upwards [hbound.bound] with x hx
    simpa [Function.comp_apply, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using hx
  apply hreal.of_norm_bounded
  intro x
  rw [norm_latticeGaussian]

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

section

open Module

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable {E : Type*} [NormedAddCommGroup E]

noncomputable def latticeTheta
    (L : Submodule ℤ E) (a : ℝ) : ℂ :=
  ∑' x : L, latticeGaussian a (x : E)

theorem latticeTheta_map_linearIsometryEquiv [NormedSpace ℝ E]
    (L : Submodule ℤ E) (e : E ≃ₗᵢ[ℝ] E) (a : ℝ) :
    latticeTheta
        (L.map (e.toLinearEquiv.restrictScalars ℤ).toLinearMap) a =
      latticeTheta L a := by
  let eZ : E ≃ₗ[ℤ] E := e.toLinearEquiv.restrictScalars ℤ
  let eL :
      L ≃ₗ[ℤ] L.map eZ.toLinearMap :=
    Submodule.equivMapOfInjective eZ.toLinearMap eZ.injective L
  rw [latticeTheta, latticeTheta, ← eL.toEquiv.tsum_eq]
  apply tsum_congr
  intro x
  unfold latticeGaussian
  rw [show ((eL.toEquiv x : L.map eZ.toLinearMap) : E) = e x by rfl,
    e.norm_map]

theorem summable_latticeTheta [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] {a : ℝ} (ha : 0 < a) :
    Summable (fun x : L ↦ latticeGaussian a (x : E)) :=
  summable_latticeGaussian L ha

noncomputable def dualLatticeTheta [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) (a : ℝ) : ℂ :=
  latticeTheta (dualLattice L) a

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

section

open Module
open scoped RealInnerProductSpace

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable {E : Type*} [NormedAddCommGroup E] {ι : Type*} [Fintype ι]

noncomputable def latticePoint (L : Submodule ℤ E) (b : Basis ι ℤ L) (n : ι → ℤ) : E :=
  (b.equivFun.symm n : L)

noncomputable def dualLatticePoint [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] [DecidableEq ι]
    (b : Basis ι ℤ L) (n : ι → ℤ) : E :=
  ((dualLatticeBasis L b).equivFun.symm n : dualLattice L)

theorem inner_dualLatticePoint_ofZLatticeBasis_equivFun_symm
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] [DecidableEq ι]
    (b : Basis ι ℤ L) (n : ι → ℤ) (x : ι → ℝ) :
    inner ℝ (dualLatticePoint L b n)
        ((b.ofZLatticeBasis ℝ L).equivFun.symm x) =
      ∑ i, (n i : ℝ) * x i := by
  rw [dualLatticePoint, Basis.equivFun_symm_apply]
  have hn :
      ((↑(∑ i, n i • dualLatticeBasis L b i) :
          dualLattice L) : E) =
        ∑ i, (n i : ℝ) • dualRealBasis L b i := by
    change (dualLattice L).subtype
      (∑ i, n i • dualLatticeBasis L b i) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul]
    have hd :
        (dualLattice L).subtype (dualLatticeBasis L b i) =
          dualRealBasis L b i :=
      dualLatticeBasis_apply_coe L b i
    rw [hd]
    exact (Int.cast_smul_eq_zsmul ℝ (n i)
      (dualRealBasis L b i)).symm
  rw [hn, sum_inner]
  have hrepr (i : ι) :
      (b.ofZLatticeBasis ℝ L).repr
          ((b.ofZLatticeBasis ℝ L).equivFun.symm x) i = x i := by
    change (b.ofZLatticeBasis ℝ L).equivFun
      ((b.ofZLatticeBasis ℝ L).equivFun.symm x) i = x i
    rw [LinearEquiv.apply_symm_apply]
  simp_rw [real_inner_smul_left,
    inner_dualRealBasis_apply, hrepr]

theorem latticeTheta_eq_tsum_coordinates
    (L : Submodule ℤ E) (b : Basis ι ℤ L) (a : ℝ) :
    latticeTheta L a =
      ∑' n : ι → ℤ, latticeGaussian a (latticePoint L b n) := by
  symm
  simpa [latticeTheta, latticePoint] using
    (Equiv.tsum_eq b.equivFun.toEquiv.symm
      (fun x : L ↦ latticeGaussian a (x : E)))

theorem dualLatticeTheta_eq_tsum_coordinates
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] [DecidableEq ι]
    (b : Basis ι ℤ L) (a : ℝ) :
    dualLatticeTheta L a =
      ∑' n : ι → ℤ, latticeGaussian a (dualLatticePoint L b n) := by
  symm
  simpa [dualLatticeTheta, latticeTheta, dualLatticePoint] using
    (Equiv.tsum_eq (dualLatticeBasis L b).equivFun.toEquiv.symm
      (fun x : dualLattice L ↦ latticeGaussian a (x : E)))

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

section

open Module

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable {E : Type*} [NormedAddCommGroup E] {ι : Type*} [Fintype ι]

noncomputable def coordinateGaussian [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) (a : ℝ) (x : ι → ℝ) : ℂ :=
  latticeGaussian a ((b.ofZLatticeBasis ℝ L).equivFun.symm x)

noncomputable def coordinateBasisMap [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) :
    C(ι → ℝ, E) :=
  let e := LinearEquiv.toContinuousLinearEquiv
    (b.ofZLatticeBasis ℝ L).equivFun.symm
  ⟨e, e.continuous⟩

theorem continuous_coordinateGaussian [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) (a : ℝ) :
    Continuous (coordinateGaussian L b a) := by
  classical
  unfold coordinateGaussian latticeGaussian
  have hlin : Continuous fun x : ι → ℝ ↦
      (b.ofZLatticeBasis ℝ L).equivFun.symm x :=
    (LinearEquiv.toContinuousLinearEquiv
      (b.ofZLatticeBasis ℝ L).equivFun.symm).continuous
  fun_prop

theorem ofZLatticeBasis_equivFun_symm_intCast
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) (n : ι → ℤ) :
    (b.ofZLatticeBasis ℝ L).equivFun.symm (fun i ↦ (n i : ℝ)) =
      latticePoint L b n := by
  rw [Basis.equivFun_symm_apply, latticePoint,
    Basis.equivFun_symm_apply]
  have hcoe :
      ((↑(∑ i, n i • b i) : L) : E) =
        ∑ i, n i • (b i : E) := by simp
  rw [hcoe]
  apply Finset.sum_congr rfl
  intro i _
  rw [Basis.ofZLatticeBasis_apply]
  exact Int.cast_smul_eq_zsmul ℝ (n i) (b i : E)

noncomputable def coordinateGaussianTranslate
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) (a : ℝ) (n : ι → ℤ) :
    C(ι → ℝ, ℂ) :=
  ⟨fun x ↦ coordinateGaussian L b a
      (x + fun i ↦ (n i : ℝ)),
    (continuous_coordinateGaussian L b a).comp
      (continuous_id.add (continuous_pi fun _ ↦ continuous_const))⟩

theorem summable_norm_latticeGaussian_latticePoint
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L]
    (b : Basis ι ℤ L) {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ι → ℤ ↦
      ‖latticeGaussian a (latticePoint L b n)‖) := by
  have hs := (Equiv.summable_iff
    (e := b.equivFun.toEquiv.symm)).mpr
      (summable_latticeGaussian L ha).norm
  simpa [Function.comp_def, latticePoint] using hs

theorem norm_coordinateGaussianTranslate_apply_le
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) {a : ℝ} (ha : 0 < a)
    (x : ι → ℝ) (n : ι → ℤ) :
    ‖coordinateGaussianTranslate L b a n x‖ ≤
      Real.exp (a * ‖coordinateBasisMap L b x‖ ^ 2) *
        ‖latticeGaussian (a / 2) (latticePoint L b n)‖ := by
  classical
  change ‖coordinateGaussian L b a
      (x + fun i ↦ (n i : ℝ))‖ ≤ _
  have hsplit :
      (b.ofZLatticeBasis ℝ L).equivFun.symm
          (x + fun i ↦ (n i : ℝ)) =
        coordinateBasisMap L b x + latticePoint L b n := by
    rw [map_add, ofZLatticeBasis_equivFun_symm_intCast]
    rfl
  rw [coordinateGaussian, hsplit]
  exact norm_latticeGaussian_add_le ha.le _ _

theorem norm_restrict_coordinateGaussianTranslate_le
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) {a : ℝ} (ha : 0 < a)
    (K : TopologicalSpace.Compacts (ι → ℝ)) (n : ι → ℤ) :
    ‖(coordinateGaussianTranslate L b a n).restrict K‖ ≤
      Real.exp (a * ‖(coordinateBasisMap L b).restrict K‖ ^ 2) *
        ‖latticeGaussian (a / 2) (latticePoint L b n)‖ := by
  classical
  apply (ContinuousMap.norm_le _ (mul_nonneg (Real.exp_pos _).le
    (norm_nonneg _))).2
  intro x
  refine (norm_coordinateGaussianTranslate_apply_le
    L b ha x n).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ ha.le
  have hx := ContinuousMap.norm_coe_le_norm
    ((coordinateBasisMap L b).restrict K) x
  change ‖coordinateBasisMap L b (x : ι → ℝ)‖ ≤
    ‖(coordinateBasisMap L b).restrict K‖ at hx
  nlinarith [norm_nonneg (coordinateBasisMap L b x),
    norm_nonneg ((coordinateBasisMap L b).restrict K)]

theorem summable_norm_restrict_coordinateGaussianTranslate
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) {a : ℝ} (ha : 0 < a)
    (K : TopologicalSpace.Compacts (ι → ℝ)) :
    Summable (fun n : ι → ℤ ↦
      ‖(coordinateGaussianTranslate L b a n).restrict K‖) := by
  classical
  let C := Real.exp
    (a * ‖(coordinateBasisMap L b).restrict K‖ ^ 2)
  have hbase := summable_norm_latticeGaussian_latticePoint
    L b (half_pos ha)
  apply (hbase.mul_left C).of_norm_bounded
  intro n
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact norm_restrict_coordinateGaussianTranslate_le L b ha K n

private theorem summable_coordinateGaussianTranslate
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) {a : ℝ} (ha : 0 < a) :
    Summable (coordinateGaussianTranslate L b a) := by
  classical
  apply ContinuousMap.summable_of_locally_summable_norm
  intro K
  exact summable_norm_restrict_coordinateGaussianTranslate L b ha K

theorem continuous_intPeriodization_coordinateGaussian
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) {a : ℝ} (ha : 0 < a) :
    Continuous (intPeriodization (coordinateGaussian L b a)) := by
  classical
  let F := coordinateGaussianTranslate L b a
  have hF : Summable F :=
    summable_coordinateGaussianTranslate L b ha
  have hcontinuous : Continuous fun x : ι → ℝ ↦ (∑' n, F n) x :=
    (∑' n, F n).continuous
  have heval (x : ι → ℝ) :
      (∑' n, F n) x =
        intPeriodization (coordinateGaussian L b a) x := by
    calc
      (∑' n, F n) x = ∑' n, (F n) x :=
        (ContinuousMap.tsum_apply hF x).symm
      _ = intPeriodization (coordinateGaussian L b a) x := rfl
  simp_all

noncomputable def gaussianTorusPeriodization
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) (a : ℝ) (ha : 0 < a) :
    C(UnitAddTorus ι, ℂ) :=
  torusPeriodization (coordinateGaussian L b a)
    (continuous_intPeriodization_coordinateGaussian L b ha)

theorem gaussianTorusPeriodization_zero
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) {a : ℝ} (ha : 0 < a) :
    gaussianTorusPeriodization L b a ha 0 = latticeTheta L a := by
  classical
  rw [show (0 : UnitAddTorus ι) =
      torusQuotientMap (0 : ι → ℝ) by rfl]
  rw [gaussianTorusPeriodization,
    torusPeriodization_apply_quotient]
  unfold intPeriodization coordinateGaussian
  simp_rw [zero_add,
    ofZLatticeBasis_equivFun_symm_intCast]
  exact (latticeTheta_eq_tsum_coordinates L b a).symm

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

section

open Module Submodule MeasureTheory Set

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def coordinateIntLattice : Submodule ℤ (ι → ℝ) :=
  span ℤ (Set.range (Pi.basisFun ℝ ι))

noncomputable def coordinateIntBasis :
    Basis ι ℤ (coordinateIntLattice (ι := ι)) :=
  (Pi.basisFun ℝ ι).restrictScalars ℤ

noncomputable def coordinateIntPoint (n : ι → ℤ) :
    coordinateIntLattice (ι := ι) :=
  (coordinateIntBasis (ι := ι)).equivFun.symm n

omit [DecidableEq ι] in
@[simp]
theorem coordinateIntPoint_apply (n : ι → ℤ) (i : ι) :
    (coordinateIntPoint n : ι → ℝ) i = n i := by
  classical
  rw [coordinateIntPoint, Basis.equivFun_symm_apply]
  change (coordinateIntLattice (ι := ι)).subtype
    (∑ j, n j • coordinateIntBasis j) i = _
  rw [map_sum]
  simp_rw [map_zsmul]
  rw [Finset.sum_apply]
  have hb (j : ι) :
      (coordinateIntLattice (ι := ι)).subtype
        (coordinateIntBasis j) =
          Pi.basisFun ℝ ι j :=
    Basis.restrictScalars_apply ℤ (Pi.basisFun ℝ ι) j
  simp_rw [hb]
  simp only [Pi.basisFun_apply, Pi.smul_apply, zsmul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · simp_all
  · simp

omit [DecidableEq ι] in
theorem pi_Ioc_ae_eq_pi_Ico :
    ({x : ι → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) 1} : Set (ι → ℝ)) =ᵐ[volume]
      {x : ι → ℝ | ∀ i, x i ∈ Ico (0 : ℝ) 1} := by
  have hioc :
      ({x : ι → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) 1} : Set (ι → ℝ)) =
        Set.pi Set.univ fun _ : ι ↦ Ioc (0 : ℝ) 1 := by grind
  have hico :
      ({x : ι → ℝ | ∀ i, x i ∈ Ico (0 : ℝ) 1} : Set (ι → ℝ)) =
        Set.pi Set.univ fun _ : ι ↦ Ico (0 : ℝ) 1 := by
    ext
    simp
  rw [hioc, hico, MeasureTheory.volume_pi]
  exact (Measure.pi_Ioc_ae_eq_pi_Icc.trans
    Measure.pi_Ico_ae_eq_pi_Icc.symm)

omit [DecidableEq ι] in
theorem integral_eq_tsum_integral_pi_Ico
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (f : (ι → ℝ) → A) (hf : Integrable f) :
    ∫ x, f x =
      ∑' n : ι → ℤ,
        ∫ x in {x : ι → ℝ | ∀ i, x i ∈ Ico 0 1},
          f ((fun i ↦ (n i : ℝ)) + x) := by
  classical
  let : VAddInvariantMeasure
      (span ℤ (Set.range (Pi.basisFun ℝ ι))) (ι → ℝ) volume :=
    ⟨fun c s _ ↦ measure_preimage_add volume (c : ι → ℝ) s⟩
  have hfund :=
    (ZSpan.isAddFundamentalDomain
      (Pi.basisFun ℝ ι) volume).integral_eq_tsum'' f hf
  rw [ZSpan.fundamentalDomain_pi_basisFun] at hfund
  have hset :
      (Set.pi Set.univ fun _ : ι ↦ Ico (0 : ℝ) 1) =
        {x : ι → ℝ | ∀ i, x i ∈ Ico 0 1} := by grind
  rw [hset] at hfund
  have hvadd
      (z : span ℤ (Set.range (Pi.basisFun ℝ ι)))
      (x : ι → ℝ) :
      z +ᵥ x = (z : ι → ℝ) + x := rfl
  simp_rw [hvadd] at hfund
  calc
    ∫ x, f x =
        ∑' z : coordinateIntLattice (ι := ι),
          ∫ x in {x : ι → ℝ | ∀ i, x i ∈ Ico 0 1},
            f ((z : ι → ℝ) + x) := by
      simpa [coordinateIntLattice] using hfund
    _ = ∑' n : ι → ℤ,
          ∫ x in {x : ι → ℝ | ∀ i, x i ∈ Ico 0 1},
            f ((coordinateIntPoint n : ι → ℝ) + x) := by
      exact (Equiv.tsum_eq
        (coordinateIntBasis (ι := ι)).equivFun.toEquiv.symm _).symm
    _ = _ := by
      apply tsum_congr
      intro n
      congr 1
      funext x
      congr 2
      funext i
      simp

omit [DecidableEq ι] in
theorem integral_eq_tsum_integral_pi_Ioc
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (f : (ι → ℝ) → A) (hf : Integrable f) :
    ∫ x, f x =
      ∑' n : ι → ℤ,
        ∫ x in {x : ι → ℝ | ∀ i, x i ∈ Ioc 0 1},
          f ((fun i ↦ (n i : ℝ)) + x) := by
  classical
  rw [integral_eq_tsum_integral_pi_Ico f hf]
  apply tsum_congr
  intro n
  exact setIntegral_congr_set pi_Ioc_ae_eq_pi_Ico.symm

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

section

open Module MeasureTheory Set

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable {E : Type*} [NormedAddCommGroup E] {ι : Type*} [Fintype ι]

noncomputable def coordinateFourierCharacter
    (n : ι → ℤ) (x : ι → ℝ) : ℂ :=
  UnitAddTorus.mFourier (-n) (torusQuotientMap x)

private theorem continuous_coordinateFourierCharacter (n : ι → ℤ) :
    Continuous (coordinateFourierCharacter n) := by
  unfold coordinateFourierCharacter
  exact (UnitAddTorus.mFourier (-n)).continuous.comp
    (continuous_pi fun i ↦
      continuous_quotient_mk'.comp (continuous_apply i))

theorem measurableSet_pi_Ioc {κ : Type*} [Finite κ] :
    MeasurableSet {x : κ → ℝ | ∀ i, x i ∈ Ioc 0 1} := by
  let := Fintype.ofFinite κ
  rw [ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  have hi : Measurable (fun x : κ → ℝ ↦ x i) := measurable_pi_apply i
  exact measurableSet_Ioc.preimage hi

@[simp]
theorem norm_coordinateFourierCharacter
    (n : ι → ℤ) (x : ι → ℝ) :
    ‖coordinateFourierCharacter n x‖ = 1 :=
  norm_mFourier_torusQuotientMap (-n) x

noncomputable def coordinateFourierGaussian
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) (a : ℝ) (n : ι → ℤ) (x : ι → ℝ) : ℂ :=
  coordinateFourierCharacter n x * coordinateGaussian L b a x

noncomputable def coordinateFourierGaussianTranslate
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) (a : ℝ) (n k : ι → ℤ)
    (x : ι → ℝ) : ℂ :=
  coordinateFourierCharacter n x * coordinateGaussianTranslate L b a k x

theorem continuous_coordinateFourierGaussianTranslate
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) (a : ℝ) (n k : ι → ℤ) :
    Continuous (coordinateFourierGaussianTranslate L b a n k) := by
  classical
  exact (continuous_coordinateFourierCharacter n).mul
    (coordinateGaussianTranslate L b a k).continuous

private theorem coordinateFourierCharacter_add_intPi
    (n k : ι → ℤ) (x : ι → ℝ) :
    coordinateFourierCharacter n ((fun i ↦ (k i : ℝ)) + x) =
      coordinateFourierCharacter n x := by
  unfold coordinateFourierCharacter
  congr 1
  rw [add_comm]
  exact torusQuotientMap_add_intPi x k

theorem coordinateFourierGaussian_add_intPi
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) (a : ℝ) (n k : ι → ℤ) (x : ι → ℝ) :
    coordinateFourierGaussian L b a n
        ((fun i ↦ (k i : ℝ)) + x) =
      coordinateFourierGaussianTranslate L b a n k x := by
  classical
  rw [coordinateFourierGaussian,
    coordinateFourierGaussianTranslate,
    coordinateFourierCharacter_add_intPi]
  congr 1
  exact congrArg (coordinateGaussian L b a) (add_comm _ _)

theorem summable_integral_norm_coordinateFourierGaussianTranslate
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) {a : ℝ} (ha : 0 < a) (n : ι → ℤ) :
    Summable (fun k : ι → ℤ ↦
      ∫ x in {x : ι → ℝ | ∀ i, x i ∈ Ioc 0 1},
        ‖coordinateFourierGaussianTranslate L b a n k x‖) := by
  classical
  let S : Set (ι → ℝ) := {x | ∀ i, x i ∈ Ioc 0 1}
  let K : TopologicalSpace.Compacts (ι → ℝ) :=
    ⟨Icc (0 : ι → ℝ) 1, isCompact_Icc⟩
  have hSK : S ⊆ K := by
    intro x hx
    exact ⟨fun i ↦ (hx i).1.le, fun i ↦ (hx i).2⟩
  have hS : MeasurableSet S := by
    dsimp [S]
    exact measurableSet_pi_Ioc
  have hKsum :=
    summable_norm_restrict_coordinateGaussianTranslate L b ha K
  have hmeasure : volume S < (⊤ : ENNReal) :=
    lt_of_le_of_lt (measure_mono hSK) K.2.measure_lt_top
  have hbound (k : ι → ℤ) :
      ∫ x in S,
          ‖coordinateFourierGaussianTranslate L b a n k x‖ ≤
        volume.real S *
          ‖(coordinateGaussianTranslate L b a k).restrict K‖ := by
    have hInt :
        IntegrableOn
          (fun x ↦ ‖coordinateFourierGaussianTranslate L b a n k x‖)
          S := by
      exact ((continuous_coordinateFourierGaussianTranslate
        L b a n k).norm.integrableOn_Icc).mono_set hSK
    have hConst :
        IntegrableOn (fun _ : ι → ℝ ↦
          ‖(coordinateGaussianTranslate L b a k).restrict K‖) S :=
      integrableOn_const (ne_of_lt hmeasure)
    calc
      ∫ x in S,
          ‖coordinateFourierGaussianTranslate L b a n k x‖ ≤
          ∫ _x in S,
            ‖(coordinateGaussianTranslate L b a k).restrict K‖ := by
        apply integral_mono_ae hInt hConst
        filter_upwards [ae_restrict_mem hS] with x hx
        rw [coordinateFourierGaussianTranslate, norm_mul,
          norm_coordinateFourierCharacter, one_mul]
        exact ContinuousMap.norm_coe_le_norm
          ((coordinateGaussianTranslate L b a k).restrict K) ⟨x, hSK hx⟩
      _ = volume.real S *
          ‖(coordinateGaussianTranslate L b a k).restrict K‖ := by simp
  apply Summable.of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hbound
  exact hKsum.mul_left (volume.real S)

theorem integral_tsum_coordinateFourierGaussianTranslate
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) {a : ℝ} (ha : 0 < a) (n : ι → ℤ) :
    ∫ x in {x : ι → ℝ | ∀ i, x i ∈ Ioc 0 1},
        ∑' k : ι → ℤ,
          coordinateFourierGaussianTranslate L b a n k x =
      ∑' k : ι → ℤ,
        ∫ x in {x : ι → ℝ | ∀ i, x i ∈ Ioc 0 1},
          coordinateFourierGaussianTranslate L b a n k x := by
  classical
  symm
  apply integral_tsum_of_summable_integral_norm
  · intro k
    let S : Set (ι → ℝ) := {x | ∀ i, x i ∈ Ioc 0 1}
    let K : Set (ι → ℝ) := Icc 0 1
    have hSK : S ⊆ K := fun x hx ↦
      ⟨fun i ↦ (hx i).1.le, fun i ↦ (hx i).2⟩
    exact ((continuous_coordinateFourierGaussianTranslate
      L b a n k).integrableOn_Icc).mono_set hSK
  · exact summable_integral_norm_coordinateFourierGaussianTranslate
      L b ha n

theorem mFourierCoeff_gaussianTorusPeriodization
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) {a : ℝ} (ha : 0 < a) (n : ι → ℤ)
    (hint : Integrable (coordinateFourierGaussian L b a n)) :
    UnitAddTorus.mFourierCoeff
        (gaussianTorusPeriodization L b a ha) n =
      ∫ x, coordinateFourierGaussian L b a n x := by
  classical
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ n 0]
  simp only [Pi.zero_apply, zero_add]
  have hpoint (x : ι → ℝ) :
      UnitAddTorus.mFourier (-n) (torusQuotientMap x) •
          gaussianTorusPeriodization L b a ha
            (torusQuotientMap x) =
        ∑' k : ι → ℤ,
          coordinateFourierGaussianTranslate L b a n k x := by
    rw [gaussianTorusPeriodization,
      torusPeriodization_apply_quotient]
    unfold intPeriodization coordinateFourierGaussianTranslate
      coordinateFourierCharacter
    rw [smul_eq_mul, tsum_mul_left]
    rfl
  change
    (∫ x in {x : ι → ℝ | ∀ i, x i ∈ Ioc 0 1},
      UnitAddTorus.mFourier (-n) (torusQuotientMap x) •
        gaussianTorusPeriodization L b a ha (torusQuotientMap x)) =
      ∫ x, coordinateFourierGaussian L b a n x
  simp_rw [hpoint]
  rw [integral_tsum_coordinateFourierGaussianTranslate L b ha n]
  rw [integral_eq_tsum_integral_pi_Ioc
    (coordinateFourierGaussian L b a n) hint]
  apply tsum_congr
  intro k
  apply setIntegral_congr_fun measurableSet_pi_Ioc
  intro x hx
  exact (coordinateFourierGaussian_add_intPi L b a n k x).symm

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

section

open Module MeasureTheory

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem map_ofZLatticeBasis_equivFun_symm_volume
    (b : Basis ι ℤ L) :
    Measure.map (b.ofZLatticeBasis ℝ L).equivFun.symm volume =
      (b.ofZLatticeBasis ℝ L).addHaar := by
  classical
  let e : (ι → ℝ) ≃L[ℝ] E :=
    LinearEquiv.toContinuousLinearEquiv
      (b.ofZLatticeBasis ℝ L).equivFun.symm
  have hcoord : (Pi.basisFun ℝ ι).addHaar =
      (volume : Measure (ι → ℝ)) := by
    rw [Basis.addHaar_def, Basis.parallelepiped_basisFun,
      addHaarMeasure_eq_volume_pi]
  rw [← hcoord]
  change Measure.map e (Pi.basisFun ℝ ι).addHaar =
    (b.ofZLatticeBasis ℝ L).addHaar
  rw [Basis.map_addHaar (Pi.basisFun ℝ ι) e]
  congr 1
  ext i
  simp [e]

omit [DecidableEq ι] in
theorem covolume_eq_volumeReal_parallelepiped
    (b : Basis ι ℤ L) :
    ZLattice.covolume L =
      volume.real
        ((b.ofZLatticeBasis ℝ L).parallelepiped : Set E) := by
  classical
  rw [ZLattice.covolume_eq_det_mul_measureReal L volume b
    (b.ofZLatticeBasis ℝ L)]
  have hfun :
      ((fun x : L ↦ (x : E)) ∘ b) =
        (b.ofZLatticeBasis ℝ L : ι → E) := by
    funext i
    simp
  rw [hfun, Basis.det_self, abs_one, one_mul]
  exact measureReal_congr
    (ZSpan.fundamentalDomain_ae_parallelepiped
      (b.ofZLatticeBasis ℝ L) volume)

omit [DecidableEq ι] in
theorem volume_parallelepiped_ofZLatticeBasis
    (b : Basis ι ℤ L) :
    volume ((b.ofZLatticeBasis ℝ L).parallelepiped : Set E) =
      ENNReal.ofReal (ZLattice.covolume L) := by
  classical
  have hfinite :
      volume ((b.ofZLatticeBasis ℝ L).parallelepiped : Set E) < ⊤ :=
    (b.ofZLatticeBasis ℝ L).parallelepiped.isCompact.measure_lt_top
  rw [covolume_eq_volumeReal_parallelepiped L b]
  exact (ENNReal.ofReal_toReal hfinite.ne).symm

omit [DecidableEq ι] in
theorem addHaar_ofZLatticeBasis_eq_inv_covolume_smul_volume
    (b : Basis ι ℤ L) :
    (b.ofZLatticeBasis ℝ L).addHaar =
      (Real.toNNReal (ZLattice.covolume L))⁻¹ • volume := by
  classical
  rw [Basis.addHaar_eq_iff]
  rw [Measure.smul_apply,
    volume_parallelepiped_ofZLatticeBasis L b]
  have hc : Real.toNNReal (ZLattice.covolume L) ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]
    exact not_le_of_gt (ZLattice.covolume_pos L)
  change
    (↑((Real.toNNReal (ZLattice.covolume L))⁻¹) : ENNReal) *
        ENNReal.ofReal (ZLattice.covolume L) = 1
  rw [ENNReal.coe_inv hc, ENNReal.ofNNReal_toNNReal]
  exact ENNReal.inv_mul_cancel
    (ENNReal.ofReal_ne_zero_iff.mpr (ZLattice.covolume_pos L))
    ENNReal.ofReal_ne_top

omit [DecidableEq ι] in
theorem integral_comp_ofZLatticeBasis_equivFun_symm
    (b : Basis ι ℤ L) (f : E → ℂ) :
    (∫ x : ι → ℝ,
        f ((b.ofZLatticeBasis ℝ L).equivFun.symm x)) =
      (Real.toNNReal (ZLattice.covolume L))⁻¹ •
        ∫ y : E, f y := by
  classical
  let e : (ι → ℝ) ≃ᵐ E :=
    (LinearEquiv.toContinuousLinearEquiv
      (b.ofZLatticeBasis ℝ L).equivFun.symm).toHomeomorph.toMeasurableEquiv
  change (∫ x : ι → ℝ, f (e x)) = _
  rw [← integral_map_equiv (μ := volume) e f]
  change (∫ y : E, f y ∂Measure.map
    (b.ofZLatticeBasis ℝ L).equivFun.symm volume) = _
  rw [map_ofZLatticeBasis_equivFun_symm_volume L b,
    addHaar_ofZLatticeBasis_eq_inv_covolume_smul_volume L b,
    integral_smul_nnreal_measure]

omit [DecidableEq ι] in
theorem integrable_comp_ofZLatticeBasis_equivFun_symm
    (b : Basis ι ℤ L) {f : E → ℂ} (hf : Integrable f) :
    Integrable
      (fun x : ι → ℝ ↦
        f ((b.ofZLatticeBasis ℝ L).equivFun.symm x)) := by
  classical
  let e : (ι → ℝ) ≃ᵐ E :=
    (LinearEquiv.toContinuousLinearEquiv
      (b.ofZLatticeBasis ℝ L).equivFun.symm).toHomeomorph.toMeasurableEquiv
  change Integrable (f ∘ e)
  rw [← integrable_map_equiv e f]
  change Integrable f (Measure.map
    (b.ofZLatticeBasis ℝ L).equivFun.symm volume)
  rw [
    map_ofZLatticeBasis_equivFun_symm_volume L b,
    addHaar_ofZLatticeBasis_eq_inv_covolume_smul_volume L b]
  exact hf.smul_measure_nnreal

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

section

open Module MeasureTheory
open scoped RealInnerProductSpace

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable {E : Type*} [NormedAddCommGroup E] {ι : Type*} [Fintype ι]

noncomputable def ambientFourierGaussian [InnerProductSpace ℝ E]
    (a : ℝ) (w y : E) : ℂ :=
  Complex.exp
    (-(a : ℂ) * (‖y‖ : ℂ) ^ 2 +
      (-2 * (Real.pi : ℂ) * Complex.I) * (inner ℝ w y : ℂ))

theorem integrable_ambientFourierGaussian
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {a : ℝ} (ha : 0 < a) (w : E) :
    Integrable (ambientFourierGaussian a w) := by
  have h :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (b := (a : ℂ)) (by simp_all) (-2 * (Real.pi : ℂ) * Complex.I) w
  convert h using 1 with y
  unfold ambientFourierGaussian
  simp

theorem coordinateFourierGaussian_eq_ambient
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] [DecidableEq ι]
    (b : Basis ι ℤ L) (a : ℝ) (n : ι → ℤ) (x : ι → ℝ) :
    coordinateFourierGaussian L b a n x =
      ambientFourierGaussian a (dualLatticePoint L b n)
        ((b.ofZLatticeBasis ℝ L).equivFun.symm x) := by
  rw [coordinateFourierGaussian, coordinateFourierCharacter,
    mFourier_neg_torusQuotientMap]
  unfold coordinateGaussian latticeGaussian ambientFourierGaussian
  rw [← Complex.exp_add]
  rw [inner_dualLatticePoint_ofZLatticeBasis_equivFun_symm L b n x]
  push_cast
  ring_nf

theorem integrable_coordinateFourierGaussian
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis ι ℤ L) {a : ℝ} (ha : 0 < a) (n : ι → ℤ) :
    Integrable (coordinateFourierGaussian L b a n) := by
  classical
  have h := integrable_comp_ofZLatticeBasis_equivFun_symm L b
    (integrable_ambientFourierGaussian
      (E := E) ha (dualLatticePoint L b n))
  apply h.congr
  filter_upwards with x
  exact (coordinateFourierGaussian_eq_ambient L b a n x).symm

theorem integral_ambientFourierGaussian
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {a : ℝ} (ha : 0 < a) (w : E) :
    (∫ y : E, ambientFourierGaussian a w y) =
      ((Real.pi : ℂ) / a) ^
          (Module.finrank ℝ E / 2 : ℂ) *
        Complex.exp
          (-(Real.pi : ℂ) ^ 2 * (‖w‖ : ℂ) ^ 2 / a) := by
  rw [← fourier_gaussian_innerProductSpace (b := (a : ℂ))
    (by simp_all) w]
  rw [Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with y
  unfold ambientFourierGaussian
  rw [smul_eq_mul, ← Complex.exp_add]
  push_cast
  rw [real_inner_comm y w]
  ring_nf

theorem mFourierCoeff_gaussianTorusPeriodization_eq
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] [DecidableEq ι]
    (b : Basis ι ℤ L) {a : ℝ} (ha : 0 < a) (n : ι → ℤ) :
    UnitAddTorus.mFourierCoeff
        (gaussianTorusPeriodization L b a ha) n =
      (Real.toNNReal (ZLattice.covolume L))⁻¹ •
        (((Real.pi : ℂ) / a) ^
            (Module.finrank ℝ E / 2 : ℂ) *
          Complex.exp
            (-(Real.pi : ℂ) ^ 2 *
              (‖dualLatticePoint L b n‖ : ℂ) ^ 2 / a)) := by
  rw [mFourierCoeff_gaussianTorusPeriodization L b ha n
    (integrable_coordinateFourierGaussian L b ha n)]
  simp_rw [coordinateFourierGaussian_eq_ambient L b a n]
  rw [integral_comp_ofZLatticeBasis_equivFun_symm L b,
    integral_ambientFourierGaussian ha]

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

section

open Module MeasureTheory

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable {E : Type*} [NormedAddCommGroup E] {ι : Type*}

theorem exp_fourierGaussian_eq_latticeGaussian
    {a : ℝ} (_ha : 0 < a) (w : E) :
    Complex.exp
        (-(Real.pi : ℂ) ^ 2 * (‖w‖ : ℂ) ^ 2 / a) =
      latticeGaussian (Real.pi ^ 2 / a) w := by
  unfold latticeGaussian
  push_cast
  grind

theorem summable_mFourierCoeff_gaussianTorusPeriodization
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] [Fintype ι]
    (b : Basis ι ℤ L) {a : ℝ} (ha : 0 < a) :
    Summable
      (UnitAddTorus.mFourierCoeff
        (gaussianTorusPeriodization L b a ha)) := by
  classical
  have hp : 0 < Real.pi ^ 2 / a := div_pos (sq_pos_of_pos Real.pi_pos) ha
  have hdual :
      Summable (fun n : ι → ℤ ↦
        latticeGaussian (Real.pi ^ 2 / a)
          (dualLatticePoint L b n)) := by
    have hs := (Equiv.summable_iff
      (e := (dualLatticeBasis L b).equivFun.toEquiv.symm)).mpr
        (summable_latticeGaussian (dualLattice L) hp)
    simpa [Function.comp_def, dualLatticePoint] using hs
  let C : ℂ :=
    (Real.toNNReal (ZLattice.covolume L))⁻¹ •
      (((Real.pi : ℂ) / a) ^
        (Module.finrank ℝ E / 2 : ℂ))
  have hscaled : Summable (fun n : ι → ℤ ↦
      C * latticeGaussian (Real.pi ^ 2 / a)
        (dualLatticePoint L b n)) :=
    hdual.mul_left C
  apply hscaled.congr
  intro n
  rw [mFourierCoeff_gaussianTorusPeriodization_eq L b ha n,
    exp_fourierGaussian_eq_latticeGaussian ha]
  dsimp [C]
  simp

theorem latticeGaussian_poissonSummation_of_basis
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] [Finite ι]
    (b : Basis ι ℤ L) {a : ℝ} (ha : 0 < a) :
    latticeTheta L a =
      (Real.toNNReal (ZLattice.covolume L))⁻¹ •
        (((Real.pi : ℂ) / a) ^
            (Module.finrank ℝ E / 2 : ℂ) *
          dualLatticeTheta L (Real.pi ^ 2 / a)) := by
  classical
  let := Fintype.ofFinite ι
  have hsummable :=
    summable_mFourierCoeff_gaussianTorusPeriodization L b ha
  have hseries :=
    UnitAddTorus.hasSum_mFourier_series_apply_of_summable
      hsummable (0 : UnitAddTorus ι)
  have hsum :
      (∑' n : ι → ℤ,
          UnitAddTorus.mFourierCoeff
            (gaussianTorusPeriodization L b a ha) n) =
        gaussianTorusPeriodization L b a ha 0 := by
    rw [← hseries.tsum_eq]
    apply tsum_congr
    intro n
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk,
      Pi.zero_apply, fourier_eval_zero, Finset.prod_const_one,
      smul_eq_mul, mul_one]
  rw [← gaussianTorusPeriodization_zero L b ha, ← hsum]
  simp_rw [mFourierCoeff_gaussianTorusPeriodization_eq L b ha,
    exp_fourierGaussian_eq_latticeGaussian ha]
  have hp : 0 < Real.pi ^ 2 / a := div_pos (sq_pos_of_pos Real.pi_pos) ha
  have hdual :
      Summable (fun n : ι → ℤ ↦
        latticeGaussian (Real.pi ^ 2 / a)
          (dualLatticePoint L b n)) := by
    have hs := (Equiv.summable_iff
      (e := (dualLatticeBasis L b).equivFun.toEquiv.symm)).mpr
        (summable_latticeGaussian (dualLattice L) hp)
    simpa [Function.comp_def, dualLatticePoint] using hs
  have hinner := hdual.mul_left
    (((Real.pi : ℂ) / a) ^
      (Module.finrank ℝ E / 2 : ℂ))
  let c : NNReal :=
    (Real.toNNReal (ZLattice.covolume L volume))⁻¹
  change
    (∑' n : ι → ℤ,
      c • (((Real.pi : ℂ) / a) ^
        (Module.finrank ℝ E / 2 : ℂ) *
        latticeGaussian (Real.pi ^ 2 / a)
          (dualLatticePoint L b n))) =
      c • (((Real.pi : ℂ) / a) ^
        (Module.finrank ℝ E / 2 : ℂ) *
        dualLatticeTheta L (Real.pi ^ 2 / a))
  rw [hinner.tsum_const_smul c]
  rw [tsum_mul_left]
  rw [← dualLatticeTheta_eq_tsum_coordinates L b]

theorem latticeGaussian_poissonSummation
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {a : ℝ} (ha : 0 < a) :
    latticeTheta L a =
      (Real.toNNReal (ZLattice.covolume L))⁻¹ •
        (((Real.pi : ℂ) / a) ^
            (Module.finrank ℝ E / 2 : ℂ) *
          dualLatticeTheta L (Real.pi ^ 2 / a)) := by
  let b := Free.chooseBasis ℤ L
  exact latticeGaussian_poissonSummation_of_basis L b ha

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Schwartz.ShiftedGaussianSummability
section






noncomputable section

namespace DedekindZetaZeroFree

open AbelianQuotient.Theta

theorem summable_shiftedGaussian
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
    (z : E) {a : ℝ} (ha : 0 < a) :
    Summable (fun ℓ : L => Real.exp (-a * ‖z + (ℓ : E)‖ ^ 2)) := by
  have hbase : Summable (fun ℓ : L => ‖latticeGaussian (a / 2) (ℓ : E)‖) :=
    (summable_latticeGaussian L (half_pos ha)).norm
  have hbound :
      Summable (fun ℓ : L =>
        Real.exp (a * ‖z‖ ^ 2) * ‖latticeGaussian (a / 2) (ℓ : E)‖) :=
    hbase.mul_left _
  apply hbound.of_norm_bounded
  intro ℓ
  have h := norm_latticeGaussian_add_le ha.le z (ℓ : E)
  rw [norm_latticeGaussian] at h
  simpa [norm_latticeGaussian] using h

theorem summable_shiftedGaussian_punctured
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
    (z : E) {a : ℝ} (ha : 0 < a) :
    Summable (fun ℓ : {ℓ : L // z + (ℓ : E) ≠ 0} =>
      Real.exp (-a * ‖z + ((ℓ : L) : E)‖ ^ 2)) := by
  exact (summable_shiftedGaussian L z ha).comp_injective Subtype.val_injective

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Poisson.RayLatticePeriodization
section






noncomputable section

open MeasureTheory

open scoped ENNReal

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Γ : Submodule ℤ E) [DiscreteTopology Γ] [IsZLattice ℝ Γ]

variable (ν : Measure E) [ν.IsAddHaarMeasure]
    (D : Set E) (hD : MeasurableSet D)
    (hfund : IsAddFundamentalDomain Γ D ν)

include hD hfund

instance latticeVAddInvariant : VAddInvariantMeasure Γ E ν :=
  ⟨fun γ s _ => measure_preimage_add ν (γ : E) s⟩

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Schwartz.ArchimedeanGaussianMellin
section






/-
The two generic square-Gaussian computations below are adapted from LeanPool's
`Odlyzko/CompletedZeta/UnitAveragedGaussian.lean`, commit
`68aa6ee63d20ad76bcc15f595adfc72949991f06`, copyright (c) 2026 The FLT Project,
released under the Apache 2.0 license. See the project's vendored license.
-/

namespace DedekindZetaZeroFree.AbelianQuotient

open MeasureTheory

private theorem integrable_square_gaussian {s : ℂ} (hs : 0 < s.re)
    {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x : ℝ =>
      (x : ℂ) ^ (2 * s - 1) * Complex.exp (-((r * x ^ 2 : ℝ) : ℂ)))
      (Set.Ioi 0) := by
  have hbase : MellinConvergent (fun t : ℝ => Complex.exp (-(t : ℂ))) s := by
    rw [MellinConvergent]
    convert Complex.GammaIntegral_convergent hs using 1
    ext t
    simp [mul_comm]
  have hscaled : MellinConvergent
      (fun t : ℝ => Complex.exp (-((r * t : ℝ) : ℂ))) s := by
    simpa only [Complex.ofReal_mul] using
      (MellinConvergent.comp_mul_left (f :=
        fun t : ℝ => Complex.exp (-(t : ℂ))) (s := s) hr).2 hbase
  have hsquare : MellinConvergent
      (fun t : ℝ => Complex.exp (-((r * t ^ 2 : ℝ) : ℂ))) (2 * s) := by
    have h := (MellinConvergent.comp_rpow
      (f := fun t : ℝ => Complex.exp (-((r * t : ℝ) : ℂ)))
      (s := 2 * s) (a := 2) (by norm_num)).2
    simp_all
  simpa only [MellinConvergent, smul_eq_mul] using hsquare

private theorem integral_square_gaussian {s : ℂ} (hs : 0 < s.re)
    {r : ℝ} (hr : 0 < r) :
    (∫ x : ℝ in Set.Ioi 0,
      (x : ℂ) ^ (2 * s - 1) * Complex.exp (-((r * x ^ 2 : ℝ) : ℂ))) =
      (2 : ℂ)⁻¹ * (1 / r : ℂ) ^ s * Complex.Gamma s := by
  have hsq := mellin_comp_rpow
    (f := fun t : ℝ => Complex.exp (-(r * t))) (2 * s) 2
  rw [show (2 * s) / (2 : ℝ) = s by norm_num] at hsq
  have hgamma := Complex.integral_cpow_mul_exp_neg_mul_Ioi hs hr
  rw [mellin] at hsq
  rw [mellin] at hsq
  simp only [smul_eq_mul, Complex.real_smul] at hsq
  rw [hgamma] at hsq
  have htwo : |(2 : ℝ)| = 2 := abs_of_pos (by norm_num)
  simpa only [htwo, Complex.ofReal_inv, Complex.ofReal_ofNat,
    Complex.ofReal_pow, Complex.ofReal_mul, one_div, Real.rpow_two, mul_assoc] using hsq

private theorem inverse_cpow {r : ℝ} (hr : 0 < r) (s : ℂ) :
    (1 / r : ℂ) ^ s = (r : ℂ) ^ (-s) := by
  rw [one_div, Complex.inv_cpow _ _ (by
    rw [Complex.arg_ofReal_of_nonneg hr.le]
    exact Real.pi_ne_zero.symm), Complex.cpow_neg]

theorem integrableOn_gaussian_real_place_mellin (s : ℂ) (a : ℝ)
    (hs : 0 < s.re) (ha : 0 < a) :
    IntegrableOn (fun q : ℝ =>
      (q : ℂ) ^ (s - 1) * Complex.exp (-((Real.pi * a * q ^ 2 : ℝ) : ℂ)))
      (Set.Ioi 0) := by
  have hs' : 0 < (s / 2).re := by simpa using half_pos hs
  have htwo : (2 : ℂ) * (s / 2) = s := by ring
  simpa only [htwo] using integrable_square_gaussian hs' (mul_pos Real.pi_pos ha)

theorem gaussian_real_place_mellin (s : ℂ) (a : ℝ)
    (hs : 0 < s.re) (ha : 0 < a) :
    (∫ q : ℝ in Set.Ioi 0,
      (q : ℂ) ^ (s - 1) * Complex.exp (-((Real.pi * a * q ^ 2 : ℝ) : ℂ))) =
      (2 : ℂ)⁻¹ * (a : ℂ) ^ (-s / 2) * Complex.Gammaℝ s := by
  have hs' : 0 < (s / 2).re := by simpa using half_pos hs
  have h := integral_square_gaussian hs' (mul_pos Real.pi_pos ha)
  simp only [mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0)] at h
  rw [h, inverse_cpow (mul_pos Real.pi_pos ha), Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg Real.pi_pos.le ha.le, Complex.Gammaℝ]
  rw [neg_div]
  ring

theorem integrableOn_gaussian_complex_place_mellin (s : ℂ) (a : ℝ)
    (hs : 0 < s.re) (ha : 0 < a) :
    IntegrableOn (fun q : ℝ =>
      (q : ℂ) ^ (2 * s - 1) * Complex.exp (-((2 * Real.pi * a * q ^ 2 : ℝ) : ℂ)))
      (Set.Ioi 0) := by
  exact integrable_square_gaussian hs (mul_pos (mul_pos (by norm_num) Real.pi_pos) ha)

theorem gaussian_complex_place_mellin (s : ℂ) (a : ℝ)
    (hs : 0 < s.re) (ha : 0 < a) :
    (∫ q : ℝ in Set.Ioi 0,
      (q : ℂ) ^ (2 * s - 1) * Complex.exp (-((2 * Real.pi * a * q ^ 2 : ℝ) : ℂ))) =
      (4 : ℂ)⁻¹ * (a : ℂ) ^ (-s) * Complex.Gammaℂ s := by
  rw [integral_square_gaussian hs (mul_pos (mul_pos (by norm_num) Real.pi_pos) ha),
    inverse_cpow (mul_pos (mul_pos (by norm_num) Real.pi_pos) ha),
    Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) ha.le,
    Complex.Gammaℂ, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

end DedekindZetaZeroFree.AbelianQuotient

end

-- Begin source: DedekindZetaZeroFree.Nonvanishing.Mellin.RealParityGaussian
section






noncomputable section

open MeasureTheory

namespace DedekindZetaZeroFree.AbelianQuotient

private theorem parity_square_cpow (a : ℝ) (s : ℂ) :
    ((a ^ 2 : ℝ) : ℂ) ^ (-s / 2) = ((|a| : ℝ) : ℂ) ^ (-s) := by
  rw [← sq_abs a, pow_two, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (abs_nonneg a) (abs_nonneg a),
    ← pow_two, ← Complex.cpow_mul_nat]
  congr 1
  ring

private theorem parity_odd_kernel (s : ℂ) (q a : ℝ) (hq : 0 < q) :
    ((q * a : ℝ) : ℂ) * (q : ℂ) ^ (s - 1) =
      (a : ℂ) * (q : ℂ) ^ ((s + 1) - 1) := by
  rw [show (s + 1) - 1 = 1 + (s - 1) by ring,
    Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hq.ne'),
    Complex.cpow_one, Complex.ofReal_mul]
  ring

private theorem parity_sign_abs (a : ℝ) (ha : a ≠ 0) :
    Real.sign a * |a| = a := by
  rcases ha.lt_or_gt with h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]
    ring
  · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]

private theorem parity_odd_cpow (a : ℝ) (ha : a ≠ 0) (s : ℂ) :
    (a : ℂ) * ((a ^ 2 : ℝ) : ℂ) ^ (-(s + 1) / 2) =
      (Real.sign a : ℂ) * ((|a| : ℝ) : ℂ) ^ (-s) := by
  have habs : ((|a| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr ha)
  have hsign : (a : ℂ) = (Real.sign a : ℂ) * ((|a| : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, parity_sign_abs a ha]
  rw [parity_square_cpow, show -(s + 1) = -s - 1 by ring,
    Complex.cpow_sub _ _ habs, Complex.cpow_one, hsign]
  field_simp

theorem real_parityGaussian_integrableOn
    (s : ℂ) (hs : 0 < s.re) (a : ℝ) (ha : a ≠ 0) (e : Bool) :
    IntegrableOn (fun q : ℝ =>
      (if e then ((q * a : ℝ) : ℂ) else 1) * (q : ℂ) ^ (s - 1) *
        Complex.exp (-((Real.pi * a ^ 2 * q ^ 2 : ℝ) : ℂ)))
      (Set.Ioi 0) volume := by
  cases e with
  | false =>
    simpa using integrableOn_gaussian_real_place_mellin s (a ^ 2) hs (sq_pos_of_ne_zero ha)
  | true =>
    have hs' : 0 < (s + 1).re := by simpa using (by linarith : 0 < s.re + 1)
    have h := (integrableOn_gaussian_real_place_mellin (s + 1) (a ^ 2)
      hs' (sq_pos_of_ne_zero ha)).const_mul (a : ℂ)
    apply IntegrableOn.congr_fun h _ measurableSet_Ioi
    intro q hq
    dsimp only
    simp only [Bool.true_eq, ↓reduceIte]
    rw [parity_odd_kernel s q a hq]
    ring

theorem real_parityGaussian_mellin
    (s : ℂ) (hs : 0 < s.re) (a : ℝ) (ha : a ≠ 0) (e : Bool) :
    let η : ℂ := if e then 1 else 0
    let χ : ℂ := if e then (Real.sign a : ℂ) else 1
    (∫ q : ℝ in Set.Ioi 0,
      (if e then ((q * a : ℝ) : ℂ) else 1) * (q : ℂ) ^ (s - 1) *
        Complex.exp (-((Real.pi * a ^ 2 * q ^ 2 : ℝ) : ℂ))) =
      (2 : ℂ)⁻¹ * Complex.Gammaℝ (s + η) * χ * ((|a| : ℝ) : ℂ) ^ (-s) := by
  cases e with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, add_zero, mul_one]
    rw [gaussian_real_place_mellin s (a ^ 2) hs (sq_pos_of_ne_zero ha), parity_square_cpow]
    ring
  | true =>
    simp only [Bool.true_eq, ↓reduceIte]
    have hs' : 0 < (s + 1).re := by simpa using (by linarith : 0 < s.re + 1)
    have hk : (∫ q : ℝ in Set.Ioi 0,
        ((q * a : ℝ) : ℂ) * (q : ℂ) ^ (s - 1) *
          Complex.exp (-((Real.pi * a ^ 2 * q ^ 2 : ℝ) : ℂ))) =
        (a : ℂ) * (∫ q : ℝ in Set.Ioi 0,
          (q : ℂ) ^ ((s + 1) - 1) *
            Complex.exp (-((Real.pi * a ^ 2 * q ^ 2 : ℝ) : ℂ))) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro q hq
      dsimp only
      rw [parity_odd_kernel s q a hq]
      ring
    rw [hk, gaussian_real_place_mellin (s + 1) (a ^ 2) hs' (sq_pos_of_ne_zero ha)]
    calc
      _ = (2 : ℂ)⁻¹ * Complex.Gammaℝ (s + 1) *
          ((a : ℂ) * ((a ^ 2 : ℝ) : ℂ) ^ (-(s + 1) / 2)) := by ring
      _ = _ := by rw [parity_odd_cpow a ha s]; ring

end DedekindZetaZeroFree.AbelianQuotient

end

end

-- Begin source: DedekindZetaZeroFree.Nonvanishing.Mellin.ArchimedeanGaussianFactors
section






namespace DedekindZetaZeroFree.AbelianQuotient.Theta

open MeasureTheory

private theorem square_cpow (a : ℝ) (ha : 0 < a) (z : ℂ) :
    ((a ^ 2 : ℝ) : ℂ) ^ z = (a : ℂ) ^ (2 * z) := by
  rw [pow_two, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ha.le ha.le,
    ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ha.ne')]
  congr 1
  ring

theorem integrableOn_gaussian_real_place_mellin (s : ℂ) (a : ℝ)
    (hs : 0 < s.re) (ha : 0 < a) :
    IntegrableOn (fun q : ℝ ↦
      (q : ℂ) ^ (s - 1) *
        Complex.exp (-((Real.pi * a ^ 2 : ℝ) : ℂ) * (q : ℂ) ^ 2))
      (Set.Ioi 0) := by
  simpa only [Complex.ofReal_mul, Complex.ofReal_pow, neg_mul] using
    AbelianQuotient.integrableOn_gaussian_real_place_mellin s (a ^ 2) hs
      (sq_pos_of_pos ha)

theorem gaussian_real_place_mellin (s : ℂ) (a : ℝ)
    (hs : 0 < s.re) (ha : 0 < a) :
    (∫ q : ℝ in Set.Ioi 0,
      (q : ℂ) ^ (s - 1) *
        Complex.exp (-((Real.pi * a ^ 2 : ℝ) : ℂ) * (q : ℂ) ^ 2)) =
      (1 / 2 : ℂ) * (a : ℂ) ^ (-s) * Complex.Gammaℝ s := by
  have h := AbelianQuotient.gaussian_real_place_mellin s (a ^ 2) hs
    (sq_pos_of_pos ha)
  rw [square_cpow a ha, show (2 : ℂ) * (-s / 2) = -s by ring] at h
  simpa only [Complex.ofReal_mul, Complex.ofReal_pow, neg_mul, one_div] using h

theorem integrableOn_gaussian_complex_place_mellin (s : ℂ) (a : ℝ)
    (hs : 0 < s.re) (ha : 0 < a) :
    IntegrableOn (fun q : ℝ ↦
      (q : ℂ) ^ (2 * s - 1) *
        Complex.exp (-((2 * Real.pi * a ^ 2 : ℝ) : ℂ) * (q : ℂ) ^ 2))
      (Set.Ioi 0) := by
  simpa only [Complex.ofReal_mul, Complex.ofReal_pow, neg_mul] using
    AbelianQuotient.integrableOn_gaussian_complex_place_mellin s (a ^ 2) hs
      (sq_pos_of_pos ha)

theorem gaussian_complex_place_mellin (s : ℂ) (a : ℝ)
    (hs : 0 < s.re) (ha : 0 < a) :
    (∫ q : ℝ in Set.Ioi 0,
      (q : ℂ) ^ (2 * s - 1) *
        Complex.exp (-((2 * Real.pi * a ^ 2 : ℝ) : ℂ) * (q : ℂ) ^ 2)) =
      (1 / 4 : ℂ) * (a : ℂ) ^ (-2 * s) * Complex.Gammaℂ s := by
  have h := AbelianQuotient.gaussian_complex_place_mellin s (a ^ 2) hs
    (sq_pos_of_pos ha)
  rw [square_cpow a ha, show (2 : ℂ) * (-s) = -2 * s by ring] at h
  simpa only [Complex.ofReal_mul, Complex.ofReal_pow, neg_mul, one_div] using h

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Fourier.RealParityGaussian
section






noncomputable section

open MeasureTheory

namespace DedekindZetaZeroFree.AbelianQuotient

def E (x : ℝ) : ℂ :=
  Complex.exp (-((Real.pi * x ^ 2 : ℝ) : ℂ))

def O (x : ℝ) : ℂ := (x : ℂ) * E x

theorem real_evenGaussian_integrable :
    Integrable (fun x : ℝ => Complex.exp (-((Real.pi * x ^ 2 : ℝ) : ℂ))) volume := by
  simpa only [Complex.ofReal_mul, Complex.ofReal_pow, neg_mul] using
    (integrable_cexp_neg_mul_sq (b := (Real.pi : ℂ))
      (by simpa using Real.pi_pos))

theorem real_oddGaussian_integrable :
    Integrable (fun x : ℝ =>
      (x : ℂ) * Complex.exp (-((Real.pi * x ^ 2 : ℝ) : ℂ))) volume := by
  simpa only [Complex.ofReal_mul, Complex.ofReal_pow, neg_mul] using
    (integrable_mul_cexp_neg_mul_sq (b := (Real.pi : ℂ))
      (by simpa using Real.pi_pos))

theorem real_evenGaussian_fourier :
    FourierTransform.fourier
      (fun x : ℝ => Complex.exp (-((Real.pi * x ^ 2 : ℝ) : ℂ))) =
      (fun ξ : ℝ => Complex.exp (-((Real.pi * ξ ^ 2 : ℝ) : ℂ))) := by
  simpa only [Complex.ofReal_mul, Complex.ofReal_pow, neg_mul, mul_one,
    div_one, Complex.one_cpow, one_mul] using
    (fourier_gaussian_pi (b := (1 : ℂ)) (by simp))

private theorem deriv_E (x : ℝ) : deriv E x = (-2 * (Real.pi : ℂ)) * O x := by
  have h : HasDerivAt (fun y : ℝ => -(Real.pi * y ^ 2))
      (-(Real.pi * (2 * x))) x := by
    convert (((hasDerivAt_id x).pow 2).const_mul Real.pi).neg using 1
    · rfl
    · simp
  have hc := h.ofReal_comp.cexp
  have he : E = (fun y : ℝ => Complex.exp ↑(-(Real.pi * y ^ 2))) := by
    ext y
    simp [E]
  rw [he, hc.deriv]
  simp only [E, O, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

theorem real_oddGaussian_fourier :
    FourierTransform.fourier
      (fun x : ℝ => (x : ℂ) * Complex.exp (-((Real.pi * x ^ 2 : ℝ) : ℂ))) =
      (fun ξ : ℝ =>
        -Complex.I * ((ξ : ℂ) * Complex.exp (-((Real.pi * ξ ^ 2 : ℝ) : ℂ)))) := by
  change FourierTransform.fourier O = fun ξ => -Complex.I * O ξ
  have hE : FourierTransform.fourier E = E := real_evenGaussian_fourier
  have hO : Integrable (fun x : ℝ => x • E x) := by
    simpa only [Complex.real_smul, E] using real_oddGaussian_integrable
  have h := Real.deriv_fourier (f := E) real_evenGaussian_integrable hO
  rw [hE] at h
  have hf : (fun x : ℝ => (-2 * (Real.pi : ℂ) * Complex.I * x) • E x) =
      (-2 * (Real.pi : ℂ) * Complex.I) • O := by
    ext x
    simp [O, smul_eq_mul, mul_assoc]
  have hs : FourierTransform.fourier ((-2 * (Real.pi : ℂ) * Complex.I) • O) =
      (-2 * (Real.pi : ℂ) * Complex.I) • FourierTransform.fourier O :=
    VectorFourier.fourierIntegral_const_smul _ _ _ _ _
  rw [hf, hs] at h
  ext x
  have hx := congrFun h x
  rw [deriv_E] at hx
  change (-2 * (Real.pi : ℂ)) * O x =
    (-2 * (Real.pi : ℂ) * Complex.I) * FourierTransform.fourier O x at hx
  have hc : (-2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  apply mul_left_cancel₀ hc
  rw [← hx]
  ring_nf
  simp [Complex.I_sq]

end DedekindZetaZeroFree.AbelianQuotient

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Schwartz.PositiveSideJetSeminorms
section






namespace DedekindZetaZeroFree.LargeSieve.Vendor

noncomputable section

open scoped NumberField Classical ContDiff

def S (b : ℝ) (N : ℕ) (h : ℝ → ℂ) : ℝ :=
  ∑ i ∈ Finset.range (N + 1),
    sSup ((fun x : ℝ => ‖iteratedDeriv i h x‖) '' Set.Icc 0 b)

def PositiveSideSupport (b : ℝ) (h : ℝ → ℂ) : Prop :=
  ∀ x : ℝ, b < x → h x = 0

def EulerIter : ℕ → (ℝ → ℂ) → (ℝ → ℂ)
  | 0, f => f
  | j + 1, f => fun x => if 0 < x then (x : ℂ) * deriv (EulerIter j f) x else 0

@[simp] theorem EulerIter_zero (f : ℝ → ℂ) : EulerIter 0 f = f := rfl

theorem EulerIter_succ_of_pos (j : ℕ) (f : ℝ → ℂ) (x : ℝ) (hx : 0 < x) :
    EulerIter (j + 1) f x = (x : ℂ) * deriv (EulerIter j f) x := by
  simp [EulerIter, hx]

theorem S_finite (b : ℝ) (hb : 0 < b) (N : ℕ) (h : ℝ → ℂ)
    (hh : ContDiff ℝ ∞ h) :
    ∀ i ∈ Finset.range (N + 1),
      BddAbove ((fun x : ℝ => ‖iteratedDeriv i h x‖) '' Set.Icc 0 b) := by
  intro i _
  have hcont : Continuous (fun x : ℝ => ‖iteratedDeriv i h x‖) :=
    (hh.continuous_iteratedDeriv i (by simp)).norm
  exact (isCompact_Icc.image hcont).bddAbove

theorem S_nonneg (b : ℝ) (hb : 0 < b) (N : ℕ) (h : ℝ → ℂ)
    (hh : ContDiff ℝ ∞ h) : 0 ≤ S b N h := by
  unfold S
  exact Finset.sum_nonneg fun i _ =>
    Real.sSup_nonneg fun y ⟨x, _, hy⟩ => hy ▸ norm_nonneg _

end

end DedekindZetaZeroFree.LargeSieve.Vendor

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Mellin.OriginLaurentAndLogarithmicResidues
section






noncomputable section

open scoped Topology

namespace DedekindZetaZeroFree.LargeSieve.Vendor

def originLaurentCoeff (A : ℂ → ℂ) (r m : ℕ) : ℂ :=
  iteratedDeriv (r - m) A 0 / ((r - m).factorial : ℂ)

def originLogResiduePolynomial (A : ℂ → ℂ) (r : ℕ) : Polynomial ℂ :=
  ∑ n ∈ Finset.range r,
    Polynomial.C (((-1 : ℂ) ^ n * originLaurentCoeff A r (n + 1)) /
      (n.factorial : ℂ)) * Polynomial.X ^ n

private lemma originLogResiduePolynomial_coeff_eq (A : ℂ → ℂ) (r n : ℕ) (hn : n < r) :
    (originLogResiduePolynomial A r).coeff n =
      (-1 : ℂ) ^ n * originLaurentCoeff A r (n + 1) / (n.factorial : ℂ) := by
  rw [originLogResiduePolynomial, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single n]
  · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
  · intro b hb hbn
    rw [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hbn)]
  · intro h
    exact absurd (Finset.mem_range.mpr hn) h

theorem originLogResiduePolynomial_natDegree_le (A : ℂ → ℂ) (r : ℕ)
    (hr : 1 ≤ r) : (originLogResiduePolynomial A r).natDegree ≤ r - 1 := by
  rw [originLogResiduePolynomial]
  refine Polynomial.natDegree_sum_le_of_forall_le (Finset.range r)
    (fun n => Polynomial.C (((-1 : ℂ) ^ n * originLaurentCoeff A r (n + 1)) /
      (n.factorial : ℂ)) * Polynomial.X ^ n) fun n hn => ?_
  have hn' : n ≤ r - 1 := by
    have := Finset.mem_range.mp hn; omega
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans hn'

theorem origin_exists_analytic_laurent (U : Set ℂ) (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (A : ℂ → ℂ) (hA : AnalyticOnNhd ℂ A U) (r : ℕ) (hr : 1 ≤ r) :
    ∃ G₀ : ℂ → ℂ, AnalyticOnNhd ℂ G₀ U ∧
      ∀ s ∈ U, s ≠ 0 →
        A s / s ^ r = G₀ s +
          ∑ m ∈ Finset.Icc 1 r, originLaurentCoeff A r m / s ^ m := by
  obtain ⟨F, hFa, hF⟩ := (hA 0 h0).exists_eventuallyEq_sum_add_pow_mul r
  set Pfun : ℂ → ℂ := fun t =>
    ∑ i ∈ Finset.range r, (t ^ i / (i.factorial : ℂ)) * iteratedDeriv i A 0 with hPfun
  have hPana : AnalyticOnNhd ℂ Pfun U := by
    intro t ht
    rw [hPfun]
    exact Finset.analyticAt_fun_sum _ (fun i hi => by fun_prop)
  refine ⟨fun s => if s = 0 then F 0 else (A s - Pfun s) / s ^ r, ?_, ?_⟩
  · intro s hs
    by_cases hs0 : s = 0
    · subst hs0
      refine hFa.congr ?_
      filter_upwards [hF] with z hz
      show F z = (if z = 0 then F 0 else (A z - Pfun z) / z ^ r)
      by_cases hz0 : z = 0
      · rw [if_pos hz0, hz0]
      · rw [if_neg hz0]
        have hz' : A z - Pfun z = z ^ r * F z := by
          rw [hz, hPfun]
          simp only [smul_eq_mul]
          ring
        rw [hz']
        field_simp
    · have hquot : AnalyticAt ℂ (fun t => (A t - Pfun t) / t ^ r) s :=
        AnalyticAt.div ((hA s hs).sub (hPana s hs)) (by fun_prop)
          (pow_ne_zero r hs0)
      refine hquot.congr ?_
      filter_upwards [compl_singleton_mem_nhds hs0] with t ht
      show (A t - Pfun t) / t ^ r = (if t = 0 then F 0 else (A t - Pfun t) / t ^ r)
      rw [if_neg (by simpa using ht)]
  · intro s hs hs0
    show A s / s ^ r = (if s = 0 then F 0 else (A s - Pfun s) / s ^ r) +
      ∑ m ∈ Finset.Icc 1 r, originLaurentCoeff A r m / s ^ m
    rw [if_neg hs0]
    have hreindex : Pfun s / s ^ r =
        ∑ m ∈ Finset.Icc 1 r, originLaurentCoeff A r m / s ^ m := by
      rw [hPfun, Finset.sum_div]
      refine Finset.sum_bij (fun i _ => r - i) ?_ ?_ ?_ ?_
      · intro i hi
        have hi' : i < r := Finset.mem_range.mp hi
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro i₁ h₁ i₂ h₂ h
        have h₁' := Finset.mem_range.mp h₁
        have h₂' := Finset.mem_range.mp h₂
        omega
      · intro m hm
        obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
        exact ⟨r - m, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i hi
        have hi' : i < r := Finset.mem_range.mp hi
        simp only [originLaurentCoeff, show r - (r - i) = i by omega]
        rw [show r = i + (r - i) by omega, pow_add]
        field_simp
        rw [show i + (r - i) - i = r - i by omega]
    rw [← hreindex, ← add_div, sub_add_cancel]

private lemma pow_mul_zero (n j : ℕ) (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) :
    iteratedDeriv n (fun s => s^j * f s) 0 =
    if j ≤ n then (n.choose j : ℂ) * (j.factorial : ℂ) * iteratedDeriv (n-j) f 0 else 0 := by
  rw [iteratedDeriv_fun_mul (by fun_prop) hf.contDiffAt]
  simp_rw [iteratedDeriv_fun_pow_zero]
  by_cases h : j ≤ n
  · rw [if_pos h, Finset.sum_eq_single j]
    · simp
    · intro b hb hbj
      simp [hbj]
    · intro hj
      exact (hj (Finset.mem_range.mpr (by omega))).elim
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro b hb
    have hbj : b ≠ j := by have := Finset.mem_range.mp hb; omega
    simp [hbj]

private lemma fac_ratio (n k : ℕ) (h : k ≤ n) :
    (n.choose k : ℂ) * (k.factorial : ℂ) / (n.factorial : ℂ) =
      1 / ((n-k).factorial : ℂ) := by
  have hh : (n.choose k : ℂ) * (k.factorial : ℂ) * ((n-k).factorial : ℂ) =
      (n.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  have h1 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have h2 : ((n-k).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n-k)
  field_simp
  exact hh

private lemma twist_coeff (n j : ℕ) (c : ℂ) (A : ℂ → ℂ) (hA : AnalyticAt ℂ A 0) :
    iteratedDeriv n (fun s => (-s)^j * Complex.exp (c*s) * A s) 0 / (n.factorial : ℂ) =
    if j ≤ n then (-1:ℂ)^j *
      ∑ i ∈ Finset.range (n-j+1), c^i * iteratedDeriv (n-j-i) A 0 /
        ((i.factorial : ℂ) * ((n-j-i).factorial : ℂ)) else 0 := by
  have he : AnalyticAt ℂ (fun s => Complex.exp (c*s) * A s) 0 := by
    exact (by fun_prop : AnalyticAt ℂ (fun s => Complex.exp (c*s)) 0).fun_mul hA
  have hfun : (fun s : ℂ => (-s)^j * Complex.exp (c*s) * A s) =
      fun s => (-1:ℂ)^j * (s^j * (Complex.exp (c*s) * A s)) := by
    ext s; rw [neg_eq_neg_one_mul, mul_pow]; ring
  rw [hfun]
  rw [iteratedDeriv_const_mul_field, pow_mul_zero n j _ he]
  by_cases hj : j ≤ n
  · rw [if_pos hj, if_pos hj]
    rw [show (-1:ℂ)^j * ((n.choose j : ℂ) * (j.factorial : ℂ) *
        iteratedDeriv (n-j) (fun s => Complex.exp (c*s) * A s) 0) / (n.factorial : ℂ) =
        (-1:ℂ)^j * ((n.choose j : ℂ) * (j.factorial : ℂ) / (n.factorial : ℂ)) *
          iteratedDeriv (n-j) (fun s => Complex.exp (c*s) * A s) 0 by ring]
    rw [fac_ratio n j hj, iteratedDeriv_fun_mul (by fun_prop) hA.contDiffAt]
    simp_rw [iteratedDeriv_cexp_const_mul, mul_zero, Complex.exp_zero, mul_one]
    rw [mul_assoc, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ n-j := by have := Finset.mem_range.mp hi; omega
    have h := fac_ratio (n-j) i hi'
    have hfac : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
    field_simp at h ⊢
    linear_combination c^i * iteratedDeriv (n-j-i) A 0 * h
  · simp [hj]

private lemma df_ratio (n j : ℕ) (h : j ≤ n) :
    (n.descFactorial j : ℂ) / (n.factorial : ℂ) =
      1 / ((n-j).factorial : ℂ) := by
  have hh : ((n-j).factorial : ℂ) * (n.descFactorial j : ℂ) =
      (n.factorial : ℂ) := by exact_mod_cast Nat.factorial_mul_descFactorial h
  have h1 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have h2 : ((n-j).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n-j)
  field_simp
  linear_combination hh

private lemma poly_eval (A : ℂ → ℂ) (r j : ℕ) (L : ℂ) :
    Polynomial.eval L ((Polynomial.derivative^[j]) (originLogResiduePolynomial A r)) =
    ∑ n ∈ Finset.range r, if j ≤ n then
      (-1:ℂ)^n * originLaurentCoeff A r (n+1) * L^(n-j) / ((n-j).factorial : ℂ)
      else 0 := by
  rw [originLogResiduePolynomial, Polynomial.iterate_derivative_sum, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Polynomial.iterate_derivative_C_mul, Polynomial.iterate_derivative_X_pow_eq_C_mul]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  by_cases hj : j ≤ n
  · rw [if_pos hj]
    calc
      _ = (-1:ℂ)^n * originLaurentCoeff A r (n+1) * L^(n-j) *
          ((n.descFactorial j : ℂ) / (n.factorial : ℂ)) := by ring
      _ = _ := by rw [df_ratio n j hj]; ring
  · rw [if_neg hj, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
    simp

private lemma coeff_identity (A : ℂ → ℂ) (hA : AnalyticAt ℂ A 0)
    (r j : ℕ) (hr : 1 ≤ r) (L : ℂ) :
    originLaurentCoeff (fun s => (-s)^j * Complex.exp (-s*L) * A s) r 1 =
      Polynomial.eval L ((Polynomial.derivative^[j]) (originLogResiduePolynomial A r)) := by
  have hf : (fun s : ℂ => (-s)^j * Complex.exp (-s*L) * A s) =
      fun s => (-s)^j * Complex.exp ((-L)*s) * A s := by
        ext s
        rw [show -s * L = -L * s by ring]
  rw [originLaurentCoeff, hf, twist_coeff (r-1) j (-L) A hA, poly_eval]
  by_cases hj : j ≤ r-1
  · rw [if_pos hj]
    conv_rhs =>
      arg 1
      rw [show r = j + (r-j) by omega]
    rw [Finset.sum_range_add (fun n => if j ≤ n then
      (-1:ℂ)^n * originLaurentCoeff A r (n+1) * L^(n-j) / ((n-j).factorial : ℂ)
      else 0) j (r-j)]
    have hz : (∑ n ∈ Finset.range j,
        if j ≤ n then (-1:ℂ)^n * originLaurentCoeff A r (n+1) *
          L^(n-j) / ((n-j).factorial : ℂ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      rw [if_neg (by have := Finset.mem_range.mp hn; omega)]
    rw [hz, zero_add, show r-1-j+1 = r-j by omega, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [if_pos (by omega : j ≤ j+i)]
    simp only [Nat.add_sub_cancel_left]
    rw [originLaurentCoeff]
    have hi' : i < r-j := Finset.mem_range.mp hi
    rw [show r - (j+i+1) = r-1-j-i by omega]
    rw [neg_eq_neg_one_mul, mul_pow, pow_add]
    ring
  · rw [if_neg hj]
    symm
    apply Finset.sum_eq_zero
    intro n hn
    rw [if_neg (by have := Finset.mem_range.mp hn; omega)]

theorem origin_exists_analytic_twisted_laurent (U : Set ℂ) (hU : IsOpen U)
    (h0 : (0 : ℂ) ∈ U) (A : ℂ → ℂ) (hA : AnalyticOnNhd ℂ A U)
    (r : ℕ) (hr : 1 ≤ r) (L : ℝ) (j : ℕ) :
    ∃ (c : ℕ → ℂ) (G : ℂ → ℂ), AnalyticOnNhd ℂ G U ∧
      (∀ s ∈ U, s ≠ 0 →
        (-s) ^ j * Complex.exp (-s * (L : ℂ)) * A s / s ^ r =
          G s + ∑ m ∈ Finset.Icc 1 r, c m / s ^ m) ∧
      c 1 = Polynomial.eval (L : ℂ)
        ((Polynomial.derivative^[j]) (originLogResiduePolynomial A r)) := by
  let B : ℂ → ℂ := fun s => (-s)^j * Complex.exp (-s*(L:ℂ)) * A s
  have hB : AnalyticOnNhd ℂ B U := by
    intro s hs
    exact (by fun_prop : AnalyticAt ℂ (fun s : ℂ => (-s)^j *
      Complex.exp (-s*(L:ℂ))) s).fun_mul (hA s hs)
  obtain ⟨G, hG, hGeq⟩ := origin_exists_analytic_laurent U hU h0 B hB r hr
  refine ⟨originLaurentCoeff B r, G, hG, hGeq, ?_⟩
  exact coeff_identity A (hA 0 h0) r j hr (L:ℂ)

private lemma hasDerivAt_poly_log (Q : Polynomial ℂ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => Q.eval (Real.log y : ℂ))
      (Q.derivative.eval (Real.log x : ℂ) * ((x : ℂ))⁻¹) x := by
  have h1 : HasDerivAt (⇑Complex.ofRealCLM) (1 : ℂ) (Real.log x) :=
    Complex.ofRealCLM.hasDerivAt
  have h2 : HasDerivAt (fun z : ℂ => Q.eval z)
      (Q.derivative.eval (Real.log x : ℂ)) (Real.log x : ℂ) :=
    Q.hasDerivAt _
  have h3 : HasDerivAt (fun y : ℝ => Q.eval (y : ℂ))
      (Q.derivative.eval (Real.log x : ℂ)) (Real.log x) := by
    convert h2.scomp (Real.log x) h1 using 1
    · ext y; rfl
    · simp
  have h4 : HasDerivAt Real.log (x⁻¹) x := Real.hasDerivAt_log hx
  have h5 := h3.scomp x h4
  convert h5 using 1
  · ext y; rfl
  · simp [Complex.ofReal_inv, mul_comm]

theorem EulerIter_eval_log_polynomial (P : Polynomial ℂ) (j : ℕ)
    (x : ℝ) (hx : 0 < x) :
    EulerIter j (fun y : ℝ => Polynomial.eval (Real.log y : ℂ) P) x =
      Polynomial.eval (Real.log x : ℂ) ((Polynomial.derivative^[j]) P) := by
  have key : ∀ j : ℕ, Set.EqOn
      (EulerIter j (fun y : ℝ => Polynomial.eval (Real.log y : ℂ) P))
      (fun y : ℝ => Polynomial.eval (Real.log y : ℂ) ((Polynomial.derivative^[j]) P))
      (Set.Ioi 0) := by
    intro j
    induction j with
    | zero => intro y _; simp [EulerIter_zero]
    | succ j ih =>
      intro y hy
      rw [EulerIter_succ_of_pos j _ y hy]
      have hyn : y ≠ 0 := ne_of_gt hy
      have hev : EulerIter j (fun y : ℝ => Polynomial.eval (Real.log y : ℂ) P)
          =ᶠ[𝓝 y]
          (fun z : ℝ => Polynomial.eval (Real.log z : ℂ) ((Polynomial.derivative^[j]) P)) := by
        filter_upwards [isOpen_Ioi.mem_nhds hy] with z hz
        exact ih hz
      rw [hev.deriv_eq, (hasDerivAt_poly_log ((Polynomial.derivative^[j]) P) hyn).deriv]
      rw [Function.iterate_succ_apply']
      have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hyn
      field_simp
  exact key j hx

theorem originLaurentCoeff_norm_le (U : Set ℂ) (hU : IsOpen U)
    (h0 : (0 : ℂ) ∈ U) (A : ℂ → ℂ) (hA : AnalyticOnNhd ℂ A U)
    (r m : ℕ) (hr : 1 ≤ r) (hm : 1 ≤ m) (hmr : m ≤ r)
    (M : ℝ) (hM : 0 ≤ M)
    (hdisk : Metric.closedBall (0 : ℂ) (1 / 2 : ℝ) ⊆ U)
    (hbound : ∀ s ∈ Metric.closedBall (0 : ℂ) (1 / 2 : ℝ), ‖A s‖ ≤ M) :
    ‖originLaurentCoeff A r m‖ ≤ 2 ^ (r - m) * M := by
  have hball : Metric.ball (0 : ℂ) (1 / 2 : ℝ) ⊆ U := fun z hz =>
    hdisk (Metric.ball_subset_closedBall hz)
  have hcl : closure (Metric.ball (0 : ℂ) (1 / 2 : ℝ)) ⊆ U :=
    Metric.closure_ball_subset_closedBall.trans hdisk
  have hf : DiffContOnCl ℂ A (Metric.ball (0 : ℂ) (1 / 2 : ℝ)) :=
    ⟨(hA.mono hball).differentiableOn, (hA.mono hcl).continuousOn⟩
  have hC : ∀ z ∈ Metric.sphere (0 : ℂ) (1 / 2 : ℝ), ‖A z‖ ≤ M := fun z hz =>
    hbound z (Metric.sphere_subset_closedBall hz)
  have hCauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    (c := (0 : ℂ)) (R := (1 / 2 : ℝ)) (C := M) (r - m) (by norm_num) hf hC
  have hfac : (0 : ℝ) < ((r - m).factorial : ℝ) := by positivity
  rw [originLaurentCoeff, norm_div, Complex.norm_natCast]
  calc ‖iteratedDeriv (r - m) A 0‖ / ((r - m).factorial : ℝ)
      ≤ (((r - m).factorial : ℝ) * M / (1 / 2 : ℝ) ^ (r - m)) /
          ((r - m).factorial : ℝ) :=
        div_le_div_of_nonneg_right hCauchy hfac.le
    _ = M / (1 / 2 : ℝ) ^ (r - m) := by field_simp
    _ = 2 ^ (r - m) * M := by
        rw [div_eq_mul_inv, one_div, inv_pow]
        field_simp

theorem originLogResiduePolynomial_coeff_norm_le (U : Set ℂ) (hU : IsOpen U)
    (h0 : (0 : ℂ) ∈ U) (A : ℂ → ℂ) (hA : AnalyticOnNhd ℂ A U)
    (r n : ℕ) (hr : 1 ≤ r) (hn : n < r) (M : ℝ) (hM : 0 ≤ M)
    (hdisk : Metric.closedBall (0 : ℂ) (1 / 2 : ℝ) ⊆ U)
    (hbound : ∀ s ∈ Metric.closedBall (0 : ℂ) (1 / 2 : ℝ), ‖A s‖ ≤ M) :
    ‖(originLogResiduePolynomial A r).coeff n‖ ≤
      2 ^ (r - n - 1) * M / (n.factorial : ℝ) := by
  rw [originLogResiduePolynomial_coeff_eq A r n hn, norm_div, norm_mul]
  have hneg : ‖(-1 : ℂ) ^ n‖ = 1 := by rw [norm_pow]; norm_num
  rw [hneg, one_mul, Complex.norm_natCast]
  have ha := originLaurentCoeff_norm_le U hU h0 A hA r (n + 1) hr (by omega) (by omega)
    M hM hdisk hbound
  have hk : r - (n + 1) = r - n - 1 := by omega
  rw [hk] at ha
  exact div_le_div_of_nonneg_right ha (by positivity)

theorem originLaurentCoeff_top (A : ℂ → ℂ) (r : ℕ) :
    originLaurentCoeff A r r = A 0 := by
  simp [originLaurentCoeff]

theorem originLogResiduePolynomial_coeff_top (A : ℂ → ℂ) (r : ℕ) (hr : 1 ≤ r) :
    (originLogResiduePolynomial A r).coeff (r - 1) =
      (-1 : ℂ) ^ (r - 1) * A 0 / ((r - 1).factorial : ℂ) := by
  rw [originLogResiduePolynomial_coeff_eq A r (r - 1) (by omega),
    show r - 1 + 1 = r by omega, originLaurentCoeff_top]

end DedekindZetaZeroFree.LargeSieve.Vendor

end

end
