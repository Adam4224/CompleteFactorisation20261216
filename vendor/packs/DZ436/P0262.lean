-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0260
public import DZ436.P0261
public import DZ436.P0249
public import DZ436.P0258
public import DZ436.P0254
public import DZ436.P0256

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.CubicRootRescaling
section






noncomputable section
namespace DedekindZetaZeroFree.KPRankOneShellRepair
open scoped NumberField
open NumberField IsDedekindDomain
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation KPRankOneRootParameter
variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q)

theorem actualRootAction_cube_rescale (P : Polarization S.heisenberg)
    (ε : Sign) (s : ℂ) (u v : (LocalField F q)ˣ) (V : InducedModule P) :
    actualRootAction F ζ hζ q S P ε s (u ^ 3 * v) V =
      (deltaHalf S.borel (rootCubeLift S.borel u) *
        rootCharacter S.borel (sourceSign ε) (sourceParameter ε s) u) •
          actualRootAction F ζ hζ q S P ε s v V := by
  have ht : S.borel.torus ((S.openCell P).rootTorus (u ^ 3 * v)) =
      S.borel.torus ((S.openCell P).rootTorus (u ^ 3)) *
        S.borel.torus ((S.openCell P).rootTorus v) := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul, (S.openCell P).torus_eq, KPRankOneOpenCellKernel.hLift]
    have hb : KPHilbert.B3 F ζ hζ (Sum.inr q) ((u ^ 3) ^ 2) (v ^ 2) = 1 := by
      rw [← pow_mul, Nat.mul_comm 3 2, pow_mul]
      exact ((KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.2.2.2.1 (u ^ 2) (v ^ 2)).1
    rw [KPPGLLocalCover.A_mul, hb, one_pow, map_one, one_mul, mul_pow]
  unfold actualRootAction
  rw [ht, map_mul]
  change actualRootAction F ζ hζ q S P ε s (u ^ 3)
    (actualRootAction F ζ hζ q S P ε s v V) = _
  exact actualRootAction_cube F ζ hζ q S P ε s u _

end DedekindZetaZeroFree.KPRankOneShellRepair

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.UniformLevelTailCutoff
section






noncomputable section
namespace DedekindZetaZeroFree.KPRankOneShellRepair
open scoped NumberField
open NumberField IsDedekindDomain
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation
variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q)

theorem actual_level_tail_uniform (P : Polarization S.heisenberg)
    (J : CompactOpenLevel (ActualCover F ζ hζ q))
    (hJ : (J.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤ S.iwasawa.compact.toOpenSubgroup)
    (ε : Sign) :
    ∀ᶠ v : LocalField F q in nhds 0, ∀ (s : ℂ)
      (φ : compactLevel S.borel P S.iwasawa (sourceSign ε) J)
      (k : S.iwasawa.compact.toOpenSubgroup) (hv : v ≠ 0),
      ((compactTrivialization S.borel P S.iwasawa (sourceSign ε) (sourceParameter ε s)
        (φ : compactPicture S.borel P S.iwasawa (sourceSign ε))).val
        (kernelW (LocalField F q) S.borel ε *
          (S.borel.upperRoot (Multiplicative.ofAdd (-(v⁻¹))) : ActualCover F ζ hζ q) * k)) =
      (ordinaryIota F ζ hζ (actualTailPhase F ζ hζ q (Units.mk0 v hv)) : ℂ) •
        actualRootAction F ζ hζ q S P ε s (Units.mk0 v hv) (φ.val.val k) := by
  have hc := lowerRootCoordinate_uniform_cutoff (LocalField F q) S.borel S.iwasawa J
  filter_upwards [hc] with v hvJ
  intro s φ k hv
  let f := compactTrivialization S.borel P S.iwasawa (sourceSign ε) (sourceParameter ε s)
    (φ : compactPicture S.borel P S.iwasawa (sourceSign ε))
  have hf : f ∈ fixedSubmodule
      (principalSeries S.borel P (sourceSign ε) (sourceParameter ε s)) J.toOpenSubgroup :=
    (compact_level_identification S.borel P S.iwasawa (sourceSign ε) J hJ
      (sourceParameter ε s) _).mp φ.property
  let j : J.toOpenSubgroup := ⟨(k : ActualCover F ζ hζ q)⁻¹ *
    actualLowerRoot F ζ hζ q v * k, by
      rw [actualLowerRoot_eq F ζ hζ q S P]
      exact hvJ k⟩
  have he : f.val (actualLowerRoot F ζ hζ q v * k) = f.val k := by
    have hh := congrArg Subtype.val (hf j)
    have hh' := congrFun hh (k : ActualCover F ζ hζ q)
    simpa [principalSeries, vectorRightTranslation, j, mul_assoc] using hh'
  have hk : f.val k = φ.val.val k := by
    have hh := (compactTrivialization S.borel P S.iwasawa (sourceSign ε)
      (sourceParameter ε s)).symm_apply_apply φ.val
    exact congrFun (congrArg Subtype.val hh) k
  have hb := actual_tail_inducing F ζ hζ q S P ε s f (Units.mk0 v hv) k
  simpa only [Units.val_mk0, Units.val_inv_eq_inv_val, he, hk] using hb

end DedekindZetaZeroFree.KPRankOneShellRepair

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.ShellDilationAndGeometricRatio
section









noncomputable section
namespace DedekindZetaZeroFree.KPRankOneShellRepair
open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation KPRankOneRootParameter
variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q)

def actualStandardIntegrand (P : Polarization S.heisenberg) (ε : Sign) (s : ℂ)
    (φ : compactPicture S.borel P S.iwasawa (sourceSign ε))
    (k : S.iwasawa.compact.toOpenSubgroup) (h : actualTorus F ζ hζ q)
    (x : LocalField F q) : ℂ :=
  ((compactTrivialization S.borel P S.iwasawa (sourceSign ε) (sourceParameter ε s) φ).val
    (kernelW (LocalField F q) S.borel ε *
      (S.borel.upperRoot (Multiplicative.ofAdd x) : ActualCover F ζ hζ q) * k)).val h

def actualShellRatio (ε : Sign) (s : ℂ) : ℂ :=
  if ε = .plus then t (LocalField F q) s else
    (residueCardinality (LocalField F q) : ℂ) * (r (LocalField F q) s)⁻¹ ^ 6

private theorem uniformizer_multiplier (ε : Sign) (s : ℂ)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ)) :
    (residueCardinality (LocalField F q) : ℂ) ^ 3 *
      (deltaHalf S.borel (rootCubeLift S.borel π) *
        rootCharacter S.borel (sourceSign ε) (sourceParameter ε s) π) =
      actualShellRatio F q ε s := by
  have hq : 0 < (residueCardinality (LocalField F q) : ℝ) := by
    exact_mod_cast (Nat.card_pos (α := IsLocalRing.ResidueField (valuation (LocalField F q)).integer))
  have ha : localAbs (LocalField F q) π = (residueCardinality (LocalField F q) : ℝ)⁻¹ := by
    simp only [localAbs, hπ, WithZero.log_exp]
    norm_cast
    simp
  have hap : localAbs (LocalField F q) (π ^ 6) = localAbs (LocalField F q) π ^ 6 := by
    simp only [pow_succ, pow_zero, localAbs_mul, localAbs_one]
  have hd : deltaHalf S.borel (rootCubeLift S.borel π) =
      (residueCardinality (LocalField F q) : ℂ)⁻¹ ^ 3 := by
    rw [deltaHalf, rootCubeLift_coordinate, normPower, hap, ha, Real.log_pow, Real.log_inv]
    have hx : (1 / 2 : ℂ) * ↑((6 : ℝ) * -Real.log (residueCardinality (LocalField F q) : ℝ)) =
        (3 : ℕ) * (-↑(Real.log (residueCardinality (LocalField F q) : ℝ)) : ℂ) := by
      push_cast
      ring
    norm_num only [Nat.cast_ofNat] at ⊢
    rw [hx, Complex.exp_nat_mul, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hq]
    simp
  have hq0 : (residueCardinality (LocalField F q) : ℂ) ≠ 0 := by
    exact_mod_cast hq.ne'
  rw [hd, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hq0, one_pow, one_mul]
  cases ε with
  | plus => exact rootCharacter_uniformizer S.borel s π hπ
  | minus =>
    change rootCharacter S.borel .minus (-s) π = _
    rw [rootCharacter_weyl_inversion, rootCharacter_uniformizer S.borel s π hπ]
    simp [actualShellRatio, t, mul_inv_rev, inv_pow, mul_comm]

private theorem tail_pointwise_rescale (P : Polarization S.heisenberg)
    (J : CompactOpenLevel (ActualCover F ζ hζ q))
    (hJ : (J.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤ S.iwasawa.compact.toOpenSubgroup)
    (ε : Sign) (π : (LocalField F q)ˣ) :
    ∀ᶠ v : LocalField F q in nhds 0, ∀ (s : ℂ)
      (φ : compactLevel S.borel P S.iwasawa (sourceSign ε) J)
      (k : S.iwasawa.compact.toOpenSubgroup) (h : actualTorus F ζ hζ q) (hv : v ≠ 0),
      actualStandardIntegrand F ζ hζ q S P ε s φ.val k h
        (-((((π ^ 3 : (LocalField F q)ˣ) : LocalField F q) * v)⁻¹)) =
      (deltaHalf S.borel (rootCubeLift S.borel π) *
        rootCharacter S.borel (sourceSign ε) (sourceParameter ε s) π) *
      actualStandardIntegrand F ζ hζ q S P ε s φ.val k h (-(v⁻¹)) := by
  have hc := actual_level_tail_uniform F ζ hζ q S P J hJ ε
  have hm : Filter.Tendsto (fun v : LocalField F q => ((π ^ 3 : (LocalField F q)ˣ) : LocalField F q) * v)
      (nhds 0) (nhds 0) := by
    have hh : Continuous (fun v : LocalField F q =>
        ((π ^ 3 : (LocalField F q)ˣ) : LocalField F q) * v) :=
      continuous_const.mul continuous_id
    simpa using (hh.continuousAt (x := (0 : LocalField F q))).tendsto
  filter_upwards [hc, hm.eventually hc] with v hv0 hv1
  intro s φ k h hv
  have hnv : (((π ^ 3 : (LocalField F q)ˣ) : LocalField F q) * v) ≠ 0 :=
    mul_ne_zero (π ^ 3).ne_zero hv
  have h0 := congrArg (fun V : InducedModule P => V.val h) (hv0 s φ k hv)
  have h1 := congrArg (fun V : InducedModule P => V.val h) (hv1 s φ k hnv)
  have hu : Units.mk0 (((π ^ 3 : (LocalField F q)ˣ) : LocalField F q) * v) hnv =
      π ^ 3 * Units.mk0 v hv := by
    apply Units.ext
    rfl
  change actualStandardIntegrand F ζ hζ q S P ε s φ.val k h (-(v⁻¹)) = _ at h0
  change actualStandardIntegrand F ζ hζ q S P ε s φ.val k h
    (-((((π ^ 3 : (LocalField F q)ˣ) : LocalField F q) * v)⁻¹)) = _ at h1
  rw [hu, actual_tail_phase_cube, actualRootAction_cube_rescale] at h1
  rw [h1, h0]
  simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem shell_inverse_cutoff (U : Set (LocalField F q)) (hU : U ∈ nhds 0) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ x ∈ actualShell F q (m : ℤ), -(x⁻¹) ∈ U := by
  obtain ⟨γ, hγ⟩ := IsValuativeTopology.mem_nhds_iff'.mp hU
  simp only [sub_zero] at hγ
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
  let b := WithZero.log (e (γ : ValueGroupWithZero (LocalField F q)))
  refine ⟨b.natAbs + 2, ?_⟩
  intro m hm x hx
  have hQ : (1 : ℝ) < residueCardinality (LocalField F q) := by
    simpa only [residueCardinality, KPCubicUnitIndices.residueCard, CubicUnitCharacters.residueCard] using
      (show (1 : ℝ) < KPCubicUnitIndices.residueCard (LocalField F q) from by
        exact_mod_cast (KPCubicUnitIndices.two_le_residueCard (LocalField F q)))
  have hx0 : x ≠ 0 := by
    intro h; subst x
    have := hx.1
    simp only [KPCubicHaar.abs_zero] at this
    exact (not_lt_of_ge (zpow_pos (lt_trans zero_lt_one hQ) _).le) this
  have hex : e (valuation (LocalField F q) x) ≠ 0 := by simpa [e] using hx0
  have heγ : e (γ : ValueGroupWithZero (LocalField F q)) ≠ 0 := by simpa [e] using γ.ne_zero
  have hlog : (m : ℤ) - 1 < WithZero.log (e (valuation (LocalField F q) x)) := by
    have hh := hx.1
    simp only [actualShell, Set.mem_setOf_eq] at hx
    simp only [KPCubicHaar.abs, if_neg hx0] at hh
    exact (zpow_lt_zpow_iff_right₀ hQ).mp hh
  apply hγ
  change valuation (LocalField F q) (-(x⁻¹)) < γ
  rw [← e.toOrderIso.lt_iff_lt]
  change e (valuation (LocalField F q) (-(x⁻¹))) < e (γ : ValueGroupWithZero (LocalField F q))
  rw [Valuation.map_neg, map_inv₀, map_inv₀, ← WithZero.exp_log hex, ← WithZero.exp_log heγ,
    ← WithZero.exp_neg, WithZero.exp_lt_exp]
  dsimp only [b] at hm
  have hb : -((WithZero.log (e (↑γ : ValueGroupWithZero (LocalField F q)))).natAbs : ℤ) ≤ WithZero.log (e (↑γ : ValueGroupWithZero (LocalField F q))) := by rw [← Int.abs_eq_natAbs]; exact neg_abs_le _
  omega

theorem actual_shell_dilation {L : Type*} [RCLike L]
      (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
      (π : (LocalField F q)ˣ)
      (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
        (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
      (m : ℤ) (f : LocalField F q → L) :
      (∫ x in actualShell F q (m + 3), f x ∂μ) =
        (residueCardinality (LocalField F q) : ℝ) ^ 3 •
          (∫ x in actualShell F q m, f (((π ^ 3 : (LocalField F q)ˣ) : LocalField F q)⁻¹ * x) ∂μ) := by
    let Q : ℝ := residueCardinality (LocalField F q)
    let c : LocalField F q := ((π ^ 3 : (LocalField F q)ˣ) : LocalField F q)
    have hc0 : c ≠ 0 := (π ^ 3).ne_zero
    have hQ : 0 < Q := by
      dsimp only [Q]
      exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (KPCubicUnitIndices.two_le_residueCard (LocalField F q)))
    have ha : KPCubicHaar.abs (LocalField F q) c = Q ^ (-3 : ℤ) := by
      dsimp only [c]
      rw [Units.val_pow_eq_pow_val, KPCubicHaar.abs_pow]
      simp only [KPCubicHaar.abs, if_neg π.ne_zero, hπ, WithZero.log_exp]
      change (Q ^ (-1 : ℤ)) ^ 3 = Q ^ (-3 : ℤ)
      rw [← zpow_natCast, ← zpow_mul]
      norm_num
    have hs : (fun x : LocalField F q => c * x) ⁻¹' actualShell F q m =
        actualShell F q (m + 3) := by
      ext x
      simp only [Set.mem_preimage, actualShell, Set.mem_setOf_eq, KPCubicHaar.abs_mul, ha]
      have h1 : Q ^ (m - 1) = Q ^ (-3 : ℤ) * Q ^ (m + 3 - 1) := by
        rw [← zpow_add₀ hQ.ne']; congr 1; omega
      have h2 : Q ^ m = Q ^ (-3 : ℤ) * Q ^ (m + 3) := by
        rw [← zpow_add₀ hQ.ne']; congr 1; omega
      change Q ^ (m - 1) < Q ^ (-3 : ℤ) * _ ∧ Q ^ (-3 : ℤ) * _ ≤ Q ^ m ↔ _
      rw [h1, h2, mul_lt_mul_iff_right₀ (zpow_pos hQ _), mul_le_mul_iff_right₀ (zpow_pos hQ _)]
    have H := (Homeomorph.mulLeft₀ c hc0).isClosedEmbedding.setIntegral_map
      (μ := μ) (f := fun x => f (c⁻¹ * x)) (actualShell F q m)
    change (∫ x in actualShell F q m, f (c⁻¹ * x) ∂Measure.map (fun x => c * x) μ) =
      (∫ x in (fun x => c * x) ⁻¹' actualShell F q m, f (c⁻¹ * (c * x)) ∂μ) at H
    rw [NonarchimedeanHaarScaling.map_mul (LocalField F q) μ c hc0, ha,
      Measure.restrict_smul, integral_smul_measure, hs] at H
    have he : (ENNReal.ofReal (Q ^ (-3 : ℤ)))⁻¹.toReal = Q ^ 3 := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (zpow_pos hQ _).le, zpow_neg,
        inv_inv]
      norm_num
    simp only [inv_mul_cancel_left₀ hc0] at H
    rw [he] at H
    exact H.symm

theorem actual_tail_shell_pointwise (P : Polarization S.heisenberg)
    (J : CompactOpenLevel (ActualCover F ζ hζ q))
    (hJ : (J.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤ S.iwasawa.compact.toOpenSubgroup)
    (ε : Sign) (π : (LocalField F q)ˣ) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ x ∈ actualShell F q (m : ℤ), ∀ (s : ℂ)
      (φ : compactLevel S.borel P S.iwasawa (sourceSign ε) J)
      (k : S.iwasawa.compact.toOpenSubgroup) (h : actualTorus F ζ hζ q),
      actualStandardIntegrand F ζ hζ q S P ε s φ.val k h
          (((π ^ 3 : (LocalField F q)ˣ) : LocalField F q)⁻¹ * x) =
        (deltaHalf S.borel (rootCubeLift S.borel π) *
          rootCharacter S.borel (sourceSign ε) (sourceParameter ε s) π) *
        actualStandardIntegrand F ζ hζ q S P ε s φ.val k h x := by
  have hc := tail_pointwise_rescale F ζ hζ q S P J hJ ε π
  obtain ⟨M, hM⟩ := shell_inverse_cutoff F q _ hc
  refine ⟨M, ?_⟩
  intro m hm x hx s φ k h
  have hx0 : x ≠ 0 := by
    intro H; subst x
    have hQ : (0 : ℝ) < residueCardinality (LocalField F q) := by
      exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (KPCubicUnitIndices.two_le_residueCard (LocalField F q)))
    have hh := hx.1
    simp only [KPCubicHaar.abs_zero] at hh
    exact (not_lt_of_ge (zpow_pos hQ _).le) hh
  have H := hM m hm x hx s φ k h (neg_ne_zero.mpr (inv_ne_zero hx0))
  have he : -((((π ^ 3 : (LocalField F q)ˣ) : LocalField F q) * -(x⁻¹))⁻¹) =
      (((π ^ 3 : (LocalField F q)ˣ) : LocalField F q)⁻¹ * x) := by
    simp [mul_inv_rev, mul_comm]
  simpa only [he, inv_neg, inv_inv, neg_neg] using H

theorem actual_tail_shell_step (P : Polarization S.heisenberg)
    (J : CompactOpenLevel (ActualCover F ζ hζ q))
    (hJ : (J.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤ S.iwasawa.compact.toOpenSubgroup)
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (ε : Sign) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ (s : ℂ)
      (φ : compactLevel S.borel P S.iwasawa (sourceSign ε) J)
      (k : S.iwasawa.compact.toOpenSubgroup) (h : actualTorus F ζ hζ q),
      (∫ x in actualShell F q ((m : ℤ) + 3),
        actualStandardIntegrand F ζ hζ q S P ε s φ.val k h x ∂μ) =
      actualShellRatio F q ε s *
        (∫ x in actualShell F q (m : ℤ),
          actualStandardIntegrand F ζ hζ q S P ε s φ.val k h x ∂μ) := by
  obtain ⟨M, hM⟩ := actual_tail_shell_pointwise F ζ hζ q S P J hJ ε π
  refine ⟨M, ?_⟩
  intro m hm s φ k h
  rw [actual_shell_dilation F q μ π hπ]
  have habs : Measurable (KPCubicHaar.abs (LocalField F q)) := by
    unfold KPCubicHaar.abs
    simpa only [KPCubicUnitIndices.residueCard, CubicUnitCharacters.residueCard] using
      KPRamifiedBetaConductorSeries.normalizedAbs_measurable (LocalField F q)
  have hset : MeasurableSet (actualShell F q (m : ℤ)) :=
    (measurableSet_lt measurable_const habs).inter (measurableSet_le habs measurable_const)
  have he := setIntegral_congr_fun (f := fun x =>
      actualStandardIntegrand F ζ hζ q S P ε s φ.val k h
        (((π ^ 3 : (LocalField F q)ˣ) : LocalField F q)⁻¹ * x))
      (g := fun x => (deltaHalf S.borel (rootCubeLift S.borel π) *
        rootCharacter S.borel (sourceSign ε) (sourceParameter ε s) π) *
        actualStandardIntegrand F ζ hζ q S P ε s φ.val k h x)
      (μ := μ) hset
      (fun x hx => hM m hm x hx s φ k h)
  rw [he, integral_const_mul]
  simp only [Complex.real_smul, Complex.ofReal_pow]
  rw [← mul_assoc]
  congr 1
  exact uniformizer_multiplier F ζ hζ q S ε s π hπ

theorem actual_uniformizer_multiplier (ε : Sign) (s : ℂ)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ)) :
    (residueCardinality (LocalField F q) : ℂ) ^ 3 *
      (deltaHalf S.borel (rootCubeLift S.borel π) *
        rootCharacter S.borel (sourceSign ε) (sourceParameter ε s) π) =
      actualShellRatio F q ε s :=
  uniformizer_multiplier F ζ hζ q S ε s π hπ

end DedekindZetaZeroFree.KPRankOneShellRepair

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.AbsoluteShellMassRecurrence
section






noncomputable section
namespace DedekindZetaZeroFree.KPRankOneShellRepair
open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation
variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q)

theorem actual_tail_shell_norm_step (P : Polarization S.heisenberg)
    (J : CompactOpenLevel (ActualCover F ζ hζ q))
    (hJ : (J.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤ S.iwasawa.compact.toOpenSubgroup)
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (ε : Sign) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ (s : ℂ)
      (φ : compactLevel S.borel P S.iwasawa (sourceSign ε) J)
      (k : S.iwasawa.compact.toOpenSubgroup) (h : actualTorus F ζ hζ q),
      (∫ x in actualShell F q ((m : ℤ) + 3),
        ‖actualStandardIntegrand F ζ hζ q S P ε s φ.val k h x‖ ∂μ) =
      ‖actualShellRatio F q ε s‖ *
        (∫ x in actualShell F q (m : ℤ),
          ‖actualStandardIntegrand F ζ hζ q S P ε s φ.val k h x‖ ∂μ) := by
  obtain ⟨M, hM⟩ := actual_tail_shell_pointwise F ζ hζ q S P J hJ ε π
  refine ⟨M, ?_⟩
  intro m hm s φ k h
  rw [actual_shell_dilation F q μ π hπ]
  have habs : Measurable (KPCubicHaar.abs (LocalField F q)) := by
    unfold KPCubicHaar.abs
    simpa only [KPCubicUnitIndices.residueCard, CubicUnitCharacters.residueCard] using
      KPRamifiedBetaConductorSeries.normalizedAbs_measurable (LocalField F q)
  have hset : MeasurableSet (actualShell F q (m : ℤ)) :=
    (measurableSet_lt measurable_const habs).inter (measurableSet_le habs measurable_const)
  have he := setIntegral_congr_fun (f := fun x =>
      ‖actualStandardIntegrand F ζ hζ q S P ε s φ.val k h
        (((π ^ 3 : (LocalField F q)ˣ) : LocalField F q)⁻¹ * x)‖)
      (g := fun x => ‖(deltaHalf S.borel (KPRankOneRootParameter.rootCubeLift S.borel π) *
        KPRankOneRootParameter.rootCharacter S.borel (sourceSign ε) (sourceParameter ε s) π)‖ *
        ‖actualStandardIntegrand F ζ hζ q S P ε s φ.val k h x‖)
      (μ := μ) hset (fun x hx => by
        dsimp only
        rw [hM m hm x hx s φ k h, norm_mul])
  rw [he, integral_const_mul]
  simp only [smul_eq_mul]
  rw [← mul_assoc]
  congr 1
  have H := congrArg norm (actual_uniformizer_multiplier F ζ hζ q S ε s π hπ)
  rw [norm_mul] at H
  have hq : (0 : ℝ) < residueCardinality (LocalField F q) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (KPCubicUnitIndices.two_le_residueCard (LocalField F q)))
  have hn : ‖(residueCardinality (LocalField F q) : ℂ) ^ 3‖ =
      (residueCardinality (LocalField F q) : ℝ) ^ 3 := by
    rw [norm_pow]
    congr 1
    simp only [Complex.norm_natCast]
  rwa [hn] at H

end DedekindZetaZeroFree.KPRankOneShellRepair

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.TailAbsoluteConvergence
section







noncomputable section
namespace DedekindZetaZeroFree.KPRankOneShellRepair
open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation KPRankOneRootParameter
variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q)

private theorem summable_three (A : ℕ → ℝ) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hA : ∀ n, 0 ≤ A n) (hrec : ∀ n, A (n + 3) = c * A n) : Summable A := by
  have hsub : ∀ i : Fin 3, Summable (fun n : ℕ => A (n * 3 + i.val)) := by
    intro i
    have he : ∀ n : ℕ, A (n * 3 + i.val) = c ^ n * A i.val := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hi : (n + 1) * 3 + i.val = (n * 3 + i.val) + 3 := by omega
        rw [hi, hrec, ih, pow_succ]
        ring
    simp_rw [he]
    exact (summable_geometric_of_lt_one hc0 hc1).mul_right _
  let e : ℕ ≃ Fin 3 × ℕ := (Nat.divModEquiv 3).trans (Equiv.prodComm ℕ (Fin 3))
  apply (e.symm.summable_iff).mp
  apply (summable_prod_of_nonneg (f := fun p : Fin 3 × ℕ => A (e.symm p))
    (fun p => hA _)).mpr
  constructor
  · intro i
    exact hsub i
  · exact summable_of_hasFiniteSupport (Set.toFinite _)

theorem actual_tail_absolute_convergence (P : Polarization S.heisenberg)
    (J : CompactOpenLevel (ActualCover F ζ hζ q))
    (hJ : (J.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤ S.iwasawa.compact.toOpenSubgroup)
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (ε : Sign) :
    ∃ M : ℕ, ∀ (s : ℂ), convergenceHalfPlane ε s →
      ∀ (φ : compactLevel S.borel P S.iwasawa (sourceSign ε) J)
        (k : S.iwasawa.compact.toOpenSubgroup) (h : actualTorus F ζ hζ q),
      IntegrableOn (actualStandardIntegrand F ζ hζ q S P ε s φ.val k h)
        (⋃ n : ℕ, actualShell F q ((M + n : ℕ) : ℤ)) μ := by
  obtain ⟨M, hM⟩ := actual_tail_shell_norm_step F ζ hζ q S P J hJ μ hμ π hπ ε
  refine ⟨M, ?_⟩
  intro s hs φ k h
  have hratio : ‖actualShellRatio F q ε s‖ < 1 := by
    have H := (convergence_iff_geometric (LocalField F q) ε s).mp hs
    cases ε with
    | plus => simpa [actualShellRatio] using H
    | minus => simpa [actualShellRatio, t, mul_inv_rev, inv_pow, mul_comm] using H
  have hc := (actual_shell_compact_partition F q M).2.2.1
  have hInt : ∀ n : ℕ, IntegrableOn (actualStandardIntegrand F ζ hζ q S P ε s φ.val k h)
      (actualShell F q ((M + n : ℕ) : ℤ)) μ := by
    intro n
    exact standardIntegral_integrableOn_compact (LocalField F q) S.borel P S.iwasawa μ ε s
      φ.val k h _ (hc _).1 (hc _).2
  apply integrableOn_iUnion_of_summable_integral_norm hInt
  let A : ℕ → ℝ := fun n => ∫ x in actualShell F q ((M + n : ℕ) : ℤ),
    ‖actualStandardIntegrand F ζ hζ q S P ε s φ.val k h x‖ ∂μ
  change Summable A
  apply summable_three A ‖actualShellRatio F q ε s‖ (norm_nonneg _) hratio
  · intro n
    exact integral_nonneg (fun x => norm_nonneg _)
  · intro n
    have H := hM (M + n) (Nat.le_add_right M n) s φ k h
    have hi : ((M + (n + 3) : ℕ) : ℤ) = ((M + n : ℕ) : ℤ) + 3 := by
      push_cast
      ring
    dsimp only [A]
    rw [hi]
    exact H

end DedekindZetaZeroFree.KPRankOneShellRepair

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.TailGeometricSum
section






set_option maxHeartbeats 4000000

noncomputable section

namespace DedekindZetaZeroFree.KPRankOneShellRepair

open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation KPRankOneRootParameter

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q)

private theorem actualShell_disjoint (m m' : ℤ) (h : m ≠ m') :
    Disjoint (actualShell F q m) (actualShell F q m') := by
  have hQ : (1 : ℝ) < (residueCardinality (LocalField F q) : ℝ) := by
    have hnat := KPJacquetExceptionalFactorSeparation.residue_cardinality_gt_one
      (K := LocalField F q)
    exact_mod_cast hnat
  rw [Set.disjoint_left]
  intro x hx hx'
  simp only [actualShell, Set.mem_setOf_eq] at hx hx'
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hx1', hx2'⟩ := hx'
  rcases lt_or_gt_of_ne h with hlt | hlt
  · have hle : (residueCardinality (LocalField F q) : ℝ) ^ m ≤
        (residueCardinality (LocalField F q) : ℝ) ^ (m' - 1) :=
      zpow_le_zpow_right₀ hQ.le (by omega)
    linarith
  · have hle : (residueCardinality (LocalField F q) : ℝ) ^ (m - 1) ≥
        (residueCardinality (LocalField F q) : ℝ) ^ m' :=
      zpow_le_zpow_right₀ hQ.le (by omega)
    linarith

theorem actual_tail_geometric_sum (P : Polarization S.heisenberg)
    (J : CompactOpenLevel (ActualCover F ζ hζ q))
    (hJ : (J.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤ S.iwasawa.compact.toOpenSubgroup)
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (ε : Sign) :
    ∃ M : ℕ, ∀ (s : ℂ), convergenceHalfPlane ε s →
      ∀ (φ : compactLevel S.borel P S.iwasawa (sourceSign ε) J)
        (k : S.iwasawa.compact.toOpenSubgroup) (h : actualTorus F ζ hζ q),
        denominator (LocalField F q) ε s *
          (∫ x in (⋃ n : ℕ, actualShell F q ((M + n : ℕ) : ℤ)),
            actualStandardIntegrand F ζ hζ q S P ε s φ.val k h x ∂μ) =
          ∑ i : Fin 3, ∫ x in actualShell F q ((M + i.val : ℕ) : ℤ),
            actualStandardIntegrand F ζ hζ q S P ε s φ.val k h x ∂μ := by
  obtain ⟨M₁, hM₁⟩ := actual_tail_shell_step F ζ hζ q S P J hJ μ hμ π hπ ε
  obtain ⟨M₂, hM₂⟩ := actual_tail_absolute_convergence F ζ hζ q S P J hJ μ hμ π hπ ε
  refine ⟨max M₁ M₂, ?_⟩
  set M : ℕ := max M₁ M₂ with hM
  have hM₁M : M₁ ≤ M := by rw [hM]; exact le_max_left _ _
  have hM₂M : M₂ ≤ M := by rw [hM]; exact le_max_right _ _
  intro s hs φ k h
  have habs : Measurable (KPCubicHaar.abs (LocalField F q)) :=
    KPRamifiedBetaConductorSeries.normalizedAbs_measurable (LocalField F q)
  have hmeas : ∀ n : ℕ, MeasurableSet (actualShell F q ((M + n : ℕ) : ℤ)) := fun n =>
    (measurableSet_lt measurable_const habs).inter (measurableSet_le habs measurable_const)
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ℕ =>
      actualShell F q ((M + n : ℕ) : ℤ)) := by
    intro a b hab
    exact actualShell_disjoint F q ((M + a : ℕ) : ℤ) ((M + b : ℕ) : ℤ) (fun hh =>
      hab (Nat.add_left_cancel (Nat.cast_injective hh)))
  have hInt₂ : IntegrableOn (actualStandardIntegrand F ζ hζ q S P ε s φ.val k h)
      (⋃ n : ℕ, actualShell F q ((M₂ + n : ℕ) : ℤ)) μ := hM₂ s hs φ k h
  have hsub : (⋃ n : ℕ, actualShell F q ((M + n : ℕ) : ℤ)) ⊆
      (⋃ n : ℕ, actualShell F q ((M₂ + n : ℕ) : ℤ)) := by
    intro x hx
    simp only [Set.mem_iUnion] at hx ⊢
    obtain ⟨n, hn⟩ := hx
    refine ⟨M + n - M₂, ?_⟩
    have hcast : (M₂ + (M + n - M₂) : ℕ) = M + n := by omega
    rw [hcast]
    exact hn
  have hInt : IntegrableOn (actualStandardIntegrand F ζ hζ q S P ε s φ.val k h)
      (⋃ n : ℕ, actualShell F q ((M + n : ℕ) : ℤ)) μ := hInt₂.mono_set hsub
  have hsum := hasSum_integral_iUnion hmeas hdisj hInt
  rw [← hsum.tsum_eq]
  set A : ℕ → ℂ := fun n =>
    ∫ x in actualShell F q ((M + n : ℕ) : ℤ),
      actualStandardIntegrand F ζ hζ q S P ε s φ.val k h x ∂μ with hA
  have hsumA : Summable A := by rw [hA]; exact hsum.summable
  have hrec : ∀ n : ℕ, A (n + 3) = actualShellRatio F q ε s * A n := by
    intro n
    have hmn : M₁ ≤ M + n := le_trans hM₁M (Nat.le_add_right M n)
    have hstep := hM₁ (M + n) hmn s φ k h
    have hidx : ((M + (n + 3) : ℕ) : ℤ) = ((M + n : ℕ) : ℤ) + 3 := by push_cast; ring
    simp only [hA]
    rw [hidx]
    exact hstep
  have hsplit := hsumA.sum_add_tsum_nat_add 3
  have hA012 : (∑ i ∈ Finset.range 3, A i) = A 0 + A 1 + A 2 := by
    simp [Finset.sum_range_succ]
  have hB : (∑' i : ℕ, A (i + 3)) = actualShellRatio F q ε s * (∑' i : ℕ, A i) := by
    rw [← tsum_mul_left]
    exact tsum_congr hrec
  have hsplit' : (∑ i ∈ Finset.range 3, A i) +
      actualShellRatio F q ε s * (∑' i : ℕ, A i) = ∑' i : ℕ, A i := by
    rw [← hB]
    exact hsplit
  have hrel : (∑' i : ℕ, A i) = (A 0 + A 1 + A 2) +
      actualShellRatio F q ε s * (∑' i : ℕ, A i) := by
    have h1 := hsplit'
    rw [hA012] at h1
    exact h1.symm
  have hden : denominator (LocalField F q) ε s = 1 - actualShellRatio F q ε s := by
    simp only [denominator, actualShellRatio]
    by_cases hε : ε = Sign.plus <;> simp [hε]
  have hlin : (1 - actualShellRatio F q ε s) * (∑' i : ℕ, A i) = A 0 + A 1 + A 2 := by
    rw [sub_mul, one_mul, sub_eq_iff_eq_add]
    exact hrel
  have hgoal : denominator (LocalField F q) ε s * (∑' i : ℕ, A i) = A 0 + A 1 + A 2 := by
    rw [hden, hlin]
  have hfin : (∑ i : Fin 3, A i.val) = A 0 + A 1 + A 2 := by
    simp [Fin.sum_univ_three]
  simpa only [hA] using hgoal.trans hfin.symm

end DedekindZetaZeroFree.KPRankOneShellRepair

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.CoordinateIntegrability
section






noncomputable section
namespace DedekindZetaZeroFree.KPRankOneShellRepair
open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation
variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q)

theorem actual_standard_integral_coordinate_integrable
    (P : Polarization S.heisenberg)
    (J : CompactOpenLevel (ActualCover F ζ hζ q))
    (hJ : (J.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤ S.iwasawa.compact.toOpenSubgroup)
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (ε : Sign) (s : ℂ) (hs : convergenceHalfPlane ε s)
    (φ : compactLevel S.borel P S.iwasawa (sourceSign ε) J)
    (k : S.iwasawa.compact.toOpenSubgroup) (h : actualTorus F ζ hζ q) :
    Integrable (actualStandardIntegrand F ζ hζ q S P ε s φ.val k h) μ := by
  obtain ⟨M, hM⟩ := actual_tail_absolute_convergence F ζ hζ q S P J hJ μ hμ π hπ ε
  obtain ⟨hC, hmC, _, _, hcover⟩ := actual_shell_compact_partition F q M
  have hc := standardIntegral_integrableOn_compact (LocalField F q) S.borel P S.iwasawa μ ε s φ.val k h _ hC hmC
  change IntegrableOn (actualStandardIntegrand F ζ hζ q S P ε s φ.val k h) _ μ at hc
  have hall := hc.union (hM s hs φ k h)
  rw [hcover, integrableOn_univ] at hall
  exact hall

end DedekindZetaZeroFree.KPRankOneShellRepair

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.CompactBorelIntegralCovariance
section








noncomputable section
namespace DedekindZetaZeroFree.KPRankOneShellRepair
open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q)

theorem actual_standard_integral_compact_borel_covariance
    (P : Polarization S.heisenberg)
    (J : CompactOpenLevel (ActualCover F ζ hζ q))
    (hJ : (J.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤
      S.iwasawa.compact.toOpenSubgroup)
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
    (ε : Sign) (s : ℂ) (hs : convergenceHalfPlane ε s)
    (φ : compactLevel S.borel P S.iwasawa (sourceSign ε) J)
    (b : S.borel.B)
    (hb : (b : ActualCover F ζ hζ q) ∈ S.iwasawa.compact.toOpenSubgroup)
    (k : S.iwasawa.compact.toOpenSubgroup) (h : actualTorus F ζ hζ q) :
    standardIntegralCoordinate (LocalField F q) S.borel P S.iwasawa μ ε s
        (φ : compactPicture S.borel P S.iwasawa (sourceSign ε))
        ((b : ActualCover F ζ hζ q) * (k : ActualCover F ζ hζ q)) h =
      ∫ x : LocalField F q,
        (inducingAction S.borel P (targetSign ε) 0 b
          ((compactTrivialization S.borel P S.iwasawa (sourceSign ε) (sourceParameter ε s)
              (φ : compactPicture S.borel P S.iwasawa (sourceSign ε))).val
            (kernelW (LocalField F q) S.borel ε *
              (S.borel.upperRoot (Multiplicative.ofAdd x) : ActualCover F ζ hζ q) *
              (k : ActualCover F ζ hζ q)))).val h ∂μ := by
  let f := compactTrivialization S.borel P S.iwasawa (sourceSign ε) (sourceParameter ε s)
    (φ : compactPicture S.borel P S.iwasawa (sourceSign ε))
  obtain ⟨t, ht⟩ := S.borel.borel_decomposition b
  let a : (LocalField F q)ˣ := (S.borel.coordinate (S.borel.retract b))⁻¹
  have ha : localAbs (LocalField F q) a = 1 := by
    have HH := localAbs_mul (LocalField F q)
      (S.borel.coordinate (S.borel.retract b)) (S.borel.coordinate (S.borel.retract b))⁻¹
    simpa [a, S.iwasawa.intersection_norm b hb, localAbs_one] using HH.symm
  let T : LocalField F q → ℂ := fun x =>
    (inducingAction S.borel P (targetSign ε) 0 b
      (f.val (kernelW (LocalField F q) S.borel ε *
        (S.borel.upperRoot (Multiplicative.ofAdd x) : ActualCover F ζ hζ q) * k))).val h
  have hp (x : LocalField F q) :
      (f.val (kernelW (LocalField F q) S.borel ε *
        (S.borel.upperRoot (Multiplicative.ofAdd x) : ActualCover F ζ hζ q) *
        ((b : ActualCover F ζ hζ q) * k))).val h =
        T ((a : LocalField F q) * x + Multiplicative.toAdd t) := by
    have H := CompactBorel.kernel_borel F ζ hζ q S P ε b t ht x
    have Hk := congrArg (fun z : ActualCover F ζ hζ q => z * k) H
    simp only [mul_assoc] at Hk ⊢
    rw [Hk, f.property.1]
    rw [CompactBorel.source_weyl_action F ζ hζ q S P ε (sourceParameter ε s) b hb]
    simp only [T, a, mul_assoc]
  change (∫ x : LocalField F q, (f.val (kernelW (LocalField F q) S.borel ε *
    (S.borel.upperRoot (Multiplicative.ofAdd x) : ActualCover F ζ hζ q) *
    ((b : ActualCover F ζ hζ q) * k))).val h ∂μ) = ∫ x, T x ∂μ
  simp_rw [hp]
  exact CompactBorel.integral_affine F q μ a ha (Multiplicative.toAdd t) T

end DedekindZetaZeroFree.KPRankOneShellRepair

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.CompactCoreLaurentExponents
section






noncomputable section
namespace DedekindZetaZeroFree.KPRankOneShellRepair
open scoped NumberField Valued
open NumberField IsDedekindDomain ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation KPRankOneRootParameter
variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q)

def initialExponent (g : ActualCover F ζ hζ q) : ℤ :=
  -WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
    (valuation (LocalField F q) (S.borel.coordinate (S.borel.retract (S.iwasawa.borelPart g)) : LocalField F q)))

def initialCoefficient (P : Polarization S.heisenberg) (ε : Sign)
    (φ : compactPicture S.borel P S.iwasawa (sourceSign ε))
    (g : ActualCover F ζ hζ q) (h : actualTorus F ζ hζ q) : ℂ :=
  deltaHalf S.borel (S.iwasawa.borelPart g) *
    (borelAction S.borel P (sourceSign ε) (S.iwasawa.borelPart g)
      (φ.val (S.iwasawa.compactPart g))).val h

theorem initialCoordinate_monomial (P : Polarization S.heisenberg) (ε : Sign)
    (φ : compactPicture S.borel P S.iwasawa (sourceSign ε))
    (g : ActualCover F ζ hζ q) (h : actualTorus F ζ hζ q) (s : ℂ) :
    ((compactTrivialization S.borel P S.iwasawa (sourceSign ε) (sourceParameter ε s) φ).val g).val h =
      initialCoefficient F ζ hζ q S P ε φ g h *
        (evaluationUnit (LocalField F q) ε s : ℂ) ^ initialExponent F ζ hζ q S g := by
  let y := S.borel.coordinate (S.borel.retract (S.iwasawa.borelPart g))
  let n : ℤ := WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
    (valuation (LocalField F q) (y : LocalField F q)))
  have hp : normPower (LocalField F q) y (sourceParameter ε s) =
      (evaluationUnit (LocalField F q) ε s : ℂ) ^ (-n) := by
    have hq : 0 < (residueCardinality (LocalField F q) : ℝ) := by
      exact_mod_cast (Nat.card_pos (α := IsLocalRing.ResidueField (valuation (LocalField F q)).integer))
    have he : (evaluationUnit (LocalField F q) ε s : ℂ) = r (LocalField F q) (sourceParameter ε s) := by
      cases ε <;> simp [evaluationUnit, sourceParameter, rUnit, r, Complex.exp_neg]
    rw [he]
    change Complex.exp (sourceParameter ε s * (Real.log ((residueCardinality (LocalField F q) : ℝ) ^ (n : ℝ)) : ℂ)) = _
    rw [Real.log_rpow hq]
    unfold r
    rw [← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  change (deltaHalf S.borel (S.iwasawa.borelPart g) * normPower (LocalField F q) y (sourceParameter ε s)) *
      (borelAction S.borel P (sourceSign ε) (S.iwasawa.borelPart g) (φ.val (S.iwasawa.compactPart g))).val h = _
  rw [hp]
  dsimp [initialCoefficient, initialExponent, y, n]
  ring

theorem initialExponent_locallyConstant : IsLocallyConstant (initialExponent F ζ hζ q S) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have hc : Continuous (fun y : ActualCover F ζ hζ q => g⁻¹ * y) :=
    continuous_const.mul continuous_id
  have hmem : ∀ᶠ y : ActualCover F ζ hζ q in nhds g,
      g⁻¹ * y ∈ S.iwasawa.compact.toOpenSubgroup :=
    hc.continuousAt.preimage_mem_nhds (by
      simpa using S.iwasawa.compact.toOpenSubgroup.isOpen.mem_nhds
        S.iwasawa.compact.toOpenSubgroup.one_mem)
  filter_upwards [hmem] with y hy
  let b : S.borel.B := (S.iwasawa.borelPart g)⁻¹ * S.iwasawa.borelPart y
  have hb : (b : ActualCover F ζ hζ q) ∈ S.iwasawa.compact.toOpenSubgroup := by
    have he : (b : ActualCover F ζ hζ q) =
        (S.iwasawa.compactPart g : ActualCover F ζ hζ q) * (g⁻¹ * y) *
          (S.iwasawa.compactPart y : ActualCover F ζ hζ q)⁻¹ := by
      calc
        (b : ActualCover F ζ hζ q) =
            (S.iwasawa.compactPart g : ActualCover F ζ hζ q) *
              (((S.iwasawa.borelPart g : ActualCover F ζ hζ q) *
                (S.iwasawa.compactPart g : ActualCover F ζ hζ q))⁻¹ *
                ((S.iwasawa.borelPart y : ActualCover F ζ hζ q) *
                  (S.iwasawa.compactPart y : ActualCover F ζ hζ q))) *
              (S.iwasawa.compactPart y : ActualCover F ζ hζ q)⁻¹ := by
          simp [b, mul_assoc]
        _ = _ := by rw [← S.iwasawa.decomposition g, ← S.iwasawa.decomposition y]
    rw [he]
    exact S.iwasawa.compact.toOpenSubgroup.mul_mem
      (S.iwasawa.compact.toOpenSubgroup.mul_mem (S.iwasawa.compactPart g).property hy)
      (S.iwasawa.compact.toOpenSubgroup.inv_mem (S.iwasawa.compactPart y).property)
  have hn := S.iwasawa.intersection_norm b hb
  have he : S.iwasawa.borelPart y = S.iwasawa.borelPart g * b := by
    simp [b]
  have ha : localAbs (LocalField F q)
      (S.borel.coordinate (S.borel.retract (S.iwasawa.borelPart y))) =
      localAbs (LocalField F q)
        (S.borel.coordinate (S.borel.retract (S.iwasawa.borelPart g))) := by
    rw [he, map_mul, map_mul, localAbs_mul, hn, mul_one]
  have hq : (1 : ℝ) < residueCardinality (LocalField F q) := by
    exact_mod_cast (Finite.one_lt_card (α := IsLocalRing.ResidueField (valuation (LocalField F q)).integer))
  unfold localAbs at ha
  have hn := (Real.rpow_right_inj (by linarith : (0 : ℝ) < residueCardinality (LocalField F q))
    (ne_of_gt hq)).mp ha
  unfold initialExponent
  congr 1
  exact_mod_cast hn

theorem initialExponent_finite_on_compact (C : Set (ActualCover F ζ hζ q)) (hC : IsCompact C) :
    (initialExponent F ζ hζ q S '' C).Finite := by
  exact (hC.image (initialExponent_locallyConstant F ζ hζ q S).continuous).finite_of_discrete

end DedekindZetaZeroFree.KPRankOneShellRepair

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.CompactCoreLaurentIntegral
section







noncomputable section
namespace DedekindZetaZeroFree.KPRankOneShellRepair
open scoped NumberField
open NumberField IsDedekindDomain MeasureTheory
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation KPRankOneRootParameter
variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q)

theorem actual_initial_cutoff_laurent (P : Polarization S.heisenberg)
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure] (ε : Sign)
    (φ : compactPicture S.borel P S.iwasawa (sourceSign ε))
    (g : ActualCover F ζ hζ q) (h : actualTorus F ζ hζ q)
    (C : Set (LocalField F q)) (hC : IsCompact C) (hmC : MeasurableSet C) :
    ∃ p : ℤ →₀ ℂ, ∀ s : ℂ,
      (∫ x in C,
        ((compactTrivialization S.borel P S.iwasawa (sourceSign ε)
          (sourceParameter ε s) φ).val
          (kernelW (LocalField F q) S.borel ε *
            (S.borel.upperRoot (Multiplicative.ofAdd x) : ActualCover F ζ hζ q) * g)).val h ∂μ) =
        p.sum (fun n c => (evaluationUnit (LocalField F q) ε s : ℂ) ^ n * c) := by
  classical
  let a : LocalField F q → ActualCover F ζ hζ q := fun x =>
    kernelW (LocalField F q) S.borel ε *
      (S.borel.upperRoot (Multiplicative.ofAdd x) : ActualCover F ζ hζ q) * g
  have ha : Continuous a :=
    (continuous_const.mul (continuous_subtype_val.comp
      (S.borel.upperRoot_continuous.comp continuous_ofAdd))).mul continuous_const
  let H : LocalField F q → ℂ → ℂ := fun x s =>
    ((compactTrivialization S.borel P S.iwasawa (sourceSign ε)
      (sourceParameter ε s) φ).val (a x)).val h
  let c : LocalField F q → ℂ := fun x => H x 0
  let e : LocalField F q → ℤ := fun x => initialExponent F ζ hζ q S (a x)
  have he : IsLocallyConstant e :=
    (initialExponent_locallyConstant F ζ hζ q S).comp_continuous ha
  have hc : IsLocallyConstant c :=
    standardIntegral_integrand_locallyConstant (LocalField F q) S.borel P S.iwasawa ε 0 φ g h
  have hm (x : LocalField F q) (s : ℂ) :
      H x s = c x * (evaluationUnit (LocalField F q) ε s : ℂ) ^ e x := by
    have hs := initialCoordinate_monomial F ζ hζ q S P ε φ (a x) h s
    have hz := initialCoordinate_monomial F ζ hζ q S P ε φ (a x) h 0
    have hu : (evaluationUnit (LocalField F q) ε 0 : ℂ) = 1 := by
      cases ε <;> simp [evaluationUnit, rUnit, r]
    rw [hu, one_zpow, mul_one] at hz
    exact hs.trans (congrArg (fun z => z * (evaluationUnit (LocalField F q) ε s : ℂ) ^ e x) hz.symm)
  have hH : IsLocallyConstant H := by
    have hh := hc.comp₂ he (fun z n => fun s : ℂ => z *
      (evaluationUnit (LocalField F q) ε s : ℂ) ^ n)
    have hfun : H = fun x s => c x * (evaluationUnit (LocalField F q) ε s : ℂ) ^ e x :=
      funext (fun x => funext (hm x))
    rw [hfun]
    exact hh
  apply KPTameTransposeBaseChartNumerator.compact_set_integral_laurent_family
    μ C hC hmC hC.measure_ne_top (evaluationUnit (LocalField F q) ε) H
    (hH.comp_continuous continuous_subtype_val)
  intro x hx
  refine ⟨Finsupp.single (e x) (c x), ?_⟩
  intro s
  rw [Finsupp.sum_single_index (by simp)]
  exact (hm x s).trans (mul_comm _ _)

end DedekindZetaZeroFree.KPRankOneShellRepair

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.ScalarLaurentNumerator
section







set_option maxHeartbeats 1000000

noncomputable section
namespace DedekindZetaZeroFree.KPRankOneShellRepair

open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneShellContinuation KPRankOneRootParameter

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q)

private lemma eval₂_id_eq_smeval (f : LaurentPolynomial ℂ) (u : ℂˣ) :
    LaurentPolynomial.eval₂ (RingHom.id ℂ) u f = f.smeval u := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, LaurentPolynomial.smeval_add, hp, hq]
  | C_mul_T n a =>
      rw [LaurentPolynomial.eval₂_C_mul_T, LaurentPolynomial.smeval_C_mul_T_n, smul_eq_mul,
        RingHom.id_apply]

private lemma smeval_eq_finsupp_sum (f : LaurentPolynomial ℂ) (u : ℂˣ) :
    f.smeval u = f.coeff.sum (fun n c => (u : ℂ) ^ n * c) := by
  rw [LaurentPolynomial.smeval_eq_sum]
  simp only [Finsupp.sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [smul_eq_mul, Units.val_zpow_eq_zpow_val, mul_comm]

theorem actual_scalar_numerator_coordinate (P : Polarization S.heisenberg)
    (J : CompactOpenLevel (ActualCover F ζ hζ q))
    (hJ : (J.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) ≤
      S.iwasawa.compact.toOpenSubgroup)
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (hμ : μ ((valuation (LocalField F q)).integer : Set (LocalField F q)) = 1)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (ε : Sign) :
    ∀ (φ : compactLevel S.borel P S.iwasawa (sourceSign ε) J)
      (k : S.iwasawa.compact.toOpenSubgroup) (h : actualTorus F ζ hζ q),
      ∃ p : ℤ →₀ ℂ, ∀ s : ℂ, convergenceHalfPlane ε s →
        denominator (LocalField F q) ε s *
          standardIntegralCoordinate (LocalField F q) S.borel P S.iwasawa μ ε s
            (φ : compactPicture S.borel P S.iwasawa (sourceSign ε))
            (k : ActualCover F ζ hζ q) h =
          p.sum (fun n c => (evaluationUnit (LocalField F q) ε s : ℂ) ^ n * c) := by
  intro φ k h
  obtain ⟨M, hM⟩ := actual_tail_geometric_sum F ζ hζ q S P J hJ μ hμ π hπ ε
  obtain ⟨M₂, hM₂⟩ := actual_tail_absolute_convergence F ζ hζ q S P J hJ μ hμ π hπ ε
  set B : Set (LocalField F q) :=
    {x | KPCubicHaar.abs (LocalField F q) x ≤
      (residueCardinality (LocalField F q) : ℝ) ^ ((M : ℤ) - 1)} with hBdef
  set T : Set (LocalField F q) :=
    ⋃ n : ℕ, actualShell F q ((M + n : ℕ) : ℤ) with hTdef
  set B₂ : Set (LocalField F q) :=
    {x | KPCubicHaar.abs (LocalField F q) x ≤
      (residueCardinality (LocalField F q) : ℝ) ^ ((M₂ : ℤ) - 1)} with hB₂def
  set T₂ : Set (LocalField F q) :=
    ⋃ n : ℕ, actualShell F q ((M₂ + n : ℕ) : ℤ) with hT₂def
  obtain ⟨hBc, hBm, hshellc, hdisj, hunion⟩ := actual_shell_compact_partition F q M
  have hshellc' : ∀ m : ℤ, IsCompact (actualShell F q m) ∧ MeasurableSet (actualShell F q m) :=
    hshellc
  have hTm : MeasurableSet T := by
    rw [hTdef]; exact MeasurableSet.iUnion fun n => (hshellc' _).2
  obtain ⟨hB₂c, hB₂m, hshellc₂, hdisj₂, hunion₂⟩ := actual_shell_compact_partition F q M₂

  obtain ⟨p_core, hp_core⟩ := actual_initial_cutoff_laurent F ζ hζ q S P μ ε
    (φ : compactPicture S.borel P S.iwasawa (sourceSign ε))
    (k : ActualCover F ζ hζ q) h B hBc hBm
  have hshell : ∀ i : Fin 3, ∃ p : ℤ →₀ ℂ, ∀ s : ℂ,
      (∫ x in actualShell F q ((M + i.val : ℕ) : ℤ),
        actualStandardIntegrand F ζ hζ q S P ε s φ.val k h x ∂μ) =
      p.sum (fun n c => (evaluationUnit (LocalField F q) ε s : ℂ) ^ n * c) := by
    intro i
    exact actual_initial_cutoff_laurent F ζ hζ q S P μ ε
      (φ : compactPicture S.borel P S.iwasawa (sourceSign ε))
      (k : ActualCover F ζ hζ q) h (actualShell F q ((M + i.val : ℕ) : ℤ))
      (hshellc' _).1 (hshellc' _).2
  choose p_i hp_i using hshell
  let cc : ℂ := if ε = Sign.plus then (residueCardinality (LocalField F q) : ℂ)⁻¹
    else (residueCardinality (LocalField F q) : ℂ)
  let Pcore : LaurentPolynomial ℂ := AddMonoidAlgebra.ofCoeff p_core
  let Pi : Fin 3 → LaurentPolynomial ℂ := fun i => AddMonoidAlgebra.ofCoeff (p_i i)
  let Ppoly : LaurentPolynomial ℂ :=
    (1 - LaurentPolynomial.C cc * LaurentPolynomial.T 6) * Pcore + ∑ i : Fin 3, Pi i
  refine ⟨Ppoly.coeff, ?_⟩
  intro s hs
  let u : ℂˣ := evaluationUnit (LocalField F q) ε s
  have hden : denominator (LocalField F q) ε s = 1 - cc * (u : ℂ) ^ 6 := by
    cases ε with
    | plus =>
        simp only [denominator, if_true, cc, u, evaluationUnit, rUnit, t, r, if_true]
        rw [Units.val_mk0]
    | minus =>
        simp only [denominator, reduceCtorEq, if_false, cc, u, evaluationUnit, rUnit, r,
          if_false, if_true, Units.val_inv_eq_inv_val, Units.val_mk0, inv_pow]
  have hstd : standardIntegralCoordinate (LocalField F q) S.borel P S.iwasawa μ ε s
        (φ : compactPicture S.borel P S.iwasawa (sourceSign ε))
        (k : ActualCover F ζ hζ q) h =
      ∫ x in (Set.univ : Set (LocalField F q)),
        actualStandardIntegrand F ζ hζ q S P ε s φ.val k h x ∂μ := by
    rw [MeasureTheory.setIntegral_univ]
    rfl
  have hIntB : IntegrableOn (actualStandardIntegrand F ζ hζ q S P ε s φ.val k h) B μ :=
    standardIntegral_integrableOn_compact (LocalField F q) S.borel P S.iwasawa μ ε s
      (φ : compactPicture S.borel P S.iwasawa (sourceSign ε))
      (k : ActualCover F ζ hζ q) h B hBc hBm
  have hIntB₂ : IntegrableOn (actualStandardIntegrand F ζ hζ q S P ε s φ.val k h) B₂ μ :=
    standardIntegral_integrableOn_compact (LocalField F q) S.borel P S.iwasawa μ ε s
      (φ : compactPicture S.borel P S.iwasawa (sourceSign ε))
      (k : ActualCover F ζ hζ q) h B₂ hB₂c hB₂m
  have hIntT₂ : IntegrableOn (actualStandardIntegrand F ζ hζ q S P ε s φ.val k h) T₂ μ :=
    hM₂ s hs φ k h
  have hIntU : IntegrableOn (actualStandardIntegrand F ζ hζ q S P ε s φ.val k h)
      (B₂ ∪ T₂) μ := hIntB₂.union hIntT₂
  have hunion₂' : B₂ ∪ T₂ = Set.univ := by rw [hB₂def, hT₂def]; exact hunion₂
  rw [hunion₂'] at hIntU
  have hIntT : IntegrableOn (actualStandardIntegrand F ζ hζ q S P ε s φ.val k h) T μ :=
    hIntU.mono_set (Set.subset_univ T)
  have hsplit : (∫ x in (Set.univ : Set (LocalField F q)),
        actualStandardIntegrand F ζ hζ q S P ε s φ.val k h x ∂μ) =
      (∫ x in B, actualStandardIntegrand F ζ hζ q S P ε s φ.val k h x ∂μ) +
      (∫ x in T, actualStandardIntegrand F ζ hζ q S P ε s φ.val k h x ∂μ) := by
    rw [← hunion]
    exact setIntegral_union hdisj hTm hIntB hIntT
  have hpc : (∫ x in B, actualStandardIntegrand F ζ hζ q S P ε s φ.val k h x ∂μ) =
      p_core.sum (fun n c => (u : ℂ) ^ n * c) := by
    simpa only [actualStandardIntegrand, u] using hp_core s
  have hgeom' : denominator (LocalField F q) ε s *
        (∫ x in T, actualStandardIntegrand F ζ hζ q S P ε s φ.val k h x ∂μ) =
      ∑ i : Fin 3, (p_i i).sum (fun n c => (u : ℂ) ^ n * c) := by
    rw [hM s hs φ k h]
    exact Finset.sum_congr rfl fun i _ => hp_i i s
  have hLHS : denominator (LocalField F q) ε s *
        standardIntegralCoordinate (LocalField F q) S.borel P S.iwasawa μ ε s
          (φ : compactPicture S.borel P S.iwasawa (sourceSign ε))
          (k : ActualCover F ζ hζ q) h =
      (1 - cc * (u : ℂ) ^ 6) * p_core.sum (fun n c => (u : ℂ) ^ n * c) +
        ∑ i : Fin 3, (p_i i).sum (fun n c => (u : ℂ) ^ n * c) := by
    rw [hstd, hsplit, mul_add, hgeom', hden, hpc]
  have hPeval : Ppoly.smeval u =
      (1 - cc * (u : ℂ) ^ 6) * p_core.sum (fun n c => (u : ℂ) ^ n * c) +
        ∑ i : Fin 3, (p_i i).sum (fun n c => (u : ℂ) ^ n * c) := by
    rw [show Ppoly.smeval u = LaurentPolynomial.eval₂ (RingHom.id ℂ) u Ppoly from
      (eval₂_id_eq_smeval Ppoly u).symm]
    have hC : LaurentPolynomial.eval₂ (RingHom.id ℂ) u
        (1 - LaurentPolynomial.C cc * LaurentPolynomial.T 6) = 1 - cc * (u : ℂ) ^ 6 := by
      rw [map_sub, map_one, LaurentPolynomial.eval₂_C_mul_T, RingHom.id_apply]
      simp
    have hcore : LaurentPolynomial.eval₂ (RingHom.id ℂ) u Pcore =
        p_core.sum (fun n c => (u : ℂ) ^ n * c) := by
      rw [eval₂_id_eq_smeval]
      exact smeval_eq_finsupp_sum Pcore u
    have hsum : LaurentPolynomial.eval₂ (RingHom.id ℂ) u (∑ i : Fin 3, Pi i) =
        ∑ i : Fin 3, (p_i i).sum (fun n c => (u : ℂ) ^ n * c) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [show Pi i = AddMonoidAlgebra.ofCoeff (p_i i) from rfl, eval₂_id_eq_smeval]
        exact smeval_eq_finsupp_sum (AddMonoidAlgebra.ofCoeff (p_i i)) u
    simp only [Ppoly, map_add, map_mul]
    rw [hC, hcore, hsum]
  rw [← smeval_eq_finsupp_sum Ppoly u]
  rw [hPeval]
  exact hLHS

end DedekindZetaZeroFree.KPRankOneShellRepair

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.CubicCharacterScalarSum
section






namespace DedekindZetaZeroFree.KPRankoneCubicScalarSum

open scoped BigOperators

open Classical

noncomputable def unramifiedFactor {F : Type*} [Field F] (a b : F) : F :=
  (1 - a * b) * (1 - a * b⁻¹) / ((1 - b) * (1 - b⁻¹))

noncomputable def betaFactor
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {F : Type*} [Field F]
    (ξ : CubicUnitCharacters.Character K) (b : F) : F :=
  if ξ = 1 then unramifiedFactor (CubicUnitCharacters.residueCard K : F)⁻¹ b
  else (CubicUnitCharacters.residueCard K : F)⁻¹ ^ CubicUnitCharacters.conductor K ξ

noncomputable local instance : Fintype CubicCharacters.Mu3 := Fintype.ofFinite _

private lemma moments {F : Type*} [Field F] (c : ℂ →+* F) (n : ℕ) :
    (∑ ζ : CubicCharacters.Mu3, c (((ζ : ℂˣ) : ℂ)) ^ n) =
      if 3 ∣ n then (3 : F) else 0 := by
  have h := KPCubicExpansion.sum_mu3_zpow (n : ℤ)
  rw [finsum_eq_sum_of_fintype] at h
  have hn : (3 : ℤ) ∣ (n : ℤ) ↔ 3 ∣ n := by exact_mod_cast Iff.rfl
  simp only [zpow_natCast, hn] at h
  simpa only [Units.val_pow_eq_pow_val, map_sum, map_pow, map_ofNat, map_zero, apply_ite] using congrArg c h

private lemma root_sum {F : Type*} [Field F] (c : ℂ →+* F) (u : F)
    (hu : 1-u^3 ≠ 0) :
    (∑ ζ : CubicCharacters.Mu3, c (((ζ : ℂˣ) : ℂ)) * u / (1-c (((ζ : ℂˣ) : ℂ))*u)^2) =
      9*u^3/(1-u^3)^2 := by
  have h3 (ζ : CubicCharacters.Mu3) : (c (((ζ : ℂˣ) : ℂ))*u)^3 = u^3 := by
    have hz : (((ζ : ℂˣ) : ℂ))^3 = 1 := by
      rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity 3 (ζ : ℂˣ)).mp ζ.2, Units.val_one]
    rw [mul_pow, ← map_pow, hz, map_one, one_mul]
  have he (ζ : CubicCharacters.Mu3) :
      c (((ζ : ℂˣ) : ℂ))*u / (1-c (((ζ : ℂˣ) : ℂ))*u)^2 =
      ((c (((ζ : ℂˣ) : ℂ))*u) + 2*(c (((ζ : ℂˣ) : ℂ))*u)^2 +
       3*(c (((ζ : ℂˣ) : ℂ))*u)^3 + 2*(c (((ζ : ℂˣ) : ℂ))*u)^4 +
       (c (((ζ : ℂˣ) : ℂ))*u)^5)/(1-u^3)^2 := by
    set v := c (((ζ : ℂˣ) : ℂ))*u
    have hf : 1-u^3 = (1-v)*(1+v+v^2) := by rw [← h3 ζ]; dsimp [v]; ring
    have hv : 1-v ≠ 0 := by intro hz; rw [hf, hz, zero_mul] at hu; exact hu rfl
    apply (div_eq_div_iff (pow_ne_zero 2 hv) (pow_ne_zero 2 hu)).mpr
    rw [hf]; ring
  simp_rw [he]
  rw [← Finset.sum_div]
  congr 1
  simp_rw [Finset.sum_add_distrib, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  have hm1 := moments c 1
  simp only [pow_one] at hm1
  rw [hm1, moments c 2, moments c 3, moments c 4, moments c 5]
  norm_num
  ring

private lemma unr {F : Type*} [Field F] (a b : F) (hb : b ≠ 0) (hb1 : 1-b ≠ 0) :
    unramifiedFactor a b = a - (1-a)^2*b/(1-b)^2 := by
  have hi : 1-b⁻¹ ≠ 0 := by
    intro h
    have : b⁻¹ = 1 := by linear_combination -h
    have : b = 1 := inv_eq_one.mp this
    exact hb1 (by rw [this]; ring)
  unfold unramifiedFactor
  have hm : b - 1 ≠ 0 := sub_ne_zero.mpr (fun h => hb1 (by rw [h]; ring))
  field_simp [hb, hb1, hi, hm]
  <;> ring

private lemma char_sum (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (ω : K) (hω : IsPrimitiveRoot ω 3)
    {F : Type*} [Field F] [CharZero F] (c : ℂ →+* F) (u : F)
    (hu : u ≠ 0) (hu3 : 1-u^3 ≠ 0) :
    (1/9 : F) * (∑ᶠ ξ : CubicUnitCharacters.Character K,
      ∑ᶠ ζ : CubicCharacters.Mu3, betaFactor K ξ (c (((ζ : ℂˣ) : ℂ))*u)) =
      unramifiedFactor (CubicUnitCharacters.residueCard K : F)⁻¹ (u^3) := by
  obtain ⟨hf, _, _, hc, hs⟩ := kp_local_unramified_character_count K ω hω
  letI := hf
  letI : Fintype (CubicUnitCharacters.Character K) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype] at hs
  have hsum : (∑ ξ : CubicUnitCharacters.Character K,
      (CubicUnitCharacters.residueCard K : F)⁻¹ ^ CubicUnitCharacters.conductor K ξ) =
      1 + 2*(CubicUnitCharacters.residueCard K : F)⁻¹ := by
    have hh := congrArg (c.comp Complex.ofRealHom) hs
    simpa only [map_sum, map_pow, map_inv₀, map_natCast, map_add, map_mul,
      map_one, map_ofNat] using hh
  have hcond : CubicUnitCharacters.conductor K 1 = 0 := (hc 1).mpr rfl
  have hz0 (ζ : CubicCharacters.Mu3) : c (((ζ : ℂˣ) : ℂ)) ≠ 0 := by
    simpa only [map_zero] using c.injective.ne (Units.ne_zero (ζ : ℂˣ))
  have hz1 (ζ : CubicCharacters.Mu3) : 1-c (((ζ : ℂˣ) : ℂ))*u ≠ 0 := by
    intro he
    have he1 : c (((ζ : ℂˣ) : ℂ))*u = 1 := by linear_combination -he
    have hh : (c (((ζ : ℂˣ) : ℂ))*u)^3 = u^3 := by
      have hz : (((ζ : ℂˣ) : ℂ))^3 = 1 := by
        rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity 3 (ζ : ℂˣ)).mp ζ.2, Units.val_one]
      rw [mul_pow, ← map_pow, hz, map_one, one_mul]
    rw [he1, one_pow] at hh
    exact hu3 (by rw [← hh]; ring)
  have hb (ξ : CubicUnitCharacters.Character K) (ζ : CubicCharacters.Mu3) :
      betaFactor K ξ (c (((ζ : ℂˣ) : ℂ))*u) =
        (CubicUnitCharacters.residueCard K : F)⁻¹ ^ CubicUnitCharacters.conductor K ξ -
          if ξ = 1 then (1-(CubicUnitCharacters.residueCard K : F)⁻¹) +
            (1-(CubicUnitCharacters.residueCard K : F)⁻¹)^2 *
            (c (((ζ : ℂˣ) : ℂ))*u / (1-c (((ζ : ℂˣ) : ℂ))*u)^2) else 0 := by
    by_cases he : ξ = 1
    · subst ξ
      simp only [betaFactor, if_pos rfl, hcond, pow_zero, ↓reduceIte]
      rw [unr _ _ (mul_ne_zero (hz0 ζ) hu) (hz1 ζ)]
      ring
    · simp [betaFactor, he]
  simp_rw [finsum_eq_sum_of_fintype, hb, Finset.sum_sub_distrib]
  have hcard : Fintype.card CubicCharacters.Mu3 = 3 := by
    rw [← Nat.card_eq_fintype_card, Complex.card_rootsOfUnity]
  simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_ofNat]
  rw [← Finset.mul_sum, hsum]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcard,
    nsmul_eq_mul, Nat.cast_ofNat, ← Finset.mul_sum, root_sum c u hu3,
    unr _ _ (pow_ne_zero 3 hu) hu3]
  ring

theorem cubic_character_sum
    (K : Type*) [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (ω : K) (hω : IsPrimitiveRoot ω 3)
    (z t : ℂ) (hz : z ≠ 0) (hzt : z ^ 3 = t) (ht : t ≠ 1) :
    (1 / 9 : ℂ) *
      (∑ᶠ ξ : CubicUnitCharacters.Character K,
        ∑ᶠ ζ : CubicCharacters.Mu3, betaFactor K ξ (((ζ : ℂˣ) : ℂ) * z)) =
      unramifiedFactor (CubicUnitCharacters.residueCard K : ℂ)⁻¹ t := by
  have hu3 : 1-z^3 ≠ 0 := sub_ne_zero.mpr (fun h => ht (hzt.symm.trans h.symm))
  simpa only [hzt, RingHom.id_apply] using
    char_sum K ω hω (RingHom.id ℂ) z hz hu3

noncomputable def finiteScalar
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (m j : ℝ) (z : ℂ) : ℂ :=
  ((m ^ 2 * j : ℝ) : ℂ) / 9 *
    (∑ᶠ ξ : CubicUnitCharacters.Character K,
      ∑ᶠ ζ : CubicCharacters.Mu3, betaFactor K ξ (((ζ : ℂˣ) : ℂ) * z))

theorem finiteScalar_eq
    (K : Type*) [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (ω : K) (hω : IsPrimitiveRoot ω 3)
    (m j : ℝ) (z t : ℂ) (hz : z ≠ 0) (hzt : z ^ 3 = t) (ht : t ≠ 1) :
    finiteScalar K m j z = ((m ^ 2 * j : ℝ) : ℂ) *
      ((1 - (CubicUnitCharacters.residueCard K : ℂ)⁻¹ * t) *
        (1 - (CubicUnitCharacters.residueCard K : ℂ)⁻¹ * t⁻¹) /
          ((1 - t) * (1 - t⁻¹))) := by
  have h := cubic_character_sum K ω hω z t hz hzt ht
  unfold finiteScalar
  rw [show ((m^2*j : ℝ) : ℂ)/9 = ((m^2*j : ℝ) : ℂ)*(1/9) by ring, mul_assoc, h]
  rfl

theorem finiteScalar_cube_root_independent
    (K : Type*) [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (ω : K) (hω : IsPrimitiveRoot ω 3)
    (m j : ℝ) (z z' t : ℂ) (hz : z ≠ 0) (hz' : z' ≠ 0)
    (hzt : z ^ 3 = t) (hz't : z' ^ 3 = t) (ht : t ≠ 1) :
    finiteScalar K m j z = finiteScalar K m j z' := by
  rw [finiteScalar_eq K ω hω m j z t hz hzt ht,
    finiteScalar_eq K ω hω m j z' t hz' hz't ht]

end DedekindZetaZeroFree.KPRankoneCubicScalarSum

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.ConditionalCubicResidueReduction
section







namespace DedekindZetaZeroFree.KPRankOneCubicResidueReduction

open MeasureTheory ValuativeRel KPLocalPrincipalSeries KPLocalStoneVonNeumann
open KPRankOneRootParameter KPRankOneShellContinuation KPRankOneGenericComposition
open scoped TensorProduct

noncomputable section

variable (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [MeasurableSpace K] [BorelSpace K]
variable {G H D : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CommGroup D] [Finite D]
variable {T : LocalHeisenbergData H D}

def integerMass (dx : Measure K) : ℝ :=
  (dx ((valuation K).integer : Set K)).toReal

def rationalResidueScalar (dx : Measure K) : RatFunc ℂ :=
  RatFunc.C (((integerMass K dx ^ 2 * KPCubicHaar.abs K (3 : K) : ℝ) : ℂ) / 9) *
    (∑ᶠ ξ : CubicUnitCharacters.Character K,
      ∑ᶠ ζ : CubicCharacters.Mu3,
        KPRankoneCubicScalarSum.betaFactor K ξ
          (RatFunc.C ((ζ : ℂˣ) : ℂ) * RatFunc.X ^ 2))

def residueScalar (dx : Measure K) (z : ℂ) : ℂ :=
  KPRankoneCubicScalarSum.finiteScalar K (integerMass K dx)
    (KPCubicHaar.abs K (3 : K)) z

def RegularPointResidueOutput
    (A : LocalBorelData (K := K) (G := G) T) (P : Polarization T)
    (I : IwasawaData A) (dx : Measure K) : Prop :=
  ∀ (s z : ℂ), z ≠ 0 → z ^ 3 = t K s →
    denominator K .plus s ≠ 0 → denominator K .minus s ≠ 0 →
    ∀ (J : CompactOpenLevel G),
      (J.toOpenSubgroup : Subgroup G) ≤ I.compact.toOpenSubgroup →
      ∀ (p : LevelLaurentOperator K A P I J .plus)
        (pRev : LevelLaurentOperator K A P I J .minus),
      IsLevelNumerator K A P I J dx .plus p →
      IsLevelNumerator K A P I J dx .minus pRev →
      (continuedLevel K A P I J .minus pRev s).comp
        (continuedLevel K A P I J .plus p s) = residueScalar K dx z • LinearMap.id ∧
      (continuedLevel K A P I J .plus p s).comp
        (continuedLevel K A P I J .minus pRev s) = residueScalar K dx z • LinearMap.id

end
end DedekindZetaZeroFree.KPRankOneCubicResidueReduction

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.CubicPGL.IwasawaCoverFactorization
section






open scoped NumberField Valued
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.ActualFiniteBorel.IwasawaProof
noncomputable section
set_option autoImplicit false
variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (q : HeightOneSpectrum (𝓞 F))
local instance : ValuativeRel (q.adicCompletion F) :=
  ClassFieldTheory.finitePlaceCompletionValuativeRel F q
local instance : IsNonarchimedeanLocalField (q.adicCompletion F) :=
  ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField F q
local instance : Group (KPPGLLocalCover.LocalPGL2 F (Sum.inr q)) :=
  @QuotientGroup.Quotient.group _ _ (KPPGLLocalCover.scalarSubgroup F (Sum.inr q))
    (KPPGLLocalCover.scalarSubgroup_normal F (Sum.inr q))

theorem covered_factor (g : KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr q)) :
    ∃ b : KPLocalSmoothRepresentation.Borel F ζ hζ q,
      ∃ k : KPRankOneCartanGeometry.coveredK0 F ζ hζ q,
        g = b.val * k.val := by
  obtain ⟨G, hG⟩ := QuotientGroup.mk_surjective
    (KPPGLLocalCover.projection F ζ hζ (Sum.inr q) g)
  obtain ⟨r, hr⟩ := triangularize F q G
  obtain ⟨k, hk⟩ := KPPGLLocalCover.projection_surjective F ζ hζ (Sum.inr q)
    (KPPGLLocalCover.baseQuotient F (Sum.inr q) (KPTameCompact.inclusion F q r⁻¹))
  have hkmem : k ∈ KPRankOneCartanGeometry.coveredK0 F ζ hζ q := by
    change KPPGLLocalCover.projection F ζ hζ (Sum.inr q) k ∈ KPRankOneCartanGeometry.K0 F q
    rw [hk]
    exact ⟨r⁻¹, rfl⟩
  have hb : g * k⁻¹ ∈ KPLocalSmoothRepresentation.Borel F ζ hζ q := by
    change KPLocalSmoothRepresentation.projection F ζ hζ q (g * k⁻¹) ∈
      KPRankOneInduction.upperBorel F q
    refine ⟨G * KPTameCompact.inclusion F q r, ?_, hr⟩
    change Matrix.ProjGenLinGroup.mk (G * KPTameCompact.inclusion F q r) =
      KPLocalSmoothRepresentation.ordinaryPGLMap F q
        (KPPGLLocalCover.projection F ζ hζ (Sum.inr q) (g * k⁻¹))
    rw [(KPPGLLocalCover.projection F ζ hζ (Sum.inr q)).map_mul,
      (KPPGLLocalCover.projection F ζ hζ (Sum.inr q)).map_inv, ← hG, hk,
      map_inv, map_inv, inv_inv]
    rfl
  refine ⟨⟨g * k⁻¹, hb⟩, ⟨k, hkmem⟩, ?_⟩
  simp

theorem covered_intersection (b : KPLocalSmoothRepresentation.Borel F ζ hζ q)
    (hb : b.val ∈ KPRankOneCartanGeometry.coveredK0 F ζ hζ q) :
    KPLocalPrincipalSeries.localAbs (q.adicCompletion F)
      (KPRankOneInduction.borelRatio F q
        ⟨KPLocalSmoothRepresentation.projection F ζ hζ q b.val, b.property⟩) = 1 := by
  obtain ⟨k, hk⟩ := hb
  apply integral_ratio F q _ k
  change Matrix.ProjGenLinGroup.mk (KPTameCompact.inclusion F q k) =
    KPLocalSmoothRepresentation.ordinaryPGLMap F q
      (KPPGLLocalCover.projection F ζ hζ (Sum.inr q) b.val)
  rw [← hk]
  rfl

end
end DedekindZetaZeroFree.ActualFiniteBorel.IwasawaProof

end
