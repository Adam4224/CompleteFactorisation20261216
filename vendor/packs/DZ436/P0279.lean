-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0287
public import DZ436.P0266
public import DZ436.P0262
public import DZ436.P0260
public import DZ436.P0277
public import DZ436.P0252
public import DZ436.P0246
public import DZ436.P0254
public import DZ436.P0268

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.ForwardUniformLaurentNumerator
section






namespace DedekindZetaZeroFree.KPRankOneReverseLaurentShellExpansion.FiniteAnnulusSteps

open scoped NumberField Valued ValuativeRel Topology
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalStoneVonNeumann KPLocalPrincipalSeries KPRankOneShellContinuation
open KPRankOneOpenCellKernel KPRankOneCenterInducedDiagonalComparison
open KPRankOneReverseRegulatorShellsRaw

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
variable [ValuativeRel (LocalField F q)] [IsNonarchimedeanLocalField (LocalField F q)]
variable {H₀ D : Type} [Group H₀] [TopologicalSpace H₀] [IsTopologicalGroup H₀]
  [CommGroup D] [Finite D] [DecidableEq D]
variable (T : LocalHeisenbergData H₀ D)
variable (A : LocalBorelData (K := LocalField F q) (G := Cover F ζ hζ q) T)
variable (P : Polarization T)
variable [MeasurableSpace (LocalField F q)] [BorelSpace (LocalField F q)]

private theorem convolution_eval {V W : Type*} [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W] (p : ℤ →₀ (V →ₗ[ℂ] W)) (ψ : ℤ →₀ V)
    (r : ℂ) (hr : r ≠ 0) :
    (∑ n ∈ p.support, ∑ m ∈ ψ.support, Finsupp.single (n + m) ((p n) (ψ m))).sum
      (fun k w => r ^ k • w) =
    (p.sum (fun n M => r ^ n • M)) (ψ.sum (fun m v => r ^ m • v)) := by
  classical
  rw [← Finsupp.sum_finsetSum_index (fun _ => smul_zero _) (fun _ _ _ => smul_add _ _ _)]
  simp only [← Finsupp.sum_finsetSum_index (fun _ => smul_zero _)
    (fun _ _ _ => smul_add _ _ _)]
  simp only [Finsupp.sum_single_index, smul_zero]
  simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
    map_smul, Finset.smul_sum, zpow_add₀ hr, mul_smul]
  rw [Finset.sum_comm]
  congr 1
  ext m
  congr 1
  ext n
  rw [smul_comm]

private theorem root_parameter (r : ℂˣ) :
    KPRankOneRootParameter.r (LocalField F q) (additiveParameter F q r) = (r : ℂ) := by
  have hq1 : 1 < residueCardinality (LocalField F q) := Finite.one_lt_card
  have hlog : (Real.log (residueCardinality (LocalField F q) : ℝ) : ℂ) ≠ 0 := by
    have hl : Real.log (residueCardinality (LocalField F q) : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast hq1)).ne'
    exact_mod_cast hl
  unfold KPRankOneRootParameter.r additiveParameter
  rw [show -(-Complex.log (r : ℂ) / (Real.log (residueCardinality (LocalField F q) : ℝ) : ℂ)) *
      (Real.log (residueCardinality (LocalField F q) : ℝ) : ℂ) = Complex.log (r : ℂ) by
    field_simp]
  exact Complex.exp_log r.ne_zero

set_option backward.isDefEq.respectTransparency false in

theorem forward_uniform_laurent_numerator
    (I : IwasawaData A) (μ : Measure (LocalField F q))
    (J : CenterStandardFamily F ζ hζ q T A I μ) (B : Binding F ζ hζ q A P)
    (rep : D → H₀) (hrep : ∀ d, T.π (rep d) = d) (d : D)
    (φ : LocalField F q → ℂ) (hφ : IsLocallyConstant φ) (hcφ : HasCompactSupport φ)
    (L : CompactOpenLevel (Cover F ζ hζ q))
    (hL : (L.toOpenSubgroup : Subgroup (Cover F ζ hζ q)) ≤ I.compact.toOpenSubgroup)
    (ψ : ℤ →₀ centerCompactLevel F ζ hζ q T A I .plus L)
    (hinput : ∀ r : ℂˣ,
      actualSection F ζ hζ q T A P B rep hrep d φ hφ hcφ r =
        centerCompactTrivialization F ζ hζ q T A I .plus (additiveParameter F q r)
          (ψ.sum (fun n f => (r : ℂ) ^ n • f)).val) :
    ∃ χ : ℤ →₀ centerCompactLevel F ζ hζ q T A I .minus L,
      ∀ r : ℂˣ, IsRegular F q r →
        forwardSection F ζ hζ q T A P I μ J B rep hrep d φ hφ hcφ r =
          centerCompactTrivialization F ζ hζ q T A I .minus (-additiveParameter F q r)
            ((1 - t F q (r : ℂ))⁻¹ • χ.sum (fun n f => (r : ℂ) ^ n • f)).val := by
  classical
  obtain ⟨p, hp, _⟩ := J.numerators L hL .plus
  let χ : ℤ →₀ centerCompactLevel F ζ hζ q T A I .minus L :=
    ∑ n ∈ p.support, ∑ m ∈ ψ.support, Finsupp.single (n + m) ((p n) (ψ m))
  refine ⟨χ, ?_⟩
  intro r hr
  have heval : evaluationUnit (LocalField F q) .plus (additiveParameter F q r) = r := by
    apply Units.ext
    simp only [evaluationUnit, if_true, KPRankOneRootParameter.rUnit,
      Units.val_mk0, root_parameter]
  have hden : denominator (LocalField F q) .plus (additiveParameter F q r) =
      1 - t F q (r : ℂ) := by
    simp only [denominator, if_true, KPRankOneRootParameter.t, root_parameter, t]
  have ha : denominator (LocalField F q) .plus (additiveParameter F q r) ≠ 0 := by
    rw [hden]
    exact hr
  have hs := J.shell_eq L .plus p hp (additiveParameter F q r) ha
    (ψ.sum (fun n f => (r : ℂ) ^ n • f))
  change J.op .plus (additiveParameter F q r)
    (centerCompactTrivialization F ζ hζ q T A I .plus (additiveParameter F q r)
      (ψ.sum (fun n f => (r : ℂ) ^ n • f)).val) = _ at hs
  unfold forwardSection
  rw [hinput r, hs]
  congr 1
  change ((denominator (LocalField F q) .plus (additiveParameter F q r))⁻¹ •
    (centerEvaluate F ζ hζ q T A I L .plus p
      (evaluationUnit (LocalField F q) .plus (additiveParameter F q r))
      (ψ.sum (fun n f => (r : ℂ) ^ n • f)))).val = _
  rw [heval, hden]
  have hc := convolution_eval
    (V := centerCompactLevel F ζ hζ q T A I .plus L)
    (W := centerCompactLevel F ζ hζ q T A I .minus L) p ψ (r : ℂ) r.ne_zero
  change χ.sum (fun n f => (r : ℂ) ^ n • f) =
    centerEvaluate F ζ hζ q T A I L .plus p r
      (ψ.sum (fun n f => (r : ℂ) ^ n • f)) at hc
  rw [hc]

end
end DedekindZetaZeroFree.KPRankOneReverseLaurentShellExpansion.FiniteAnnulusSteps

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.ReverseCompactLaurentAnnulus
section






namespace DedekindZetaZeroFree.KPRankOneReverseLaurentShellExpansion.FiniteAnnulusSteps

open scoped NumberField Valued ValuativeRel Topology
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalStoneVonNeumann KPLocalPrincipalSeries KPRankOneShellContinuation
open KPRankOneOpenCellKernel KPRankOneCenterInducedDiagonalComparison
open KPRankOneReverseRegulatorShellsRaw

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
variable [ValuativeRel (LocalField F q)] [IsNonarchimedeanLocalField (LocalField F q)]
variable {H₀ D : Type} [Group H₀] [TopologicalSpace H₀] [IsTopologicalGroup H₀]
  [CommGroup D] [Finite D] [DecidableEq D]
variable (T : LocalHeisenbergData H₀ D)
variable (A : LocalBorelData (K := LocalField F q) (G := Cover F ζ hζ q) T)
variable (P : Polarization T)
variable [MeasurableSpace (LocalField F q)] [BorelSpace (LocalField F q)]

def reverseCompactLaurentIntegrand
    (I : IwasawaData A) (B : Binding F ζ hζ q A P)
    (L : CompactOpenLevel (Cover F ζ hζ q))
    (χ : ℤ →₀ centerCompactLevel F ζ hζ q T A I .minus L)
    (r : ℂˣ) (lam : ℂ) (h : H₀) (v : (LocalField F q)ˣ) : ℂ :=
  (B.eta (kappa F ζ hζ q v 0) : ℂ) *
    (reverseRoot F ζ hζ q T A P B r v
      ((centerCompactTrivialization F ζ hζ q T A I .minus (-additiveParameter F q r)
        ((1 - t F q (r : ℂ))⁻¹ • χ.sum (fun n f => (r : ℂ) ^ n • f)).val).val
          (openCoordinate F ζ hζ q (v : LocalField F q)))).val h *
    normPower (LocalField F q) v lam

theorem reverse_compact_normPower_regulator (v : (LocalField F q)ˣ) (lam : ℂ) :
    normPower (LocalField F q) v lam = Q F q lam ^ (-valuationIndex F q v) := by
  have hq : 0 < (residueCardinality (LocalField F q) : ℝ) := by
    exact_mod_cast (Nat.card_pos (α := IsLocalRing.ResidueField
      (Valuation.integer (valuation (LocalField F q)))))
  rw [normPower, localAbs, Real.log_rpow hq, Q, ← Complex.exp_int_mul]
  congr 1
  simp only [valuationIndex]
  push_cast
  ring

theorem reverse_compact_normPower_root (v : (LocalField F q)ˣ) (r : ℂˣ) :
    normPower (LocalField F q) v (-additiveParameter F q r) =
      (r : ℂ) ^ valuationIndex F q v := by
  have hq1 : 1 < residueCardinality (LocalField F q) := Finite.one_lt_card
  have hq : 0 < (residueCardinality (LocalField F q) : ℝ) := by exact_mod_cast lt_trans Nat.zero_lt_one hq1
  have hlog : (Real.log (residueCardinality (LocalField F q) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.log_pos (by exact_mod_cast hq1)).ne'
  rw [normPower, localAbs, Real.log_rpow hq, ← Complex.exp_log (Units.ne_zero r),
    ← Complex.exp_int_mul]
  congr 1
  simp only [valuationIndex, additiveParameter]
  rw [Complex.ofReal_mul]
  field_simp
  norm_cast

theorem reverse_compact_valuationIndex_sq (v : (LocalField F q)ˣ) :
    valuationIndex F q (v ^ 2) = 2 * valuationIndex F q v := by
  have hv : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (v : LocalField F q)) ≠ 0 := by simp
  simp only [valuationIndex, pow_two, Units.val_mul, map_mul, WithZero.log_mul hv hv]
  ring

def reverseCompactRootExponent (I : IwasawaData A) (v : (LocalField F q)ˣ) : ℤ :=
  2 * valuationIndex F q v + valuationIndex F q
    (A.coordinate (A.retract (I.borelPart (openCoordinate F ζ hζ q (v : LocalField F q)))))

def reverseCompactRootCoefficient
    (I : IwasawaData A) (B : Binding F ζ hζ q A P)
    (L : CompactOpenLevel (Cover F ζ hζ q))
    (f : centerCompactLevel F ζ hζ q T A I .minus L)
    (h : H₀) (v : (LocalField F q)ˣ) : ℂ :=
  (B.eta (kappa F ζ hζ q v 0) : ℂ) *
    (centerTorus F ζ hζ q T A .minus (B.rootTorus v)
      (centerInducingAction F ζ hζ q T A .minus 0
        (I.borelPart (openCoordinate F ζ hζ q (v : LocalField F q)))
        (f.val.val (I.compactPart (openCoordinate F ζ hζ q (v : LocalField F q)))))).val h

theorem reverse_compact_pointwise_laurent
    (I : IwasawaData A) (B : Binding F ζ hζ q A P)
    (L : CompactOpenLevel (Cover F ζ hζ q))
    (χ : ℤ →₀ centerCompactLevel F ζ hζ q T A I .minus L)
    (r : ℂˣ) (lam : ℂ) (h : H₀) (v : (LocalField F q)ˣ) :
    reverseCompactLaurentIntegrand F ζ hζ q T A P I B L χ r lam h v =
      (∑ n ∈ χ.support,
        reverseCompactRootCoefficient F ζ hζ q T A P I B L (χ n) h v *
          (r : ℂ) ^ (n + reverseCompactRootExponent F ζ hζ q T A I v) *
          Q F q lam ^ (-valuationIndex F q v)) / (1 - t F q (r : ℂ)) := by
  classical
  let x := openCoordinate F ζ hζ q (v : LocalField F q)
  let b := I.borelPart x
  let y := A.coordinate (A.retract b)
  have hs : inducingScalar A (-additiveParameter F q r) b =
      deltaHalf A b * (r : ℂ) ^ valuationIndex F q y := by
    exact congrArg (deltaHalf A b * ·) (reverse_compact_normPower_root F q y r)
  have hs0 : inducingScalar A 0 b = deltaHalf A b := by simp [inducingScalar, normPower]
  change (B.eta (kappa F ζ hζ q v 0) : ℂ) *
    (normPower (LocalField F q) (v ^ 2) (-additiveParameter F q r) •
      centerTorus F ζ hζ q T A .minus (B.rootTorus v)
        (inducingScalar A (-additiveParameter F q r) b •
          centerTorus F ζ hζ q T A .minus (A.retract b)
            (((1 - t F q (r : ℂ))⁻¹ • χ.sum (fun n f => (r : ℂ) ^ n • f)).val.val
              (I.compactPart x)))).val h * normPower (LocalField F q) v lam = _
  rw [hs, reverse_compact_normPower_root, reverse_compact_valuationIndex_sq,
    reverse_compact_normPower_regulator]
  simp only [Finsupp.sum, Submodule.coe_smul, Submodule.coe_sum, Pi.smul_apply,
    Finset.sum_apply, map_smul, map_sum, smul_eq_mul]
  change _ = (∑ n ∈ χ.support,
    ((B.eta (kappa F ζ hζ q v 0) : ℂ) *
      (centerTorus F ζ hζ q T A .minus (B.rootTorus v)
        (inducingScalar A 0 b • centerTorus F ζ hζ q T A .minus (A.retract b)
          ((χ n).val.val (I.compactPart x)))).val h) *
      (r : ℂ) ^ (n + (2 * valuationIndex F q v + valuationIndex F q y)) *
      Q F q lam ^ (-valuationIndex F q v)) / (1 - t F q (r : ℂ))
  rw [hs0]
  simp only [map_smul, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  change _ = (∑ n ∈ χ.support,
    ((B.eta (kappa F ζ hζ q v 0) : ℂ) * (deltaHalf A b *
      (centerTorus F ζ hζ q T A .minus (B.rootTorus v)
        (centerTorus F ζ hζ q T A .minus (A.retract b)
          ((χ n).val.val (I.compactPart x)))).val h)) *
      (r : ℂ) ^ (n + (2 * valuationIndex F q v + valuationIndex F q y)) *
      Q F q lam ^ (-valuationIndex F q v)) / (1 - t F q (r : ℂ))
  simp only [zpow_add₀ r.ne_zero, div_eq_mul_inv]
  simp only [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  ring

theorem reverse_compact_laurent_annulus_of_finite_integrable_coefficients
    (I : IwasawaData A) (μ : Measure (LocalField F q))
    (B : Binding F ζ hζ q A P) (L : CompactOpenLevel (Cover F ζ hζ q))
    (χ : ℤ →₀ centerCompactLevel F ζ hζ q T A I .minus L) (N : ℕ)
    (M : Finset (ℤ × ℤ))
    (hM : ∀ v ∈ annulusRegion F q N,
      (reverseCompactRootExponent F ζ hζ q T A I v, -valuationIndex F q v) ∈ M)
    (hmeas : ∀ n ij, MeasurableSet {v : (LocalField F q)ˣ |
      ij = (n + reverseCompactRootExponent F ζ hζ q T A I v, -valuationIndex F q v)})
    (hc : ∀ h n, n ∈ χ.support → IntegrableOn
      (reverseCompactRootCoefficient F ζ hζ q T A P I B L (χ n) h)
        (annulusRegion F q N) (multiplicativeMeasure F q μ)) :
    ∃ (S : Finset (ℤ × ℤ)) (c : H₀ → (ℤ × ℤ) → (LocalField F q)ˣ → ℂ),
      (∀ h ij, ij ∈ S → IntegrableOn (c h ij)
        (annulusRegion F q N) (multiplicativeMeasure F q μ)) ∧
      ∀ (r : ℂˣ), IsRegular F q r → ∀ lam : ℂ, ∀ h v,
        v ∈ annulusRegion F q N →
        reverseCompactLaurentIntegrand F ζ hζ q T A P I B L χ r lam h v =
          (∑ ij ∈ S, c h ij v * (r : ℂ) ^ ij.1 * (Q F q lam) ^ ij.2) /
            (1 - t F q (r : ℂ)) := by
  classical
  let S := χ.support.biUnion fun n => M.image fun ej => (n + ej.1, ej.2)
  let c : H₀ → (ℤ × ℤ) → (LocalField F q)ˣ → ℂ := fun h ij v =>
    ∑ n ∈ χ.support,
      if ij = (n + reverseCompactRootExponent F ζ hζ q T A I v, -valuationIndex F q v)
      then reverseCompactRootCoefficient F ζ hζ q T A P I B L (χ n) h v else 0
  refine ⟨S, c, ?_, ?_⟩
  · intro h ij hij
    apply integrable_finsetSum
    intro n hn
    have hi := (hc h n hn).indicator (hmeas n ij)
    change Integrable _ _ at hi
    convert hi using 1
    funext v
    simp only [Set.indicator_apply, Set.mem_setOf_eq]
  · intro r hr lam h v hv
    rw [reverse_compact_pointwise_laurent]
    congr 1
    dsimp [c]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n hn
    have hin : (n + reverseCompactRootExponent F ζ hζ q T A I v, -valuationIndex F q v) ∈ S := by
      apply Finset.mem_biUnion.mpr
      refine ⟨n, hn, ?_⟩
      exact Finset.mem_image.mpr ⟨_, hM v hv, rfl⟩
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq' S _ _]
    simp [hin]

private theorem iwasawa_abs_right_invariant
    (I : IwasawaData A) (g j : Cover F ζ hζ q) (hj : j ∈ I.compact.toOpenSubgroup) :
    localAbs (LocalField F q) (A.coordinate (A.retract (I.borelPart (g * j)))) =
      localAbs (LocalField F q) (A.coordinate (A.retract (I.borelPart g))) := by
  have he : ((I.borelPart g)⁻¹ * I.borelPart (g * j) : Cover F ζ hζ q) =
      (I.compactPart g : Cover F ζ hζ q) * j * (I.compactPart (g * j) : Cover F ζ hζ q)⁻¹ := by
    have h1 := I.decomposition g
    have h2 := I.decomposition (g * j)
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    apply eq_mul_inv_iff_mul_eq.mpr
    rw [mul_assoc, ← h2]
    calc
      (I.borelPart g : Cover F ζ hζ q)⁻¹ * (g * j) =
          (I.borelPart g : Cover F ζ hζ q)⁻¹ *
            (((I.borelPart g : Cover F ζ hζ q) * (I.compactPart g : Cover F ζ hζ q)) * j) := by
        congr 2
      _ = _ := by group
  have hm : ((I.borelPart g)⁻¹ * I.borelPart (g * j) : Cover F ζ hζ q) ∈
      I.compact.toOpenSubgroup := by
    rw [he]
    exact I.compact.toOpenSubgroup.mul_mem
      (I.compact.toOpenSubgroup.mul_mem (I.compactPart g).property hj)
      (I.compact.toOpenSubgroup.inv_mem (I.compactPart (g * j)).property)
  have hn := I.intersection_norm ((I.borelPart g)⁻¹ * I.borelPart (g * j)) hm
  simp only [map_mul, map_inv, localAbs_mul] at hn
  have hi (y : (LocalField F q)ˣ) : localAbs (LocalField F q) y⁻¹ = (localAbs (LocalField F q) y)⁻¹ := by
    have hh := localAbs_mul (LocalField F q) y y⁻¹
    rw [mul_inv_cancel, localAbs_one] at hh
    exact eq_inv_of_mul_eq_one_right hh.symm
  rw [hi] at hn
  exact ((inv_mul_eq_one₀ (localAbs_pos _ _).ne').mp hn).symm

theorem reverse_compact_iwasawa_valuation_locallyConstant (I : IwasawaData A) :
    IsLocallyConstant (fun g : Cover F ζ hζ q =>
      valuationIndex F q (A.coordinate (A.retract (I.borelPart g)))) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have hc : Continuous (fun g' : Cover F ζ hζ q => g⁻¹ * g') := continuous_const.mul continuous_id
  have hn : ∀ᶠ g' in nhds g, g⁻¹ * g' ∈ I.compact.toOpenSubgroup :=
    hc.continuousAt.preimage_mem_nhds (by simpa using
      I.compact.toOpenSubgroup.isOpen.mem_nhds I.compact.toOpenSubgroup.one_mem)
  filter_upwards [hn] with g' hg'
  have ha := iwasawa_abs_right_invariant F ζ hζ q T A I g (g⁻¹ * g') hg'
  simp only [mul_inv_cancel_left] at ha
  have hq : 1 < (residueCardinality (LocalField F q) : ℝ) := by exact_mod_cast (Finite.one_lt_card : 1 < residueCardinality (LocalField F q))
  unfold localAbs at ha
  have he := (Real.rpow_right_inj (lt_trans zero_lt_one hq) hq.ne').mp ha
  exact_mod_cast he

theorem reverse_compact_valuationIndex_locallyConstant :
    IsLocallyConstant (valuationIndex F q) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro v
  have hc := (valuation (LocalField F q)).locally_const
    (x := (v : LocalField F q)) (by simp)
  have hn := Units.continuous_val.continuousAt.preimage_mem_nhds hc
  filter_upwards [hn] with w hw
  change valuation (LocalField F q) (w : LocalField F q) = valuation (LocalField F q) (v : LocalField F q) at hw
  simp only [valuationIndex, hw]

theorem reverse_compact_exponents_locallyConstant
    (I : IwasawaData A) (P : Polarization T) (B : Binding F ζ hζ q A P) :
    IsLocallyConstant (fun v : (LocalField F q)ˣ =>
      (reverseCompactRootExponent F ζ hζ q T A I v, -valuationIndex F q v)) := by
  have hn : Continuous (nLift F ζ hζ q) := by
    have he : nLift F ζ hζ q = fun s =>
        (A.upperRoot (Multiplicative.ofAdd s) : Cover F ζ hζ q) :=
      funext (fun s => (B.upper_eq s).symm)
    rw [he]
    exact continuous_subtype_val.comp (A.upperRoot_continuous.comp continuous_ofAdd)
  have hopen : Continuous (openCoordinate F ζ hζ q) := continuous_const.mul hn
  have hi := (reverse_compact_iwasawa_valuation_locallyConstant F ζ hζ q T A I).comp_continuous
    (hopen.comp Units.continuous_val)
  have hv := reverse_compact_valuationIndex_locallyConstant F q
  rw [IsLocallyConstant.iff_eventually_eq]
  intro v
  have hv' := (IsLocallyConstant.iff_eventually_eq _).mp hv v
  have hi' := (IsLocallyConstant.iff_eventually_eq _).mp hi v
  filter_upwards [hv', hi'] with w hw hk
  dsimp only [Function.comp_def] at hk
  simp only [reverseCompactRootExponent, hw, hk]

theorem reverse_compact_exponents_finite_on_compact
    (I : IwasawaData A) (P : Polarization T) (B : Binding F ζ hζ q A P)
    (C : Set (LocalField F q)ˣ) (hC : IsCompact C) :
    ∃ M : Finset (ℤ × ℤ), ∀ v ∈ C,
      (reverseCompactRootExponent F ζ hζ q T A I v, -valuationIndex F q v) ∈ M := by
  classical
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
  have hl := (reverse_compact_exponents_locallyConstant F ζ hζ q T A I P B).comp_continuous
    (continuous_subtype_val : Continuous (fun v : C => (v : (LocalField F q)ˣ)))
  refine ⟨hl.range_finite.toFinset, ?_⟩
  intro v hv
  exact hl.range_finite.mem_toFinset.mpr ⟨⟨v, hv⟩, rfl⟩

private lemma root_cont (B : Binding F ζ hζ q A P) : Continuous B.rootTorus := by
 have hc := (KPPGLLocalCover.finite_lifts_continuous F ζ hζ q _
   (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q)).2.2
 have ht : Continuous (fun v => A.torus (B.rootTorus v)) := by
   apply Continuous.subtype_mk
   change Continuous (fun v => (A.torus (B.rootTorus v) : Cover F ζ hζ q))
   simp_rw [B.torus_eq]
   exact hc.comp (continuous_id.pow 2)
 have he : B.rootTorus = fun v => A.retract (A.torus (B.rootTorus v)) := by
   funext v; exact (A.retract_torus _).symm
 rw [he]
 exact A.retract_continuous.comp ht
private lemma kappa_lc : IsLocallyConstant (fun v : (LocalField F q)ˣ => kappa F ζ hζ q v 0) := by
 let m := KPAdelicCoverRestrictedProduct.depth F ζ hζ q
 have hm := KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q
 letI := KPLocalChartTopology.translatedTopology F ζ hζ q m
 letI := (KPLocalChartTopology.finite_topological_group F ζ hζ q m hm).2.2
 have hn := KPStandardLocalRootLifts.finite_N_continuous F ζ hζ q m hm
 have ha := KPStandardLocalRootLifts.finite_A_continuous F ζ hζ q m hm
 have hs := (KPScalarSplitCentral.finite_continuous_closed F ζ hζ q m hm).1
 have hl : Continuous (fun v : (LocalField F q)ˣ => bruhatLeft F ζ hζ q v 0) :=
   (((continuous_const.mul (hn.comp (Units.continuous_val.comp continuous_inv).neg)).mul continuous_const).mul continuous_const)
 have hr : Continuous (fun v : (LocalField F q)ˣ => bruhatRight F ζ hζ q v 0) :=
   (hs.comp continuous_inv).mul
     (((ha.comp (continuous_id.pow 2)).mul (hn.comp (Units.continuous_val.comp continuous_inv))).mul continuous_const |>.mul
       (hn.comp (continuous_const.add Units.continuous_val)))
 have hq : Continuous (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)) := QuotientGroup.continuous_mk
 have he (v : (LocalField F q)ˣ) :
     KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
       (bruhatLeft F ζ hζ q v 0 * (bruhatRight F ζ hζ q v 0)⁻¹) =
     KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) (kappa F ζ hζ q v 0) := by
   rw [raw_bruhat_identity, mul_inv_cancel_right]
   rfl
 have hc : Continuous (fun v : (LocalField F q)ˣ =>
     KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) (kappa F ζ hζ q v 0)) := by
   simp_rw [← he]
   exact hq.comp (hl.mul hr.inv)
 letI : Group (KPPGLLocalCover.LocalPGL2 F (Sum.inr q)) :=
   @QuotientGroup.Quotient.group _ _ (KPPGLLocalCover.scalarSubgroup F (Sum.inr q))
    (KPPGLLocalCover.scalarSubgroup_normal F (Sum.inr q))
 letI : TopologicalSpace (rootsOfUnity 3 F) := ⊥
 letI := (KPPGLLocalCover.finite_discrete_kernel F ζ hζ q m hm).1
 have hsub : Continuous (fun v : (LocalField F q)ˣ =>
   (⟨KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) (kappa F ζ hζ q v 0),
     by rw [← KPPGLLocalCover.range_centralInjection_eq_ker_projection]; exact ⟨_, rfl⟩⟩ :
     (KPPGLLocalCover.projection F ζ hζ (Sum.inr q)).ker)) := hc.subtype_mk _
 have hh := (IsLocallyConstant.iff_continuous _).mpr hsub
 rw [IsLocallyConstant.iff_eventually_eq] at hh ⊢
 intro v
 filter_upwards [hh v] with w hw
 exact KPPGLLocalCover.centralInjection_injective F ζ hζ (Sum.inr q) (congrArg Subtype.val hw)

private lemma center_lc (f : CenterModule T) : IsLocallyConstant f.val := by
 let J : Subgroup H₀ := T.ω.toMonoidHom.ker.map T.C.subtype
 have hJ : IsOpen (J : Set H₀) := by
   exact T.center_open.isOpenMap_subtype_val _ T.character_kernel_open
 rw [IsLocallyConstant.iff_eventually_eq]
 intro h
 have hc : Continuous (fun y : H₀ => y * h⁻¹) := continuous_id.mul continuous_const
 have hn : ∀ᶠ y in nhds h, y * h⁻¹ ∈ J :=
   hc.continuousAt.preimage_mem_nhds (by simpa using hJ.mem_nhds J.one_mem)
 filter_upwards [hn] with y hy
 obtain ⟨c, hc, he⟩ := hy
 have hw : T.ω c = 1 := hc
 have hf := f.property c h
 change (c : H₀) = y * h⁻¹ at he
 have hey : (c : H₀) * h = y := by rw [he]; group
 simpa [hey, hw] using hf
private lemma coeff_lc (I : IwasawaData A) (B : Binding F ζ hζ q A P)
 (L : CompactOpenLevel (Cover F ζ hζ q))
 (f : centerCompactLevel F ζ hζ q T A I .minus L) (h : H₀) :
 IsLocallyConstant (reverseCompactRootCoefficient F ζ hζ q T A P I B L f h) := by
 let fs := centerCompactTrivialization F ζ hζ q T A I .minus 0 f.val
 have hfs : IsLocallyConstant fs.val := by
   obtain ⟨J, hJ⟩ := fs.property.2
   rw [IsLocallyConstant.iff_eventually_eq]
   intro g
   have hc : Continuous (fun y : Cover F ζ hζ q => g⁻¹ * y) := continuous_const.mul continuous_id
   have hn : ∀ᶠ y in nhds g, g⁻¹ * y ∈ J :=
     hc.continuousAt.preimage_mem_nhds (by simpa using J.isOpen.mem_nhds J.one_mem)
   filter_upwards [hn] with y hy
   have he := congrFun (hJ (g⁻¹ * y) hy) g
   simpa [vectorRightTranslation] using he
 have hn : Continuous (nLift F ζ hζ q) :=
   (KPPGLLocalCover.finite_lifts_continuous F ζ hζ q _
    (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q)).1
 have hopen : Continuous (fun v : (LocalField F q)ˣ => openCoordinate F ζ hζ q (v : LocalField F q)) :=
   continuous_const.mul (hn.comp Units.continuous_val)
 have hfs' := hfs.comp_continuous hopen
 have hr := root_cont F ζ hζ q T A P B
 have hk := kappa_lc F ζ hζ q
 rw [IsLocallyConstant.iff_eventually_eq] at hfs' hk ⊢
 intro v
 have hrc : Continuous (fun w : (LocalField F q)ˣ => h * A.weyl (B.rootTorus w)) :=
   continuous_const.mul (A.weyl.continuous.comp hr)
 have hfval := (center_lc T (fs.val (openCoordinate F ζ hζ q (v : LocalField F q)))).comp_continuous hrc
 have hfval' := (IsLocallyConstant.iff_eventually_eq _).mp hfval v
 filter_upwards [hfs' v, hk v, hfval'] with w hw hk' hh
 change (B.eta (kappa F ζ hζ q w 0) : ℂ) *
   (fs.val (openCoordinate F ζ hζ q (w : LocalField F q))).val (h * A.weyl (B.rootTorus w)) =
   (B.eta (kappa F ζ hζ q v 0) : ℂ) *
   (fs.val (openCoordinate F ζ hζ q (v : LocalField F q))).val (h * A.weyl (B.rootTorus v))
 dsimp only [Function.comp_def] at hw hh
 rw [hw, hk', hh]

private lemma ann_compact (N : ℕ) : IsCompact (annulusRegion F q N) := by
 let γ := (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)).symm (WithZero.exp (N : ℤ))
 let C : Set (LocalField F q) := {x | valuation (LocalField F q) x ≤ γ}
 have hC : IsCompact C := IsNonarchimedeanLocalField.isCompact_closedBall _ _
 have hb : IsCompact {v : (LocalField F q)ˣ | (v : LocalField F q) ∈ C ∧ ((v⁻¹ : (LocalField F q)ˣ) : LocalField F q) ∈ C} := by
   have hc := Units.isClosedEmbedding_embedProduct (α := LocalField F q) |>.isCompact_preimage
     (hC.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr hC))
   exact hc
 convert hb using 1
 ext v
 have hz : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
   (valuation (LocalField F q) (v : LocalField F q)) ≠ 0 := by simp
 have hzi : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
   (valuation (LocalField F q) ((v⁻¹ : (LocalField F q)ˣ) : LocalField F q)) ≠ 0 := by simp
 have he : valuationIndex F q v⁻¹ = -valuationIndex F q v := by
   simp [valuationIndex, WithZero.log_inv]
 simp only [annulusRegion, Set.mem_setOf_eq, C, γ]
 have hi (x : ValueGroupWithZero (LocalField F q)) :
   x ≤ (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)).symm (WithZero.exp (N : ℤ)) ↔
   IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q) x ≤ WithZero.exp (N : ℤ) := by
   exact (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)).toOrderIso.le_symm_apply
 rw [hi, hi]
 rw [← WithZero.log_le_iff_le_exp hz, ← WithZero.log_le_iff_le_exp hzi]
 change _ ↔ valuationIndex F q v ≤ (N : ℤ) ∧ valuationIndex F q v⁻¹ ≤ (N : ℤ)
 rw [he]
 omega

theorem reverse_compact_annulus_isCompact (N : ℕ) : IsCompact (annulusRegion F q N) := by
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
  let lo := e.symm (WithZero.exp (-(N : ℤ)))
  let hi := e.symm (WithZero.exp (N : ℤ))
  apply (Units.isEmbedding_val₀ (G₀ := LocalField F q)).isCompact_iff.mpr
  have he : Units.val '' annulusRegion F q N =
      {x : LocalField F q | valuation (LocalField F q) x ≤ hi} ∩
      {x : LocalField F q | valuation (LocalField F q) x < lo}ᶜ := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hv0 : e (valuation (LocalField F q) (v : LocalField F q)) ≠ 0 := by simp
      have hval := WithZero.exp_log hv0
      change -(N : ℤ) ≤ valuationIndex F q v ∧ valuationIndex F q v ≤ (N : ℤ) at hv
      constructor
      · change valuation (LocalField F q) (v : LocalField F q) ≤ hi
        apply e.toOrderIso.le_iff_le.mp
        change e (valuation (LocalField F q) (v : LocalField F q)) ≤ e (e.symm (WithZero.exp (N : ℤ)))
        rw [e.apply_symm_apply, ← hval, WithZero.exp_le_exp]
        exact hv.2
      · change ¬ valuation (LocalField F q) (v : LocalField F q) < lo
        apply not_lt.mpr
        apply e.toOrderIso.le_iff_le.mp
        change e (e.symm (WithZero.exp (-(N : ℤ)))) ≤ e (valuation (LocalField F q) (v : LocalField F q))
        rw [e.apply_symm_apply, ← hval, WithZero.exp_le_exp]
        exact hv.1
    · rintro ⟨hxhi, hxlo⟩
      change valuation (LocalField F q) x ≤ hi at hxhi
      have hxlo' : lo ≤ valuation (LocalField F q) x := not_lt.mp hxlo
      have hlo : lo ≠ 0 := by simp [lo]
      have hx : x ≠ 0 := by
        intro hx
        subst x
        simp only [map_zero, nonpos_iff_eq_zero] at hxlo'
        exact hlo hxlo'
      let v := Units.mk0 x hx
      have hv0 : e (valuation (LocalField F q) x) ≠ 0 := by simp [hx]
      refine ⟨v, ?_, rfl⟩
      change -(N : ℤ) ≤ WithZero.log (e (valuation (LocalField F q) x)) ∧
        WithZero.log (e (valuation (LocalField F q) x)) ≤ (N : ℤ)
      have ha := e.toOrderIso.le_iff_le.mpr hxlo'
      have hb := e.toOrderIso.le_iff_le.mpr hxhi
      change e (e.symm (WithZero.exp (-(N : ℤ)))) ≤ e (valuation (LocalField F q) x) at ha
      change e (valuation (LocalField F q) x) ≤ e (e.symm (WithZero.exp (N : ℤ))) at hb
      rw [e.apply_symm_apply, ← WithZero.exp_log hv0, WithZero.exp_le_exp] at ha hb
      exact ⟨ha, hb⟩
  rw [he]
  have hc := IsNonarchimedeanLocalField.isCompact_closedBall (LocalField F q) hi
  have ho : IsOpen {x : LocalField F q | valuation (LocalField F q) x < lo} := by
    obtain ⟨a, ha⟩ := ValuativeRel.valuation_surjective lo
    rw [← ha]
    simp_rw [← (valuation (LocalField F q)).restrict_lt_iff]
    exact (valuation (LocalField F q)).isOpen_ball _
  exact hc.inter_right ho.isClosed_compl

theorem reverse_compact_laurent_annulus
    (I : IwasawaData A) (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (B : Binding F ζ hζ q A P) (L : CompactOpenLevel (Cover F ζ hζ q))
    (hL : (L.toOpenSubgroup : Subgroup (Cover F ζ hζ q)) ≤ I.compact.toOpenSubgroup)
    (χ : ℤ →₀ centerCompactLevel F ζ hζ q T A I .minus L) (N : ℕ) :
    ∃ (S : Finset (ℤ × ℤ)) (c : H₀ → (ℤ × ℤ) → (LocalField F q)ˣ → ℂ),
      (∀ h ij, ij ∈ S → IntegrableOn (c h ij)
        (annulusRegion F q N) (multiplicativeMeasure F q μ)) ∧
      ∀ (r : ℂˣ), IsRegular F q r → ∀ lam : ℂ, ∀ h v,
        v ∈ annulusRegion F q N →
        reverseCompactLaurentIntegrand F ζ hζ q T A P I B L χ r lam h v =
          (∑ ij ∈ S, c h ij v * (r : ℂ) ^ ij.1 * (Q F q lam) ^ ij.2) /
            (1 - t F q (r : ℂ)) := by
  classical
  letI : BorelSpace (LocalField F q)ˣ := by
    constructor
    unfold Units.instMeasurableSpace
    rw [‹BorelSpace (LocalField F q)›.measurable_eq, ← borel_comap]
    rw [← (Units.isEmbedding_val₀ (G₀ := LocalField F q)).isInducing.eq_induced]
  have hC := ann_compact F q N
  obtain ⟨M, hM⟩ := reverse_compact_exponents_finite_on_compact F ζ hζ q T A I P B _ hC
  have hhaar : (multiplicativeMeasure F q μ).IsHaarMeasure := by
    letI := IsTopologicalAddGroup.rightUniformSpace (LocalField F q)
    haveI := isUniformAddGroup_of_addCommGroup (G := LocalField F q)
    have hc : IsCompact (KPCubicUnitIndices.Integers (LocalField F q) : Set (LocalField F q)) :=
      IsNonarchimedeanLocalField.isCompact_closedBall _ 1
    have ho : IsOpen (KPCubicUnitIndices.Integers (LocalField F q) : Set (LocalField F q)) := by
      simpa only [KPCubicUnitIndices.Integers] using (Valuation.isOpen_integer (v := valuation (LocalField F q)))
    have hp : 0 < μ (KPCubicUnitIndices.Integers (LocalField F q) : Set (LocalField F q)) :=
      ho.measure_pos (μ := μ) ⟨0, by simp⟩
    exact (kp_rankone_cubic_haar_power_measure (LocalField F q) μ _
      (ENNReal.toReal_pos hp.ne' hc.measure_lt_top.ne) (ENNReal.ofReal_toReal hc.measure_lt_top.ne).symm).1
  letI := hhaar
  apply reverse_compact_laurent_annulus_of_finite_integrable_coefficients F ζ hζ q T A P I μ B L χ N M hM
  · intro n ij
    have hl := (reverse_compact_exponents_locallyConstant F ζ hζ q T A I P B).comp
      (fun ej : ℤ × ℤ => (n + ej.1, ej.2))
    exact measurableSet_eq_fun measurable_const hl.continuous.measurable
  · intro h n hn
    exact (coeff_lc F ζ hζ q T A P I B L (χ n) h).continuous.continuousOn.integrableOn_compact hC

end
end DedekindZetaZeroFree.KPRankOneReverseLaurentShellExpansion.FiniteAnnulusSteps

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.InfinityValuationBlocks
section






namespace DedekindZetaZeroFree.KPRankOneReverseLaurentShellExpansion.InfinityTailNumeratorSteps

open scoped NumberField Valued ValuativeRel
open NumberField IsDedekindDomain ValuativeRel
open KPRankOneOpenCellKernel KPRankOneReverseRegulatorShellsRaw

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (q : HeightOneSpectrum (𝓞 F))
variable [ValuativeRel (LocalField F q)] [IsNonarchimedeanLocalField (LocalField F q)]

def infinityBlock (N n : ℕ) : Set (LocalField F q)ˣ :=
  {v | (N : ℤ) + 3 * (n : ℤ) < valuationIndex F q v ∧
    valuationIndex F q v ≤ (N : ℤ) + 3 * ((n : ℤ) + 1)}

end
end DedekindZetaZeroFree.KPRankOneReverseLaurentShellExpansion.InfinityTailNumeratorSteps

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.ReverseShellLaurentDenominator
section






namespace DedekindZetaZeroFree.KPRankOneReverseLaurentShellExpansion

open scoped NumberField Valued ValuativeRel
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalPrincipalSeries KPRankOneOpenCellKernel
open KPRankOneReverseRegulatorShellsRaw

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (q : HeightOneSpectrum (𝓞 F))
variable [ValuativeRel (LocalField F q)] [IsNonarchimedeanLocalField (LocalField F q)]

 def shiftNumerator (p : ShellNumerator) (i j : ℤ) (c : ℂ) : ShellNumerator :=
  c • p.mapDomain (fun ij => (ij.1 + i, ij.2 + j))

private theorem evaluate_add (p s : ShellNumerator) (r Q : ℂ) :
    evaluateNumerator (p + s) r Q = evaluateNumerator p r Q + evaluateNumerator s r Q := by
  unfold evaluateNumerator
  apply Finsupp.sum_add_index'
  · intro ij; simp
  · intro ij a b; ring

private theorem evaluate_neg (p : ShellNumerator) (r Q : ℂ) :
    evaluateNumerator (-p) r Q = -evaluateNumerator p r Q := by
  have h := evaluate_add p (-p) r Q
  have hzero : evaluateNumerator (0 : ShellNumerator) r Q = 0 := by
    simp [evaluateNumerator]
  rw [add_neg_cancel, hzero] at h
  linear_combination -h

private theorem evaluate_shift (p : ShellNumerator) (i j : ℤ) (c r Q : ℂ)
    (hr : r ≠ 0) (hQ : Q ≠ 0) :
    evaluateNumerator (shiftNumerator p i j c) r Q =
      c * r ^ i * Q ^ j * evaluateNumerator p r Q := by
  unfold shiftNumerator evaluateNumerator
  rw [Finsupp.sum_smul_index (fun _ => by simp)]
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]
  simp only [zpow_add₀ hr, zpow_add₀ hQ]
  rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ij hij
  ring

theorem combine_laurent_shell_numerators (p₀ pA pInf : ShellNumerator) :
    ∃ p : ShellNumerator, ∀ r Q : ℂ, r ≠ 0 → Q ≠ 0 →
      shellDenominator F q r Q ≠ 0 →
      evaluateNumerator p r Q / shellDenominator F q r Q =
        (evaluateNumerator p₀ r Q / ((1 - t F q r) * smallFactor F q r Q) +
          evaluateNumerator pA r Q / (1 - t F q r)) +
        evaluateNumerator pInf r Q / ((1 - t F q r) * infinityFactor F q Q) := by
  classical
  let k : ℂ := (residueCardinality (LocalField F q) : ℂ) ^ (-3 : ℤ)
  let b : ℂ := (residueCardinality (LocalField F q) : ℂ)
  let mInf : ShellNumerator → ShellNumerator := fun s => s + -shiftNumerator s 0 (-3) k
  let mSmall : ShellNumerator → ShellNumerator := fun s => s + -shiftNumerator s (-6) 3 b
  refine ⟨(mInf p₀ + mInf (mSmall pA)) + mSmall pInf, ?_⟩
  intro r Q hr hQ hd
  have eInf (s : ShellNumerator) :
      evaluateNumerator (mInf s) r Q = evaluateNumerator s r Q * infinityFactor F q Q := by
    dsimp [mInf]
    rw [evaluate_add, evaluate_neg, evaluate_shift s 0 (-3) k r Q hr hQ]
    simp only [zpow_zero]
    dsimp [infinityFactor, k]
    ring
  have eSmall (s : ShellNumerator) :
      evaluateNumerator (mSmall s) r Q = evaluateNumerator s r Q * smallFactor F q r Q := by
    dsimp [mSmall]
    rw [evaluate_add, evaluate_neg, evaluate_shift s (-6) 3 b r Q hr hQ]
    simp only [smallFactor, t, mul_inv_rev, inv_inv, zpow_neg, zpow_natCast, inv_pow]
    dsimp [b]
    norm_num only [zpow_neg, zpow_natCast]
    ring_nf
    rw [inv_pow r 6]
    rfl
  rw [evaluate_add, evaluate_add, eInf, eInf, eSmall, eSmall]
  change (1 - t F q r) * smallFactor F q r Q * infinityFactor F q Q ≠ 0 at hd
  have h1 : 1 - t F q r ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hd).1).1
  have hs : smallFactor F q r Q ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hd).1).2
  have hi : infinityFactor F q Q ≠ 0 := (mul_ne_zero_iff.mp hd).2
  change _ / ((1 - t F q r) * smallFactor F q r Q * infinityFactor F q Q) = _
  field_simp
  <;> ring

end
end DedekindZetaZeroFree.KPRankOneReverseLaurentShellExpansion

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.CubicPGL.LocalBorelData
section







open scoped NumberField Valued
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.ActualFiniteBorel
open KPLocalPrincipalSeries KPLocalStoneVonNeumann
noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (q : HeightOneSpectrum (𝓞 F))

abbrev chartDepth : ℕ := KPAdelicCoverRestrictedProduct.depth F ζ hζ q

theorem chartDepth_admissible :
    KPLocalChartTopology.MatrixChartDepth F q (chartDepth F ζ hζ q) :=
  KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q

local instance : TopologicalSpace (KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr q)) :=
  KPPGLLocalCover.finiteTopology F ζ hζ q (KPAdelicCoverRestrictedProduct.depth F ζ hζ q)

local instance : IsTopologicalGroup (KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr q)) :=
  (KPPGLLocalCover.finite_topological_cover F ζ hζ q _
    (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q)).2.2.1

abbrev actualBorel := KPLocalSmoothRepresentation.Borel F ζ hζ q

theorem actual_openCell_binding :
    letI := ActualFiniteTorus.finiteCubeClasses F ζ hζ q
    ∃ A : LocalBorelData (K := q.adicCompletion F)
        (G := KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr q))
        (ActualFiniteTorus.actualHeisenberg F ζ hζ q),
      A.B = actualBorel F ζ hζ q ∧
      A.coordinate = ActualFiniteTorus.coordinate F ζ hζ q ∧
      A.cubeLift = ActualFiniteTorus.cubeLift F ζ hζ q ∧
      (∀ t, (A.torus t : KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr q)) = t.val) ∧
      (∀ b : A.B, ∀ hb : (b : KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr q)) ∈
          actualBorel F ζ hζ q,
        A.coordinate (A.retract b) = KPRankOneInduction.borelRatio F q
          ⟨KPLocalSmoothRepresentation.projection F ζ hζ q b.val, hb⟩) ∧
      A.liftedW = KPRankOneOpenCellKernel.signedWeyl F ζ hζ q ∧
      (∀ x : q.adicCompletion F,
        (A.upperRoot (Multiplicative.ofAdd x) :
          KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr q)) =
          KPPGLLocalCover.N F ζ hζ (Sum.inr q) x) ∧
      (∀ g : KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inr q),
        A.projection (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) g) =
          Matrix.ProjGenLinGroup.mk g.g) ∧
      (∀ P : Polarization (ActualFiniteTorus.actualHeisenberg F ζ hζ q),
        ∃ B : KPRankOneOpenCellKernel.Binding F ζ hζ q A P,
          B.eta = ActualFiniteTorus.ordinaryIota F ζ hζ ∧
          B.rootTorus = (fun v => ActualFiniteTorus.torusLift F ζ hζ q (v ^ 2)) ∧
          B.centralTorus = ActualFiniteTorus.central F ζ hζ q) := by
  letI := ActualFiniteTorus.finiteCubeClasses F ζ hζ q
  let root := (KPLocalSmoothRepresentation.upperRoot F ζ hζ q).codRestrict
    (actualBorel F ζ hζ q) (KPLocalInductionJacquetReciprocity.upperRoot_mem_borel F ζ hζ q)
  let torus := KPLocalInductionJacquetReciprocity.torusToBorel F ζ hζ q
    (chartDepth F ζ hζ q) (chartDepth_admissible F ζ hζ q)
  have coord (e : rootsOfUnity 3 F) (y : (q.adicCompletion F)ˣ)
      (t : ActualFiniteTorus.H F ζ hζ q)
      (ht : t.val = ActualFiniteTorus.normalWord F ζ hζ q e y) :
      ActualFiniteTorus.coordinate F ζ hζ q t = y :=
    ((ActualFiniteTorus.actual_torus_normal_form F ζ hζ q).2.2.2.2.2.2 e y t ht).1
  have cube_value (y : (q.adicCompletion F)ˣ) :
      ((ActualFiniteTorus.actualHeisenberg F ζ hζ q).ω
        (ActualFiniteTorus.cubeLift F ζ hζ q y) : ℂ) =
      normPower (q.adicCompletion F) (y ^ 3) (1 / 6) := by
    have hv := (ActualFiniteTorus.prescribed_center_character F ζ hζ q).2.2.2.2.1 1 y
    change (ActualFiniteTorus.rawCenterValue F ζ hζ q
      (ActualFiniteTorus.cubeLift F ζ hζ q y) : ℂ) = _
    simpa using hv
  let A : LocalBorelData (K := q.adicCompletion F)
      (G := KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr q))
      (ActualFiniteTorus.actualHeisenberg F ζ hζ q) := {
    B := actualBorel F ζ hζ q
    projection := KPLocalSmoothRepresentation.projection F ζ hζ q
    torus := torus
    torus_injective := by
      intro x y h
      exact Subtype.ext (congrArg (fun b : actualBorel F ζ hζ q => b.val) h)
    torus_continuous := continuous_subtype_val.subtype_mk _
    retract := KPLocalInductionJacquetReciprocity.borelRetraction F ζ hζ q
    retract_continuous := KPLocalInductionJacquetReciprocity.borelRetraction_continuous
      F ζ hζ q (chartDepth F ζ hζ q) (chartDepth_admissible F ζ hζ q)
    retract_torus := KPLocalInductionJacquetReciprocity.borelRetraction_torus
      F ζ hζ q (chartDepth F ζ hζ q) (chartDepth_admissible F ζ hζ q)
    upperRoot := root
    upperRoot_continuous := ((KPPGLLocalCover.finite_lifts_continuous F ζ hζ q
      (chartDepth F ζ hζ q) (chartDepth_admissible F ζ hζ q)).1.comp continuous_toAdd).subtype_mk _
    upperRoot_injective := by
      intro x y h
      have he := congrArg (fun b : actualBorel F ζ hζ q =>
        KPLocalSmoothRepresentation.projection F ζ hζ q b.val) h
      change Matrix.ProjGenLinGroup.mk (KubotaRankTwo.n _ x.toAdd) =
        Matrix.ProjGenLinGroup.mk (KubotaRankTwo.n _ y.toAdd) at he
      obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp he
      have h11 := congrArg (fun B => B 1 1) hu
      have h01 := congrArg (fun B => B 0 1) hu
      simp [KubotaRankTwo.n, Matrix.GeneralLinearGroup.mkOfDetNeZero,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.coe_scalar,
        Matrix.scalar] at h11 h01
      apply Multiplicative.toAdd.injective
      simpa [h11] using h01
    upperRoot_projection := fun _ => rfl
    retract_upperRoot := KPLocalInductionJacquetReciprocity.borelRetraction_upperRoot F ζ hζ q
    borel_decomposition := by
      intro b
      obtain ⟨x, hx⟩ := KPLocalInductionJacquetReciprocity.borelRetraction_decomposition F ζ hζ q b
      exact ⟨x, Subtype.ext hx⟩
    coordinate := ActualFiniteTorus.coordinate F ζ hζ q
    coordinate_continuous := (ActualFiniteTorus.actual_torus_normal_form F ζ hζ q).2.2.2.1
    torus_projection := Geometry.torus_projection F ζ hζ q
    cubeLift := ActualFiniteTorus.cubeLift F ζ hζ q
    cube_coordinate := fun y => coord 1 (y ^ 3) _ rfl
    exceptional_cube := cube_value
    liftedW := KPPGLLocalCover.signedW F ζ hζ (Sum.inr q)
    liftedW_projection := rfl
    weyl := Geometry.weyl F ζ hζ q
    weyl_from_lift := fun _ => rfl
    weylCenter := Geometry.weylCenter F ζ hζ q
    weylCenter_coe := fun _ => rfl
    weyl_cube := Geometry.weyl_cube F ζ hζ q }
  refine ⟨A, rfl, rfl, rfl, (fun _ => rfl), ?_, ?_, (fun _ => rfl), (fun _ => rfl), ?_⟩
  · intro b hb
    exact Geometry.retract_coordinate F ζ hζ q b
  · change KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
      (KPStandardLocalRootLifts.signedW F ζ hζ (Sum.inr q)) = _
    rw [KPRankOneOpenCellKernel.signedWeyl, KPRankOneOpenCellKernel.signedWeyl_eq_prescribed_signed]
  · intro P
    let B : KPRankOneOpenCellKernel.Binding F ζ hζ q A P := {
      projection_eq := fun _ => rfl
      weyl_eq := by
        change KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
          (KPStandardLocalRootLifts.signedW F ζ hζ (Sum.inr q)) = _
        rw [KPRankOneOpenCellKernel.signedWeyl, KPRankOneOpenCellKernel.signedWeyl_eq_prescribed_signed]
      upper_eq := fun _ => rfl
      rootTorus := fun v => ActualFiniteTorus.torusLift F ζ hζ q (v ^ 2)
      torus_eq := by
        intro v
        simp [A, torus, ActualFiniteTorus.torusLift, ActualFiniteTorus.normalWord,
          KPRankOneOpenCellKernel.hLift, KPLocalInductionJacquetReciprocity.torusToBorel]
      coordinate_eq := fun v => coord 1 (v ^ 2) _ rfl
      centralTorus := ActualFiniteTorus.central F ζ hζ q
      central_eq := fun _ => rfl
      central_coordinate := by
        intro e
        apply coord e 1
        simp [ActualFiniteTorus.central, ActualFiniteTorus.normalWord, KPPGLLocalCover.A,
          KPStandardLocalRootLifts.A_one]
      eta := ActualFiniteTorus.ordinaryIota F ζ hζ
      eta_injective := by
        intro x y h
        apply Subtype.ext
        exact congrArg (fun z : rootsOfUnity 6 F => (z : Fˣ))
          (KPLocalCover.coefficientEmbedding_injective F ζ hζ h)
      genuine := by
        intro ε e V
        have hv : ((ActualFiniteTorus.actualHeisenberg F ζ hζ q).ω
            (ActualFiniteTorus.centerInjection F ζ hζ q e) : ℂ) =
            (ActualFiniteTorus.ordinaryIota F ζ hζ e : ℂ) := by
          have hh := (ActualFiniteTorus.prescribed_center_character F ζ hζ q).2.2.2.2.1 e 1
          change (ActualFiniteTorus.rawCenterValue F ζ hζ q
            (ActualFiniteTorus.centerInjection F ζ hζ q e) : ℂ) = _
          simpa [normPower, localAbs_one] using hh
        cases ε
        · change tau P (A.retract (A.torus (ActualFiniteTorus.central F ζ hζ q e))) V = _
          rw [A.retract_torus]
          have ht := tau_hasCentralCharacter (ActualFiniteTorus.actualHeisenberg F ζ hζ q) P
            (ActualFiniteTorus.centerInjection F ζ hζ q e) V
          change tau P (ActualFiniteTorus.central F ζ hζ q e) V =
            ((ActualFiniteTorus.actualHeisenberg F ζ hζ q).ω
              (ActualFiniteTorus.centerInjection F ζ hζ q e) : ℂ) • V at ht
          rw [hv] at ht
          exact ht
        · change tau P (A.weyl (A.retract (A.torus (ActualFiniteTorus.central F ζ hζ q e)))) V = _
          rw [A.retract_torus]
          change tau P (Geometry.weyl F ζ hζ q (ActualFiniteTorus.central F ζ hζ q e)) V = _
          rw [Geometry.weyl_central]
          have ht := tau_hasCentralCharacter (ActualFiniteTorus.actualHeisenberg F ζ hζ q) P
            (ActualFiniteTorus.centerInjection F ζ hζ q e) V
          change tau P (ActualFiniteTorus.central F ζ hζ q e) V =
            ((ActualFiniteTorus.actualHeisenberg F ζ hζ q).ω
              (ActualFiniteTorus.centerInjection F ζ hζ q e) : ℂ) • V at ht
          rw [hv] at ht
          exact ht }
    exact ⟨B, rfl, rfl, rfl⟩

end
end DedekindZetaZeroFree.ActualFiniteBorel

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.CubicPGL.CompactIwasawa
section







open scoped NumberField Valued
open NumberField IsDedekindDomain
namespace DedekindZetaZeroFree.ActualFiniteBorel
open KPLocalPrincipalSeries KPLocalStoneVonNeumann
noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (q : HeightOneSpectrum (𝓞 F))

local instance : ValuativeRel (q.adicCompletion F) :=
  ClassFieldTheory.finitePlaceCompletionValuativeRel F q
local instance : IsNonarchimedeanLocalField (q.adicCompletion F) :=
  ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField F q

abbrev fullCompact := KPRankOneCartanGeometry.coveredK0 F ζ hζ q

def fullCompactLevel (m : ℕ) (hm : KPLocalChartTopology.MatrixChartDepth F q m) :
    letI := KPPGLLocalCover.finiteTopology F ζ hζ q m
    CompactOpenLevel (KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr q)) := by
  letI := KPPGLLocalCover.finiteTopology F ζ hζ q m
  exact {
    toOpenSubgroup := {
      toSubgroup := fullCompact F ζ hζ q
      isOpen' := (KPRankOneCartanGeometry.coveredK0_compact_open F ζ hζ q m hm).2 }
    isCompact := (KPRankOneCartanGeometry.coveredK0_compact_open F ζ hζ q m hm).1 }

theorem actual_compact_iwasawa (m : ℕ)
    (hm : KPLocalChartTopology.MatrixChartDepth F q m) :
    letI := KPPGLLocalCover.finiteTopology F ζ hζ q m
    letI : IsTopologicalGroup (KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr q)) :=
      (KPPGLLocalCover.finite_topological_cover F ζ hζ q m hm).2.2.1
    ∀ {D : Type} [CommGroup D] [Finite D]
      (T : LocalHeisenbergData (KPLocalSmoothRepresentation.Torus F ζ hζ q) D)
      (A : LocalBorelData (K := q.adicCompletion F)
        (G := KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr q)) T),
      A.B = KPLocalSmoothRepresentation.Borel F ζ hζ q →
      (∀ (b : A.B) (hb : (b : KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr q)) ∈
          KPLocalSmoothRepresentation.Borel F ζ hζ q),
        A.coordinate (A.retract b) = KPRankOneInduction.borelRatio F q
          ⟨KPLocalSmoothRepresentation.projection F ζ hζ q b,
            hb⟩) →
      ∃ I : IwasawaData A,
        I.compact = fullCompactLevel F ζ hζ q m hm := by
  classical
  letI := KPPGLLocalCover.finiteTopology F ζ hζ q m
  letI : IsTopologicalGroup (KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr q)) :=
    (KPPGLLocalCover.finite_topological_cover F ζ hζ q m hm).2.2.1
  intro D _ _ T A hB hratio
  let L := fullCompactLevel F ζ hζ q m hm
  have hex (g : KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr q)) :
      ∃ b : A.B, ∃ k : L.toOpenSubgroup, g = (b : _) * (k : _) := by
    obtain ⟨b, k, hg⟩ := IwasawaProof.covered_factor F ζ hζ q g
    refine ⟨⟨b.val, hB.symm ▸ b.property⟩, ⟨k.val, k.property⟩, hg⟩
  let bp (g : KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr q)) : A.B :=
    if hg : g ∈ L.toOpenSubgroup then 1 else Classical.choose (hex g)
  let kp (g : KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr q)) : L.toOpenSubgroup :=
    if hg : g ∈ L.toOpenSubgroup then ⟨g, hg⟩
    else Classical.choose (Classical.choose_spec (hex g))
  refine ⟨{
    compact := L
    borelPart := bp
    compactPart := kp
    decomposition := ?_
    borelPart_compact := ?_
    compactPart_compact := ?_
    intersection_norm := ?_ }, rfl⟩
  · intro g
    by_cases hg : g ∈ L.toOpenSubgroup
    · simp [bp, kp, hg]
    · simpa [bp, kp, hg] using
        Classical.choose_spec (Classical.choose_spec (hex g))
  · intro k
    simp [bp, k.property]
  · intro k
    simp [kp, k.property]
  · intro b hb
    have hbb : (b : KPPGLLocalCover.CubicPGL2 F ζ hζ (Sum.inr q)) ∈
        KPLocalSmoothRepresentation.Borel F ζ hζ q := hB ▸ b.property
    rw [hratio b hbb]
    exact IwasawaProof.covered_intersection F ζ hζ q ⟨b.val, hbb⟩ hb

end
end DedekindZetaZeroFree.ActualFiniteBorel

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.FiniteHeisenbergInductionAndBorelRetraction
section







attribute [local instance 2000] DedekindZetaZeroFree.KPRankOneOpenCellKernel.coverTopology

open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel

namespace DedekindZetaZeroFree.KPExceptionalRaw

open KPLocalPrincipalSeries KPLocalStoneVonNeumann
open KPRankOneShellContinuation

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (q : HeightOneSpectrum (𝓞 F))

theorem ordinaryIota_injective : Function.Injective (ordinaryIota F ζ hζ) := by
  intro x y h
  have h' := KPLocalCover.coefficientEmbedding_injective F ζ hζ h
  apply Subtype.ext
  exact congrArg (fun z : rootsOfUnity 6 F => (z : Fˣ)) h'

theorem raw_split_scalars (z : (LocalField F q)ˣ) :
    KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
      (KPScalarSplitCentral.scalarHom F ζ hζ (Sum.inr q) z) = 1 := by
  apply (QuotientGroup.eq_one_iff _).mpr
  exact ⟨z, rfl⟩

theorem raw_prescribed_center {D : Type} [CommGroup D] [Finite D]
    (T : LocalHeisenbergData (actualTorus F ζ hζ q) D)
    (A : LocalBorelData (K := LocalField F q) (G := ActualCover F ζ hζ q) T)
    (central : rootsOfUnity 3 F →* T.C)
    (hcentral : ∀ e, T.ω (central e) = ordinaryIota F ζ hζ e)
    (e : rootsOfUnity 3 F) (x y : (LocalField F q)ˣ) :
    (T.ω (central e * A.cubeLift (x / y)) : ℂ) =
      (ordinaryIota F ζ hζ e : ℂ) *
        normPower (LocalField F q) (x ^ 3 / y ^ 3) (1 / 6) := by
  rw [map_mul, Units.val_mul, hcentral, A.exceptional_cube, div_pow]

theorem exists_rawFiniteInducingData :
    Nonempty (RawFiniteInducingData F ζ hζ q) := by
  classical
  letI := ActualFiniteTorus.finiteCubeClasses F ζ hζ q
  obtain ⟨A, hB, hcoord, hcube, htorus, hratio, _, _, _, hopen⟩ :=
    ActualFiniteBorel.actual_openCell_binding F ζ hζ q
  obtain ⟨P⟩ := (ActualFiniteTorus.actual_heisenberg_and_polarization F ζ hζ q).2.2.2.2
  obtain ⟨I, _⟩ := ActualFiniteBorel.actual_compact_iwasawa F ζ hζ q
    (ActualFiniteBorel.chartDepth F ζ hζ q)
    (ActualFiniteBorel.chartDepth_admissible F ζ hζ q)
    (ActualFiniteTorus.actualHeisenberg F ζ hζ q) A hB hratio
  let central := ActualFiniteTorus.centerInjection F ζ hζ q
  have hcentral : ∀ e,
      (ActualFiniteTorus.actualHeisenberg F ζ hζ q).ω (central e) =
        ordinaryIota F ζ hζ e := by
    intro e
    change ActualFiniteTorus.rawCenterValue F ζ hζ q
      (ActualFiniteTorus.centerInjection F ζ hζ q e) = ActualFiniteTorus.ordinaryIota F ζ hζ e
    apply Units.ext
    have hv := (ActualFiniteTorus.prescribed_center_character F ζ hζ q).2.2.2.2.1 e 1
    simpa [normPower, localAbs_one] using hv
  refine ⟨{
    D := ActualFiniteTorus.D F q
    cubeClassEquiv := MulEquiv.refl _
    heisenberg := ActualFiniteTorus.actualHeisenberg F ζ hζ q
    borel := A
    borel_eq := hB
    torus_full := htorus
    coordinate_lift := ?_
    cube_class := ?_
    center_exact := rfl
    cube_actual := ?_
    central := central
    central_actual := fun _ => rfl
    central_character := hcentral
    center_parameterization := ?_
    prescribed_center := raw_prescribed_center F ζ hζ q _ A central hcentral
    split_scalars := raw_split_scalars F ζ hζ q
    polarization := P
    iwasawa := I
    openCell := fun Q => Classical.choose (hopen Q)
    openCell_ordinary := fun Q => (Classical.choose_spec (hopen Q)).1 }⟩
  · intro t y ht
    rw [hcoord]
    apply ((ActualFiniteTorus.actual_torus_normal_form F ζ hζ q).2.2.2.2.2.2 1 y t _).1
    simpa [ActualFiniteTorus.normalWord] using ht
  · intro t
    rw [hcoord]
    rfl
  · intro y
    rw [hcube]
    change ActualFiniteTorus.normalWord F ζ hζ q 1 (y ^ 3) = _
    simp [ActualFiniteTorus.normalWord]
  · intro c
    obtain ⟨⟨e, v⟩, hv, _⟩ :=
      (ActualFiniteTorus.actual_center_cube_normal_form F ζ hζ q).2.2.2.2.1 c
    obtain ⟨y, hy⟩ := v.property
    refine ⟨e, y, 1, ?_⟩
    rw [div_one, hcube]
    apply Subtype.ext
    change (c : actualTorus F ζ hζ q) =
      ActualFiniteTorus.central F ζ hζ q e * ActualFiniteTorus.torusLift F ζ hζ q (y ^ 3)
    change y ^ 3 = (v : (LocalField F q)ˣ) at hy
    rw [hy]
    exact hv

end
end DedekindZetaZeroFree.KPExceptionalRaw

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.SmoothDualCompactPairing
section









section
noncomputable section
set_option maxHeartbeats 1200000
open scoped Topology NNReal
namespace DedekindZetaZeroFree.KPLocalInducedCompactPairing

def bidualMap {G V : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (hρ : SmoothRepresentation ρ) :
    V →ₗ[ℂ] smoothSubmodule (smoothPart ρ.dual).dual := by
  let j : V →ₗ[ℂ] Module.Dual ℂ (smoothSubmodule ρ.dual) :=
    { toFun := fun v =>
        { toFun := fun ℓ => ℓ.val v
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  refine j.codRestrict _ ?_
  intro v
  rw [mem_smoothSubmodule]
  obtain ⟨U, hU⟩ := hρ v
  refine ⟨U, ?_⟩
  intro g hg
  ext ℓ
  change ℓ.val (ρ (g⁻¹)⁻¹ v) = ℓ.val v
  rw [inv_inv, hU g hg]

end DedekindZetaZeroFree.KPLocalInducedCompactPairing

end

end

section

noncomputable section

set_option linter.style.haveILetI false

namespace DedekindZetaZeroFree.KPLocalInducedSmoothDual

section Dual

variable {G V : Type*} [Group G] [TopologicalSpace G]
  [AddCommGroup V] [Module ℂ V]

abbrev SmoothDual (ρ : Representation ℂ G V) := smoothSubmodule ρ.dual

abbrev smoothDualRepresentation [IsTopologicalGroup G]
    (ρ : Representation ℂ G V) : Representation ℂ G (SmoothDual ρ) :=
  smoothPart ρ.dual

end Dual

end DedekindZetaZeroFree.KPLocalInducedSmoothDual

end

end

section

noncomputable section
set_option maxHeartbeats 1200000
open scoped Topology NNReal
namespace DedekindZetaZeroFree.KPLocalInducedCompactPairing

open scoped NumberField NNReal
open NumberField IsDedekindDomain KPLocalSmoothRepresentation
section AlgebraicAveraging

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module ℂ V]

theorem smooth_orbit_locallyConstant (ρ : Representation ℂ G V) (v : V)
    (hv : SmoothVector ρ v) : IsLocallyConstant (fun g => ρ g v) := by
  obtain ⟨J, hJ⟩ := hv
  rw [IsLocallyConstant.iff_exists_open]
  intro g
  refine ⟨(fun y => g⁻¹ * y) ⁻¹' (J : Set G),
    J.isOpen.preimage (continuous_const.mul continuous_id), ?_, ?_⟩
  · simpa using J.one_mem
  · intro y hy
    have heq : y = g * (g⁻¹ * y) := by simp
    rw [heq, map_mul, Module.End.mul_apply, hJ _ hy]

end AlgebraicAveraging

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
  (w : HeightOneSpectrum (RingOfIntegers F)) (m : ℕ)
  (hm : KPLocalChartTopology.MatrixChartDepth F w m)

end DedekindZetaZeroFree.KPLocalInducedCompactPairing

end
end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.Cubic.ArithmeticInducingData
section






open scoped NumberField Valued
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree.KPActualScalarBinding

noncomputable section

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (q : HeightOneSpectrum (𝓞 F))

abbrev ActualKPBinding := KPExceptionalRaw.RawFiniteInducingData F ζ hζ q

end
end DedekindZetaZeroFree.KPActualScalarBinding

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.ExceptionalParameterContinuation
section







open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPExceptionalRaw
open KPLocalPrincipalSeries KPLocalStoneVonNeumann
open KPRankOneShellContinuation KPRankOneForwardTestVector
noncomputable section
set_option autoImplicit false
variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (q : HeightOneSpectrum (𝓞 F))

include hζ in
 theorem root : ∃ ξ : (valuation (LocalField F q)).integer,
    (ξ : LocalField F q) = algebraMap F (LocalField F q) (ζ ^ 4) ∧ IsPrimitiveRoot ξ 3 := by
  have hp : IsPrimitiveRoot (algebraMap F (LocalField F q) (ζ ^ 4)) 3 :=
    (hζ.pow (by norm_num) (by norm_num : 12 = 4 * 3)).map_of_injective
      (FaithfulSMul.algebraMap_injective F (LocalField F q))
  have hv : valuation (LocalField F q) (algebraMap F (LocalField F q) (ζ ^ 4)) = 1 := by
    apply (pow_eq_one_iff_of_nonneg zero_le (by norm_num : (3 : ℕ) ≠ 0)).mp
    rw [← map_pow, hp.pow_eq_one, map_one]
  let ξ : (valuation (LocalField F q)).integer := ⟨algebraMap F (LocalField F q) (ζ ^ 4),
    by rw [Valuation.mem_integer_iff, hv]⟩
  refine ⟨ξ, rfl, ?_⟩
  exact (show IsPrimitiveRoot (((valuation (LocalField F q)).integer.subtype) ξ) 3 from hp).of_map_of_injective Subtype.val_injective

end
end DedekindZetaZeroFree.KPExceptionalRaw

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.Jacquet.ExceptionalPlusBruhatExactSequence
section









open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPExceptionalRaw.FiniteSource.ImagesIrreducibilitySteps.PlusLengthSteps
open KPLocalPrincipalSeries KPLocalStoneVonNeumann KPLocalJacquetImage
open KPJacquetExceptionalFactorSeparation
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (q : HeightOneSpectrum (𝓞 F))
variable (S : RawFiniteInducingData F ζ hζ q)

section ModelTransport
open KPLocalSmoothRepresentation
open scoped NNReal
variable (w : HeightOneSpectrum (𝓞 F)) (m : ℕ)
  (hm : KPLocalChartTopology.MatrixChartDepth F w m)
  (R : RawFiniteInducingData F ζ hζ w) (P : Polarization R.heisenberg)
private theorem localAbs_norm (y : (KPRankOneInduction.LocalField F w)ˣ) :
 localAbs (KPRankOneInduction.LocalField F w) y = ‖(y : KPRankOneInduction.LocalField F w)‖ := by
 let K := KPRankOneInduction.LocalField F w
 let μ : Measure K := Measure.addHaar
 letI : (Valued.v (R := K) (Γ₀ := WithZero (Multiplicative ℤ))).Compatible :=
  Valuation.Compatible.ofValuation _
 have h := (IntrinsicHaarScaling.map_mul K μ (y : K) y.ne_zero).symm.trans
  (CompletionHaarModule.map_mul F w μ y)
 have ha : IntrinsicHaarScaling.abs K (y : K) = localAbs K y := by
  simp only [IntrinsicHaarScaling.abs, if_neg y.ne_zero, IntrinsicHaarScaling.residueCard,
   localAbs, residueCardinality, Real.rpow_intCast]
 have hp := localAbs_pos K y
 rw [ha, ← ENNReal.ofReal_inv_of_pos hp, ← ENNReal.ofReal_inv_of_pos (norm_pos_iff.mpr y.ne_zero)] at h
 have hh := congrArg (fun ν : Measure K => ν ((valuation K).integer : Set K)) h
 simp only [Measure.smul_apply, smul_eq_mul] at hh
 letI := IsTopologicalAddGroup.rightUniformSpace K
 haveI := isUniformAddGroup_of_addCommGroup (G := K)
 have h0 : μ ((valuation K).integer : Set K) ≠ 0 :=
  by
   have he : ((valuation K).integer : Set K) = ((Valued.v (R := K) (Γ₀ := WithZero (Multiplicative ℤ))).integer : Set K) := by
    ext x
    change valuation K x ≤ 1 ↔ Valued.v x ≤ 1
    exact (Valuation.vle_one_iff (valuation K)).symm.trans (Valuation.vle_one_iff Valued.v)
   rw [he]
   exact (Valued.isOpen_integer K).measure_ne_zero μ ⟨0, by simp⟩
 have ht : μ ((valuation K).integer : Set K) ≠ ⊤ :=
  (IsNonarchimedeanLocalField.isCompact_closedBall K 1).measure_lt_top.ne
 have hi := (ENNReal.mul_right_inj h0 ht).mp (by simpa only [mul_comm] using hh)
 have hi' := congrArg ENNReal.toReal hi
 simp only [ENNReal.toReal_ofReal (inv_nonneg.mpr hp.le),
  ENNReal.toReal_ofReal (inv_nonneg.mpr (norm_nonneg _))] at hi'
 exact inv_injective hi'
theorem projection_binding (g : FiniteCover F ζ hζ w) :
 R.borel.projection g = projection F ζ hζ w g := by
 obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (KPPGLLocalCover.splitScalarSubgroup F ζ hζ (Sum.inr w)) g
 exact (R.openCell R.polarization).projection_eq g

theorem raw_modulus_binding (h : Torus F ζ hζ w) :
 (((dB F ζ hζ w (KPLocalInductionJacquetReciprocity.torusToBorel F ζ hζ w m hm h) : ℝ≥0) : ℝ) : ℂ) = deltaHalf R.borel (R.borel.torus h) := by
 have hp : Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d (KPRankOneInduction.LocalField F w) (R.borel.coordinate h) 1) = projection F ζ hζ w h.val := by
  rw [← R.torus_full h, ← projection_binding F ζ hζ w R]
  exact (R.borel.torus_projection h).symm
 have hd := KPRankOneInduction.deltaB_eq F w (projection F ζ hζ w)
   (KPLocalInductionJacquetReciprocity.torusToBorel F ζ hζ w m hm h)
   (KubotaRankTwo.d (KPRankOneInduction.LocalField F w) (R.borel.coordinate h) 1) hp (by simp [KubotaRankTwo.coe_d])
 simp only [KubotaRankTwo.coe_d, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
  Matrix.head_cons, Matrix.head_fin_const, div_one] at hd
 change (((KPRankOneInduction.halfModulus (deltaB F ζ hζ w)
  (KPLocalInductionJacquetReciprocity.torusToBorel F ζ hζ w m hm h) : ℝ≥0) : ℝ) : ℂ) = _
 rw [KPRankOneInduction.halfModulus_eq, hd]
 simp only [Units.val_one, div_one]
 unfold deltaHalf
 rw [R.borel.retract_torus]
 unfold normPower
 rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
  KPLocalPrincipalSeriesNormWeights.exp_mul_log_real (localAbs_pos _ _), localAbs_norm F w,
  Real.sqrt_eq_rpow]

 def borelBridge : R.borel.B ≃* Borel F ζ hζ w :=
  MulEquiv.subgroupCongr R.borel_eq

include hm in
private theorem retraction_binding (b : R.borel.B) :
    KPLocalInductionJacquetReciprocity.borelRetraction F ζ hζ w
      (borelBridge F ζ hζ w R b) = R.borel.retract b := by
  obtain ⟨x, hx⟩ := R.borel.borel_decomposition b
  have he : (borelBridge F ζ hζ w R b : FiniteCover F ζ hζ w) =
      (R.borel.retract b : FiniteCover F ζ hζ w) *
        upperRoot F ζ hζ w x := by
    have hv := congrArg Subtype.val hx
    simp only [Subgroup.coe_mul] at hv
    rw [R.torus_full] at hv
    have hn := (R.openCell R.polarization).upper_eq (Multiplicative.toAdd x)
    change (R.borel.upperRoot x : FiniteCover F ζ hζ w) = upperRoot F ζ hζ w x at hn
    rw [hn] at hv
    exact hv
  let q := KPLocalInductionJacquetReciprocity.borelRetraction F ζ hζ w
  have hb : borelBridge F ζ hζ w R b =
      KPLocalInductionJacquetReciprocity.torusToBorel F ζ hζ w m hm (R.borel.retract b) *
        ⟨upperRoot F ζ hζ w x,
          KPLocalInductionJacquetReciprocity.upperRoot_mem_borel F ζ hζ w x⟩ :=
    Subtype.ext he
  rw [hb, map_mul, KPLocalInductionJacquetReciprocity.borelRetraction_torus,
    KPLocalInductionJacquetReciprocity.borelRetraction_upperRoot, mul_one]

include hm in
private theorem full_modulus_binding (b : R.borel.B) :
    (((dB F ζ hζ w (borelBridge F ζ hζ w R b) : ℝ≥0) : ℝ) : ℂ) =
      inducingScalar R.borel 0 b := by
  rw [← KPLocalInductionJacquetReciprocity.dB_retraction F ζ hζ w m hm,
    retraction_binding F ζ hζ w m hm R, raw_modulus_binding F ζ hζ w m hm R]
  simp [inducingScalar, deltaHalf, normPower, R.borel.retract_torus]

theorem raw_principal_series_equiv_core (ε : Sign) :
    letI : AddCommGroup (sectionSpace R.borel P ε 0) := inferInstance
    let τ : Representation ℂ (Torus F ζ hζ w) (InducedModule P) :=
      match ε with
      | .plus => tau P
      | .minus => weylConjugate P R.borel.weyl
    Nonempty ((principalSeries R.borel P ε 0).Equiv
      (KPLocalInductionJacquetReciprocity.inducedAction F ζ hζ w m hm τ)) := by
  let τ : Representation ℂ (Torus F ζ hζ w) (InducedModule P) :=
    match ε with
    | .plus => tau P
    | .minus => weylConjugate P R.borel.weyl
  change Nonempty ((principalSeries R.borel P ε 0).Equiv
    (KPLocalInductionJacquetReciprocity.inducedAction F ζ hζ w m hm τ))
  have ht : KPRankOneOpenCellKernel.coverTopology F ζ hζ w =
      finiteCoverTopology F ζ hζ w m :=
    KPPGLLocalCover.finiteTopology_independent F ζ hζ w _ m
      (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ w) hm
  let B := Borel F ζ hζ w
  let q := KPLocalInductionJacquetReciprocity.borelRetraction F ζ hζ w
  let σ := inflatedRepresentation F ζ hζ w q τ
  let EQ := letI := finiteCoverTopology F ζ hζ w m
    letI := (KPPGLLocalCover.finite_topological_cover F ζ hζ w m hm).2.2.1
    EqSections B σ (dB F ζ hζ w)
  let IND := PrincipalSeries F ζ hζ w m q τ
  have ha (b : R.borel.B) (v : InducedModule P) :
      inducingAction R.borel P ε 0 b v =
        normalizedSectionRepresentation B σ (dB F ζ hζ w)
          (borelBridge F ζ hζ w R b) v := by
    change inducingScalar R.borel 0 b • borelAction R.borel P ε b v =
      (((dB F ζ hζ w (borelBridge F ζ hζ w R b) : ℝ≥0) : ℝ) : ℂ) •
        τ (q (borelBridge F ζ hζ w R b)) v
    rw [full_modulus_binding F ζ hζ w m hm R,
      retraction_binding F ζ hζ w m hm R]
    cases ε <;> rfl
  have hc (f : FiniteCover F ζ hζ w → InducedModule P) :
      (∀ (b : R.borel.B) (g : FiniteCover F ζ hζ w),
        f (b.val * g) = inducingAction R.borel P ε 0 b (f g)) ↔
      f ∈ EQ := by
    constructor
    · intro hf b g
      obtain ⟨b, rfl⟩ := (borelBridge F ζ hζ w R).surjective b
      exact (hf b g).trans (ha b (f g))
    · intro hf b g
      exact (hf (borelBridge F ζ hζ w R b) g).trans (ha b (f g)).symm
  have hs (f : EQ) :
      SmoothVector vectorRightTranslation f.val ↔ f ∈ IND := by
    let rightFixed (t : TopologicalSpace (FiniteCover F ζ hζ w)) :=
      @Exists (@OpenSubgroup (FiniteCover F ζ hζ w) _ t)
        (fun J => ∀ j ∈ J, ∀ x, f.val (x * j) = f.val x)
    have hsource : SmoothVector vectorRightTranslation f.val ↔
        rightFixed (KPRankOneOpenCellKernel.coverTopology F ζ hζ w) := by
      constructor
      · rintro ⟨J, hJ⟩
        exact ⟨J, fun j hj x => congrFun (hJ j hj) x⟩
      · rintro ⟨J, hJ⟩
        exact ⟨J, fun j hj => funext (hJ j hj)⟩
    rw [hsource]
    rw [show rightFixed (KPRankOneOpenCellKernel.coverTopology F ζ hζ w) =
      rightFixed (finiteCoverTopology F ζ hζ w m) from congrArg rightFixed ht]
    change rightFixed (finiteCoverTopology F ζ hζ w m) ↔ _
    letI := finiteCoverTopology F ζ hζ w m
    letI := (KPPGLLocalCover.finite_topological_cover F ζ hζ w m hm).2.2.1
    change rightFixed (finiteCoverTopology F ζ hζ w m) ↔
      f ∈ smoothSubmodule (eqSectionsRepresentation B σ (dB F ζ hζ w))
    rw [mem_smoothSubmodule]
    constructor
    · rintro ⟨J, hJ⟩
      exact ⟨J, fun j hj => Subtype.ext (funext (hJ j hj))⟩
    · rintro ⟨J, hJ⟩
      exact ⟨J, fun j hj x => congrFun (congrArg Subtype.val (hJ j hj)) x⟩
  let e : sectionSpace R.borel P ε 0 ≃ₗ[ℂ] IND :=
    { toFun := fun f => ⟨⟨f.val, (hc f.val).mp f.property.1⟩,
        (hs ⟨f.val, (hc f.val).mp f.property.1⟩).mp f.property.2⟩
      invFun := fun f => ⟨f.val.val, (hc f.val.val).mpr f.val.property,
        (hs f.val).mpr f.property⟩
      left_inv := by intro f; rfl
      right_inv := by intro f; rfl
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  refine ⟨Representation.Equiv.mk e ?_⟩
  intro g
  ext f x
  rfl

 theorem root_binding (x : Multiplicative (LocalField F w)) :
    KPLocalJacquetImage.root R.borel x = upperRoot F ζ hζ w x := by
  exact (R.openCell R.polarization).upper_eq (Multiplicative.toAdd x)

def raw_jacquet_equiv {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (ActualCover F ζ hζ w) V}
    {σ : Representation ℂ (ActualCover F ζ hζ w) W} (e : ρ.Equiv σ) :
    (jacquetRepresentation R.borel ρ).Equiv
      (KPLocalInductionJacquetReciprocity.jacquetAction F ζ hζ w σ) := by
  let ρN : Representation ℂ (Multiplicative (LocalField F w)) V := ρ.comp (KPLocalJacquetImage.root R.borel)
  let σN : Representation ℂ (Multiplicative (LocalField F w)) W := rootTwistedRepresentation σ (upperRoot F ζ hζ w) 1
  let fN : ρN.IntertwiningMap σN :=
    ⟨e.toLinearEquiv.toLinearMap, by
      intro x; ext v
      simpa [ρN, σN, rootTwistedRepresentation, root_binding F ζ hζ w R] using
        (Representation.IntertwiningMap.isIntertwining ρ σ e.toIntertwiningMap (KPLocalJacquetImage.root R.borel x) v)
    ⟩
  let gN : σN.IntertwiningMap ρN :=
    ⟨e.symm.toLinearEquiv.toLinearMap, by
      intro x; ext v
      simpa [ρN, σN, rootTwistedRepresentation, root_binding F ζ hζ w R] using
        (Representation.IntertwiningMap.isIntertwining σ ρ e.symm.toIntertwiningMap (KPLocalJacquetImage.root R.borel x) v)
    ⟩
  let f := Representation.Coinvariants.map ρN σN fN
  let g := Representation.Coinvariants.map σN ρN gN
  let el : Representation.Coinvariants ρN ≃ₗ[ℂ] Representation.Coinvariants σN :=
    { toLinearMap := f
      invFun := g
      left_inv := by
        intro x
        obtain ⟨v, rfl⟩ := Representation.Coinvariants.mk_surjective ρN x
        change Representation.Coinvariants.mk ρN (e.symm (e v)) = _
        simp
      right_inv := by
        intro x
        obtain ⟨v, rfl⟩ := Representation.Coinvariants.mk_surjective σN x
        change Representation.Coinvariants.mk σN (e (e.symm v)) = _
        simp }
  refine Representation.Equiv.mk el ?_
  intro h
  apply LinearMap.ext
  intro x
  obtain ⟨v, rfl⟩ := Representation.Coinvariants.mk_surjective ρN x
  change Representation.Coinvariants.mk σN (e (ρ (R.borel.torus h : ActualCover F ζ hζ w) v)) =
    Representation.Coinvariants.mk σN (σ h.val (e v))
  rw [R.torus_full]
  exact congrArg (Representation.Coinvariants.mk σN)
    (Representation.IntertwiningMap.isIntertwining ρ σ e.toIntertwiningMap h.val v)

theorem raw_alpha_binding (h : actualTorus F ζ hζ w) :
    KPJacquetOpenCell.alpha F ζ hζ w h = R.borel.weyl h := by
  apply Subtype.ext
  have hw : (KPPGLLocalCover.W F ζ hζ (Sum.inr w))⁻¹ =
      KPPGLLocalCover.W F ζ hζ (Sum.inr w) :=
    inv_eq_of_mul_eq_one_left (by simpa [pow_two] using KPPGLLocalCover.W_sq F ζ hζ (Sum.inr w))
  have hc : Commute (KPPGLLocalCover.A F ζ hζ (Sum.inr w) (-1)) h.val := by
    have he : KPPGLLocalCover.A F ζ hζ (Sum.inr w) (-1) =
        ((R.borel.cubeLift (-1) : actualTorus F ζ hζ w) : ActualCover F ζ hζ w) := by
      simpa only [pow_succ, pow_zero, one_mul, neg_mul_neg, mul_neg, mul_one, neg_neg] using (R.cube_actual (-1)).symm
    rw [he]
    exact congrArg Subtype.val ((Subgroup.mem_center_iff.mp
      (R.heisenberg.central (R.borel.cubeLift (-1)).property) h).symm)
  rw [← R.torus_full (R.borel.weyl h), R.borel.weyl_from_lift,
    (R.openCell R.polarization).weyl_eq, R.torus_full]
  simp only [KPRankOneOpenCellKernel.signedWeyl, KPRankOneOpenCellKernel.signedWeylRaw, map_mul]
  change KPPGLLocalCover.W F ζ hζ (Sum.inr w) * h.val *
    (KPPGLLocalCover.W F ζ hζ (Sum.inr w))⁻¹ =
    (KPPGLLocalCover.A F ζ hζ (Sum.inr w) (-1) * KPPGLLocalCover.W F ζ hζ (Sum.inr w))⁻¹ *
      h.val * (KPPGLLocalCover.A F ζ hζ (Sum.inr w) (-1) * KPPGLLocalCover.W F ζ hζ (Sum.inr w))
  rw [mul_inv_rev, hw]
  simp only [mul_assoc]
  rw [← mul_assoc (KPPGLLocalCover.A F ζ hζ (Sum.inr w) (-1))⁻¹ h.val,
    hc.inv_left.eq]
  simp only [mul_assoc, inv_mul_cancel_left]

end ModelTransport

section WeightAdapters
open scoped NNReal
open KPLocalSmoothRepresentation
variable (w : HeightOneSpectrum (𝓞 F)) (m : ℕ)
  (hm : KPLocalChartTopology.MatrixChartDepth F w m)
  (S : RawFiniteInducingData F ζ hζ w)
  (P : Polarization S.heisenberg)
 local instance instFiniteDimensionalComplexExceptionalPlusInducedModule : FiniteDimensional ℂ (InducedModule P) :=
  tau_moduleFinite S.heisenberg P
include hm in
private theorem raw_smooth :
    let ρ := tau P
    letI := finiteCoverTopology F ζ hζ w m
    SmoothRepresentation ρ := by
  have ht := KPPGLLocalCover.finiteTopology_independent F ζ hζ w m
    (KPAdelicCoverRestrictedProduct.depth F ζ hζ w) hm
    (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ w)
  change @SmoothRepresentation _ _ _
    (@instTopologicalSpaceSubtype _ _ (KPPGLLocalCover.finiteTopology F ζ hζ w m)) _ _ _
  rw [ht]
  exact tau_smooth S.heisenberg P

 def comparisonTorus : Torus F ζ hζ w :=
 ⟨S.borel.liftedW⁻¹ * (KPPGLLocalCover.W F ζ hζ (Sum.inr w))⁻¹, by
  let A := (KubotaRankTwo.w (KPRankOneInduction.LocalField F w))⁻¹ *
    (KPStandardLocalRootLifts.weylSwap (KPRankOneInduction.LocalField F w))⁻¹
  refine ⟨A, ?_, ?_, ?_⟩
  · change Matrix.ProjGenLinGroup.mk A = projection F ζ hζ w _
    simp only [map_mul, map_inv]
    rw [← projection_binding F ζ hζ w S S.borel.liftedW,
      S.borel.liftedW_projection]
    dsimp [A]
    rw [map_mul, map_inv, map_inv]
    rfl
  · dsimp [A]
    simp [KubotaRankTwo.w, Matrix.inv_def,
     Matrix.adjugate_fin_two, KPStandardLocalRootLifts.weylSwap, Units.val_mul,
     Matrix.mul_apply, Fin.sum_univ_two]
  · dsimp [A]
    simp [KubotaRankTwo.w, Matrix.inv_def,
     Matrix.adjugate_fin_two, KPStandardLocalRootLifts.weylSwap, Units.val_mul,
     Matrix.mul_apply, Fin.sum_univ_two]⟩

theorem weyl_comparison (h : Torus F ζ hζ w) :
 comparisonTorus F ζ hζ w S * KPJacquetOpenCell.alpha F ζ hζ w h =
 S.borel.weyl h * comparisonTorus F ζ hζ w S := by
 apply Subtype.ext
 have he := S.borel.weyl_from_lift h
 rw [S.torus_full, S.torus_full] at he
 change (_ * _) * (_ * h.val * _) = (S.borel.weyl h).val * (_ * _)
 rw [he]
 group

 theorem scalar_weight (h : Torus F ζ hζ w) :
    (Real.sqrt (KPJacquetOpenCell.d F ζ hζ w m hm h) : ℂ) =
      inducingScalar S.borel 0 (S.borel.torus h) := by
  simp only [inducingScalar, normPower, zero_mul, Complex.exp_zero, mul_one]
  rw [← raw_modulus_binding F ζ hζ w m hm S]
  change _ = (((KPRankOneInduction.halfModulus (deltaB F ζ hζ w)
    (KPLocalInductionJacquetReciprocity.torusToBorel F ζ hζ w m hm h) : ℝ≥0) : ℝ) : ℂ)
  rw [KPRankOneInduction.halfModulus_eq]
  rfl

 local instance instNormedAddCommGroupExceptionalPlusInducedModule : NormedAddCommGroup (InducedModule P) :=
  let e := (Module.finBasis ℂ (InducedModule P)).equivFun
  NormedAddCommGroup.induced _ _ e e.injective
 local instance instNormedSpaceComplexExceptionalPlusInducedModule : NormedSpace ℂ (InducedModule P) :=
  let e := (Module.finBasis ℂ (InducedModule P)).equivFun
  NormedSpace.induced ℂ _ _ e

 def openWeightEquiv :
    (KPJacquetOrdinaryCell.openWeight F ζ hζ w m hm (tau P)).Equiv
      (factorMinus S.borel P) := by
  let k := comparisonTorus F ζ hζ w S
  refine Representation.Equiv.mk
    (LinearMap.GeneralLinearGroup.toLinearEquiv ((tau P).asGroupHom k)) ?_
  intro h
  apply LinearMap.ext
  intro v
  change tau P k ((Real.sqrt (KPJacquetOpenCell.d F ζ hζ w m hm h) : ℂ) •
    tau P (KPJacquetOpenCell.alpha F ζ hζ w h) v) =
      inducingScalar S.borel 0 (S.borel.torus h) •
        tau P (S.borel.weyl (S.borel.retract (S.borel.torus h))) (tau P k v)
  rw [scalar_weight F ζ hζ w m hm S, S.borel.retract_torus, map_smul]
  congr 1
  have he := congrArg (fun t => tau P t v) (weyl_comparison F ζ hζ w S h)
  simpa only [map_mul, Module.End.mul_apply] using he

 def closedWeightEquiv :
    (KPJacquetOrdinaryCell.closedWeight F ζ hζ w m hm (tau P)).Equiv
      (factorPlus S.borel P) := by
  refine Representation.Equiv.mk (LinearEquiv.refl ℂ _) ?_
  intro h
  apply LinearMap.ext
  intro v
  change (Real.sqrt (KPJacquetOpenCell.d F ζ hζ w m hm h) : ℂ) • tau P h v =
    inducingScalar S.borel 0 (S.borel.torus h) •
      tau P (S.borel.retract (S.borel.torus h)) v
  rw [scalar_weight F ζ hζ w m hm S, S.borel.retract_torus]

end WeightAdapters

set_option synthInstance.maxHeartbeats 100000 in
theorem independent_plus_jacquet_short_exact (P : Polarization S.heisenberg) : by
    letI : AddCommGroup (sectionSpace S.borel P .plus 0) := inferInstance
    exact ∃ (i : (factorMinus S.borel P).IntertwiningMap
        (jacquetRepresentation S.borel (IPlus S.borel P)))
      (p : (jacquetRepresentation S.borel (IPlus S.borel P)).IntertwiningMap
        (factorPlus S.borel P)),
      Function.Injective i ∧ Function.Surjective p ∧ Function.Exact i p := by
  letI : FiniteDimensional ℂ (InducedModule P) := tau_moduleFinite S.heisenberg P
  let eb := (Module.finBasis ℂ (InducedModule P)).equivFun
  letI : NormedAddCommGroup (InducedModule P) :=
    NormedAddCommGroup.induced _ _ eb eb.injective
  letI : NormedSpace ℂ (InducedModule P) := NormedSpace.induced ℂ _ _ eb
  let m := KPAdelicCoverRestrictedProduct.depth F ζ hζ q
  have hm : KPLocalChartTopology.MatrixChartDepth F q m :=
    KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q
  have hs := raw_smooth F ζ hζ q m hm S P
  let μ : Measure (LocalField F q) := Measure.addHaar
  obtain ⟨e⟩ := raw_principal_series_equiv_core F ζ hζ q m hm S P .plus
  let E := raw_jacquet_equiv F ζ hζ q S
    (V := sectionSpace S.borel P .plus 0)
    (W := KPLocalSmoothRepresentation.PrincipalSeries F ζ hζ q m
      (KPLocalInductionJacquetReciprocity.borelRetraction F ζ hζ q) (tau P))
    (ρ := IPlus S.borel P)
    (σ := KPLocalInductionJacquetReciprocity.inducedAction F ζ hζ q m hm (tau P)) e
  let O := openWeightEquiv F ζ hζ q m hm S P
  let C := closedWeightEquiv F ζ hζ q m hm S P
  let i₀ : (KPJacquetOrdinaryCell.openWeight F ζ hζ q m hm (tau P)).IntertwiningMap
      (KPJacquetOrdinaryCell.torusAction F ζ hζ q m hm (tau P)) :=
    { toLinearMap := KPJacquetOrdinaryCell.openInjection F ζ hζ q m hm (tau P) hs μ
      isIntertwining' := by
        intro h
        apply LinearMap.ext
        intro v
        exact (KPJacquetOrdinaryCell.ordinary_cell_short_exact F ζ hζ q m hm (tau P) hs μ).2.2.2.1 h v }
  let p₀ : (KPJacquetOrdinaryCell.torusAction F ζ hζ q m hm (tau P)).IntertwiningMap
      (KPJacquetOrdinaryCell.closedWeight F ζ hζ q m hm (tau P)) :=
    { toLinearMap := KPJacquetOrdinaryCell.closedProjection F ζ hζ q m hm (tau P)
      isIntertwining' := by
        intro h
        apply LinearMap.ext
        intro v
        exact (KPJacquetOrdinaryCell.ordinary_cell_short_exact F ζ hζ q m hm (tau P) hs μ).2.2.2.2 h v }
  let i := E.symm.toIntertwiningMap.comp (i₀.comp O.symm.toIntertwiningMap)
  let p := C.toIntertwiningMap.comp (p₀.comp E.toIntertwiningMap)
  obtain ⟨hi, hex, hp, _, _⟩ :=
    KPJacquetOrdinaryCell.ordinary_cell_short_exact F ζ hζ q m hm (tau P) hs μ
  refine ⟨i, p, ?_, ?_, ?_⟩
  · exact E.symm.injective.comp (hi.comp O.symm.injective)
  · exact C.surjective.comp (hp.comp E.surjective)
  · intro x
    change C (p₀ (E x)) = 0 ↔ ∃ v, E.symm (i₀ (O.symm v)) = x
    constructor
    · intro hx
      have hx₀ : p₀ (E x) = 0 := C.injective (by simpa using hx)
      have hmem : E x ∈ LinearMap.range i₀.toLinearMap := by
        rw [hex]
        exact hx₀
      obtain ⟨v, hv⟩ := hmem
      refine ⟨O v, ?_⟩
      rw [O.symm_apply_apply]
      exact (congrArg E.symm hv).trans (E.symm_apply_apply x)
    · rintro ⟨v, rfl⟩
      have hmem : i₀ (O.symm v) ∈ LinearMap.ker p₀.toLinearMap := by
        rw [← hex]
        exact ⟨O.symm v, rfl⟩
      change p₀ (i₀ (O.symm v)) = 0 at hmem
      simp only [E.apply_symm_apply, hmem, map_zero]

end
end DedekindZetaZeroFree.KPExceptionalRaw.FiniteSource.ImagesIrreducibilitySteps.PlusLengthSteps

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.UnramifiedCompactFixedSections
section







open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPExceptionalRaw.FiniteSource.GoodSphericalVector
open KPLocalPrincipalSeries KPLocalStoneVonNeumann
noncomputable section
set_option autoImplicit false
variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (q : HeightOneSpectrum (𝓞 F))
variable (S : RawFiniteInducingData F ζ hζ q)

def actual_split_compact_level
    (ht : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3) :
    CompactOpenLevel (ActualCover F ζ hζ q) := by
  let m := KPAdelicCoverRestrictedProduct.depth F ζ hζ q
  have hm := KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q
  letI := KPLocalChartTopology.translatedTopology F ζ hζ q m
  letI := (KPLocalChartTopology.finite_topological_group F ζ hζ q m hm).2.2
  let k := KPGoodCompactSplitting.kStar F ζ hζ q ht
  let p := KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
  have hk : IsCompact (Set.range k) :=
    KPGoodCompactSplitting.kStar_compact_image F ζ hζ q ht m hm
  have ho : IsOpen (Set.range k) :=
    KPGoodCompactSplitting.kStar_open_image F ζ hζ q ht m hm
  have hq : Continuous p := QuotientGroup.continuous_mk
  have hqo : IsOpenMap p := QuotientGroup.isOpenMap_coe
  have he : Set.range (p.comp k) = p '' Set.range k := by
    simp [MonoidHom.comp_apply, Set.range_comp]
  refine { toOpenSubgroup := {
    toSubgroup := (p.comp k).range
    isOpen' := ?_ }, isCompact := ?_ }
  · change IsOpen (Set.range (p.comp k))
    rw [he]
    exact hqo _ ho
  · change IsCompact (Set.range (p.comp k))
    rw [he]
    exact hk.image hq

@[simp] theorem actual_split_compact_level_subgroup
    (ht : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3) :
    ((actual_split_compact_level F ζ hζ q ht).toOpenSubgroup :
      Subgroup (ActualCover F ζ hζ q)) =
      (((KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)).comp
        (KPGoodCompactSplitting.kStar F ζ hζ q ht)).range) := rfl

theorem actual_split_compact_factor (ht : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (g : ActualCover F ζ hζ q) :
    ∃ b : S.borel.B, ∃ k : (actual_split_compact_level F ζ hζ q ht).toOpenSubgroup,
      g = (b : ActualCover F ζ hζ q) * (k : ActualCover F ζ hζ q) := by
  letI : Group (KPPGLLocalCover.LocalPGL2 F (Sum.inr q)) :=
    @QuotientGroup.Quotient.group _ _ (KPPGLLocalCover.scalarSubgroup F (Sum.inr q))
      (KPPGLLocalCover.scalarSubgroup_normal F (Sum.inr q))
  obtain ⟨G, hG⟩ := QuotientGroup.mk_surjective
    (KPPGLLocalCover.projection F ζ hζ (Sum.inr q) g)
  obtain ⟨r, hr⟩ := ActualFiniteBorel.IwasawaProof.triangularize F q G
  let K := ((KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)).comp
    (KPGoodCompactSplitting.kStar F ζ hζ q ht)) r⁻¹
  have hkmem : K ∈ (actual_split_compact_level F ζ hζ q ht).toOpenSubgroup := ⟨r⁻¹, rfl⟩
  have hb : g * K⁻¹ ∈ S.borel.B := by
    rw [S.borel_eq]
    change KPLocalSmoothRepresentation.projection F ζ hζ q (g * K⁻¹) ∈
      KPRankOneInduction.upperBorel F q
    refine ⟨G * KPTameCompact.inclusion F q r, ?_, hr⟩
    change Matrix.ProjGenLinGroup.mk (G * KPTameCompact.inclusion F q r) =
      KPLocalSmoothRepresentation.ordinaryPGLMap F q
        (KPPGLLocalCover.projection F ζ hζ (Sum.inr q) (g * K⁻¹))
    rw [(KPPGLLocalCover.projection F ζ hζ (Sum.inr q)).map_mul,
      (KPPGLLocalCover.projection F ζ hζ (Sum.inr q)).map_inv, ← hG]
    change _ = KPLocalSmoothRepresentation.ordinaryPGLMap F q
      (KPPGLLocalCover.baseQuotient F (Sum.inr q) G *
        (KPPGLLocalCover.baseQuotient F (Sum.inr q)
          (KPTameCompact.inclusion F q r⁻¹))⁻¹)
    rw [map_mul, map_inv, map_inv, inv_inv]
    rfl
  refine ⟨⟨g * K⁻¹, hb⟩, ⟨K, hkmem⟩, ?_⟩
  simp

 abbrev rawSplit
    (ht : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3) :=
  (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)).comp
    (KPGoodCompactSplitting.kStar F ζ hζ q ht)
 abbrev rawCompact
    (ht : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3) :=
  (rawSplit F ζ hζ q ht).range

theorem actual_split_compact_retract
    (ht : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (b : S.borel.B)
    (hb : b.val ∈ (actual_split_compact_level F ζ hζ q ht).toOpenSubgroup) :
    S.borel.retract b ∈
      (((KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)).comp
        (KPGoodCompactSplitting.kStar F ζ hζ q ht)).range).comap
          (Subgroup.subtype (actualTorus F ζ hζ q)) := by
  obtain ⟨k, hk⟩ := hb
  have hbB : b.val ∈ actualBorel F ζ hζ q := S.borel_eq ▸ b.property
  obtain ⟨A, hA, hA10⟩ := hbB
  have hp : Matrix.ProjGenLinGroup.mk (KPTameCompact.inclusion F q k) =
      KPLocalSmoothRepresentation.projection F ζ hζ q b.val := by
    rw [← hk]; rfl
  obtain ⟨u, he⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp (hp.trans hA.symm)
  have hz : (KPTameCompact.inclusion F q k) 1 0 = 0 := by
    have he10 := congrArg (fun C : KPRankOneInduction.GL2 F q => C 1 0) he
    simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply,
      Fin.reduceEq, if_true, if_false, mul_zero, zero_add, add_zero, hA10] at he10
    exact (mul_eq_zero.mp he10).resolve_right u.ne_zero
  have hki : k 1 0 = 0 := by
    apply Subtype.ext
    simpa [KPTameCompact.inclusion, KPLocalCube.integerInclusion,
      Matrix.GeneralLinearGroup.map_apply] using hz
  have hdet : IsUnit (k 0 0 * k 1 1) := by
    simpa [Matrix.det_fin_two, hki] using k.det.isUnit
  let a : (KPTameCompact.O F q)ˣ := (isUnit_of_mul_isUnit_left hdet).unit
  have ha : (a : KPTameCompact.O F q) = k 0 0 := (isUnit_of_mul_isUnit_left hdet).unit_spec
  let t : KPTameCompact.O F q := - (a⁻¹ : (KPTameCompact.O F q)ˣ) * k 0 1
  let d := k * KPStandardLocalRootLifts.integralN F q t
  have hd10 : (KPTameCompact.inclusion F q d) 1 0 = 0 := by
    simp [d, map_mul, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two, KPStandardLocalRootLifts.integralN, KPTameCompact.inclusion,
      KPLocalCube.integerInclusion, Matrix.GeneralLinearGroup.map_apply, hki]
  have hd01 : (KPTameCompact.inclusion F q d) 0 1 = 0 := by
    have hai : k 0 0 * ((a⁻¹ : (KPTameCompact.O F q)ˣ) : KPTameCompact.O F q) = 1 := by
      rw [← ha]; exact Units.mul_inv a
    have hdt : k 0 0 * t + k 0 1 = 0 := by
      dsimp [t]
      rw [← mul_assoc, mul_neg, hai]
      simp
    change ((KPTameCompact.O F q).subtype ((d 0 1))) = 0
    rw [show d 0 1 = 0 by
      simpa [d, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        KPStandardLocalRootLifts.integralN] using hdt]
    rfl
  let D := rawSplit F ζ hζ q ht d
  have hD : D ∈ actualTorus F ζ hζ q := by
    exact ⟨KPTameCompact.inclusion F q d, rfl, hd10, hd01⟩
  let j : actualTorus F ζ hζ q := ⟨D, hD⟩
  have hn : (S.borel.upperRoot (Multiplicative.ofAdd (t : LocalField F q)) :
      ActualCover F ζ hζ q) = rawSplit F ζ hζ q ht
        (KPStandardLocalRootLifts.integralN F q t) := by
    rw [(S.openCell S.polarization).upper_eq]
    change KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
      (KPStandardLocalRootLifts.N F ζ hζ (Sum.inr q) (t : LocalField F q)) = _
    rw [KPStandardLocalRootLifts.N_eq_compact F ζ hζ q ht t]
    rfl
  have hbj : b * S.borel.upperRoot (Multiplicative.ofAdd (t : LocalField F q)) =
      S.borel.torus j := by
    apply Subtype.ext
    rw [S.torus_full]
    change b.val * _ = D
    rw [hn, ← hk]
    exact (rawSplit F ζ hζ q ht).map_mul _ _ |>.symm
  have hr : S.borel.retract b = j := by
    have h := congrArg S.borel.retract hbj
    simpa only [map_mul, S.borel.retract_upperRoot, mul_one,
      S.borel.retract_torus] using h
  change (S.borel.retract b : ActualCover F ζ hζ q) ∈ rawCompact F ζ hζ q ht
  rw [hr]
  exact ⟨d, rfl⟩

private lemma raw_split_projection (g : ActualCover F ζ hζ q) :
    S.borel.projection g = KPLocalSmoothRepresentation.projection F ζ hζ q g := by
  obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective g
  exact (S.openCell S.polarization).projection_eq r

private lemma raw_split_ratio (b : S.borel.B) :
    S.borel.coordinate (S.borel.retract b) =
      KPRankOneInduction.borelRatio F q
        ⟨KPLocalSmoothRepresentation.projection F ζ hζ q b.val,
          show b.val ∈ actualBorel F ζ hζ q from S.borel_eq ▸ b.property⟩ := by
  obtain ⟨x, hx⟩ := S.borel.borel_decomposition b
  let y := S.borel.coordinate (S.borel.retract b)
  let G := KubotaRankTwo.d (LocalField F q) y 1 *
    KubotaRankTwo.n (LocalField F q) (Multiplicative.toAdd x)
  have hG : Matrix.ProjGenLinGroup.mk G =
      KPLocalSmoothRepresentation.projection F ζ hζ q b.val := by
    rw [← raw_split_projection F ζ hζ q S]
    have hp := congrArg (fun c : S.borel.B => S.borel.projection c.val) hx
    simpa only [G, y, Subgroup.coe_mul, map_mul, S.borel.torus_projection,
      S.borel.upperRoot_projection] using hp.symm
  have h10 : G 1 0 = 0 := by
    simp [G, KubotaRankTwo.d, KubotaRankTwo.n, Matrix.GeneralLinearGroup.coe_mul,
      Matrix.mul_apply, Fin.sum_univ_two]
  apply Units.ext
  symm
  rw [KPRankOneInduction.borelRatio_eq F q _ G hG h10]
  simp [G, KubotaRankTwo.d, KubotaRankTwo.n, Matrix.GeneralLinearGroup.coe_mul,
    Matrix.mul_apply, Fin.sum_univ_two, y]

private lemma raw_split_intersection_norm
    (ht : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (b : S.borel.B) (hb : b.val ∈ rawCompact F ζ hζ q ht) :
    localAbs (LocalField F q) (S.borel.coordinate (S.borel.retract b)) = 1 := by
  rw [raw_split_ratio F ζ hζ q S]
  have hbb : b.val ∈ actualBorel F ζ hζ q := S.borel_eq ▸ b.property
  have hc : b.val ∈ KPRankOneCartanGeometry.coveredK0 F ζ hζ q := by
    obtain ⟨k, hk⟩ := hb
    exact ⟨k, hk ▸ rfl⟩
  exact ActualFiniteBorel.IwasawaProof.covered_intersection F ζ hζ q ⟨b.val, hbb⟩ hc

theorem actual_split_compact_iwasawa
    (ht : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3) :
    ∃ I : IwasawaData S.borel,
      (I.compact.toOpenSubgroup : Subgroup (ActualCover F ζ hζ q)) =
        (((KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)).comp
          (KPGoodCompactSplitting.kStar F ζ hζ q ht)).range) := by
  classical
  let L := actual_split_compact_level F ζ hζ q ht
  have hex (g : ActualCover F ζ hζ q) :
      ∃ b : S.borel.B, ∃ k : L.toOpenSubgroup, g = b.val * k.val :=
    actual_split_compact_factor F ζ hζ q S ht g
  let bp (g : ActualCover F ζ hζ q) : S.borel.B :=
    if hg : g ∈ L.toOpenSubgroup then 1 else Classical.choose (hex g)
  let kp (g : ActualCover F ζ hζ q) : L.toOpenSubgroup :=
    if hg : g ∈ L.toOpenSubgroup then ⟨g, hg⟩
    else Classical.choose (Classical.choose_spec (hex g))
  refine ⟨{
    compact := L
    borelPart := bp
    compactPart := kp
    decomposition := ?_
    borelPart_compact := ?_
    compactPart_compact := ?_
    intersection_norm := ?_ }, rfl⟩
  · intro g
    by_cases hg : g ∈ L.toOpenSubgroup
    · simp [bp, kp, hg]
    · simpa [bp, kp, hg] using
        Classical.choose_spec (Classical.choose_spec (hex g))
  · intro k
    simp [bp, k.property]
  · intro k
    simp [kp, k.property]
  · intro b hb
    exact raw_split_intersection_norm F ζ hζ q S ht b hb

end
end DedekindZetaZeroFree.KPExceptionalRaw.FiniteSource.GoodSphericalVector

end
