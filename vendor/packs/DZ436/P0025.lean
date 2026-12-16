-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import ValuedFieldTheory.Valuation.AbsoluteValue.Extension
public import ValuedFieldTheory.Valuation.AbsoluteValue.Nonarchimedean
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import DZ436.P0023
public import Mathlib.RingTheory.Complex
public import DZ436.P0015
public import DZ436.P0017
public import Mathlib.RingTheory.Norm.Transitivity

@[expose] public section

-- Begin source: ValuedFieldTheory.Valuation.AbsoluteValue.SpectralExtension
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Spectral extensions of nonarchimedean absolute values

The spectral norm gives the unique extension of a complete nonarchimedean
absolute value to an algebraic field extension.
-/

noncomputable section

namespace AbsoluteValue

@[reducible]  def spectral_withAbsNontriviallyNormedField
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (hv : v.IsNontrivial) :
    NontriviallyNormedField (WithAbs v) :=
  NontriviallyNormedField.ofNormNeOne
    (by
      rcases hv with ⟨x, hx0, hx1⟩
      refine ⟨WithAbs.toAbs v x, ?_, ?_⟩
      · intro hx
        apply hx0
        simpa using congrArg (WithAbs.equiv v) hx
      · simpa [WithAbs.norm_eq_apply_ofAbs] using hx1)

/-- Algebraicity is transported across the canonical `WithAbs` base-field
equivalence. -/
 instance withAbsAlgebra_isAlgebraic
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (v : AbsoluteValue K ℝ) :
    Algebra.IsAlgebraic (WithAbs v) L := by
  exact Algebra.IsAlgebraic.tower_top
    (K := K) (L := WithAbs v) (A := L)

/-- The strong triangle inequality on the induced normed-field structure. -/
private theorem withAbs_isUltrametricDist
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : IsNonarchimedean (v : K → ℝ)) :
    IsUltrametricDist (WithAbs v) := by
  refine IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm ?_
  intro x y
  simpa [WithAbs.norm_eq_apply_ofAbs] using
    hnonarch (WithAbs.equiv v x) (WithAbs.equiv v y)

/-- existence branch: the spectral extension restricts to the
given absolute value on the base field. -/
private theorem spectral_spectralNorm_extends_base
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : AbsoluteValue K ℝ) (x : K) :
    _root_.spectralNorm (WithAbs v) L (algebraMap K L x) = v x := by
  let : Algebra.IsAlgebraic (WithAbs v) L :=
    withAbsAlgebra_isAlgebraic v
  simpa [WithAbs.algebraMap_left_apply, WithAbs.norm_eq_apply_ofAbs] using
    (_root_.spectralNorm_extends
      (K := WithAbs v) (L := L) ((WithAbs.equiv v).symm x))

/-- existence branch: the spectral extension satisfies the
strong triangle inequality in the nonarchimedean case. -/
 theorem spectral_spectralNorm_strong_triangle
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : AbsoluteValue K ℝ)
    (hnonarch : IsNonarchimedean (v : K → ℝ)) (x y : L) :
    _root_.spectralNorm (WithAbs v) L (x + y) ≤
      max (_root_.spectralNorm (WithAbs v) L x)
        (_root_.spectralNorm (WithAbs v) L y) := by
  let : IsUltrametricDist (WithAbs v) :=
    withAbs_isUltrametricDist v hnonarch
  let : Algebra.IsAlgebraic (WithAbs v) L :=
    withAbsAlgebra_isAlgebraic v
  exact _root_.isNonarchimedean_spectralNorm
    (K := WithAbs v) (L := L) x y

/-- existence branch: the spectral extension vanishes exactly
at zero. -/
 theorem spectral_spectralNorm_eq_zero_iff
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : AbsoluteValue K ℝ) (x : L) :
    _root_.spectralNorm (WithAbs v) L x = 0 ↔ x = 0 := by
  let : Algebra.IsAlgebraic (WithAbs v) L :=
    withAbsAlgebra_isAlgebraic v
  constructor
  · intro hx
    exact _root_.eq_zero_of_map_spectralNorm_eq_zero
      (K := WithAbs v) (L := L) hx
      (Algebra.IsAlgebraic.isAlgebraic x)
  · intro hx
    rw [hx]
    exact _root_.spectralNorm_zero (K := WithAbs v) (L := L)

/-- existence branch: multiplicativity of the spectral
extension over an algebraic extension. -/
 theorem spectral_spectralNorm_mul
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : CompleteSpace (WithAbs v))
    (hnonarch : IsNonarchimedean (v : K → ℝ))
    (hv : v.IsNontrivial) (x y : L) :
    _root_.spectralNorm (WithAbs v) L (x * y) =
      _root_.spectralNorm (WithAbs v) L x *
        _root_.spectralNorm (WithAbs v) L y := by
  let : NontriviallyNormedField (WithAbs v) :=
    spectral_withAbsNontriviallyNormedField v hv
  let : Algebra (WithAbs v) L :=
    WithAbs.algebraLeft L v
  let : CompleteSpace (WithAbs v) :=
    hcomplete
  let : IsUltrametricDist (WithAbs v) :=
    withAbs_isUltrametricDist v hnonarch
  let : Algebra.IsAlgebraic (WithAbs v) L :=
    withAbsAlgebra_isAlgebraic v
  simpa [_root_.spectralAlgNorm_def] using
    (_root_.spectralAlgNorm_mul (K := WithAbs v) (L := L) x y)

/-- existence branch: the spectral norm, bundled as the unique
nonarchimedean absolute-value extension of the complete base valuation. -/
noncomputable def spectralExtension
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : CompleteSpace (WithAbs v))
    (hnonarch : IsNonarchimedean (v : K → ℝ))
    (hv : v.IsNontrivial) : AbsoluteValue L ℝ where
  toFun := _root_.spectralNorm (WithAbs v) L
  map_mul' x y :=
    spectral_spectralNorm_mul (K := K) (L := L)
      v hcomplete hnonarch hv x y
  nonneg' x := _root_.spectralNorm_nonneg (K := WithAbs v) (L := L) x
  eq_zero' x := spectral_spectralNorm_eq_zero_iff (K := K) (L := L) v x
  add_le' x y := by
    have hstrong :=
      spectral_spectralNorm_strong_triangle v hnonarch x y
    have hx_nonneg :
        0 ≤ _root_.spectralNorm (WithAbs v) L x :=
      _root_.spectralNorm_nonneg (K := WithAbs v) (L := L) x
    have hy_nonneg :
        0 ≤ _root_.spectralNorm (WithAbs v) L y :=
      _root_.spectralNorm_nonneg (K := WithAbs v) (L := L) y
    exact hstrong.trans
      (max_le
        (le_add_of_nonneg_right hy_nonneg)
        (le_add_of_nonneg_left hx_nonneg))

/-- The absolute-value extension constructed is
nonarchimedean. -/
theorem spectralExtension_isNonarchimedean
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : CompleteSpace (WithAbs v))
    (hnonarch : IsNonarchimedean (v : K → ℝ))
    (hv : v.IsNontrivial) :
    IsNonarchimedean
      (spectralExtension (K := K) (L := L)
        v hcomplete hnonarch hv : L → ℝ) := by
  intro x y
  simpa [spectralExtension] using
    spectral_spectralNorm_strong_triangle v hnonarch x y

/-- The absolute-value extension constructed restricts to
the given base valuation. -/
theorem spectralExtension_extends
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : CompleteSpace (WithAbs v))
    (hnonarch : IsNonarchimedean (v : K → ℝ))
    (hv : v.IsNontrivial) :
    Extends v (spectralExtension (K := K) (L := L)
      v hcomplete hnonarch hv) :=
  spectral_spectralNorm_extends_base v

/-- Pointwise uniqueness of the spectral norm among extending absolute values. -/
private theorem spectral_unique_spectralNorm
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : CompleteSpace (WithAbs v))
    (hnonarch : IsNonarchimedean (v : K → ℝ))
    (hv : v.IsNontrivial)
    (w : AbsoluteValue L ℝ)
    (hw_ext : Extends v w)
    (x : L) :
    w x = _root_.spectralNorm (WithAbs v) L x := by
  let : NontriviallyNormedField (WithAbs v) :=
    spectral_withAbsNontriviallyNormedField v hv
  let : Algebra (WithAbs v) L :=
    WithAbs.algebraLeft L v
  let : CompleteSpace (WithAbs v) :=
    hcomplete
  let : IsUltrametricDist (WithAbs v) :=
    withAbs_isUltrametricDist v hnonarch
  let : Algebra.IsAlgebraic (WithAbs v) L :=
    withAbsAlgebra_isAlgebraic v
  refine _root_.spectralNorm_unique_field_norm_ext
    (K := WithAbs v) (L := L) (f := w) ?_ x
  intro a
  rw [WithAbs.algebraMap_left_apply, hw_ext]
  exact (WithAbs.norm_eq_apply_ofAbs v a).symm

/-- nonarchimedean complete branch: uniqueness of the
absolute-value extension, stated as equality with the constructed extension. -/
theorem eq_spectralExtension_of_extends
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : CompleteSpace (WithAbs v))
    (hnonarch : IsNonarchimedean (v : K → ℝ))
    (hv : v.IsNontrivial)
    (w : AbsoluteValue L ℝ)
    (hw_ext : Extends v w) :
    w = spectralExtension (K := K) (L := L)
      v hcomplete hnonarch hv := by
  ext x
  exact spectral_unique_spectralNorm
    v hcomplete hnonarch hv w hw_ext x


end AbsoluteValue

end

end

-- Begin source: ValuedFieldTheory.Valuation.AbsoluteValue.AlgebraicExtension.Core
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# Unique extension to algebraic field extensions

A nontrivial real-valued absolute value on a complete field extends uniquely to
every algebraic field extension. Both the archimedean and nonarchimedean
branches are included.
-/

noncomputable section

namespace AbsoluteValue

 abbrev algebraicExtension_standardRealAbsoluteValue : AbsoluteValue ℝ ℝ :=
  NormedField.toAbsoluteValue ℝ

/-- archimedean standard branch: the usual absolute value on
`ℂ`. -/
 abbrev algebraicExtension_standardComplexAbsoluteValue : AbsoluteValue ℂ ℝ :=
  NormedField.toAbsoluteValue ℂ

/-- If `0 < s ≤ 1`, the `s`-power of a real-valued absolute value is again a
real-valued absolute value.  This is the exponent transport needed for the
archimedean branch after Ostrowski's theorem. -/
noncomputable def rpow
    {F : Type*} [Field F] (v : AbsoluteValue F ℝ)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) : AbsoluteValue F ℝ where
  toFun x := v x ^ s
  map_mul' x y := by
    rw [v.map_mul, Real.mul_rpow (v.nonneg x) (v.nonneg y)]
  nonneg' x := Real.rpow_nonneg (v.nonneg x) s
  eq_zero' x := by
    rw [Real.rpow_eq_zero (v.nonneg x) hs0.ne']
    exact v.eq_zero
  add_le' x y := by
    calc
      v (x + y) ^ s ≤ (v x + v y) ^ s :=
        Real.rpow_le_rpow (v.nonneg _) (v.add_le x y) hs0.le
      _ ≤ v x ^ s + v y ^ s :=
        Real.rpow_add_le_add_rpow (v.nonneg x) (v.nonneg y) hs0.le hs1

/-- Raising an absolute value to a real power evaluates by real exponentiation. -/
@[simp]
theorem rpow_apply
    {F : Type*} [Field F] (v : AbsoluteValue F ℝ)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) (x : F) :
    rpow v s hs0 hs1 x = v x ^ s :=
  rfl

/-- A positive real power of a nonarchimedean absolute value is again an
absolute value.

Unlike `AbsoluteValue.rpow`, no upper bound on the exponent is needed here:
the ultrametric inequality is preserved by every strictly increasing positive
power.  This is the normalization operation for a nonarchimedean valuation
class. -/
noncomputable def nonarchimedeanRpow
    {F : Type*} [Field F] (v : AbsoluteValue F ℝ)
    (hv : IsNonarchimedean (v : F → ℝ))
    (s : ℝ) (hs : 0 < s) : AbsoluteValue F ℝ where
  toFun x := v x ^ s
  map_mul' x y := by
    rw [v.map_mul, Real.mul_rpow (v.nonneg x) (v.nonneg y)]
  nonneg' x := Real.rpow_nonneg (v.nonneg x) s
  eq_zero' x := by
    rw [Real.rpow_eq_zero (v.nonneg x) hs.ne']
    exact v.eq_zero
  add_le' x y := by
    rcases le_total (v x) (v y) with hxy | hyx
    · calc
        v (x + y) ^ s ≤ v y ^ s := by
          apply Real.rpow_le_rpow (v.nonneg _)
          · simpa [max_eq_right hxy] using hv x y
          · exact hs.le
        _ ≤ v x ^ s + v y ^ s :=
          le_add_of_nonneg_left (Real.rpow_nonneg (v.nonneg x) s)
    · calc
        v (x + y) ^ s ≤ v x ^ s := by
          apply Real.rpow_le_rpow (v.nonneg _)
          · simpa [max_eq_left hyx] using hv x y
          · exact hs.le
        _ ≤ v x ^ s + v y ^ s :=
          le_add_of_nonneg_right (Real.rpow_nonneg (v.nonneg y) s)

@[simp]
theorem nonarchimedeanRpow_apply
    {F : Type*} [Field F] (v : AbsoluteValue F ℝ)
    (hv : IsNonarchimedean (v : F → ℝ))
    (s : ℝ) (hs : 0 < s) (x : F) :
    nonarchimedeanRpow v hv s hs x = v x ^ s :=
  rfl

/-- Positive-power normalization does not change the underlying
nonarchimedean valuation class. -/
theorem isEquiv_nonarchimedeanRpow
    {F : Type*} [Field F] (v : AbsoluteValue F ℝ)
    (hv : IsNonarchimedean (v : F → ℝ))
    (s : ℝ) (hs : 0 < s) :
    v.IsEquiv (nonarchimedeanRpow v hv s hs) := by
  rw [AbsoluteValue.isEquiv_iff_exists_rpow_eq]
  exact ⟨s, hs, rfl⟩

/-- The usual complex absolute value restricts to the usual real absolute value. -/
 theorem algebraicExtension_standardComplexAbsoluteValue_extends_standardReal
    (x : ℝ) :
    algebraicExtension_standardComplexAbsoluteValue (algebraMap ℝ ℂ x) =
      algebraicExtension_standardRealAbsoluteValue x := by
  change ‖(algebraMap ℝ ℂ x)‖ = ‖x‖
  simp

/-- Pull back an absolute value along a `K`-algebra equivalence.  This is the
transport step used after the archimedean classification identifies a complete
archimedean field with `ℝ` or `ℂ`. -/
noncomputable def compAlgEquiv
    {K L E : Type*} [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra K E] (e : L ≃ₐ[K] E)
    (w : AbsoluteValue E ℝ) : AbsoluteValue L ℝ :=
  w.comp (f := e.toRingHom) e.injective

/-- Composition with an algebra equivalence evaluates the absolute value after transport. -/
@[simp]
theorem compAlgEquiv_apply
    {K L E : Type*} [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra K E] (e : L ≃ₐ[K] E)
    (w : AbsoluteValue E ℝ) (x : L) :
    compAlgEquiv e w x = w (e x) :=
  rfl

/-- Transporting an extending absolute value along an algebra equivalence preserves extension. -/
@[simp]
theorem compAlgEquiv_extends_apply
    {K L E : Type*} [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra K E] (e : L ≃ₐ[K] E)
    (w : AbsoluteValue E ℝ) (v : AbsoluteValue K ℝ)
    (hw : ∀ x : K, w (algebraMap K E x) = v x)
    (x : K) :
    compAlgEquiv e w (algebraMap K L x) =
      v x := by
  change w (e (algebraMap K L x)) = v x
  rw [AlgEquiv.commutes, hw]

/-- Pullback along an algebra equivalence preserves exact extension of the base value. -/
theorem compAlgEquiv_extends
    {K L E : Type*} [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra K E] (e : L ≃ₐ[K] E)
    (w : AbsoluteValue E ℝ) (v : AbsoluteValue K ℝ)
    (hw : Extends v w) :
    Extends v (compAlgEquiv e w) :=
  compAlgEquiv_extends_apply e w v hw

/-- Completeness is preserved when an absolute value is pulled back along an
algebra equivalence. -/
theorem compAlgEquiv_complete
    {K L E : Type*} [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra K E] (e : L ≃ₐ[K] E)
    (w : AbsoluteValue E ℝ)
    (hwcomplete : CompleteSpace (WithAbs w)) :
    CompleteSpace (WithAbs (compAlgEquiv e w)) := by
  let e' : WithAbs (compAlgEquiv e w) ≃ WithAbs w :=
    (WithAbs.congr (compAlgEquiv e w) w e.toRingEquiv).toEquiv
  have he' : Isometry e' := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm, dist_eq_norm]
    rw [WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs]
    dsimp only [e']
    rw [WithAbs.ofAbs_sub, WithAbs.ofAbs_sub]
    change w (e x.ofAbs - e y.ofAbs) =
      w (e (x.ofAbs - y.ofAbs))
    exact congrArg w (map_sub e x.ofAbs y.ofAbs).symm
  exact (completeSpace_congr he'.isUniformEmbedding).2 hwcomplete

 theorem algebraicExtension_real_algEquiv_real_unique_rpow_extension
    {L : Type*} [Field L] [Algebra ℝ L] (e : L ≃ₐ[ℝ] ℝ)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (w : AbsoluteValue L ℝ)
    (hw : ∀ x : ℝ, w (algebraMap ℝ L x) =
      algebraicExtension_standardRealAbsoluteValue x ^ s) :
    w = rpow
      (compAlgEquiv
        e algebraicExtension_standardRealAbsoluteValue)
      s hs0 hs1 := by
  ext x
  have hx : x = algebraMap ℝ L (e x) := by
    calc
      x = e.symm (e x) := by simp
      _ = algebraMap ℝ L (e x) := by
        simpa using (AlgEquiv.commutes e.symm (e x))
  rw [hx, hw]
  exact congrArg (fun t : ℝ => t ^ s)
    (compAlgEquiv_extends_apply e
      algebraicExtension_standardRealAbsoluteValue algebraicExtension_standardRealAbsoluteValue
      (fun x => rfl) (e x)).symm

/-- In the `ℂ` branch over `ℝ`, the `s`-power of the usual complex absolute
value is the unique extension of the `s`-power of the usual real absolute
value. -/
 theorem algebraicExtension_real_algEquiv_complex_unique_rpow_extension
    {L : Type*} [Field L] [Algebra ℝ L] (e : L ≃ₐ[ℝ] ℂ)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (w : AbsoluteValue L ℝ)
    (hw : ∀ x : ℝ, w (algebraMap ℝ L x) =
      algebraicExtension_standardRealAbsoluteValue x ^ s) :
    w = rpow
      (compAlgEquiv
        e algebraicExtension_standardComplexAbsoluteValue)
      s hs0 hs1 := by
  let e' : WithAbs w ≃ₐ[ℝ] ℂ :=
    (WithAbs.algEquiv ℝ w).trans e
  have hnorm :
      ∀ r : ℝ, ‖algebraMap ℝ (WithAbs w) r‖ = ‖r‖ ^ s := by
    intro r
    rw [WithAbs.norm_eq_apply_ofAbs, WithAbs.algebraMap_right_apply]
    change w (algebraMap ℝ L r) =
      algebraicExtension_standardRealAbsoluteValue r ^ s
    exact hw r
  ext x
  let y : WithAbs w := WithAbs.toAbs w x
  change w x = ‖e x‖ ^ s
  calc
    w x = ‖y‖ := by
      simp [y, WithAbs.norm_eq_apply_ofAbs]
    _ = ‖e'.symm (e' y)‖ := by simp
    _ = ‖e' y‖ ^ s :=
      AlgEquiv.norm_symm_apply_eq_norm_rpow
        (F := WithAbs w) (s := s) hs0 hnorm e' (e' y)
    _ = ‖e x‖ ^ s := by simp [y, e']

/-- Over `ℂ`, an absolute value extending the `s`-power of the usual complex
absolute value is the transported `s`-power. -/
 theorem algebraicExtension_complex_algEquiv_complex_unique_rpow_extension
    {L : Type*} [Field L] [Algebra ℂ L] (e : L ≃ₐ[ℂ] ℂ)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (w : AbsoluteValue L ℝ)
    (hw : ∀ z : ℂ, w (algebraMap ℂ L z) =
      algebraicExtension_standardComplexAbsoluteValue z ^ s) :
    w = rpow
      (compAlgEquiv
        e algebraicExtension_standardComplexAbsoluteValue)
      s hs0 hs1 := by
  ext x
  have hx : x = algebraMap ℂ L (e x) := by
    calc
      x = e.symm (e x) := by simp
      _ = algebraMap ℂ L (e x) := by
        simpa using (AlgEquiv.commutes e.symm (e x))
  rw [hx, hw]
  exact congrArg (fun t : ℝ => t ^ s)
    (compAlgEquiv_extends_apply e
      algebraicExtension_standardComplexAbsoluteValue algebraicExtension_standardComplexAbsoluteValue
      (fun z => rfl) (e x)).symm

/-- A chosen absolute-value extension together with its uniqueness property. -/
structure UniqueExtension
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (v : AbsoluteValue K ℝ) where
  /-- The chosen absolute value on the extension field. -/
  extension : AbsoluteValue L ℝ
  /-- The chosen absolute value restricts to the given base absolute value. -/
  isExtension : Extends v extension
  /-- Every extension of the base absolute value equals the chosen one. -/
  unique :
    ∀ w : AbsoluteValue L ℝ,
      Extends v w → w = extension

 noncomputable def algebraicExtension_realRpow
    {L : Type*} [Field L] [Algebra ℝ L] [Algebra.IsAlgebraic ℝ L]
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    UniqueExtension (K := ℝ) (L := L)
      (rpow
        algebraicExtension_standardRealAbsoluteValue s hs0 hs1) :=
  Classical.choice <| by
    rcases Real.nonempty_algEquiv_or L with hreal | hcomplex
    · rcases hreal with ⟨e⟩
      exact ⟨
        { extension :=
            rpow
              (compAlgEquiv
                e algebraicExtension_standardRealAbsoluteValue)
              s hs0 hs1
          isExtension := by
            intro x
            simp only [rpow_apply]
            rw [compAlgEquiv_extends_apply e
              algebraicExtension_standardRealAbsoluteValue
              algebraicExtension_standardRealAbsoluteValue (fun x => rfl) x]
          unique :=
            algebraicExtension_real_algEquiv_real_unique_rpow_extension
              e s hs0 hs1 }⟩
    · rcases hcomplex with ⟨e⟩
      exact ⟨
        { extension :=
            rpow
              (compAlgEquiv
                e algebraicExtension_standardComplexAbsoluteValue)
              s hs0 hs1
          isExtension := by
            intro x
            simp only [rpow_apply]
            rw [compAlgEquiv_extends_apply e
              algebraicExtension_standardComplexAbsoluteValue
              algebraicExtension_standardRealAbsoluteValue
              algebraicExtension_standardComplexAbsoluteValue_extends_standardReal x]
          unique :=
            algebraicExtension_real_algEquiv_complex_unique_rpow_extension
              e s hs0 hs1 }⟩

/-- archimedean `s`-power theorem over `ℂ`: every algebraic
extension of `ℂ` has a unique absolute value extending `|z|^s`, for
`0 < s ≤ 1`. -/
 noncomputable def algebraicExtension_complexRpow
    {L : Type*} [Field L] [Algebra ℂ L] [Algebra.IsAlgebraic ℂ L]
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    UniqueExtension (K := ℂ) (L := L)
      (rpow
        algebraicExtension_standardComplexAbsoluteValue s hs0 hs1) := by
  letI : Algebra.IsIntegral ℂ L := Algebra.IsAlgebraic.isIntegral
  let e0 : ℂ ≃ₐ[ℂ] L :=
    AlgEquiv.ofBijective (Algebra.ofId ℂ L)
      (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := L))
  let e : L ≃ₐ[ℂ] ℂ := e0.symm
  exact
    { extension :=
        rpow
          (compAlgEquiv
            e algebraicExtension_standardComplexAbsoluteValue)
          s hs0 hs1
      isExtension := by
        intro z
        simp only [rpow_apply]
        rw [compAlgEquiv_extends_apply e
          algebraicExtension_standardComplexAbsoluteValue
          algebraicExtension_standardComplexAbsoluteValue (fun z => rfl) z]
      unique :=
        algebraicExtension_complex_algEquiv_complex_unique_rpow_extension
          e s hs0 hs1 }

/-- Algebraicity is preserved under transport of the base field by a ring equivalence. -/
 theorem algebraicExtension_isAlgebraic_of_base_ringEquiv
    {K E L : Type*} [Field K] [Field E] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (σ : K ≃+* E) :
    letI : Algebra E K := RingHom.toAlgebra σ.symm.toRingHom
    letI : Algebra E L :=
      RingHom.toAlgebra ((algebraMap K L).comp σ.symm.toRingHom)
    Algebra.IsAlgebraic E L := by
  let : Algebra E K := RingHom.toAlgebra σ.symm.toRingHom
  let : Algebra E L :=
    RingHom.toAlgebra ((algebraMap K L).comp σ.symm.toRingHom)
  have : IsScalarTower E K L :=
    IsScalarTower.of_algebraMap_eq (fun r => by
      simp [RingHom.algebraMap_toAlgebra])
  let e : K ≃ₐ[E] E := AlgEquiv.ofRingEquiv (f := σ) (by
    intro r
    simp [RingHom.algebraMap_toAlgebra])
  have : Algebra.IsAlgebraic E K := e.symm.isAlgebraic
  exact Algebra.IsAlgebraic.trans E K L

/-- Transport a unique algebraic absolute-value extension after replacing the
base field by a ring-equivalent field; the top algebra structure is
transported along the same equivalence. -/
 noncomputable def algebraicExtension_baseRingEquiv
    {K E L : Type*} [Field K] [Field E] [Field L] [Algebra K L]
    (σ : K ≃+* E) (vK : AbsoluteValue K ℝ) (vE : AbsoluteValue E ℝ)
    (hvσ : ∀ x : K, vE (σ x) = vK x)
    (R :
      letI : Algebra E L :=
        RingHom.toAlgebra ((algebraMap K L).comp σ.symm.toRingHom)
      UniqueExtension (K := E) (L := L) vE) :
    UniqueExtension (K := K) (L := L) vK := by
  letI : Algebra E L :=
    RingHom.toAlgebra ((algebraMap K L).comp σ.symm.toRingHom)
  exact
    { extension := R.extension
      isExtension := by
        intro x
        have hbase := R.isExtension (σ x)
        have hmap :
            algebraMap E L (σ x) = algebraMap K L x := by
          simp [RingHom.algebraMap_toAlgebra]
        calc
          R.extension (algebraMap K L x)
              = R.extension (algebraMap E L (σ x)) := by rw [hmap]
          _ = vE (σ x) := hbase
          _ = vK x := hvσ x
      unique := by
        intro w hw
        apply R.unique w
        intro z
        have hmap :
            algebraMap E L z = algebraMap K L (σ.symm z) := by
          simp [RingHom.algebraMap_toAlgebra]
        calc
          w (algebraMap E L z)
              = w (algebraMap K L (σ.symm z)) := by rw [hmap]
          _ = vK (σ.symm z) := hw (σ.symm z)
          _ = vE z := by
            simpa using (hvσ (σ.symm z)).symm }

/-- The archimedean branch of the unique algebraic-extension construction. -/
 noncomputable def algebraicExtension_archimedean
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : CompleteSpace (WithAbs v))
    (harch : ¬ IsNonarchimedean (v : K → ℝ)) :
    UniqueExtension (K := K) (L := L) v :=
  Classical.choice <| by
  classical
  let : CharZero K := AbsoluteValue.charZero_of_not_isNonarchimedean v harch
  rcases AbsoluteValue.ostrowski_of_complete v hcomplete harch with
    ⟨s, hs0, hs1, hbranch⟩
  rcases hbranch with hreal | hcomplex
  · rcases hreal with ⟨σ, hσ⟩
    let : Algebra ℝ K := RingHom.toAlgebra σ.symm.toRingHom
    let : Algebra ℝ L :=
      RingHom.toAlgebra ((algebraMap K L).comp σ.symm.toRingHom)
    have : Algebra.IsAlgebraic ℝ L :=
      algebraicExtension_isAlgebraic_of_base_ringEquiv (K := K) (E := ℝ)
        (L := L) σ
    let R :=
      algebraicExtension_realRpow
        (L := L) s hs0 hs1
    exact ⟨
      algebraicExtension_baseRingEquiv
        (K := K) (E := ℝ) (L := L) σ v
        (rpow
          algebraicExtension_standardRealAbsoluteValue s hs0 hs1)
        (fun x => (hσ x).symm) R⟩
  · rcases hcomplex with ⟨σ, hσ⟩
    let : Algebra ℂ K := RingHom.toAlgebra σ.symm.toRingHom
    let : Algebra ℂ L :=
      RingHom.toAlgebra ((algebraMap K L).comp σ.symm.toRingHom)
    have : Algebra.IsAlgebraic ℂ L :=
      algebraicExtension_isAlgebraic_of_base_ringEquiv (K := K) (E := ℂ)
        (L := L) σ
    let R :=
      algebraicExtension_complexRpow
        (L := L) s hs0 hs1
    exact ⟨
      algebraicExtension_baseRingEquiv
        (K := K) (E := ℂ) (L := L) σ v
        (rpow
          algebraicExtension_standardComplexAbsoluteValue s hs0 hs1)
        (fun x => (hσ x).symm) R⟩

/-- nonarchimedean algebraic-extension theorem:
existence and uniqueness of the extension over any algebraic extension. -/
 noncomputable def algebraicExtension_nonarchimedean
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : CompleteSpace (WithAbs v))
    (hnonarch : IsNonarchimedean (v : K → ℝ))
    (hv : v.IsNontrivial) :
    UniqueExtension (K := K) (L := L) v where
  extension :=
    spectralExtension (K := K) (L := L)
      v hcomplete hnonarch hv
  isExtension :=
    spectralExtension_extends
      (K := K) (L := L) v hcomplete hnonarch hv
  unique :=
    eq_spectralExtension_of_extends
      (K := K) (L := L) v hcomplete hnonarch hv

/-- algebraic-extension theorem for the nontrivial
valuations: a complete valued field has a unique absolute-value extension to
every algebraic extension.  The proof splits into the archimedean branch above
and the nonarchimedean spectral branch. -/
noncomputable def uniqueAlgebraicExtension
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : CompleteSpace (WithAbs v))
    (hv : v.IsNontrivial) :
    UniqueExtension (K := K) (L := L) v := by
  by_cases hnonarch : IsNonarchimedean (v : K → ℝ)
  · exact algebraicExtension_nonarchimedean
      v hcomplete hnonarch hv
  · exact algebraicExtension_archimedean
      v hcomplete hnonarch


/-- Existence and uniqueness as a unique-existence statement. -/
theorem existsUnique_extends_of_isAlgebraic
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : CompleteSpace (WithAbs v))
    (hv : v.IsNontrivial) :
    ∃! w : AbsoluteValue L ℝ, Extends v w := by
  let R := uniqueAlgebraicExtension (K := K) (L := L) v hcomplete hv
  exact ⟨R.extension, R.isExtension, fun w hw => R.unique w hw⟩

end AbsoluteValue

end

end

-- Begin source: ValuedFieldTheory.Valuation.AbsoluteValue.AlgebraicExtension.UniqueExtensionCoefficients
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# the nonarchimedean valuation construction, the irreducible coefficient estimate: the coefficient norm of an irreducible polynomial

The unique nonarchimedean extension to a splitting field is invariant under
all ground-field automorphisms.  Normality of a splitting field therefore
forces all conjugate roots of an irreducible polynomial to have one common
absolute value.  Vieta's factorization and the strong triangle inequality
then bound every coefficient by the larger endpoint coefficient.
-/

noncomputable section

open Polynomial

namespace AlgebraicNumberTheory
namespace Valuations

/-- The hypothesis that `w` is the unique nonarchimedean exact
extension of `v` to `L`. -/
def IsUniqueNonarchimedeanAbsoluteValueExtension
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (v : AbsoluteValue K ℝ) (w : AbsoluteValue L ℝ) : Prop :=
  LubinTate.Valuations.NonarchimedeanAbsoluteValue w ∧ AbsoluteValue.Extends v w ∧
    ∀ u : AbsoluteValue L ℝ,
      LubinTate.Valuations.NonarchimedeanAbsoluteValue u → AbsoluteValue.Extends v u → u = w

/-- Uniqueness of the nonarchimedean extension makes it invariant under every
ground-field automorphism of the splitting field. -/
theorem uniqueNonarchimedeanAbsoluteValueExtension_map_algEquiv_eq
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    {v : AbsoluteValue K ℝ} {w : AbsoluteValue L ℝ}
    (huniq : IsUniqueNonarchimedeanAbsoluteValueExtension v w)
    (σ : L ≃ₐ[K] L) (x : L) :
    w (σ x) = w x := by
  let u : AbsoluteValue L ℝ := w.comp (f := σ.toRingHom) σ.injective
  have hu_nonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue u := by
    rcases huniq.1 with ⟨C, hC⟩
    refine ⟨C, ?_⟩
    intro n
    change w (σ (n : L)) ≤ C
    simpa using hC n
  have hu_extends : AbsoluteValue.Extends v u := by
    intro a
    change w (σ (algebraMap K L a)) = v a
    rw [σ.commutes]
    exact huniq.2.1 a
  have hueq : u = w := huniq.2.2 u hu_nonarch hu_extends
  exact congrArg (fun z : AbsoluteValue L ℝ => z x) hueq

/-- In a normal extension, roots of one irreducible ground-field polynomial
have equal absolute value under the unique extension. -/
theorem uniqueNonarchimedeanAbsoluteValueExtension_eq_on_roots_of_irreducible
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Normal K L]
    {v : AbsoluteValue K ℝ} {w : AbsoluteValue L ℝ}
    (huniq : IsUniqueNonarchimedeanAbsoluteValueExtension v w)
    {p : Polynomial K} (hp : Irreducible p)
    {α β : L}
    (hα : α ∈ (p.map (algebraMap K L)).roots)
    (hβ : β ∈ (p.map (algebraMap K L)).roots) :
    w α = w β := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hmap0 : p.map (algebraMap K L) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap K L).injective).2 hp0
  have hαeval : (aeval α) p = 0 := by
    simpa [aeval_def] using (Polynomial.mem_roots hmap0).1 hα
  have hβeval : (aeval β) p = 0 := by
    simpa [aeval_def] using (Polynomial.mem_roots hmap0).1 hβ
  have hmin : minpoly K α = minpoly K β := by
    rw [← minpoly.eq_of_irreducible hp hαeval,
      ← minpoly.eq_of_irreducible hp hβeval]
  obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit L).1 hmin
  rw [← hσ]
  exact uniqueNonarchimedeanAbsoluteValueExtension_map_algEquiv_eq huniq σ β

/-- A direct nonarchimedean Vieta estimate.  If every element of `s` has
absolute value at most `B`, with `B ≥ 1`, then every coefficient of
`∏_{α∈s}(X-α)` has absolute value at most `B ^ |s|`. -/
theorem abs_coeff_prod_X_sub_C_le_pow_card
    {L : Type*} [Field L]
    (w : AbsoluteValue L ℝ) (hstrong : LubinTate.Valuations.StrongTriangle w)
    (B : ℝ) (hB : 1 ≤ B) (s : Multiset L)
    (hs : ∀ α ∈ s, w α ≤ B) (i : ℕ) :
    w (((s.map (fun α => X - C α)).prod).coeff i) ≤ B ^ s.card := by
  induction s using Multiset.induction_on generalizing i with
  | empty =>
      cases i <;> simp [Polynomial.coeff_one]
  | @cons α s ih =>
      have hα : w α ≤ B := hs α (by simp)
      have hs' : ∀ β ∈ s, w β ≤ B := by
        intro β hβ
        exact hs β (by simp [hβ])
      have hB0 : 0 ≤ B := zero_le_one.trans hB
      have hpow_step : B ^ s.card ≤ B ^ (s.card + 1) := by
        rw [pow_succ]
        exact le_mul_of_one_le_right (pow_nonneg hB0 _) hB
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
      cases i with
      | zero =>
          have hq := ih hs' 0
          calc
            w (((X - C α) * (s.map (fun β => X - C β)).prod).coeff 0) =
                w α * w (((s.map (fun β => X - C β)).prod).coeff 0) := by
              simp [Polynomial.coeff_zero_eq_eval_zero]
            _ ≤ B * B ^ s.card :=
              mul_le_mul hα hq (w.nonneg _) hB0
            _ = B ^ (s.card + 1) := by
              rw [pow_succ]
              ac_rfl
      | succ j =>
          rw [Polynomial.coeff_X_sub_C_mul]
          have hqj := ih hs' j
          have hqsucc := ih hs' (j + 1)
          have hterm :
              w (α * ((s.map (fun β => X - C β)).prod).coeff (j + 1)) ≤
                B ^ (s.card + 1) := by
            rw [w.map_mul]
            calc
              w α * w (((s.map (fun β => X - C β)).prod).coeff (j + 1)) ≤
                  B * B ^ s.card :=
                mul_le_mul hα hqsucc (w.nonneg _) hB0
              _ = B ^ (s.card + 1) := by
                rw [pow_succ]
                ac_rfl
          have hsum := hstrong
            (((s.map (fun β => X - C β)).prod).coeff j)
            (-α * ((s.map (fun β => X - C β)).prod).coeff (j + 1))
          calc
            w (((s.map (fun β => X - C β)).prod).coeff j -
                α * ((s.map (fun β => X - C β)).prod).coeff (j + 1)) ≤
                max
                  (w (((s.map (fun β => X - C β)).prod).coeff j))
                  (w (α * ((s.map (fun β => X - C β)).prod).coeff (j + 1))) := by
              simpa [sub_eq_add_neg] using hsum
            _ ≤ B ^ (s.card + 1) :=
              max_le (hqj.trans hpow_step) hterm

/-- If all entries of a multiset have one absolute value, the absolute value
of their product is the corresponding power. -/
theorem abs_multiset_prod_eq_pow_card_of_eq
    {L : Type*} [Field L] (w : AbsoluteValue L ℝ)
    (t : ℝ) (s : Multiset L) (hs : ∀ α ∈ s, w α = t) :
    w s.prod = t ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons α s ih =>
      have hα : w α = t := hs α (by simp)
      have hs' : ∀ β ∈ s, w β = t := by
        intro β hβ
        exact hs β (by simp [hβ])
      simp only [Multiset.prod_cons, Multiset.card_cons, w.map_mul, hα, ih hs', pow_succ]
      ac_rfl

/-- the irreducible coefficient estimate, coefficient estimate before taking the finite maximum.
All conjugate roots have one value; Vieta's formula and the direct finite
nonarchimedean estimate above bound every coefficient by an endpoint. -/
theorem uniqueExtensionCoefficients_coeff_abs_le_endpoint_max_of_unique_extension
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (v : AbsoluteValue K ℝ) (w : AbsoluteValue L ℝ)
    (f : Polynomial K) [IsSplittingField K L f]
    (huniq : IsUniqueNonarchimedeanAbsoluteValueExtension v w)
    (hirr : Irreducible f) :
    ∀ i : ℕ, v (f.coeff i) ≤ max (v (f.coeff 0)) (v f.leadingCoeff) := by
  let : Normal K L := Normal.of_isSplittingField f
  have hsplit : (f.map (algebraMap K L)).Splits :=
    IsSplittingField.splits L f
  have hmap0 : f.map (algebraMap K L) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap K L).injective).2 hirr.ne_zero
  have hroots_ne : (f.map (algebraMap K L)).roots ≠ 0 := by
    intro hz
    have hcard := hsplit.natDegree_eq_card_roots
    rw [hz] at hcard
    have hdeg : f.natDegree = 0 := by
      simpa using hcard
    exact hirr.natDegree_pos.ne' hdeg
  obtain ⟨α, hα⟩ := Multiset.exists_mem_of_ne_zero hroots_ne
  let t : ℝ := w α
  have hall : ∀ β ∈ (f.map (algebraMap K L)).roots, w β = t := by
    intro β hβ
    exact uniqueNonarchimedeanAbsoluteValueExtension_eq_on_roots_of_irreducible
      huniq hirr hβ hα
  have ht0 : 0 ≤ t := w.nonneg α
  have hstrong : LubinTate.Valuations.StrongTriangle w :=
    LubinTate.Valuations.strong_triangle_of_nonarchimedean w huniq.1
  have hlead : w (algebraMap K L f.leadingCoeff) = v f.leadingCoeff :=
    huniq.2.1 f.leadingCoeff
  have hconst :
      v (f.coeff 0) =
        v f.leadingCoeff * t ^ (f.map (algebraMap K L)).roots.card := by
    calc
      v (f.coeff 0) = w (algebraMap K L (f.coeff 0)) :=
        (huniq.2.1 (f.coeff 0)).symm
      _ = w ((f.map (algebraMap K L)).coeff 0) := by
        rw [Polynomial.coeff_map]
      _ = w (((-1) ^ (f.map (algebraMap K L)).natDegree) *
          (f.map (algebraMap K L)).leadingCoeff *
            (f.map (algebraMap K L)).roots.prod) := by
        rw [hsplit.coeff_zero_eq_leadingCoeff_mul_prod_roots]
      _ = v f.leadingCoeff * t ^ (f.map (algebraMap K L)).roots.card := by
        rw [w.map_mul, w.map_mul,
          Polynomial.leadingCoeff_map_of_injective (algebraMap K L).injective,
          hlead,
          abs_multiset_prod_eq_pow_card_of_eq w t
            (f.map (algebraMap K L)).roots hall]
        simp
  intro i
  have hcoeff :
      algebraMap K L (f.coeff i) =
        algebraMap K L f.leadingCoeff *
          (((f.map (algebraMap K L)).roots.map (fun β => X - C β)).prod).coeff i := by
    rw [← Polynomial.coeff_map]
    conv_lhs => rw [hsplit.eq_prod_roots]
    rw [Polynomial.coeff_C_mul,
      Polynomial.leadingCoeff_map_of_injective (algebraMap K L).injective]
  have hcoeff_value :
      v (f.coeff i) =
        v f.leadingCoeff *
          w ((((f.map (algebraMap K L)).roots.map
            (fun β => X - C β)).prod).coeff i) := by
    rw [← huniq.2.1 (f.coeff i), hcoeff, w.map_mul, hlead]
  rcases le_total t 1 with ht | ht
  · have hq :
        w ((((f.map (algebraMap K L)).roots.map
          (fun β => X - C β)).prod).coeff i) ≤
            (1 : ℝ) ^ (f.map (algebraMap K L)).roots.card :=
      abs_coeff_prod_X_sub_C_le_pow_card w hstrong 1 le_rfl
        (f.map (algebraMap K L)).roots
        (fun β hβ => (hall β hβ).trans_le ht) i
    rw [hcoeff_value]
    have hmul :
        v f.leadingCoeff *
            w ((((f.map (algebraMap K L)).roots.map
              (fun β => X - C β)).prod).coeff i) ≤
          v f.leadingCoeff := by
      have := mul_le_mul_of_nonneg_left (by simpa using hq)
        (v.nonneg f.leadingCoeff)
      simpa using this
    exact hmul.trans (le_max_right _ _)
  · have hq :
        w ((((f.map (algebraMap K L)).roots.map
          (fun β => X - C β)).prod).coeff i) ≤
            t ^ (f.map (algebraMap K L)).roots.card :=
      abs_coeff_prod_X_sub_C_le_pow_card w hstrong t ht
        (f.map (algebraMap K L)).roots
        (fun β hβ => (hall β hβ).le) i
    rw [hcoeff_value]
    have hmul := mul_le_mul_of_nonneg_left hq (v.nonneg f.leadingCoeff)
    rw [← hconst] at hmul
    exact hmul.trans (le_max_left _ _)

/-- the irreducible coefficient estimate in the notation.  For an irreducible polynomial,
if the nonarchimedean absolute value has a unique exact extension to its
splitting field, its coefficient norm is the larger of its constant and
leading coefficient absolute values. -/
theorem uniqueExtensionCoefficients_polynomialCoeffAbsMax_eq_endpoint_max
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (v : AbsoluteValue K ℝ) (w : AbsoluteValue L ℝ)
    (f : Polynomial K) [IsSplittingField K L f]
    (huniq : IsUniqueNonarchimedeanAbsoluteValueExtension v w)
    (hirr : Irreducible f) :
    polynomialCoeffAbsMax v f =
      max (v (f.coeff 0)) (v f.leadingCoeff) := by
  let T : Finset ℝ :=
    (Finset.range (f.natDegree + 1)).image fun i => v (f.coeff i)
  let hT : T.Nonempty := by
    refine ⟨v (f.coeff 0), ?_⟩
    exact Finset.mem_image.mpr ⟨0, by simp, rfl⟩
  change T.max' hT = max (v (f.coeff 0)) (v f.leadingCoeff)
  refine le_antisymm ?_ ?_
  · refine Finset.max'_le T hT _ ?_
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, _hi, rfl⟩
    exact uniqueExtensionCoefficients_coeff_abs_le_endpoint_max_of_unique_extension
      v w f huniq hirr i
  · refine max_le ?_ ?_
    · exact Finset.le_max' T (v (f.coeff 0))
        (Finset.mem_image.mpr ⟨0, by simp, rfl⟩)
    · exact Finset.le_max' T (v f.leadingCoeff)
        (Finset.mem_image.mpr
          ⟨f.natDegree, by simp,
            by rw [Polynomial.leadingCoeff]⟩)

end Valuations
end AlgebraicNumberTheory

end

end

-- Begin source: ValuedFieldTheory.Valuation.AbsoluteValue.AlgebraicExtension.FiniteNormExtension
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

/-!
# Finite-extension norm formula for complete valuations

The nonarchimedean branch uses mathlib's spectral norm.  The archimedean branch
uses the completed Ostrowski theorem, reducing the statement to the
standard `ℝ` and `ℂ` absolute values.
-/

noncomputable section

namespace AlgebraicNumberTheory
namespace Valuations

/-- the finite-degree norm construction, archimedean standard branch: the usual absolute value on
`ℝ`, bundled in the same `AbsoluteValue` API as the rest of the absolute-value construction. -/
 abbrev finiteStandardRealAbsoluteValue : AbsoluteValue ℝ ℝ :=
  NormedField.toAbsoluteValue ℝ

/-- the finite-degree norm construction, archimedean standard branch: the usual absolute value on
`ℂ`. -/
 abbrev finiteStandardComplexAbsoluteValue : AbsoluteValue ℂ ℝ :=
  NormedField.toAbsoluteValue ℂ


/-- Taking a positive `s`-power of an absolute value does not change its
uniformity. -/
private theorem finiteRpowUniformSpaceEq
    {F : Type*} [Field F] (v : AbsoluteValue F ℝ)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (AbsoluteValue.rpow v s hs0 hs1).uniformSpace =
      v.uniformSpace := by
  apply le_antisymm
  · exact
      ((AbsoluteValue.hasBasis_uniformity
        (AbsoluteValue.rpow v s hs0 hs1)).le_basis_iff
          (AbsoluteValue.hasBasis_uniformity v)).2 (by
        intro ε hε
        refine ⟨ε ^ s, Real.rpow_pos_of_pos hε s, ?_⟩
        intro p hp
        change v (p.2 - p.1) ^ s < ε ^ s at hp
        exact (Real.rpow_lt_rpow_iff (v.nonneg _) (le_of_lt hε) hs0).1 hp)
  · exact
      ((AbsoluteValue.hasBasis_uniformity v).le_basis_iff
        (AbsoluteValue.hasBasis_uniformity
          (AbsoluteValue.rpow v s hs0 hs1))).2 (by
        intro ε hε
        refine ⟨ε ^ s⁻¹, Real.rpow_pos_of_pos hε s⁻¹, ?_⟩
        intro p hp
        change v (p.2 - p.1) < ε ^ s⁻¹ at hp
        change v (p.2 - p.1) ^ s < ε
        have hpow :
            v (p.2 - p.1) ^ s < (ε ^ s⁻¹) ^ s :=
          Real.rpow_lt_rpow (v.nonneg _) hp hs0
        have hεpow : (ε ^ s⁻¹) ^ s = ε := by
          rw [← Real.rpow_mul (le_of_lt hε) s⁻¹ s,
            inv_mul_cancel₀ hs0.ne', Real.rpow_one]
        simpa [hεpow] using hpow)

/-- Completeness is unchanged by taking a positive `s`-power of an absolute
value. -/
 theorem finiteRpowCompleteIff
    {F : Type*} [Field F] (v : AbsoluteValue F ℝ)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    IsCompleteForAbsoluteValue
        (AbsoluteValue.rpow v s hs0 hs1) ↔
      IsCompleteForAbsoluteValue v := by
  dsimp [IsCompleteForAbsoluteValue]
  rw [finiteRpowUniformSpaceEq v s hs0 hs1]

/-- The absolute value underlying a complete normed field is complete. -/
private theorem finiteStandardComplete
    (F : Type*) [NormedField F] [CompleteSpace F] :
    IsCompleteForAbsoluteValue (NormedField.toAbsoluteValue F) := by
  apply (absoluteValueCompleteness_completeSpace_withAbs_iff_complete _).1
  let e : WithAbs (NormedField.toAbsoluteValue F) ≃ᵢ F :=
    { toEquiv := (WithAbs.equiv _).toEquiv
      isometry_toFun := by
        rw [isometry_iff_dist_eq]
        intro x y
        simp only [dist_eq_norm_sub, WithAbs.norm_eq_apply_ofAbs,
          WithAbs.ofAbs_sub]
        rfl }
  exact e.completeSpace

/-- The standard real absolute value is complete. -/
 theorem finiteStandardRealComplete :
    IsCompleteForAbsoluteValue finiteStandardRealAbsoluteValue :=
  finiteStandardComplete ℝ

/-- The standard complex absolute value is complete. -/
 theorem finiteStandardComplexComplete :
    IsCompleteForAbsoluteValue finiteStandardComplexAbsoluteValue :=
  finiteStandardComplete ℂ

/-- The `s`-power of the standard real absolute value is complete. -/
private theorem finiteStandardRealRpowComplete
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    IsCompleteForAbsoluteValue
      (AbsoluteValue.rpow
        finiteStandardRealAbsoluteValue s hs0 hs1) :=
  (finiteRpowCompleteIff
    finiteStandardRealAbsoluteValue s hs0 hs1).2
    finiteStandardRealComplete

/-- The `s`-power of the standard complex absolute value is complete. -/
private theorem finiteStandardComplexRpowComplete
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    IsCompleteForAbsoluteValue
      (AbsoluteValue.rpow
        finiteStandardComplexAbsoluteValue s hs0 hs1) :=
  (finiteRpowCompleteIff
    finiteStandardComplexAbsoluteValue s hs0 hs1).2
    finiteStandardComplexComplete

/-- the finite-degree norm construction, archimedean standard branch: the usual complex absolute
value extends the usual real absolute value. -/
 theorem finiteStandardComplexExtendsReal
    (x : ℝ) :
    finiteStandardComplexAbsoluteValue (algebraMap ℝ ℂ x) =
      finiteStandardRealAbsoluteValue x := by
  change ‖(algebraMap ℝ ℂ x)‖ = ‖x‖
  simp


/-- Completeness is preserved when an absolute value is pulled back along an
algebra equivalence. -/
 theorem finiteCompAlgEquivComplete
    {K L E : Type*} [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra K E] (e : L ≃ₐ[K] E)
    (w : AbsoluteValue E ℝ)
    (hwcomplete : IsCompleteForAbsoluteValue w) :
    IsCompleteForAbsoluteValue
      (AbsoluteValue.compAlgEquiv e w) :=
  (absoluteValueCompleteness_completeSpace_withAbs_iff_complete _).1
    (AbsoluteValue.compAlgEquiv_complete e w
      (completeSpace_withAbs_of_isCompleteForAbsoluteValue w hwcomplete))

/-- In the `ℝ` branch, an absolute value extending the `s`-power of the
standard real absolute value is the `s`-power of the transported standard
absolute value. -/
 theorem finiteRealAlgEquivRealUniqueRpowExtension
    {L : Type*} [Field L] [Algebra ℝ L] (e : L ≃ₐ[ℝ] ℝ)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (w : AbsoluteValue L ℝ)
    (hw : ∀ x : ℝ, w (algebraMap ℝ L x) =
      finiteStandardRealAbsoluteValue x ^ s) :
    w = AbsoluteValue.rpow
      (AbsoluteValue.compAlgEquiv
        e finiteStandardRealAbsoluteValue)
      s hs0 hs1 := by
  ext x
  have hx : x = algebraMap ℝ L (e x) := by
    calc
      x = e.symm (e x) := by simp
      _ = algebraMap ℝ L (e x) := by
        simpa using (AlgEquiv.commutes e.symm (e x))
  rw [hx, hw]
  exact congrArg (fun t : ℝ => t ^ s)
    (AbsoluteValue.compAlgEquiv_extends_apply e
      finiteStandardRealAbsoluteValue finiteStandardRealAbsoluteValue
      (fun x => rfl) (e x)).symm

/-- In the `ℂ` branch over `ℝ`, the `s`-power of the usual complex absolute
value is the unique extension of the `s`-power of the usual real absolute
value. -/
 theorem finiteRealAlgEquivComplexUniqueRpowExtension
    {L : Type*} [Field L] [Algebra ℝ L] (e : L ≃ₐ[ℝ] ℂ)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (w : AbsoluteValue L ℝ)
    (hw : ∀ x : ℝ, w (algebraMap ℝ L x) =
      finiteStandardRealAbsoluteValue x ^ s) :
    w = AbsoluteValue.rpow
      (AbsoluteValue.compAlgEquiv
        e finiteStandardComplexAbsoluteValue)
      s hs0 hs1 := by
  let : Algebra ℝ (WithAbs w) := inferInstance
  let e' : WithAbs w ≃ₐ[ℝ] ℂ :=
    (WithAbs.algEquiv ℝ w).trans e
  have hnorm :
      ∀ r : ℝ, ‖algebraMap ℝ (WithAbs w) r‖ = ‖r‖ ^ s := by
    intro r
    rw [WithAbs.norm_eq_apply_ofAbs, WithAbs.algebraMap_right_apply]
    change w (algebraMap ℝ L r) =
      finiteStandardRealAbsoluteValue r ^ s
    exact hw r
  ext x
  let y : WithAbs w := WithAbs.toAbs w x
  change w x = ‖e x‖ ^ s
  calc
    w x = ‖y‖ := by
      simp [y, WithAbs.norm_eq_apply_ofAbs]
    _ = ‖e'.symm (e' y)‖ := by simp
    _ = ‖e' y‖ ^ s :=
      AlgEquiv.norm_symm_apply_eq_norm_rpow
        (F := WithAbs w) (s := s) hs0 hnorm e' (e' y)
    _ = ‖e x‖ ^ s := by simp [y, e']

/-- Over `ℂ`, an absolute value extending the `s`-power of the usual complex
absolute value is the transported `s`-power. -/
 theorem finiteComplexAlgEquivComplexUniqueRpowExtension
    {L : Type*} [Field L] [Algebra ℂ L] (e : L ≃ₐ[ℂ] ℂ)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (w : AbsoluteValue L ℝ)
    (hw : ∀ z : ℂ, w (algebraMap ℂ L z) =
      finiteStandardComplexAbsoluteValue z ^ s) :
    w = AbsoluteValue.rpow
      (AbsoluteValue.compAlgEquiv
        e finiteStandardComplexAbsoluteValue)
      s hs0 hs1 := by
  ext x
  have hx : x = algebraMap ℂ L (e x) := by
    calc
      x = e.symm (e x) := by simp
      _ = algebraMap ℂ L (e x) := by
        simpa using (AlgEquiv.commutes e.symm (e x))
  rw [hx, hw]
  exact congrArg (fun t : ℝ => t ^ s)
    (AbsoluteValue.compAlgEquiv_extends_apply e
      finiteStandardComplexAbsoluteValue finiteStandardComplexAbsoluteValue
      (fun z => rfl) (e x)).symm

/-- the finite-degree norm construction, archimedean standard branch over `ℝ | ℝ`: the construction's
finite norm formula in degree one is the usual real absolute value. -/
private theorem finiteNormExtension_real_self_normFormulaValue_eq_standard
    (x : ℝ) :
    finiteExtensionNormFormulaValue (K := ℝ) (L := ℝ)
      finiteStandardRealAbsoluteValue x =
      finiteStandardRealAbsoluteValue x := by
  rw [finiteExtensionNormFormulaValue, Module.finrank_self ℝ]
  simp

/-- the finite-degree norm construction, archimedean standard branch over `ℂ | ℂ`: the construction's
finite norm formula in degree one is the usual complex absolute value. -/
private theorem finiteNormExtension_complex_self_normFormulaValue_eq_standard
    (z : ℂ) :
    finiteExtensionNormFormulaValue (K := ℂ) (L := ℂ)
      finiteStandardComplexAbsoluteValue z =
      finiteStandardComplexAbsoluteValue z := by
  rw [finiteExtensionNormFormulaValue, Module.finrank_self ℂ]
  simp

/-- the finite-degree norm construction, archimedean standard branch over `ℂ | ℝ`: the construction's
finite norm formula `|N_{ℂ/ℝ}(z)|^(1/2)` is the usual complex absolute value. -/
private theorem finiteNormExtension_real_complex_normFormulaValue_eq_standard
    (z : ℂ) :
    finiteExtensionNormFormulaValue (K := ℝ) (L := ℂ)
      finiteStandardRealAbsoluteValue z =
      finiteStandardComplexAbsoluteValue z := by
  rw [finiteExtensionNormFormulaValue, Algebra.norm_complex_apply,
    Complex.finrank_real_complex]
  change ‖Complex.normSq z‖ ^ (1 / (2 : ℝ)) = ‖z‖
  rw [Real.norm_eq_abs, abs_of_nonneg (Complex.normSq_nonneg z),
    Complex.normSq_eq_norm_sq]
  rw [show (1 / (2 : ℝ)) = ((2 : ℕ) : ℝ)⁻¹ by norm_num]
  exact Real.pow_rpow_inv_natCast (norm_nonneg z)
    (by norm_num : (2 : ℕ) ≠ 0)

/-- The finite norm formula commutes with taking an `s`-power of the
base absolute value. -/
private theorem finiteNormExtension_finite_normFormulaValue_rpow
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ) (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (x : L) :
    finiteExtensionNormFormulaValue
        (AbsoluteValue.rpow v s hs0 hs1) x =
      finiteExtensionNormFormulaValue v x ^ s := by
  rw [finiteExtensionNormFormulaValue, finiteExtensionNormFormulaValue]
  simp only [AbsoluteValue.rpow_apply]
  let a : ℝ := v (Algebra.norm K x)
  have ha : 0 ≤ a := v.nonneg _
  change (a ^ s) ^ (1 / (Module.finrank K L : ℝ)) =
    (a ^ (1 / (Module.finrank K L : ℝ))) ^ s
  rw [← Real.rpow_mul ha s (1 / (Module.finrank K L : ℝ)),
    ← Real.rpow_mul ha (1 / (Module.finrank K L : ℝ)) s]
  rw [mul_comm s (1 / (Module.finrank K L : ℝ))]

/-- The finite norm formula is invariant under algebra equivalence of
the top field. -/
 theorem finiteNormExtension_finite_normFormulaValue_algEquiv
    {K L E : Type*} [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra K E]
    [FiniteDimensional K L] [FiniteDimensional K E]
    (v : AbsoluteValue K ℝ) (e : L ≃ₐ[K] E) (x : L) :
    finiteExtensionNormFormulaValue v x =
      finiteExtensionNormFormulaValue v (e x) := by
  rw [finiteExtensionNormFormulaValue, finiteExtensionNormFormulaValue]
  rw [Algebra.norm_eq_of_algEquiv e x]
  rw [e.toLinearEquiv.finrank_eq]

/-- the finite-degree norm construction, archimedean `s`-power branch over `ℝ | ℝ`: the finite
norm formula is `|x|^s`. -/
 theorem finiteNormExtension_real_self_normFormulaValue_eq_rpow
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) (x : ℝ) :
    finiteExtensionNormFormulaValue (K := ℝ) (L := ℝ)
      (AbsoluteValue.rpow
        finiteStandardRealAbsoluteValue s hs0 hs1) x =
      finiteStandardRealAbsoluteValue x ^ s := by
  rw [finiteNormExtension_finite_normFormulaValue_rpow]
  rw [finiteNormExtension_real_self_normFormulaValue_eq_standard]

/-- the finite-degree norm construction, archimedean `s`-power branch over `ℂ | ℂ`: the finite
norm formula is `|z|^s`. -/
 theorem finiteNormExtension_complex_self_normFormulaValue_eq_rpow
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) (z : ℂ) :
    finiteExtensionNormFormulaValue (K := ℂ) (L := ℂ)
      (AbsoluteValue.rpow
        finiteStandardComplexAbsoluteValue s hs0 hs1) z =
      finiteStandardComplexAbsoluteValue z ^ s := by
  rw [finiteNormExtension_finite_normFormulaValue_rpow]
  rw [finiteNormExtension_complex_self_normFormulaValue_eq_standard]

/-- the finite-degree norm construction, archimedean `s`-power branch over `ℂ | ℝ`: the finite
norm formula is the `s`-power of the usual complex absolute value. -/
 theorem finiteNormExtension_real_complex_normFormulaValue_eq_rpow
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) (z : ℂ) :
    finiteExtensionNormFormulaValue (K := ℝ) (L := ℂ)
      (AbsoluteValue.rpow
        finiteStandardRealAbsoluteValue s hs0 hs1) z =
      finiteStandardComplexAbsoluteValue z ^ s := by
  rw [finiteNormExtension_finite_normFormulaValue_rpow]
  rw [finiteNormExtension_real_complex_normFormulaValue_eq_standard]

/-- The nontrivial-valuation convention excludes the trivial valuation in the nontrivial-valuation convention; for the
nonarchimedean spectral branch this supplies the corresponding mathlib
`NontriviallyNormedField` instance on `WithAbs v`. -/
@[reducible]  def finiteWithAbsNontriviallyNormedField
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (hv : v.IsNontrivial) :
    NontriviallyNormedField (WithAbs v) :=
  NontriviallyNormedField.ofNormNeOne
    (by
      rcases hv with ⟨x, hx0, hx1⟩
      refine ⟨WithAbs.toAbs v x, ?_, ?_⟩
      · intro hx
        apply hx0
        simpa using congrArg (WithAbs.equiv v) hx
      · simpa [WithAbs.norm_eq_apply_ofAbs] using hx1)

/-- `WithAbs` is only a type synonym, so algebraicity is transported from the
original base field without adding data. -/
 instance finiteWithAbsAlgebraIsAlgebraic
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (v : AbsoluteValue K ℝ) :
    Algebra.IsAlgebraic (WithAbs v) L := by
  exact Algebra.IsAlgebraic.tower_top
    (K := K) (L := WithAbs v) (A := L)

/-- the real absolute-value classification, translated to the `WithAbs` normed-field structure. -/
private theorem finiteWithAbsIsUltrametricDist
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v) :
    IsUltrametricDist (WithAbs v) := by
  refine IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm ?_
  intro x y
  simpa [WithAbs.norm_eq_apply_ofAbs] using
    (LubinTate.Valuations.strong_triangle_of_nonarchimedean v hnonarch
      (WithAbs.equiv v x) (WithAbs.equiv v y))

/-- the finite-degree norm construction, existence branch: the spectral extension restricts to the
given chosen valuation on the base field. -/
private theorem finiteSpectralNormExtendsBase
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : AbsoluteValue K ℝ) (x : K) :
    _root_.spectralNorm (WithAbs v) L (algebraMap K L x) = v x := by
  let : Algebra.IsAlgebraic (WithAbs v) L :=
    finiteWithAbsAlgebraIsAlgebraic v
  simpa [WithAbs.algebraMap_left_apply, WithAbs.norm_eq_apply_ofAbs] using
    (_root_.spectralNorm_extends
      (K := WithAbs v) (L := L) ((WithAbs.equiv v).symm x))

/-- the finite-degree norm construction, existence branch: the spectral extension satisfies the
strong triangle inequality in the nonarchimedean case. -/
private theorem finiteSpectralNormStrongTriangle
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v) (x y : L) :
    _root_.spectralNorm (WithAbs v) L (x + y) ≤
      max (_root_.spectralNorm (WithAbs v) L x)
        (_root_.spectralNorm (WithAbs v) L y) := by
  let : IsUltrametricDist (WithAbs v) :=
    finiteWithAbsIsUltrametricDist v hnonarch
  let : Algebra.IsAlgebraic (WithAbs v) L :=
    finiteWithAbsAlgebraIsAlgebraic v
  exact _root_.isNonarchimedean_spectralNorm
    (K := WithAbs v) (L := L) x y

/-- the finite-degree norm construction, existence branch: the spectral extension vanishes exactly
at zero. -/
private theorem finiteSpectralNormEqZeroIff
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : AbsoluteValue K ℝ) (x : L) :
    _root_.spectralNorm (WithAbs v) L x = 0 ↔ x = 0 := by
  let : Algebra.IsAlgebraic (WithAbs v) L :=
    finiteWithAbsAlgebraIsAlgebraic v
  constructor
  · intro hx
    exact _root_.eq_zero_of_map_spectralNorm_eq_zero
      (K := WithAbs v) (L := L) hx
      (Algebra.IsAlgebraic.isAlgebraic x)
  · intro hx
    rw [hx]
    exact _root_.spectralNorm_zero (K := WithAbs v) (L := L)

/-- the finite-degree norm construction, existence branch: multiplicativity of the spectral
extension over an algebraic extension. -/
private theorem finiteSpectralNormMul
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : IsCompleteForAbsoluteValue v)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : v.IsNontrivial) (x y : L) :
    _root_.spectralNorm (WithAbs v) L (x * y) =
      _root_.spectralNorm (WithAbs v) L x *
        _root_.spectralNorm (WithAbs v) L y := by
  let : NontriviallyNormedField (WithAbs v) :=
    finiteWithAbsNontriviallyNormedField v hv
  let : Algebra (WithAbs v) L :=
    WithAbs.algebraLeft L v
  let : CompleteSpace (WithAbs v) :=
    completeSpace_withAbs_of_isCompleteForAbsoluteValue v hcomplete
  let : IsUltrametricDist (WithAbs v) :=
    finiteWithAbsIsUltrametricDist v hnonarch
  let : Algebra.IsAlgebraic (WithAbs v) L :=
    finiteWithAbsAlgebraIsAlgebraic v
  simpa [_root_.spectralAlgNorm_def] using
    (_root_.spectralAlgNorm_mul (K := WithAbs v) (L := L) x y)

 theorem finiteBaseIsNonarchimedean
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v) :
    IsNonarchimedean (v : K → ℝ) :=
  (LubinTate.Valuations.strong_triangle_iff_isNonarchimedean v).1
    (LubinTate.Valuations.strong_triangle_of_nonarchimedean v hnonarch)

 noncomputable def finiteSpectralExtension
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : IsCompleteForAbsoluteValue v)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : v.IsNontrivial) : AbsoluteValue L ℝ :=
  AbsoluteValue.spectralExtension v
    (completeSpace_withAbs_of_isCompleteForAbsoluteValue v hcomplete)
    (finiteBaseIsNonarchimedean v hnonarch) hv

private theorem finiteSpectralExtension_extends_base
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : IsCompleteForAbsoluteValue v)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : v.IsNontrivial) (x : K) :
    finiteSpectralExtension (K := K) (L := L)
      v hcomplete hnonarch hv (algebraMap K L x) = v x := by
  simpa [finiteSpectralExtension] using
    (AbsoluteValue.spectralExtension_extends
      (K := K) (L := L) v
      (completeSpace_withAbs_of_isCompleteForAbsoluteValue v hcomplete)
      (finiteBaseIsNonarchimedean v hnonarch) hv x)

/-- Finite-dimensional completeness for the spectral norm. -/
private theorem finiteSpectralNormCompleteSpace
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : IsCompleteForAbsoluteValue v)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : v.IsNontrivial) :
    letI : NontriviallyNormedField (WithAbs v) :=
      finiteWithAbsNontriviallyNormedField v hv
    letI : Algebra (WithAbs v) L :=
      WithAbs.algebraLeft L v
    letI : CompleteSpace (WithAbs v) :=
      completeSpace_withAbs_of_isCompleteForAbsoluteValue v hcomplete
    letI : IsUltrametricDist (WithAbs v) :=
      finiteWithAbsIsUltrametricDist v hnonarch
    letI : Algebra.IsAlgebraic (WithAbs v) L :=
      finiteWithAbsAlgebraIsAlgebraic v
    @CompleteSpace L (_root_.spectralNorm.uniformSpace (WithAbs v) L) := by
  let : NontriviallyNormedField (WithAbs v) :=
    finiteWithAbsNontriviallyNormedField v hv
  let : Algebra (WithAbs v) L :=
    WithAbs.algebraLeft L v
  let : CompleteSpace (WithAbs v) :=
    completeSpace_withAbs_of_isCompleteForAbsoluteValue v hcomplete
  let : IsUltrametricDist (WithAbs v) :=
    finiteWithAbsIsUltrametricDist v hnonarch
  let : Algebra.IsAlgebraic (WithAbs v) L :=
    finiteWithAbsAlgebraIsAlgebraic v
  infer_instance

/-- the finite-degree norm construction, finite-extension completeness for the constructed
absolute-value extension. -/
private theorem finiteSpectralExtensionComplete
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : IsCompleteForAbsoluteValue v)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : v.IsNontrivial) :
    IsCompleteForAbsoluteValue
      (finiteSpectralExtension (K := K) (L := L)
        v hcomplete hnonarch hv) := by
  let : NontriviallyNormedField (WithAbs v) :=
    finiteWithAbsNontriviallyNormedField v hv
  let : Algebra (WithAbs v) L :=
    WithAbs.algebraLeft L v
  let : CompleteSpace (WithAbs v) :=
    completeSpace_withAbs_of_isCompleteForAbsoluteValue v hcomplete
  let : IsUltrametricDist (WithAbs v) :=
    finiteWithAbsIsUltrametricDist v hnonarch
  let : Algebra.IsAlgebraic (WithAbs v) L :=
    finiteWithAbsAlgebraIsAlgebraic v
  apply (absoluteValueCompleteness_completeSpace_withAbs_iff_complete _).1
  let : NormedField L :=
    _root_.spectralNorm.normedField (WithAbs v) L
  let : CompleteSpace L :=
    finiteSpectralNormCompleteSpace
      (K := K) (L := L) v hcomplete hnonarch hv
  let e :
      WithAbs (finiteSpectralExtension (K := K) (L := L)
        v hcomplete hnonarch hv) ≃ᵢ L :=
    { toEquiv := (WithAbs.equiv _).toEquiv
      isometry_toFun := by
        rw [isometry_iff_dist_eq]
        intro x y
        simp only [dist_eq_norm_sub, WithAbs.norm_eq_apply_ofAbs,
          WithAbs.ofAbs_sub]
        rfl }
  exact e.completeSpace

/-- the finite-degree norm construction, finite norm-formula source: the spectral extension is
computed from the constant coefficient of the minimal polynomial. -/
private theorem finiteSpectralNormEqMinpolyCoeffZeroRpow
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : IsCompleteForAbsoluteValue v)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : v.IsNontrivial) (x : L) :
    _root_.spectralNorm (WithAbs v) L x =
      v ((minpoly K x).coeff 0) ^
        (1 / ((minpoly K x).natDegree : ℝ)) := by
  let : NontriviallyNormedField (WithAbs v) :=
    finiteWithAbsNontriviallyNormedField v hv
  let : Algebra (WithAbs v) L :=
    WithAbs.algebraLeft L v
  let : CompleteSpace (WithAbs v) :=
    completeSpace_withAbs_of_isCompleteForAbsoluteValue v hcomplete
  let : IsUltrametricDist (WithAbs v) :=
    finiteWithAbsIsUltrametricDist v hnonarch
  let : Algebra.IsAlgebraic (WithAbs v) L :=
    finiteWithAbsAlgebraIsAlgebraic v
  let : Algebra.IsIntegral K L := Algebra.IsAlgebraic.isIntegral
  have hminpoly :
      (minpoly K x).map (WithAbs.equiv v).symm =
        minpoly (WithAbs v) x := by
    apply minpoly.map_eq_of_equiv_equiv
      (f := (WithAbs.equiv v).symm)
      (g := RingEquiv.refl L)
    ext a
    simp [WithAbs.algebraMap_left_apply]
  have hs :=
    _root_.spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow
      (K := WithAbs v) (L := L) x
  rw [← hminpoly] at hs
  simpa [WithAbs.norm_eq_apply_ofAbs] using hs

/-- the finite-degree norm construction, the same constant-term formula for the constructed
absolute-value extension. -/
private theorem finiteSpectralExtensionEqMinpolyCoeffZeroRpow
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : IsCompleteForAbsoluteValue v)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : v.IsNontrivial) (x : L) :
    finiteSpectralExtension (K := K) (L := L)
      v hcomplete hnonarch hv x =
      v ((minpoly K x).coeff 0) ^
        (1 / ((minpoly K x).natDegree : ℝ)) :=
  finiteSpectralNormEqMinpolyCoeffZeroRpow
    v hcomplete hnonarch hv x

/-- the finite-degree norm construction, finite norm-formula source: the absolute value of the
finite-extension norm is the corresponding power of the absolute value of the
constant coefficient of the minimal polynomial. -/
private theorem finiteNormExtension_abs_norm_eq_minpoly_coeff_zero_pow_relfinrank
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ) (x : L) :
    v (Algebra.norm K x) =
      v ((minpoly K x).coeff 0) ^
        (Module.finrank (IntermediateField.adjoin K ({x} : Set L)) L) := by
  let : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  let : Algebra.IsIntegral K L := Algebra.IsAlgebraic.isIntegral
  have hxint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  rw [Algebra.norm_eq_norm_adjoin K x, map_pow]
  have hgen :
      Algebra.norm K (IntermediateField.AdjoinSimple.gen K x) =
        (-1 : K) ^ (minpoly K x).natDegree * (minpoly K x).coeff 0 := by
    simpa [IntermediateField.adjoin.powerBasis_gen,
      IntermediateField.minpoly_gen, IntermediateField.adjoin.powerBasis_dim]
      using
        (Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly
          (IntermediateField.adjoin.powerBasis hxint))
  rw [hgen, v.map_mul, v.map_pow, AbsoluteValue.map_neg]
  simp

/-- For a nonnegative real number, taking an `n`th natural power and then the
reciprocal `m*n` real power cancels the `n` factor. -/
private theorem finiteNatPowRpowInvMulCancel
    {a : ℝ} (ha : 0 ≤ a) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (a ^ n) ^ (1 / ((m * n : ℕ) : ℝ)) = a ^ (1 / (m : ℝ)) := by
  by_cases ha0 : a = 0
  · have hmn_ne : ((m * n : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast Nat.mul_ne_zero (Nat.ne_of_gt hm) (Nat.ne_of_gt hn)
    have hm_ne : (m : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt hm
    rw [ha0, zero_pow (Nat.ne_of_gt hn),
      Real.zero_rpow (one_div_ne_zero hmn_ne),
      Real.zero_rpow (one_div_ne_zero hm_ne)]
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (fun h => ha0 h.symm)
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha_pos.le]
    have hm_ne : (m : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt hm
    have hn_ne : (n : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt hn
    congr 1
    field_simp [hm_ne, hn_ne]
    norm_num [Nat.cast_mul, mul_comm]

/-- Symmetric form of `finiteNatPowRpowInvMulCancel`, cancelling the left
natural-power factor. -/
private theorem finiteNatPowRpowInvMulCancelLeft
    {a : ℝ} (ha : 0 ≤ a) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (a ^ m) ^ (1 / ((m * n : ℕ) : ℝ)) = a ^ (1 / (n : ℝ)) := by
  simpa [Nat.mul_comm] using
    (finiteNatPowRpowInvMulCancel (a := a) ha (m := n) (n := m) hn hm)

/-- the finite-degree norm construction, finite case: the norm formula agrees with the
constructed spectral absolute-value extension. -/
 theorem finiteNormExtension_finite_normFormulaValue_eq_spectralAbsoluteValue
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : IsCompleteForAbsoluteValue v)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : v.IsNontrivial) (x : L) :
    finiteExtensionNormFormulaValue v x =
      finiteSpectralExtension (K := K) (L := L)
        v hcomplete hnonarch hv x := by
  let : Algebra.IsIntegral K L := Algebra.IsAlgebraic.isIntegral
  have hxint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  let E : IntermediateField K L := IntermediateField.adjoin K ({x} : Set L)
  let : FiniteDimensional K E :=
    IntermediateField.adjoin.finiteDimensional hxint
  let : FiniteDimensional E L := FiniteDimensional.right K E L
  have hd_pos : 0 < (minpoly K x).natDegree :=
    minpoly.natDegree_pos hxint
  have hr_pos : 0 < Module.finrank E L :=
    Module.finrank_pos (R := E) (M := L)
  rw [finiteExtensionNormFormulaValue,
    finiteNormExtension_abs_norm_eq_minpoly_coeff_zero_pow_relfinrank,
    finiteSpectralExtensionEqMinpolyCoeffZeroRpow]
  rw [← Module.finrank_mul_finrank K E L,
    IntermediateField.adjoin.finrank hxint]
  exact finiteNatPowRpowInvMulCancel
    (v.nonneg ((minpoly K x).coeff 0)) hd_pos hr_pos

/-- the finite-degree norm construction, finite case: the finite norm formula inherits the strong
triangle inequality from the spectral extension. -/
theorem finiteNormExtension_finite_normFormulaValue_strong_triangle
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : IsCompleteForAbsoluteValue v)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : v.IsNontrivial) (x y : L) :
    finiteExtensionNormFormulaValue v (x + y) ≤
      max (finiteExtensionNormFormulaValue v x)
        (finiteExtensionNormFormulaValue v y) := by
  rw [finiteNormExtension_finite_normFormulaValue_eq_spectralAbsoluteValue
      v hcomplete hnonarch hv (x + y),
    finiteNormExtension_finite_normFormulaValue_eq_spectralAbsoluteValue
      v hcomplete hnonarch hv x,
    finiteNormExtension_finite_normFormulaValue_eq_spectralAbsoluteValue
      v hcomplete hnonarch hv y]
  simpa [finiteSpectralExtension, AbsoluteValue.spectralExtension] using
    finiteSpectralNormStrongTriangle v hnonarch x y

/-- the finite-degree norm construction, finite nonarchimedean branch: the norm formula,
bundled as an absolute value on the finite extension. -/
noncomputable def finiteNormExtension_finite_normFormulaAbsoluteValue
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : IsCompleteForAbsoluteValue v)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : v.IsNontrivial) : AbsoluteValue L ℝ where
  toFun := finiteExtensionNormFormulaValue v
  map_mul' x y := by
    rw [finiteNormExtension_finite_normFormulaValue_eq_spectralAbsoluteValue
        v hcomplete hnonarch hv (x * y),
      finiteNormExtension_finite_normFormulaValue_eq_spectralAbsoluteValue
        v hcomplete hnonarch hv x,
      finiteNormExtension_finite_normFormulaValue_eq_spectralAbsoluteValue
        v hcomplete hnonarch hv y]
    exact (finiteSpectralExtension (K := K) (L := L)
      v hcomplete hnonarch hv).map_mul x y
  nonneg' x := finiteExtensionNormFormulaValue_nonneg v x
  eq_zero' x := by
    rw [finiteNormExtension_finite_normFormulaValue_eq_spectralAbsoluteValue
      v hcomplete hnonarch hv x]
    exact (finiteSpectralExtension (K := K) (L := L)
      v hcomplete hnonarch hv).eq_zero' x
  add_le' x y := by
    have hstrong :=
      finiteNormExtension_finite_normFormulaValue_strong_triangle
        v hcomplete hnonarch hv x y
    have hx_nonneg : 0 ≤ finiteExtensionNormFormulaValue v x :=
      finiteExtensionNormFormulaValue_nonneg v x
    have hy_nonneg : 0 ≤ finiteExtensionNormFormulaValue v y :=
      finiteExtensionNormFormulaValue_nonneg v y
    exact hstrong.trans
      (max_le
        (le_add_of_nonneg_right hy_nonneg)
        (le_add_of_nonneg_left hx_nonneg))

/-- The bundled finite norm formula is pointwise the function
`x ↦ |N_{L/K}(x)|^(1/[L:K])`. -/
theorem finiteNormExtension_finite_normFormulaAbsoluteValue_apply
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : IsCompleteForAbsoluteValue v)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : v.IsNontrivial) (x : L) :
    finiteNormExtension_finite_normFormulaAbsoluteValue (K := K) (L := L)
      v hcomplete hnonarch hv x =
      finiteExtensionNormFormulaValue v x :=
  rfl

/-- In the finite case, the norm-formula absolute value agrees with the
spectral extension. -/
private theorem finiteNormExtension_finite_normFormulaAbsoluteValue_eq_spectralAbsoluteValue
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : IsCompleteForAbsoluteValue v)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : v.IsNontrivial) :
    finiteNormExtension_finite_normFormulaAbsoluteValue (K := K) (L := L)
      v hcomplete hnonarch hv =
      finiteSpectralExtension (K := K) (L := L)
        v hcomplete hnonarch hv := by
  ext x
  exact finiteNormExtension_finite_normFormulaValue_eq_spectralAbsoluteValue
    v hcomplete hnonarch hv x

/-- the finite-degree norm construction, finite case: the norm-formula absolute value restricts to
the given base valuation. -/
theorem finiteNormExtension_finite_normFormulaAbsoluteValue_extends_base
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : IsCompleteForAbsoluteValue v)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : v.IsNontrivial) (x : K) :
    finiteNormExtension_finite_normFormulaAbsoluteValue (K := K) (L := L)
      v hcomplete hnonarch hv (algebraMap K L x) = v x := by
  rw [finiteNormExtension_finite_normFormulaAbsoluteValue_eq_spectralAbsoluteValue
    v hcomplete hnonarch hv]
  exact finiteSpectralExtension_extends_base
    (K := K) (L := L) v hcomplete hnonarch hv x

/-- the finite-degree norm construction, finite case: the finite extension is complete for the
norm-formula absolute value. -/
theorem finiteNormExtension_finite_normFormulaAbsoluteValue_complete
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : IsCompleteForAbsoluteValue v)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : v.IsNontrivial) :
    IsCompleteForAbsoluteValue
      (finiteNormExtension_finite_normFormulaAbsoluteValue (K := K) (L := L)
        v hcomplete hnonarch hv) := by
  rw [finiteNormExtension_finite_normFormulaAbsoluteValue_eq_spectralAbsoluteValue
    v hcomplete hnonarch hv]
  exact finiteSpectralExtensionComplete
    (K := K) (L := L) v hcomplete hnonarch hv


/-- the finite-degree norm construction, finite case: the norm-formula absolute value is the unique
absolute-value extension of the complete nonarchimedean base valuation. -/
theorem finiteNormExtension_unique_extension_finite_normFormulaAbsoluteValue
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : IsCompleteForAbsoluteValue v)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : v.IsNontrivial)
    (w : AbsoluteValue L ℝ)
    (hw_ext : ∀ x : K, w (algebraMap K L x) = v x) :
    w = finiteNormExtension_finite_normFormulaAbsoluteValue (K := K) (L := L)
      v hcomplete hnonarch hv := by
  rw [finiteNormExtension_finite_normFormulaAbsoluteValue_eq_spectralAbsoluteValue
    v hcomplete hnonarch hv]
  simpa [finiteSpectralExtension] using
    (AbsoluteValue.eq_spectralExtension_of_extends
      (K := K) (L := L) v
      (completeSpace_withAbs_of_isCompleteForAbsoluteValue v hcomplete)
      (finiteBaseIsNonarchimedean v hnonarch) hv w hw_ext)

/-- Explicit result package for the finite-degree norm construction, finite nonarchimedean case:
the unique extension is the norm formula and the finite extension is complete. -/
structure FiniteNormExtensionFiniteExtensionResult
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ) where
  /-- The distinguished absolute value on the finite extension. -/
  extension : AbsoluteValue L ℝ
  /-- The distinguished absolute value restricts to the given base absolute value. -/
  extends_base : ∀ x : K, extension (algebraMap K L x) = v x
  /-- Every extension of the base absolute value equals the distinguished extension. -/
  unique :
    ∀ w : AbsoluteValue L ℝ,
      (∀ x : K, w (algebraMap K L x) = v x) → w = extension
  /-- The distinguished extension is given by the finite-extension norm formula. -/
  norm_formula : ∀ x : L, extension x = finiteExtensionNormFormulaValue v x
  /-- The distinguished extension is complete. -/
  complete_extension : IsCompleteForAbsoluteValue extension

/-- Finite-extension result packages over the same base absolute value are
unique.  In particular, choosing a package does not affect its public value. -/
theorem FiniteNormExtensionFiniteExtensionResult.ext_unique
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    {v : AbsoluteValue K ℝ}
    (R S : FiniteNormExtensionFiniteExtensionResult (K := K) (L := L) v) :
    R = S := by
  cases R with
  | mk extensionR extendsBaseR uniqueR normFormulaR completeR =>
      cases S with
      | mk extensionS extendsBaseS uniqueS normFormulaS completeS =>
          have hExtension : extensionS = extensionR :=
            uniqueR extensionS extendsBaseS
          subst extensionS
          rfl

/-- the finite-degree norm construction, explicit archimedean finite theorem over `ℝ`: in
finite degree, the unique extension is the norm formula and the extension is
complete. -/
 noncomputable def finiteNormExtension_real_finite_rpow_extension
    {L : Type*} [Field L] [Algebra ℝ L]
    [FiniteDimensional ℝ L]
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    FiniteNormExtensionFiniteExtensionResult (K := ℝ) (L := L)
      (AbsoluteValue.rpow
        finiteStandardRealAbsoluteValue s hs0 hs1) :=
  Classical.choice <| by
    rcases Real.nonempty_algEquiv_or L with hreal | hcomplex
    · rcases hreal with ⟨e⟩
      exact ⟨
        { extension :=
            AbsoluteValue.rpow
              (AbsoluteValue.compAlgEquiv
                e finiteStandardRealAbsoluteValue)
              s hs0 hs1
          extends_base := by
            intro x
            simp only [AbsoluteValue.rpow_apply]
            rw [AbsoluteValue.compAlgEquiv_extends_apply e
              finiteStandardRealAbsoluteValue
              finiteStandardRealAbsoluteValue (fun x => rfl) x]
          unique :=
            finiteRealAlgEquivRealUniqueRpowExtension
              e s hs0 hs1
          norm_formula := by
            intro x
            calc
              AbsoluteValue.rpow
                  (AbsoluteValue.compAlgEquiv
                    e finiteStandardRealAbsoluteValue)
                  s hs0 hs1 x
                  = finiteStandardRealAbsoluteValue (e x) ^ s := rfl
              _ = finiteExtensionNormFormulaValue (K := ℝ) (L := ℝ)
                    (AbsoluteValue.rpow
                      finiteStandardRealAbsoluteValue s hs0 hs1) (e x) := by
                    exact (finiteNormExtension_real_self_normFormulaValue_eq_rpow
                      s hs0 hs1 (e x)).symm
              _ = finiteExtensionNormFormulaValue (K := ℝ) (L := L)
                    (AbsoluteValue.rpow
                      finiteStandardRealAbsoluteValue s hs0 hs1) x := by
                    exact (finiteNormExtension_finite_normFormulaValue_algEquiv
                      (AbsoluteValue.rpow
                        finiteStandardRealAbsoluteValue s hs0 hs1) e x).symm
          complete_extension := by
            exact (finiteRpowCompleteIff
              (AbsoluteValue.compAlgEquiv
                e finiteStandardRealAbsoluteValue)
              s hs0 hs1).2
              (finiteCompAlgEquivComplete e
                finiteStandardRealAbsoluteValue
                finiteStandardRealComplete) }⟩
    · rcases hcomplex with ⟨e⟩
      exact ⟨
        { extension :=
            AbsoluteValue.rpow
              (AbsoluteValue.compAlgEquiv
                e finiteStandardComplexAbsoluteValue)
              s hs0 hs1
          extends_base := by
            intro x
            simp only [AbsoluteValue.rpow_apply]
            rw [AbsoluteValue.compAlgEquiv_extends_apply e
              finiteStandardComplexAbsoluteValue
              finiteStandardRealAbsoluteValue
              finiteStandardComplexExtendsReal x]
          unique :=
            finiteRealAlgEquivComplexUniqueRpowExtension
              e s hs0 hs1
          norm_formula := by
            intro x
            calc
              AbsoluteValue.rpow
                  (AbsoluteValue.compAlgEquiv
                    e finiteStandardComplexAbsoluteValue)
                  s hs0 hs1 x
                  = finiteStandardComplexAbsoluteValue (e x) ^ s := rfl
              _ = finiteExtensionNormFormulaValue (K := ℝ) (L := ℂ)
                    (AbsoluteValue.rpow
                      finiteStandardRealAbsoluteValue s hs0 hs1) (e x) := by
                    exact (finiteNormExtension_real_complex_normFormulaValue_eq_rpow
                      s hs0 hs1 (e x)).symm
              _ = finiteExtensionNormFormulaValue (K := ℝ) (L := L)
                    (AbsoluteValue.rpow
                      finiteStandardRealAbsoluteValue s hs0 hs1) x := by
                    exact (finiteNormExtension_finite_normFormulaValue_algEquiv
                      (AbsoluteValue.rpow
                        finiteStandardRealAbsoluteValue s hs0 hs1) e x).symm
          complete_extension := by
            exact (finiteRpowCompleteIff
              (AbsoluteValue.compAlgEquiv
                e finiteStandardComplexAbsoluteValue)
              s hs0 hs1).2
              (finiteCompAlgEquivComplete e
                finiteStandardComplexAbsoluteValue
                finiteStandardComplexComplete) }⟩

/-- the finite-degree norm construction, explicit archimedean finite theorem over `ℂ`: in
finite degree, the unique extension is the norm formula and the extension is
complete. -/
 noncomputable def finiteNormExtension_complex_finite_rpow_extension
    {L : Type*} [Field L] [Algebra ℂ L]
    [FiniteDimensional ℂ L]
    (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    FiniteNormExtensionFiniteExtensionResult (K := ℂ) (L := L)
      (AbsoluteValue.rpow
        finiteStandardComplexAbsoluteValue s hs0 hs1) := by
  letI : Algebra.IsIntegral ℂ L := Algebra.IsAlgebraic.isIntegral
  let e0 : ℂ ≃ₐ[ℂ] L :=
    AlgEquiv.ofBijective (Algebra.ofId ℂ L)
      (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := L))
  let e : L ≃ₐ[ℂ] ℂ := e0.symm
  exact
    { extension :=
        AbsoluteValue.rpow
          (AbsoluteValue.compAlgEquiv
            e finiteStandardComplexAbsoluteValue)
          s hs0 hs1
      extends_base := by
        intro z
        simp only [AbsoluteValue.rpow_apply]
        rw [AbsoluteValue.compAlgEquiv_extends_apply e
          finiteStandardComplexAbsoluteValue
          finiteStandardComplexAbsoluteValue (fun z => rfl) z]
      unique :=
        finiteComplexAlgEquivComplexUniqueRpowExtension
          e s hs0 hs1
      norm_formula := by
        intro x
        calc
          AbsoluteValue.rpow
              (AbsoluteValue.compAlgEquiv
                e finiteStandardComplexAbsoluteValue)
              s hs0 hs1 x
              = finiteStandardComplexAbsoluteValue (e x) ^ s := rfl
          _ = finiteExtensionNormFormulaValue (K := ℂ) (L := ℂ)
                (AbsoluteValue.rpow
                  finiteStandardComplexAbsoluteValue s hs0 hs1) (e x) := by
                exact (finiteNormExtension_complex_self_normFormulaValue_eq_rpow
                  s hs0 hs1 (e x)).symm
          _ = finiteExtensionNormFormulaValue (K := ℂ) (L := L)
                (AbsoluteValue.rpow
                  finiteStandardComplexAbsoluteValue s hs0 hs1) x := by
                exact (finiteNormExtension_finite_normFormulaValue_algEquiv
                  (AbsoluteValue.rpow
                    finiteStandardComplexAbsoluteValue s hs0 hs1) e x).symm
      complete_extension := by
        exact (finiteRpowCompleteIff
          (AbsoluteValue.compAlgEquiv
            e finiteStandardComplexAbsoluteValue)
          s hs0 hs1).2
          (finiteCompAlgEquivComplete e
            finiteStandardComplexAbsoluteValue
            finiteStandardComplexComplete) }

/-- Algebraicity is preserved when the base field is replaced by a ring
equivalent field and the top algebra structure is transported through the same
equivalence. -/
 theorem finiteIsAlgebraicOfBaseRingEquiv
    {K E L : Type*} [Field K] [Field E] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (σ : K ≃+* E) :
    letI : Algebra E K := RingHom.toAlgebra σ.symm.toRingHom
    letI : Algebra E L :=
      RingHom.toAlgebra ((algebraMap K L).comp σ.symm.toRingHom)
    Algebra.IsAlgebraic E L := by
  let : Algebra E K := RingHom.toAlgebra σ.symm.toRingHom
  let : Algebra E L :=
    RingHom.toAlgebra ((algebraMap K L).comp σ.symm.toRingHom)
  have : IsScalarTower E K L :=
    IsScalarTower.of_algebraMap_eq (fun r => by
      simp [RingHom.algebraMap_toAlgebra])
  let e : K ≃ₐ[E] E := AlgEquiv.ofRingEquiv (f := σ) (by
    intro r
    simp [RingHom.algebraMap_toAlgebra])
  have : Algebra.IsAlgebraic E K := e.symm.isAlgebraic
  exact Algebra.IsAlgebraic.trans E K L

/-- Finite-dimensionality is preserved when the base field is replaced by an
equivalent field and the top algebra structure is transported along the same
equivalence. -/
 theorem finiteNormExtension_finiteDimensional_of_base_ringEquiv
    {K E L : Type*} [Field K] [Field E] [Field L] [Algebra K L]
    [FiniteDimensional K L] (σ : K ≃+* E) :
    letI : Algebra E L :=
      RingHom.toAlgebra ((algebraMap K L).comp σ.symm.toRingHom)
    FiniteDimensional E L := by
  let : Algebra E K := RingHom.toAlgebra σ.symm.toRingHom
  let : Algebra E L :=
    RingHom.toAlgebra ((algebraMap K L).comp σ.symm.toRingHom)
  have : IsScalarTower E K L :=
    IsScalarTower.of_algebraMap_eq (fun r => by
      simp [RingHom.algebraMap_toAlgebra])
  let e : K ≃ₐ[E] E := AlgEquiv.ofRingEquiv (f := σ) (by
    intro r
    simp [RingHom.algebraMap_toAlgebra])
  have : Module.Finite E K := Module.Finite.equiv e.symm.toLinearEquiv
  exact FiniteDimensional.trans E K L

/-- The finite norm formula is preserved by replacing the base field by
an equivalent field, provided the two base absolute values correspond under
that equivalence. -/
 theorem finiteNormExtension_finite_normFormulaValue_base_ringEquiv
    {K E L : Type*} [Field K] [Field E] [Field L] [Algebra K L]
    [FiniteDimensional K L] (σ : K ≃+* E)
    (vK : AbsoluteValue K ℝ) (vE : AbsoluteValue E ℝ)
    (hvσ : ∀ x : K, vE (σ x) = vK x)
    (x : L) :
    letI : Algebra E L :=
      RingHom.toAlgebra ((algebraMap K L).comp σ.symm.toRingHom)
    letI : FiniteDimensional E L :=
      finiteNormExtension_finiteDimensional_of_base_ringEquiv (K := K)
        (E := E) (L := L) σ
    finiteExtensionNormFormulaValue (K := E) (L := L) vE x =
      finiteExtensionNormFormulaValue (K := K) (L := L) vK x := by
  let : Algebra E K := RingHom.toAlgebra σ.symm.toRingHom
  let : Algebra E L :=
    RingHom.toAlgebra ((algebraMap K L).comp σ.symm.toRingHom)
  have : IsScalarTower E K L :=
    IsScalarTower.of_algebraMap_eq (fun r => by
      simp [RingHom.algebraMap_toAlgebra])
  let e : K ≃ₐ[E] E := AlgEquiv.ofRingEquiv (f := σ) (by
    intro r
    simp [RingHom.algebraMap_toAlgebra])
  have : Module.Finite E K := Module.Finite.equiv e.symm.toLinearEquiv
  have : FiniteDimensional E L := FiniteDimensional.trans E K L
  have hfinEK : Module.finrank E K = 1 := by
    rw [e.toLinearEquiv.finrank_eq]
    simp
  have hfin : Module.finrank K L = Module.finrank E L := by
    have hmul := Module.finrank_mul_finrank E K L
    rwa [hfinEK, one_mul] at hmul
  have he : (algebraMap E L).comp σ.toRingHom = algebraMap K L := by
    ext x
    simp [RingHom.algebraMap_toAlgebra]
  have hnorm : Algebra.norm E x = σ (Algebra.norm K x) :=
    (Algebra.norm_eq_of_ringEquiv σ he x).symm
  rw [finiteExtensionNormFormulaValue, finiteExtensionNormFormulaValue]
  rw [hnorm, hvσ, ← hfin]


/-- Transport a finite-extension result across an equivalent base field. -/
 noncomputable def finiteNormExtension_finiteExtensionResult_base_ringEquiv
    {K E L : Type*} [Field K] [Field E] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (σ : K ≃+* E) (vK : AbsoluteValue K ℝ) (vE : AbsoluteValue E ℝ)
    (hvσ : ∀ x : K, vE (σ x) = vK x)
    (R :
      letI : Algebra E L :=
        RingHom.toAlgebra ((algebraMap K L).comp σ.symm.toRingHom)
      letI : FiniteDimensional E L :=
        finiteNormExtension_finiteDimensional_of_base_ringEquiv
          (K := K) (E := E) (L := L) σ
      FiniteNormExtensionFiniteExtensionResult (K := E) (L := L) vE) :
    FiniteNormExtensionFiniteExtensionResult (K := K) (L := L) vK := by
  letI : Algebra E L :=
    RingHom.toAlgebra ((algebraMap K L).comp σ.symm.toRingHom)
  letI : FiniteDimensional E L :=
    finiteNormExtension_finiteDimensional_of_base_ringEquiv
      (K := K) (E := E) (L := L) σ
  exact
    { extension := R.extension
      extends_base := by
        intro x
        have hbase := R.extends_base (σ x)
        have hmap :
            algebraMap E L (σ x) = algebraMap K L x := by
          simp [RingHom.algebraMap_toAlgebra]
        calc
          R.extension (algebraMap K L x)
              = R.extension (algebraMap E L (σ x)) := by rw [hmap]
          _ = vE (σ x) := hbase
          _ = vK x := hvσ x
      unique := by
        intro w hw
        apply R.unique w
        intro z
        have hmap :
            algebraMap E L z = algebraMap K L (σ.symm z) := by
          simp [RingHom.algebraMap_toAlgebra]
        calc
          w (algebraMap E L z)
              = w (algebraMap K L (σ.symm z)) := by rw [hmap]
          _ = vK (σ.symm z) := hw (σ.symm z)
          _ = vE z := by
            simpa using (hvσ (σ.symm z)).symm
      norm_formula := by
        intro x
        calc
          R.extension x
              = finiteExtensionNormFormulaValue (K := E) (L := L) vE x :=
                R.norm_formula x
          _ = finiteExtensionNormFormulaValue (K := K) (L := L) vK x := by
                exact finiteNormExtension_finite_normFormulaValue_base_ringEquiv
                  (K := K) (E := E) (L := L) σ vK vE hvσ x
      complete_extension := R.complete_extension }


/-- the finite-degree norm construction, explicit finite nonarchimedean theorem: in finite degree,
the unique extension is `|N_{L/K}(x)|^(1/[L:K])`, and the finite extension is
complete. -/
noncomputable def finiteNormExtension_nonarchimedean_finite_extension
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : IsCompleteForAbsoluteValue v)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    (hv : v.IsNontrivial) :
    FiniteNormExtensionFiniteExtensionResult (K := K) (L := L) v where
  extension :=
    finiteNormExtension_finite_normFormulaAbsoluteValue (K := K) (L := L)
      v hcomplete hnonarch hv
  extends_base :=
    finiteNormExtension_finite_normFormulaAbsoluteValue_extends_base
      (K := K) (L := L) v hcomplete hnonarch hv
  unique :=
    finiteNormExtension_unique_extension_finite_normFormulaAbsoluteValue
      (K := K) (L := L) v hcomplete hnonarch hv
  norm_formula :=
    finiteNormExtension_finite_normFormulaAbsoluteValue_apply
      (K := K) (L := L) v hcomplete hnonarch hv
  complete_extension :=
    finiteNormExtension_finite_normFormulaAbsoluteValue_complete
      (K := K) (L := L) v hcomplete hnonarch hv

/-- Explicit archimedean finite-extension theorem: after the archimedean
classification, the finite norm formula and completeness reduce to the standard
`ℝ`/`ℂ` cases. -/
noncomputable def finiteNormExtension_archimedean_finite_extension
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : IsCompleteForAbsoluteValue v)
    (harch : LubinTate.Valuations.ArchimedeanAbsoluteValue v) :
    FiniteNormExtensionFiniteExtensionResult (K := K) (L := L) v :=
  Classical.choice <| by
  classical
  have harchStandard : ¬ IsNonarchimedean (v : K → ℝ) := by
    intro hnonarch
    exact harch ((AbsoluteValue.isNonarchimedean_iff_bounded_nat v).1 hnonarch)
  let : CharZero K :=
    AbsoluteValue.charZero_of_not_isNonarchimedean v harchStandard
  rcases AbsoluteValue.ostrowski_of_complete v
      (completeSpace_withAbs_of_isCompleteForAbsoluteValue v hcomplete)
      harchStandard with
    ⟨s, hs0, hs1, hbranch⟩
  rcases hbranch with hreal | hcomplex
  · rcases hreal with ⟨σ, hσ⟩
    let : Algebra ℝ K := RingHom.toAlgebra σ.symm.toRingHom
    let : Algebra ℝ L :=
      RingHom.toAlgebra ((algebraMap K L).comp σ.symm.toRingHom)
    have : Algebra.IsAlgebraic ℝ L :=
      finiteIsAlgebraicOfBaseRingEquiv (K := K) (E := ℝ)
        (L := L) σ
    have : FiniteDimensional ℝ L :=
      finiteNormExtension_finiteDimensional_of_base_ringEquiv (K := K) (E := ℝ)
        (L := L) σ
    let R := finiteNormExtension_real_finite_rpow_extension (L := L) s hs0 hs1
    exact ⟨
      finiteNormExtension_finiteExtensionResult_base_ringEquiv
        (K := K) (E := ℝ) (L := L) σ v
        (AbsoluteValue.rpow
          finiteStandardRealAbsoluteValue s hs0 hs1)
        (fun x => (hσ x).symm) R⟩
  · rcases hcomplex with ⟨σ, hσ⟩
    let : Algebra ℂ K := RingHom.toAlgebra σ.symm.toRingHom
    let : Algebra ℂ L :=
      RingHom.toAlgebra ((algebraMap K L).comp σ.symm.toRingHom)
    have : Algebra.IsAlgebraic ℂ L :=
      finiteIsAlgebraicOfBaseRingEquiv (K := K) (E := ℂ)
        (L := L) σ
    have : FiniteDimensional ℂ L :=
      finiteNormExtension_finiteDimensional_of_base_ringEquiv (K := K) (E := ℂ)
        (L := L) σ
    let R := finiteNormExtension_complex_finite_rpow_extension (L := L) s hs0 hs1
    exact ⟨
      finiteNormExtension_finiteExtensionResult_base_ringEquiv
        (K := K) (E := ℂ) (L := L) σ v
        (AbsoluteValue.rpow
          finiteStandardComplexAbsoluteValue s hs0 hs1)
        (fun x => (hσ x).symm) R⟩

/-- the finite-degree norm construction, explicit finite theorem for the nontrivial
valuations: in finite degree the unique extension is the norm formula, and the
finite extension is complete. -/
noncomputable def finiteNormExtension_finite_extension
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ)
    (hcomplete : IsCompleteForAbsoluteValue v)
    (hv : v.IsNontrivial) :
    FiniteNormExtensionFiniteExtensionResult (K := K) (L := L) v := by
  by_cases hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v
  · exact finiteNormExtension_nonarchimedean_finite_extension
      v hcomplete hnonarch hv
  · exact finiteNormExtension_archimedean_finite_extension
      v hcomplete hnonarch

end Valuations
end AlgebraicNumberTheory

end

end
