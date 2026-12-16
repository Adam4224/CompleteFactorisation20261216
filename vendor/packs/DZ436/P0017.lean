-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.Analysis.Normed.Field.WithAbs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.Topology.UniformSpace.AbsoluteValue
public import DZ436.P0015
public import Mathlib.RingTheory.AdicCompletion.Basic
public import DZ436.P0013
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Valuation.Integral
public import Mathlib.RingTheory.Valuation.RamificationGroup
public import Mathlib.FieldTheory.Normal.Basic

@[expose] public section

-- Begin source: ValuedFieldTheory.Valuation.AbsoluteValue.Completeness
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Minimal absolute-value norm API

This file keeps only the lightweight explicit definitions used by the
current Section 4 formalization.  The old experimental completion and norm
formula development was removed because it duplicated mathlib APIs and no
longer compiled.
-/

noncomputable section

namespace AlgebraicNumberTheory
namespace Valuations

/-- A valued field is complete if it is complete for the uniformity
induced by its absolute value. -/
def IsCompleteForAbsoluteValue {K : Type*} [Field K] (v : AbsoluteValue K ℝ) : Prop :=
  @CompleteSpace K v.uniformSpace

/-- The uniformity attached directly to an absolute value agrees with the
uniformity coming from the normed-field structure induced by that absolute
value. -/
theorem absoluteValue_uniformSpace_eq_toNormedField
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) :
    v.uniformSpace = (AbsoluteValue.toNormedField v).toUniformSpace := by
  let : NormedField K := AbsoluteValue.toNormedField v
  ext s
  rw [(AbsoluteValue.hasBasis_uniformity v).mem_iff,
    Metric.uniformity_basis_dist.mem_iff]
  have hdist : ∀ p : K × K, dist p.1 p.2 = v (p.1 - p.2) := by
    intro p
    change v (-p.1 + p.2) = v (p.1 - p.2)
    simpa [sub_eq_add_neg, add_comm] using (v.map_sub p.1 p.2).symm
  simp [hdist, AbsoluteValue.map_sub]

/-- Completeness in the absolute-value uniformity is the same as
completeness of the corresponding `WithAbs` normed field. -/
theorem absoluteValueCompleteness_completeSpace_withAbs_iff_complete
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) :
    CompleteSpace (WithAbs v) ↔ IsCompleteForAbsoluteValue v := by
  let : NormedField K := AbsoluteValue.toNormedField v
  let e : WithAbs v ≃ᵢ K :=
    { toEquiv := (WithAbs.equiv v).toEquiv
      isometry_toFun := by
        rw [isometry_iff_dist_eq]
        intro x y
        simp only [dist_eq_norm_sub,
          WithAbs.norm_eq_apply_ofAbs, WithAbs.ofAbs_sub]
        rfl }
  rw [e.completeSpace_iff]
  change @CompleteSpace K (AbsoluteValue.toNormedField v).toUniformSpace ↔
    @CompleteSpace K v.uniformSpace
  rw [← absoluteValue_uniformSpace_eq_toNormedField v]

/-- A complete valued field is complete as the corresponding `WithAbs`
normed field. -/
theorem completeSpace_withAbs_of_isCompleteForAbsoluteValue
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hcomplete : IsCompleteForAbsoluteValue v) :
    CompleteSpace (WithAbs v) :=
  (absoluteValueCompleteness_completeSpace_withAbs_iff_complete v).2 hcomplete

/-- Sequence form of the sequential completeness criterion: a complete valued field is exactly one
where every Cauchy sequence in the absolute-value topology converges. -/
theorem absoluteValueCompleteness_complete_iff_cauchySeq_converges
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) :
    IsCompleteForAbsoluteValue v ↔
      ∀ u : ℕ → WithAbs v, CauchySeq u →
        ∃ a : WithAbs v, Filter.Tendsto u Filter.atTop (nhds a) := by
  constructor
  · intro hcomplete u hu
    let : CompleteSpace (WithAbs v) :=
      completeSpace_withAbs_of_isCompleteForAbsoluteValue v hcomplete
    exact cauchySeq_tendsto_of_complete hu
  · intro hseq
    exact (absoluteValueCompleteness_completeSpace_withAbs_iff_complete v).1
      (Metric.complete_of_cauchySeq_tendsto hseq)

/-- The nontrivial-valuation convention excludes the trivial valuation; this supplies the
corresponding mathlib `NontriviallyNormedField` instance for `WithAbs v`. -/
@[reducible]
def withAbsNontriviallyNormedField
    {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (hv : v.IsNontrivial) :
    NontriviallyNormedField (WithAbs v) :=
  NontriviallyNormedField.ofNormNeOne
    (by
      rcases hv with ⟨x, hx0, hx1⟩
      refine ⟨(WithAbs.equiv v).symm x, ?_, ?_⟩
      · intro hx
        apply hx0
        simpa using congrArg (WithAbs.equiv v) hx
      · simpa [WithAbs.norm_eq_apply_ofAbs] using hx1)

/-- The finite-degree norm-formula candidate:
`x ↦ |N_{L/K}(x)|^{1/[L:K]}`. -/
def finiteExtensionNormFormulaValue
    {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ) (x : L) : ℝ :=
  Real.rpow (v (Algebra.norm K x)) (1 / (Module.finrank K L : ℝ))

/-- The finite-degree norm formula candidate is nonnegative. -/
theorem finiteExtensionNormFormulaValue_nonneg
    {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (v : AbsoluteValue K ℝ) (x : L) :
    0 ≤ finiteExtensionNormFormulaValue v x :=
  Real.rpow_nonneg (v.nonneg _) _

end Valuations
end AlgebraicNumberTheory

end

end

-- Begin source: ValuedFieldTheory.Valuation.AbsoluteValue.PrincipalAdicCompleteness
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Principal adic filtrations in complete nonarchimedean valuation rings

For a complete nonarchimedean absolute value, a nonzero element of the open
unit ball generates a separated and precomplete principal filtration on the
closed unit ball.  These facts are shared by the coefficientwise Hensel
construction and the irreducible-polynomial coefficient estimate.
-/

noncomputable section

namespace AlgebraicNumberTheory
namespace Valuations

/-- Membership in the `π`-adic principal power is exactly the corresponding
absolute-value bound on the closed unit ball of a nonarchimedean valued field. -/
theorem principal_pow_mem_iff_abs_le
    {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    {π x : absoluteValueValuationSubring v hnonarch}
    (hπne : π ≠ 0) (n : ℕ) :
    x ∈ (Ideal.span ({π} : Set
        (absoluteValueValuationSubring v hnonarch))) ^ n ↔
      v (x : K) ≤ v ((π : absoluteValueValuationSubring v hnonarch) : K) ^ n := by
  let V := absoluteValueValuationSubring v hnonarch
  have hπK_ne : ((π : V) : K) ≠ 0 := by
    intro hzero
    exact hπne (Subtype.ext hzero)
  constructor
  · intro hx
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx
    rcases hx with ⟨c, hc⟩
    have hc_abs : v ((c : V) : K) ≤ 1 :=
      (mem_absoluteValueValuationSubring_iff
        v hnonarch ((c : V) : K)).1 c.property
    calc
      v (x : K) = v ((((π : V) : K) ^ n) * ((c : V) : K)) := by
        exact congrArg (fun y : V => v ((y : V) : K)) hc
      _ = v (((π : V) : K) ^ n) * v ((c : V) : K) := by rw [v.map_mul]
      _ = v ((π : V) : K) ^ n * v ((c : V) : K) := by rw [map_pow]
      _ ≤ v ((π : V) : K) ^ n * 1 :=
        mul_le_mul_of_nonneg_left hc_abs (pow_nonneg (v.nonneg _) n)
      _ = v ((π : V) : K) ^ n := by rw [mul_one]
  · intro hx
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    let cK : K := (x : K) / (((π : V) : K) ^ n)
    have hπpow_pos : 0 < v (((π : V) : K) ^ n) := by
      exact v.pos (pow_ne_zero n hπK_ne)
    have hcK_mem : cK ∈ V := by
      rw [mem_absoluteValueValuationSubring_iff]
      have hdiv :
          v cK = v (x : K) / v (((π : V) : K) ^ n) := by
        change v ((x : K) / (((π : V) : K) ^ n)) =
          v (x : K) / v (((π : V) : K) ^ n)
        rw [div_eq_mul_inv, v.map_mul, map_inv₀, div_eq_mul_inv]
      rw [hdiv]
      exact div_le_one_of_le₀ (by simpa [map_pow] using hx) (le_of_lt hπpow_pos)
    refine ⟨⟨cK, hcK_mem⟩, ?_⟩
    apply Subtype.ext
    change (x : K) = (((π : V) : K) ^ n) * cK
    change (x : K) =
      (((π : V) : K) ^ n) * ((x : K) / (((π : V) : K) ^ n))
    rw [mul_comm, div_mul_cancel₀]
    exact pow_ne_zero n hπK_ne

/-- Principal congruence modulo `(π)^n` is exactly an absolute-value bound for
the difference. -/
theorem principal_smodEq_iff_abs_sub_le
    {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    {π x y : absoluteValueValuationSubring v hnonarch}
    (hπne : π ≠ 0) {n : ℕ} :
    x ≡ y [SMOD
      ((Ideal.span ({π} : Set
        (absoluteValueValuationSubring v hnonarch))) ^ n •
          ⊤ : Submodule
            (absoluteValueValuationSubring v hnonarch)
            (absoluteValueValuationSubring v hnonarch))] ↔
    v ((x : K) - (y : K)) ≤
      v ((π : absoluteValueValuationSubring v hnonarch) : K) ^ n := by
  let V := absoluteValueValuationSubring v hnonarch
  constructor
  · intro hxy
    have hmem : (x - y : V) ∈ (Ideal.span ({π} : Set V)) ^ n := by
      have h := SModEq.sub_mem.mp hxy
      simpa [smul_eq_mul, Ideal.mul_top, V] using h
    simpa using
      (principal_pow_mem_iff_abs_le
        v hnonarch (π := π) (x := x - y) hπne n).1 hmem
  · intro hxy
    rw [SModEq.sub_mem]
    have hmem : (x - y : V) ∈ (Ideal.span ({π} : Set V)) ^ n := by
      rw [principal_pow_mem_iff_abs_le
        v hnonarch (π := π) (x := x - y) hπne n]
      simpa using hxy
    simpa [smul_eq_mul, Ideal.mul_top, V] using hmem

/-- Forward direction of
`principal_smodEq_iff_abs_sub_le`. -/
theorem abs_sub_le_of_principal_smodEq
    {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    {π x y : absoluteValueValuationSubring v hnonarch}
    (hπne : π ≠ 0) {n : ℕ}
    (hxy : x ≡ y [SMOD
      ((Ideal.span ({π} : Set
        (absoluteValueValuationSubring v hnonarch))) ^ n •
          ⊤ : Submodule
            (absoluteValueValuationSubring v hnonarch)
            (absoluteValueValuationSubring v hnonarch))]) :
    v ((x : K) - (y : K)) ≤
      v ((π : absoluteValueValuationSubring v hnonarch) : K) ^ n :=
  (principal_smodEq_iff_abs_sub_le
    v hnonarch (π := π) (x := x) (y := y) hπne).1 hxy

/-- Principal separatedness for the element `π` chosen in the proof, as
soon as `π` is a nonzero element of the open unit ball. -/
theorem principalHausdorff_of_nonzero_mem_maximalIdeal
    {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    {π : absoluteValueValuationSubring v hnonarch}
    (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch)) :
    IsHausdorff (Ideal.span ({π} : Set
      (absoluteValueValuationSubring v hnonarch)))
      (absoluteValueValuationSubring v hnonarch) := by
  let V := absoluteValueValuationSubring v hnonarch
  refine ⟨?_⟩
  intro x hx
  have hπ_abs_lt : v ((π : V) : K) < 1 :=
    (absoluteValueValuationSubring_mem_maximalIdeal_iff_abs_lt_one
      v hnonarch π).1 hπmem
  have hπK_ne : ((π : V) : K) ≠ 0 := by
    intro hzero
    exact hπne (Subtype.ext hzero)
  by_contra hxne
  have hxK_ne : (x : K) ≠ 0 := by
    intro hxzero
    exact hxne (Subtype.ext hxzero)
  have hx_abs_pos : 0 < v (x : K) := v.pos hxK_ne
  rcases exists_pow_lt_of_lt_one hx_abs_pos hπ_abs_lt with ⟨n, hn⟩
  have hxmem : x ∈ (Ideal.span ({π} : Set V)) ^ n := by
    have h := (SModEq.zero.mp (hx n))
    simpa [smul_eq_mul, Ideal.mul_top, V] using h
  have hx_abs_le :=
    (principal_pow_mem_iff_abs_le
      v hnonarch (π := π) (x := x) hπne n).1 hxmem
  exact not_lt_of_ge hx_abs_le hn

/-- Principal precompleteness for the element `π` chosen in the proof,
deduced from completeness of the valued field. -/
theorem principalPrecomplete_of_complete
    {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ)
    (hcomplete : IsCompleteForAbsoluteValue v)
    (hnonarch : LubinTate.Valuations.NonarchimedeanAbsoluteValue v)
    {π : absoluteValueValuationSubring v hnonarch}
    (hπne : π ≠ 0)
    (hπmem : π ∈ IsLocalRing.maximalIdeal
      (absoluteValueValuationSubring v hnonarch)) :
    IsPrecomplete (Ideal.span ({π} : Set
      (absoluteValueValuationSubring v hnonarch)))
      (absoluteValueValuationSubring v hnonarch) := by
  let V := absoluteValueValuationSubring v hnonarch
  let I : Ideal V := Ideal.span ({π} : Set V)
  have hπ_abs_lt : v ((π : V) : K) < 1 :=
    (absoluteValueValuationSubring_mem_maximalIdeal_iff_abs_lt_one
      v hnonarch π).1 hπmem
  have hπK_ne : ((π : V) : K) ≠ 0 := by
    intro hzero
    exact hπne (Subtype.ext hzero)
  have hπ_abs_pos : 0 < v ((π : V) : K) := v.pos hπK_ne
  refine ⟨?_⟩
  intro f hf
  let u : ℕ → WithAbs v := fun n => (WithAbs.equiv v).symm ((f n : V) : K)
  have hu : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rcases exists_pow_lt_of_lt_one hε hπ_abs_lt with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    intro m hm n hn
    wlog hmn : m ≤ n generalizing m n with H
    · have hnm : n ≤ m := le_of_not_ge hmn
      simpa [dist_comm] using H n hn m hm hnm
    have hsub_le :
        v (((f m : V) : K) - ((f n : V) : K)) ≤
          v ((π : V) : K) ^ m :=
      abs_sub_le_of_principal_smodEq
        v hnonarch (π := π) hπne (hf hmn)
    have hpow_le : v ((π : V) : K) ^ m ≤ v ((π : V) : K) ^ N :=
      pow_le_pow_of_le_one (le_of_lt hπ_abs_pos) hπ_abs_lt.le hm
    have hdist_le :
        dist (u m) (u n) ≤ v ((π : V) : K) ^ N := by
      calc
        dist (u m) (u n) =
            v (((f m : V) : K) - ((f n : V) : K)) := by
          simp [u, dist_eq_norm, WithAbs.norm_eq_apply_ofAbs]
        _ ≤ v ((π : V) : K) ^ m := hsub_le
        _ ≤ v ((π : V) : K) ^ N := hpow_le
    exact hdist_le.trans_lt hN
  rcases (absoluteValueCompleteness_complete_iff_cauchySeq_converges v).1
      hcomplete u hu with
    ⟨a, ha⟩
  let aK : K := WithAbs.equiv v a
  have ha_dist_lt_one : ∃ N : ℕ, dist (u N) a < 1 := by
    rcases Filter.eventually_atTop.1
        ((Metric.tendsto_nhds.mp ha) 1 zero_lt_one) with
      ⟨N, hN⟩
    exact ⟨N, hN N le_rfl⟩
  rcases ha_dist_lt_one with ⟨N₁, hN₁⟩
  have ha_sub_lt_one :
      v (aK - ((f N₁ : V) : K)) < 1 := by
    have hfa : v (((f N₁ : V) : K) - aK) < 1 := by
      simpa [aK, u, dist_eq_norm, WithAbs.norm_eq_apply_ofAbs] using hN₁
    have hneg : aK - ((f N₁ : V) : K) = -(((f N₁ : V) : K) - aK) := by
      ring
    rw [hneg]
    rw [v.map_neg]
    simpa using hfa
  have ha_mem : aK ∈ V := by
    rw [mem_absoluteValueValuationSubring_iff]
    have hfN_mem : v (((f N₁ : V) : K)) ≤ 1 :=
      (mem_absoluteValueValuationSubring_iff
        v hnonarch (((f N₁ : V) : K))).1 (f N₁).property
    calc
      v aK = v (((f N₁ : V) : K) + (aK - ((f N₁ : V) : K))) := by
        ring_nf
      _ ≤ max (v (((f N₁ : V) : K))) (v (aK - ((f N₁ : V) : K))) :=
        LubinTate.Valuations.strong_triangle_of_nonarchimedean
          v hnonarch (((f N₁ : V) : K)) (aK - ((f N₁ : V) : K))
      _ ≤ 1 := max_le hfN_mem ha_sub_lt_one.le
  let L : V := ⟨aK, ha_mem⟩
  refine ⟨L, ?_⟩
  intro n
  have hπpow_pos : 0 < v ((π : V) : K) ^ n :=
    pow_pos hπ_abs_pos n
  rcases Filter.eventually_atTop.1
      ((Metric.tendsto_nhds.mp ha) (v ((π : V) : K) ^ n) hπpow_pos) with
    ⟨N₀, hN₀⟩
  let N : ℕ := max n N₀
  have hnN : n ≤ N := le_max_left n N₀
  have hN₀N : N₀ ≤ N := le_max_right n N₀
  have hsub_le :
      v (((f n : V) : K) - ((f N : V) : K)) ≤
        v ((π : V) : K) ^ n :=
    abs_sub_le_of_principal_smodEq
      v hnonarch (π := π) hπne (hf hnN)
  have hN_lim :
      v (((f N : V) : K) - aK) ≤ v ((π : V) : K) ^ n := by
    have hdist := hN₀ N hN₀N
    exact le_of_lt (by
      simpa [aK, u, dist_eq_norm, WithAbs.norm_eq_apply_ofAbs] using hdist)
  have hdiff_le :
      v (((f n : V) : K) - (L : K)) ≤ v ((π : V) : K) ^ n := by
    calc
      v (((f n : V) : K) - (L : K)) =
          v ((((f n : V) : K) - ((f N : V) : K)) +
              (((f N : V) : K) - (L : K))) := by
        ring_nf
      _ ≤ max
          (v (((f n : V) : K) - ((f N : V) : K)))
          (v (((f N : V) : K) - (L : K))) :=
        LubinTate.Valuations.strong_triangle_of_nonarchimedean
          v hnonarch
          (((f n : V) : K) - ((f N : V) : K))
          (((f N : V) : K) - (L : K))
      _ ≤ v ((π : V) : K) ^ n := max_le hsub_le hN_lim
  exact
    (principal_smodEq_iff_abs_sub_le
      v hnonarch (π := π) (x := f n) (y := L) hπne).2
      (by simpa [L] using hdiff_le)

end Valuations
end AlgebraicNumberTheory

end

end

-- Begin source: ValuedFieldTheory.Valuation.DiscreteValuationField.ChevalleyExtension
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

namespace ValuationTheory

/-!
# Chevalley's valuation extension theorem

Mathlib has the predicate `Valuation.HasExtension` and the induced valuation
subring/residue-field API.  This file proves the field-extension form of
Chevalley's valuation extension theorem from mathlib's maximal local subring
construction: a local subring of a field is dominated by a valuation subring.
-/

noncomputable section

universe u v w x y z

namespace DiscreteValuationField
namespace Valuation

open ValuationTheory.DiscreteValuationField.ResidueField

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
variable {ΓK : Type w} [LinearOrderedCommGroupWithZero ΓK]

/-- A valuation on `K` has some extension to the field extension `L / K`.

Chevalley's extension theorem is precisely the general existence theorem for
this predicate under algebraic field-extension hypotheses. -/
def HasSomeExtensionTo (vK : _root_.Valuation K ΓK) : Prop :=
  ∃ ΓL : Type v,
    ∃ _ : LinearOrderedCommGroupWithZero ΓL,
      ∃ vL : _root_.Valuation L ΓL, vK.HasExtension vL

/-- If a valuation subring `B` of the extension field dominates the base
valuation ring locally, then any base-field element whose image lies in `B`
already lies in the base valuation ring. -/
theorem mem_base_valuationSubring_of_lift_mem
    (vK : _root_.Valuation K ΓK)
    (B : ValuationSubring L)
    (hB : ∀ x : vK.valuationSubring, algebraMap vK.valuationSubring L x ∈ B.toSubring)
    (hlocal : IsLocalHom
      ((algebraMap vK.valuationSubring L).codRestrict B.toSubring hB))
    {x : K} (hxB : algebraMap K L x ∈ B.toSubring) :
    x ∈ vK.valuationSubring := by
  let A := vK.valuationSubring
  rcases A.mem_or_inv_mem x with hxA | hxinvA
  · exact hxA
  · by_cases hx0 : x = 0
    · simp [hx0]
    let y : A := ⟨x⁻¹, hxinvA⟩
    let f : A →+* B.toSubring :=
      (algebraMap A L).codRestrict B.toSubring hB
    let : IsLocalHom f := by
      dsimp [f, A]
      exact hlocal
    have hfy_unit : IsUnit (f y) := by
      apply IsUnit.of_mul_eq_one (⟨algebraMap K L x, hxB⟩ : B.toSubring)
      ext
      change (algebraMap K L) (x⁻¹) * (algebraMap K L) x = 1
      rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
    have hy_unit : IsUnit y := IsUnit.of_map f y hfy_unit
    have hy_val : A.valuation (x⁻¹) = 1 := by
      simpa [y] using (A.valuation_eq_one_iff y).1 hy_unit
    have hx_val : A.valuation x = 1 := by
      rw [← inv_inv x, map_inv₀, hy_val, inv_one]
    exact A.mem_of_valuation_le_one x hx_val.le

/-- Chevalley's theorem in valuation-subring form.

For any field extension `L / K`, a valuation subring of `K` admits a dominating
valuation subring of `L`, and the original valuation subring is exactly the
pullback of the extension valuation subring along `K → L`.  This is the
construction-level statement behind `chevalley_hasSomeExtensionTo`; downstream
finite-extension arguments can use the returned subring `B` before passing to
its canonical valuation. -/
theorem exists_extension_valuationSubring
    (vK : _root_.Valuation K ΓK) :
    ∃ B : ValuationSubring L,
      ∃ hB : ∀ x : vK.valuationSubring,
        algebraMap vK.valuationSubring L x ∈ B.toSubring,
        IsLocalHom
          ((algebraMap vK.valuationSubring L).codRestrict B.toSubring hB) ∧
        ∀ x : K, algebraMap K L x ∈ B.toSubring ↔
          x ∈ vK.valuationSubring := by
  obtain ⟨B, hB, hlocal⟩ :=
    IsLocalRing.exists_factor_valuationRing
      (f := algebraMap vK.valuationSubring L)
  refine ⟨B, hB, hlocal, ?_⟩
  intro x
  constructor
  · intro hxB
    exact mem_base_valuationSubring_of_lift_mem vK B hB hlocal hxB
  · intro hxA
    have hxB :
        algebraMap vK.valuationSubring L
            (⟨x, hxA⟩ : vK.valuationSubring) ∈ B.toSubring :=
      hB ⟨x, hxA⟩
    rw [IsScalarTower.algebraMap_apply vK.valuationSubring K L] at hxB
    simpa using hxB

/-- Exact pullback of valuation subrings gives a `HasExtension` proof for the
canonical valuation attached to the target valuation subring. -/
theorem hasExtension_valuation_of_valuationSubring_pullback
    (vK : _root_.Valuation K ΓK) (B : ValuationSubring L)
    (hpullback : ∀ x : K, algebraMap K L x ∈ B.toSubring ↔
      x ∈ vK.valuationSubring) :
    vK.HasExtension B.valuation := by
  apply _root_.Valuation.HasExtension.ofComapInteger
  apply le_antisymm
  · intro x hx
    have hxB : algebraMap K L x ∈ B.toSubring := by
      exact B.mem_of_valuation_le_one _ hx
    have hxA : x ∈ vK.valuationSubring := (hpullback x).1 hxB
    exact (vK.mem_integer_iff x).2
      ((vK.mem_valuationSubring_iff x).2 hxA)
  · intro x hx
    have hxA : x ∈ vK.valuationSubring := by
      exact (vK.mem_valuationSubring_iff x).1
        ((vK.mem_integer_iff x).1 hx)
    have hxB : algebraMap K L x ∈ B.toSubring := (hpullback x).2 hxA
    exact (B.valuation_le_one_iff (algebraMap K L x)).2 hxB

/-- A `HasExtension` proof for the canonical valuation attached to a valuation
subring gives exact pullback of valuation subrings. -/
theorem valuationSubring_pullback_of_hasExtension_valuation
    (vK : _root_.Valuation K ΓK) (B : ValuationSubring L)
    [vK.HasExtension B.valuation] (x : K) :
    algebraMap K L x ∈ B.toSubring ↔ x ∈ vK.valuationSubring := by
  constructor
  · intro hxB
    have hx_le : B.valuation (algebraMap K L x) ≤ 1 :=
      (B.valuation_le_one_iff (algebraMap K L x)).2 hxB
    have hxK_le : vK x ≤ 1 :=
      (_root_.Valuation.HasExtension.val_map_le_one_iff vK B.valuation x).1 hx_le
    exact (vK.mem_valuationSubring_iff x).1 hxK_le
  · intro hxK
    have hxK_le : vK x ≤ 1 :=
      (vK.mem_valuationSubring_iff x).2 hxK
    have hx_le : B.valuation (algebraMap K L x) ≤ 1 :=
      (_root_.Valuation.HasExtension.val_map_le_one_iff vK B.valuation x).2 hxK_le
    exact (B.valuation_le_one_iff (algebraMap K L x)).1 hx_le

/-- For the canonical valuation attached to a valuation subring of the target
field, `HasExtension` is equivalent to exact pullback of valuation subrings. -/
theorem hasExtension_valuation_iff_valuationSubring_pullback
    (vK : _root_.Valuation K ΓK) (B : ValuationSubring L) :
    vK.HasExtension B.valuation ↔
      ∀ x : K, algebraMap K L x ∈ B.toSubring ↔
        x ∈ vK.valuationSubring := by
  constructor
  · intro hExt
    let : vK.HasExtension B.valuation := hExt
    exact valuationSubring_pullback_of_hasExtension_valuation vK B
  · intro hpullback
    exact hasExtension_valuation_of_valuationSubring_pullback vK B hpullback

/-- Every element integral over the base valuation ring lies in any valuation
ring extending the base valuation.  This is the valuation-theoretic integral
closure bridge used before specializing to complete or Henselian DVFs. -/
theorem integralClosure_mem_valuationSubring_of_hasExtension
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : _root_.Valuation K ΓK) (vL : _root_.Valuation L ΓL)
    [vK.HasExtension vL] (z : integralClosure vK.valuationSubring L) :
    (z : L) ∈ vL.valuationSubring := by
  have hz_base : IsIntegral vK.valuationSubring (z : L) :=
    z.2
  have hz_target : IsIntegral vL.valuationSubring (z : L) :=
    IsIntegral.tower_top (A := vL.valuationSubring) hz_base
  exact _root_.Valuation.Integers.mem_of_integral
    (_root_.Valuation.valuationSubring.integers (v := vL)) hz_target

/-- The actual integral closure over the base valuation ring has exact
pullback to the base field: a base-field element is integral over the base
valuation ring in the extension field exactly when it already belongs to the
base valuation ring.

This is the construction-level input needed to turn the actual integral
closure into a valuation subring extending `vK` once the Henselian frontier
proves the valuative dichotomy for that integral closure. -/
theorem algebraMap_mem_integralClosure_valuationSubring_iff
    (vK : _root_.Valuation K ΓK) (a : K) :
    algebraMap K L a ∈ (integralClosure vK.valuationSubring L).toSubring ↔
      a ∈ vK.valuationSubring := by
  let A := vK.valuationSubring
  constructor
  · intro ha
    have ha_integral_L : IsIntegral A (algebraMap K L a) := ha
    have ha_integral_K : IsIntegral A a := by
      let f : K →ₐ[A] L := IsScalarTower.toAlgHom A K L
      exact (isIntegral_algHom_iff f (RingHom.injective _)).mp ha_integral_L
    have hclosed : IsIntegrallyClosedIn A K :=
      (isIntegrallyClosed_iff_isIntegrallyClosedIn (R := A) (K := K)).mp
        inferInstance
    let : IsIntegrallyClosedIn A K := hclosed
    rcases IsIntegrallyClosedIn.algebraMap_eq_of_integral
        (R := A) (A := K) ha_integral_K with
      ⟨b, hb⟩
    rw [← hb]
    exact b.2
  · intro ha
    change algebraMap A L (⟨a, ha⟩ : A) ∈
      (integralClosure A L).toSubring
    exact algebraMap_mem (integralClosure A L) (⟨a, ha⟩ : A)

/-- If the actual integral closure over the base valuation ring satisfies the
valuation-ring dichotomy inside the extension field, then it is the underlying
subring of an actual `ValuationSubring L`.

This is not a replacement for the Henselian uniqueness theorem: the remaining
frontier is to prove the dichotomy from Henselian hypotheses.  The theorem
constructs the valuation object that that proof will feed into. -/
def integralClosureValuationSubringOfMemOrInv
    (vK : _root_.Valuation K ΓK)
    (hval :
      ∀ z : L,
        z ∈ (integralClosure vK.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure vK.valuationSubring L).toSubring) :
    ValuationSubring L :=
  ValuationSubring.ofSubring
    (integralClosure vK.valuationSubring L).toSubring hval

/-- The Chevalley valuation ring contains every integral element or its inverse. -/
@[simp] theorem mem_integralClosureValuationSubringOfMemOrInv
    (vK : _root_.Valuation K ΓK)
    (hval :
      ∀ z : L,
        z ∈ (integralClosure vK.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure vK.valuationSubring L).toSubring)
    (z : L) :
    z ∈ integralClosureValuationSubringOfMemOrInv (L := L) vK hval ↔
      z ∈ (integralClosure vK.valuationSubring L).toSubring :=
  ValuationSubring.mem_ofSubring _ _ z

/-- The valuation subring built from the actual integral closure has exact
base-field pullback. -/
theorem integralClosureValuationSubringOfMemOrInv_pullback
    (vK : _root_.Valuation K ΓK)
    (hval :
      ∀ z : L,
        z ∈ (integralClosure vK.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure vK.valuationSubring L).toSubring)
    (a : K) :
    algebraMap K L a ∈
        integralClosureValuationSubringOfMemOrInv (L := L) vK hval ↔
      a ∈ vK.valuationSubring := by
  rw [mem_integralClosureValuationSubringOfMemOrInv]
  exact algebraMap_mem_integralClosure_valuationSubring_iff (L := L) vK a

/-- Once the actual integral closure over the base valuation ring has been
proved to be a valuation subring, its canonical valuation is an extension of
the base valuation. -/
theorem integralClosureValuationSubringOfMemOrInv_hasExtension
    (vK : _root_.Valuation K ΓK)
    (hval :
      ∀ z : L,
        z ∈ (integralClosure vK.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure vK.valuationSubring L).toSubring) :
    vK.HasExtension
      (integralClosureValuationSubringOfMemOrInv (L := L) vK hval).valuation := by
  exact hasExtension_valuation_of_valuationSubring_pullback vK
    (integralClosureValuationSubringOfMemOrInv (L := L) vK hval)
    (integralClosureValuationSubringOfMemOrInv_pullback (L := L) vK hval)

/-- The valuation subring built from the actual integral closure is the actual
integral closure of the base valuation ring in the extension field.

This removes the earlier packaging gap: after the Henselian frontier supplies
the valuative dichotomy for `integralClosure vK.valuationSubring L`, the
constructed valuation subring carries the canonical extension valuation and
satisfies the defining `IsIntegralClosure` equivalence, not merely equality of
underlying subrings. -/
theorem integralClosureValuationSubringOfMemOrInv_isIntegralClosure
    (vK : _root_.Valuation K ΓK)
    (hval :
      ∀ z : L,
        z ∈ (integralClosure vK.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure vK.valuationSubring L).toSubring) :
    let B := integralClosureValuationSubringOfMemOrInv (L := L) vK hval
    letI : vK.HasExtension B.valuation :=
      integralClosureValuationSubringOfMemOrInv_hasExtension (L := L) vK hval
    IsIntegralClosure B vK.valuationSubring L := by
  let B := integralClosureValuationSubringOfMemOrInv (L := L) vK hval
  let : vK.HasExtension B.valuation :=
    integralClosureValuationSubringOfMemOrInv_hasExtension (L := L) vK hval
  change IsIntegralClosure B vK.valuationSubring L
  refine
    { algebraMap_injective := Subtype.coe_injective
      isIntegral_iff := ?_ }
  intro z
  constructor
  · intro hz
    refine ⟨⟨z, ?_⟩, ?_⟩
    · exact
        (mem_integralClosureValuationSubringOfMemOrInv
          (L := L) vK hval z).2 hz
    · rfl
  · rintro ⟨y, rfl⟩
    exact
      (mem_integralClosureValuationSubringOfMemOrInv
        (L := L) vK hval (y : L)).1 y.2

/-- The integral-closure valuation subring is contained in every valuation
subring whose canonical valuation extends the base valuation. -/
theorem integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : _root_.Valuation K ΓK) (vL : _root_.Valuation L ΓL)
    (hval :
      ∀ z : L,
        z ∈ (integralClosure vK.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure vK.valuationSubring L).toSubring)
    [vK.HasExtension vL] :
    integralClosureValuationSubringOfMemOrInv (L := L) vK hval ≤
      vL.valuationSubring := by
  intro z hz
  have hz_integral :
      z ∈ (integralClosure vK.valuationSubring L).toSubring := by
    exact
      (mem_integralClosureValuationSubringOfMemOrInv
        (L := L) vK hval z).1 hz
  exact integralClosure_mem_valuationSubring_of_hasExtension
    (L := L) vK vL ⟨z, hz_integral⟩

/-- Construction-level package for the integral-closure valuation subring:
the actual integral closure, once it satisfies the valuation-ring dichotomy,
is a valuation subring whose canonical valuation extends the base valuation. -/
theorem exists_integralClosure_valuationSubring_of_forall_mem_or_inv
    (vK : _root_.Valuation K ΓK)
    (hval :
      ∀ z : L,
        z ∈ (integralClosure vK.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure vK.valuationSubring L).toSubring) :
    ∃ B : ValuationSubring L,
      B.toSubring = (integralClosure vK.valuationSubring L).toSubring ∧
        vK.HasExtension B.valuation := by
  refine ⟨integralClosureValuationSubringOfMemOrInv (L := L) vK hval,
    rfl, ?_⟩
  exact integralClosureValuationSubringOfMemOrInv_hasExtension (L := L) vK hval

/-- Construction-level package for the actual integral-closure valuation
subring, including the integral-closure proof itself.  The second witness is
kept explicit so downstream proofs can install it as an instance only where
they need the induced algebra structure from the base valuation ring. -/
theorem exists_integralClosure_valuationSubring_isIntegralClosure_of_forall_mem_or_inv
    (vK : _root_.Valuation K ΓK)
    (hval :
      ∀ z : L,
        z ∈ (integralClosure vK.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure vK.valuationSubring L).toSubring) :
    ∃ B : ValuationSubring L,
      ∃ hExt : vK.HasExtension B.valuation,
        letI : vK.HasExtension B.valuation := hExt
        B.toSubring = (integralClosure vK.valuationSubring L).toSubring ∧
          IsIntegralClosure B vK.valuationSubring L := by
  let B := integralClosureValuationSubringOfMemOrInv (L := L) vK hval
  let hExt : vK.HasExtension B.valuation :=
    integralClosureValuationSubringOfMemOrInv_hasExtension (L := L) vK hval
  refine ⟨B, hExt, ?_⟩
  let : vK.HasExtension B.valuation := hExt
  exact ⟨rfl, integralClosureValuationSubringOfMemOrInv_isIntegralClosure
    (L := L) vK hval⟩

/-- A valuation overring of a valuation subring is equal to it when the
corresponding localization prime is the maximal ideal of the smaller valuation
subring.  This is the prime-theoretic comparison bridge used after proving
that an integral closure has a unique prime above the base maximal ideal. -/
theorem valuationSubring_eq_of_le_of_idealOfLE_eq_maximalIdeal
    (R S : ValuationSubring L) (hRS : R ≤ S)
    (hcenter :
      ValuationSubring.idealOfLE R S hRS = IsLocalRing.maximalIdeal R) :
    S = R := by
  have hcenter_self :
      ValuationSubring.idealOfLE R R le_rfl = IsLocalRing.maximalIdeal R := by
    change (IsLocalRing.maximalIdeal R).comap (R.inclusion R le_rfl) =
      IsLocalRing.maximalIdeal R
    ext x
    rfl
  have hle :
      ValuationSubring.idealOfLE R R le_rfl ≤
        ValuationSubring.idealOfLE R S hRS := by
    intro x hx
    rw [hcenter_self] at hx
    rw [hcenter]
    exact hx
  have hOfPrime :
      ValuationSubring.ofPrime R (ValuationSubring.idealOfLE R S hRS) ≤
        ValuationSubring.ofPrime R (ValuationSubring.idealOfLE R R le_rfl) :=
    ValuationSubring.ofPrime_le_of_le (A := R)
      (ValuationSubring.idealOfLE R R le_rfl)
      (ValuationSubring.idealOfLE R S hRS) hle
  have hSR : S ≤ R := by
    intro x hx
    have hx' :
        x ∈ ValuationSubring.ofPrime R
          (ValuationSubring.idealOfLE R S hRS) := by
      rwa [ValuationSubring.ofPrime_idealOfLE R S hRS]
    have hx'' := hOfPrime hx'
    rwa [ValuationSubring.ofPrime_idealOfLE R R le_rfl] at hx''
  exact le_antisymm hSR hRS

/-- Elementwise form of the center condition for a valuation overring.
The center `idealOfLE R S hRS` is the maximal ideal of `R` exactly when
membership in the maximal ideal of `S`, after the inclusion `R → S`, agrees
with membership in the maximal ideal of `R`. -/
theorem idealOfLE_eq_maximalIdeal_of_mem_maximalIdeal_iff
    (R S : ValuationSubring L) (hRS : R ≤ S)
    (hmem :
      ∀ x : R,
        R.inclusion S hRS x ∈ IsLocalRing.maximalIdeal S ↔
          x ∈ IsLocalRing.maximalIdeal R) :
    ValuationSubring.idealOfLE R S hRS = IsLocalRing.maximalIdeal R := by
  ext x
  change R.inclusion S hRS x ∈ IsLocalRing.maximalIdeal S ↔
    x ∈ IsLocalRing.maximalIdeal R
  exact hmem x

/-- Elementwise maximal-ideal criterion for collapse of a valuation overring.
This is the form used when the remaining Henselian argument proves equality
of centers by checking elements, rather than by manipulating `idealOfLE`
directly. -/
theorem valuationSubring_eq_of_le_of_mem_maximalIdeal_iff
    (R S : ValuationSubring L) (hRS : R ≤ S)
    (hmem :
      ∀ x : R,
        R.inclusion S hRS x ∈ IsLocalRing.maximalIdeal S ↔
          x ∈ IsLocalRing.maximalIdeal R) :
    S = R :=
  valuationSubring_eq_of_le_of_idealOfLE_eq_maximalIdeal R S hRS
    (idealOfLE_eq_maximalIdeal_of_mem_maximalIdeal_iff R S hRS hmem)

/-- A valuation overring of a valuation subring is equal to it as soon as the
inclusion is local.  This is the local-map form of
`valuationSubring_eq_of_le_of_idealOfLE_eq_maximalIdeal`. -/
theorem valuationSubring_eq_of_le_of_inclusion_isLocalHom
    (R S : ValuationSubring L) (hRS : R ≤ S)
    [IsLocalHom (R.inclusion S hRS)] :
    S = R := by
  refine valuationSubring_eq_of_le_of_idealOfLE_eq_maximalIdeal R S hRS ?_
  change (IsLocalRing.maximalIdeal S).comap (R.inclusion S hRS) =
    IsLocalRing.maximalIdeal R
  exact comap_maximalIdeal_eq
    (R.inclusion S hRS)

/-- Chevalley's intersection theorem in the form needed for valuation
extensions: an element is integral over the image of the base valuation ring
exactly when it lies in every valuation subring of the extension field
containing that image.  This is the construction-level bridge from the actual
integral closure frontier to valuation-overring arguments. -/
theorem mem_integralClosure_baseRange_iff_forall_valuationSubring
    (vK : _root_.Valuation K ΓK) (z : L) :
    z ∈ (integralClosure
        (Subring.closure (Set.range (algebraMap vK.valuationSubring L))) L).toSubring ↔
      ∀ V : ValuationSubring L,
        (∀ x : vK.valuationSubring,
          algebraMap vK.valuationSubring L x ∈ V.toSubring) →
        z ∈ V.toSubring := by
  rw [← iInf_valuationSubring_superset
    (s := Set.range (algebraMap vK.valuationSubring L))]
  rw [Subring.mem_iInf]
  constructor
  · intro hz V hV
    exact hz ⟨V, by
      rintro _ ⟨x, rfl⟩
      exact hV x⟩
  · intro hz V
    exact hz V.1 (fun x => V.2 (Set.mem_range_self x))

/-- The actual integral closure over the base valuation ring has the same
underlying subring as the integral closure over the bottom `vK`-subalgebra of
`L`, i.e. over the image of the base valuation ring. -/
theorem integralClosure_toSubring_eq_integralClosure_botSubalgebra_toSubring
    (vK : _root_.Valuation K ΓK) :
    (integralClosure vK.valuationSubring L).toSubring =
      (integralClosure (⊥ : Subalgebra vK.valuationSubring L) L).toSubring := by
  let A := vK.valuationSubring
  let B : Subalgebra A L := ⊥
  have hsurj : Function.Surjective (algebraMap A B) := by
    intro y
    rcases Algebra.mem_bot.mp y.2 with ⟨x, hx⟩
    exact ⟨x, Subtype.ext hx⟩
  let : Algebra.IsIntegral A B :=
    Algebra.isIntegral_of_surjective hsurj
  ext z
  change IsIntegral A z ↔ IsIntegral B z
  constructor
  · intro hz
    exact IsIntegral.tower_top (A := B) hz
  · intro hz
    exact isIntegral_trans z hz

/-- The actual integral closure over the base valuation ring agrees, as an
underlying subring of the extension field, with the integral closure over the
subring generated by the image of the base valuation ring. -/
theorem integralClosure_toSubring_eq_integralClosure_baseRange
    (vK : _root_.Valuation K ΓK) :
    (integralClosure vK.valuationSubring L).toSubring =
      (integralClosure
        (Subring.closure (Set.range (algebraMap vK.valuationSubring L))) L).toSubring := by
  have hbotIntegral :
      (integralClosure (⊥ : Subalgebra vK.valuationSubring L) L).toSubring =
        (integralClosure
          ((⊥ : Subalgebra vK.valuationSubring L).toSubring) L).toSubring := by
    ext z
    change IsIntegral (⊥ : Subalgebra vK.valuationSubring L) z ↔
      IsIntegral ((⊥ : Subalgebra vK.valuationSubring L).toSubring) z
    rfl
  have hbot :
      ((⊥ : Subalgebra vK.valuationSubring L).toSubring) =
        Subring.closure (Set.range (algebraMap vK.valuationSubring L)) := by
    calc
      ((⊥ : Subalgebra vK.valuationSubring L).toSubring) =
          (Algebra.adjoin vK.valuationSubring (∅ : Set L)).toSubring := by
        rw [Algebra.adjoin_empty]
      _ = Subring.closure
          (Set.range (algebraMap vK.valuationSubring L) ∪ (∅ : Set L)) := by
        rw [Algebra.adjoin_eq_ring_closure]
      _ = Subring.closure (Set.range (algebraMap vK.valuationSubring L)) := by
        rw [Set.union_empty]
  rw [← hbot]
  rw [← hbotIntegral]
  exact integralClosure_toSubring_eq_integralClosure_botSubalgebra_toSubring (L := L) vK

/-- Chevalley's intersection theorem for the actual integral closure over the
base valuation ring: an element is integral over the base valuation ring iff
it lies in every valuation subring of the extension field containing the base
valuation ring's image. -/
theorem mem_integralClosure_iff_forall_valuationSubring
    (vK : _root_.Valuation K ΓK) (z : L) :
    z ∈ (integralClosure vK.valuationSubring L).toSubring ↔
      ∀ V : ValuationSubring L,
        (∀ x : vK.valuationSubring,
          algebraMap vK.valuationSubring L x ∈ V.toSubring) →
        z ∈ V.toSubring := by
  rw [integralClosure_toSubring_eq_integralClosure_baseRange (L := L) vK]
  exact mem_integralClosure_baseRange_iff_forall_valuationSubring
    (L := L) vK z

/-- The canonical map from the actual integral closure of the base valuation
ring to any valuation ring extending the base valuation. -/
def integralClosureToValuationSubringOfHasExtension
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : _root_.Valuation K ΓK) (vL : _root_.Valuation L ΓL)
    [vK.HasExtension vL] :
    integralClosure vK.valuationSubring L →+* vL.valuationSubring where
  toFun z :=
    ⟨(z : L),
      integralClosure_mem_valuationSubring_of_hasExtension
        (L := L) vK vL z⟩
  map_zero' := by ext; simp
  map_one' := by ext; simp
  map_add' z₁ z₂ := by ext; simp
  map_mul' z₁ z₂ := by ext; simp

/-- The canonical map from the integral closure to an extending valuation ring is inclusion. -/
@[simp] theorem integralClosureToValuationSubringOfHasExtension_apply
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : _root_.Valuation K ΓK) (vL : _root_.Valuation L ΓL)
    [vK.HasExtension vL]
    (z : integralClosure vK.valuationSubring L) :
    ((integralClosureToValuationSubringOfHasExtension
      (L := L) vK vL z : vL.valuationSubring) : L) = z :=
  rfl

/-- The integral-closure map into an extension valuation ring is injective. -/
theorem integralClosureToValuationSubringOfHasExtension_injective
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : _root_.Valuation K ΓK) (vL : _root_.Valuation L ΓL)
    [vK.HasExtension vL] :
    Function.Injective
      (integralClosureToValuationSubringOfHasExtension
        (L := L) vK vL) := by
  intro z₁ z₂ hz
  apply Subtype.ext
  exact congrArg (fun z : vL.valuationSubring => (z : L)) hz

/-- If an extension valuation ring is finite over the base valuation ring, then
each of its elements is integral over the base valuation ring. -/
theorem valuationSubring_mem_integralClosure_of_moduleFinite
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : _root_.Valuation K ΓK) (vL : _root_.Valuation L ΓL)
    [vK.HasExtension vL]
    [Module.Finite vK.valuationSubring vL.valuationSubring]
    (z : vL.valuationSubring) :
    (z : L) ∈ integralClosure vK.valuationSubring L := by
  have hz_ring : IsIntegral vK.valuationSubring z :=
    IsIntegral.of_finite vK.valuationSubring z
  have hz_field : IsIntegral vK.valuationSubring
      (algebraMap vL.valuationSubring L z) :=
    hz_ring.map
      (IsScalarTower.toAlgHom vK.valuationSubring vL.valuationSubring L)
  rw [mem_integralClosure_iff]
  simpa using hz_field

/-- If an extension valuation ring is integral over the base valuation ring,
then every target valuation-ring element lies in the actual integral closure.
This is the construction-level condition needed in the Henselian
finite-extension frontier. -/
theorem valuationSubring_mem_integralClosure_of_isIntegral
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : _root_.Valuation K ΓK) (vL : _root_.Valuation L ΓL)
    [vK.HasExtension vL]
    [Algebra.IsIntegral vK.valuationSubring vL.valuationSubring]
    (z : vL.valuationSubring) :
    (z : L) ∈ integralClosure vK.valuationSubring L := by
  have hz_ring : IsIntegral vK.valuationSubring z :=
    Algebra.IsIntegral.isIntegral (R := vK.valuationSubring) z
  have hz_field : IsIntegral vK.valuationSubring
      (algebraMap vL.valuationSubring L z) :=
    hz_ring.map
      (IsScalarTower.toAlgHom vK.valuationSubring vL.valuationSubring L)
  rw [mem_integralClosure_iff]
  simpa using hz_field

/-- The reverse map from a module-finite extension valuation ring into the
actual integral closure. -/
def valuationSubringToIntegralClosureOfModuleFinite
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : _root_.Valuation K ΓK) (vL : _root_.Valuation L ΓL)
    [vK.HasExtension vL]
    [Module.Finite vK.valuationSubring vL.valuationSubring] :
    vL.valuationSubring →+* integralClosure vK.valuationSubring L where
  toFun z :=
    ⟨(z : L),
      valuationSubring_mem_integralClosure_of_moduleFinite
        (L := L) vK vL z⟩
  map_zero' := by ext; simp
  map_one' := by ext; simp
  map_add' z₁ z₂ := by ext; simp
  map_mul' z₁ z₂ := by ext; simp

/-- Under module finiteness, a valuation-ring element maps to its integral-closure class. -/
@[simp] theorem valuationSubringToIntegralClosureOfModuleFinite_apply
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : _root_.Valuation K ΓK) (vL : _root_.Valuation L ΓL)
    [vK.HasExtension vL]
    [Module.Finite vK.valuationSubring vL.valuationSubring]
    (z : vL.valuationSubring) :
    ((valuationSubringToIntegralClosureOfModuleFinite
      (L := L) vK vL z : integralClosure vK.valuationSubring L) : L) = z :=
  rfl

/-- Under module-finiteness, the integral closure maps onto the extension
valuation ring. -/
theorem integralClosureToValuationSubringOfHasExtension_surjective_of_moduleFinite
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : _root_.Valuation K ΓK) (vL : _root_.Valuation L ΓL)
    [vK.HasExtension vL]
    [Module.Finite vK.valuationSubring vL.valuationSubring] :
    Function.Surjective
      (integralClosureToValuationSubringOfHasExtension
        (L := L) vK vL) := by
  intro z
  refine ⟨valuationSubringToIntegralClosureOfModuleFinite
    (L := L) vK vL z, ?_⟩
  ext
  rfl

/-- Under module-finiteness, the integral-closure map into the extension
valuation ring is bijective. -/
theorem integralClosureToValuationSubringOfHasExtension_bijective_of_moduleFinite
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : _root_.Valuation K ΓK) (vL : _root_.Valuation L ΓL)
    [vK.HasExtension vL]
    [Module.Finite vK.valuationSubring vL.valuationSubring] :
    Function.Bijective
      (integralClosureToValuationSubringOfHasExtension
        (L := L) vK vL) :=
  ⟨integralClosureToValuationSubringOfHasExtension_injective
      (L := L) vK vL,
    integralClosureToValuationSubringOfHasExtension_surjective_of_moduleFinite
      (L := L) vK vL⟩

/-- A module-finite extension valuation ring is canonically equivalent to the
actual integral closure of the base valuation ring in the field extension. -/
noncomputable def integralClosureRingEquivValuationSubringOfModuleFinite
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : _root_.Valuation K ΓK) (vL : _root_.Valuation L ΓL)
    [vK.HasExtension vL]
    [Module.Finite vK.valuationSubring vL.valuationSubring] :
    integralClosure vK.valuationSubring L ≃+* vL.valuationSubring :=
  RingEquiv.ofBijective
    (integralClosureToValuationSubringOfHasExtension
      (L := L) vK vL)
    (integralClosureToValuationSubringOfHasExtension_bijective_of_moduleFinite
      (L := L) vK vL)

/-- A module-finite extension valuation ring is the actual integral closure of
the base valuation ring in the field extension. -/
theorem valuationSubring_isIntegralClosure_of_moduleFinite
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : _root_.Valuation K ΓK) (vL : _root_.Valuation L ΓL)
    [vK.HasExtension vL]
    [Module.Finite vK.valuationSubring vL.valuationSubring] :
    IsIntegralClosure vL.valuationSubring vK.valuationSubring L := by
  refine
    { algebraMap_injective := Subtype.coe_injective
      isIntegral_iff := ?_ }
  intro z
  constructor
  · intro hz
    refine ⟨integralClosureToValuationSubringOfHasExtension
      (L := L) vK vL ⟨z, hz⟩, ?_⟩
    rfl
  · rintro ⟨y, rfl⟩
    exact valuationSubring_mem_integralClosure_of_moduleFinite
      (L := L) vK vL y

/-- An extension valuation ring that is integral over the base valuation ring is
the actual integral closure of the base valuation ring in the field extension.
No finite-module certificate is introduced here; the proof is the defining
integral-closure equivalence. -/
theorem valuationSubring_isIntegralClosure_of_isIntegral
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : _root_.Valuation K ΓK) (vL : _root_.Valuation L ΓL)
    [vK.HasExtension vL]
    [Algebra.IsIntegral vK.valuationSubring vL.valuationSubring] :
    IsIntegralClosure vL.valuationSubring vK.valuationSubring L := by
  refine
    { algebraMap_injective := Subtype.coe_injective
      isIntegral_iff := ?_ }
  intro z
  constructor
  · intro hz
    refine ⟨integralClosureToValuationSubringOfHasExtension
      (L := L) vK vL ⟨z, hz⟩, ?_⟩
    rfl
  · rintro ⟨y, rfl⟩
    exact valuationSubring_mem_integralClosure_of_isIntegral
      (L := L) vK vL y

/-- Two valuation extensions of the same base valuation have the same
valuation subring once both extension valuation rings are integral over the
base valuation ring.

This is the target-free uniqueness bridge used by the Henselian finite-level
route: after the Henselian argument proves integrality for all extension
valuation rings, no chosen target `DVF` package is needed to compare them. -/
theorem valuationSubring_eq_of_hasExtension_of_isIntegral
    {Γ₁ : Type x} {Γ₂ : Type y}
    [LinearOrderedCommGroupWithZero Γ₁]
    [LinearOrderedCommGroupWithZero Γ₂]
    (vK : _root_.Valuation K ΓK)
    (v₁ : _root_.Valuation L Γ₁) (v₂ : _root_.Valuation L Γ₂)
    [vK.HasExtension v₁] [vK.HasExtension v₂]
    [Algebra.IsIntegral vK.valuationSubring v₁.valuationSubring]
    [Algebra.IsIntegral vK.valuationSubring v₂.valuationSubring] :
    v₁.valuationSubring = v₂.valuationSubring := by
  ext z
  constructor
  · intro hz
    have hz_int : z ∈ integralClosure vK.valuationSubring L :=
      valuationSubring_mem_integralClosure_of_isIntegral
        (L := L) vK v₁ ⟨z, hz⟩
    exact integralClosure_mem_valuationSubring_of_hasExtension
      (L := L) vK v₂ ⟨z, hz_int⟩
  · intro hz
    have hz_int : z ∈ integralClosure vK.valuationSubring L :=
      valuationSubring_mem_integralClosure_of_isIntegral
        (L := L) vK v₂ ⟨z, hz⟩
    exact integralClosure_mem_valuationSubring_of_hasExtension
      (L := L) vK v₁ ⟨z, hz_int⟩

/-- Valuation-equivalence form of
`valuationSubring_eq_of_hasExtension_of_isIntegral`. -/
theorem valuation_isEquiv_of_hasExtension_of_isIntegral
    {Γ₁ : Type x} {Γ₂ : Type y}
    [LinearOrderedCommGroupWithZero Γ₁]
    [LinearOrderedCommGroupWithZero Γ₂]
    (vK : _root_.Valuation K ΓK)
    (v₁ : _root_.Valuation L Γ₁) (v₂ : _root_.Valuation L Γ₂)
    [vK.HasExtension v₁] [vK.HasExtension v₂]
    [Algebra.IsIntegral vK.valuationSubring v₁.valuationSubring]
    [Algebra.IsIntegral vK.valuationSubring v₂.valuationSubring] :
    v₁.IsEquiv v₂ :=
  (_root_.Valuation.isEquiv_iff_valuationSubring v₁ v₂).2
    (valuationSubring_eq_of_hasExtension_of_isIntegral
      (L := L) vK v₁ v₂)

/-- Elementwise form of target-free integral valuation-extension uniqueness. -/
theorem mem_valuationSubring_iff_of_hasExtension_of_isIntegral
    {Γ₁ : Type x} {Γ₂ : Type y}
    [LinearOrderedCommGroupWithZero Γ₁]
    [LinearOrderedCommGroupWithZero Γ₂]
    (vK : _root_.Valuation K ΓK)
    (v₁ : _root_.Valuation L Γ₁) (v₂ : _root_.Valuation L Γ₂)
    [vK.HasExtension v₁] [vK.HasExtension v₂]
    [Algebra.IsIntegral vK.valuationSubring v₁.valuationSubring]
    [Algebra.IsIntegral vK.valuationSubring v₂.valuationSubring]
    (z : L) :
    z ∈ v₁.valuationSubring ↔ z ∈ v₂.valuationSubring := by
  rw [valuationSubring_eq_of_hasExtension_of_isIntegral
    (L := L) vK v₁ v₂]

/-- An integral extension valuation ring is exactly the valuation subring
constructed from the actual integral closure, once that integral closure has
the valuation-ring dichotomy.

This is the comparison form used in finite-extension arguments: after proving
integrality of a chosen extension valuation ring, no separate equality with
the Chevalley/integral-closure construction has to be assumed. -/
theorem valuationSubring_eq_integralClosureValuationSubringOfMemOrInv_of_isIntegral
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : _root_.Valuation K ΓK) (vL : _root_.Valuation L ΓL)
    (hval :
      ∀ z : L,
        z ∈ (integralClosure vK.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure vK.valuationSubring L).toSubring)
    [vK.HasExtension vL]
    [Algebra.IsIntegral vK.valuationSubring vL.valuationSubring] :
    vL.valuationSubring =
      integralClosureValuationSubringOfMemOrInv (L := L) vK hval := by
  ext z
  constructor
  · intro hz
    exact
      (mem_integralClosureValuationSubringOfMemOrInv
        (L := L) vK hval z).2
        (valuationSubring_mem_integralClosure_of_isIntegral
          (L := L) vK vL ⟨z, hz⟩)
  · intro hz
    exact
      (integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
        (L := L) vK vL hval) hz

/-- If an extension valuation ring is already the actual integral closure in a
finite separable field extension over a Noetherian base valuation ring, then it
is finite over the base valuation ring.  This is the generic finite-extension
input needed before specializing uniqueness of valuation extensions to
Henselian DVFs. -/
theorem moduleFinite_valuationSubring_of_isIntegralClosure
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : _root_.Valuation K ΓK) (vL : _root_.Valuation L ΓL)
    [vK.HasExtension vL]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [IsNoetherianRing vK.valuationSubring]
    [IsIntegralClosure vL.valuationSubring vK.valuationSubring L] :
    Module.Finite vK.valuationSubring vL.valuationSubring := by
  let : IsFractionRing vK.valuationSubring K :=
    (_root_.Valuation.valuationSubring.integers (v := vK)).isFractionRing
  let : IsIntegrallyClosed vK.valuationSubring := by
    infer_instance
  exact IsIntegralClosure.finite vK.valuationSubring K L vL.valuationSubring

/-- Once the actual integral closure has been proved to be a valuation subring,
finite separability and Noetherianity of the base valuation ring make the
constructed integral-closure valuation ring finite over the base valuation
ring. -/
theorem moduleFinite_integralClosureValuationSubringOfMemOrInv
    (vK : _root_.Valuation K ΓK)
    (hval :
      ∀ z : L,
        z ∈ (integralClosure vK.valuationSubring L).toSubring ∨
          z⁻¹ ∈ (integralClosure vK.valuationSubring L).toSubring)
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [IsNoetherianRing vK.valuationSubring] :
    let B := integralClosureValuationSubringOfMemOrInv (L := L) vK hval
    letI : vK.HasExtension B.valuation :=
      integralClosureValuationSubringOfMemOrInv_hasExtension (L := L) vK hval
    Module.Finite vK.valuationSubring B.valuation.valuationSubring := by
  let B := integralClosureValuationSubringOfMemOrInv (L := L) vK hval
  let : vK.HasExtension B.valuation :=
    integralClosureValuationSubringOfMemOrInv_hasExtension (L := L) vK hval
  let : IsIntegralClosure B.valuation.valuationSubring vK.valuationSubring L := by
    rw [ValuationSubring.valuationSubring_valuation B]
    exact integralClosureValuationSubringOfMemOrInv_isIntegralClosure
      (L := L) vK hval
  exact moduleFinite_valuationSubring_of_isIntegralClosure
    (L := L) vK B.valuation

/-- For finite separable field extensions with a chosen valuation extension
over a Noetherian base valuation ring, being the integral closure is equivalent
to being finite as a module over the base valuation ring. -/
theorem valuationSubring_isIntegralClosure_iff_moduleFinite
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : _root_.Valuation K ΓK) (vL : _root_.Valuation L ΓL)
    [vK.HasExtension vL]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [IsNoetherianRing vK.valuationSubring] :
    IsIntegralClosure vL.valuationSubring vK.valuationSubring L ↔
      Module.Finite vK.valuationSubring vL.valuationSubring := by
  constructor
  · intro hIntegralClosure
    let : IsIntegralClosure vL.valuationSubring vK.valuationSubring L :=
      hIntegralClosure
    exact moduleFinite_valuationSubring_of_isIntegralClosure
      (L := L) vK vL
  · intro hFinite
    let : Module.Finite vK.valuationSubring vL.valuationSubring :=
      hFinite
    exact valuationSubring_isIntegralClosure_of_moduleFinite
      (L := L) vK vL

/-- For any chosen valuation extension, being the actual integral closure is
equivalent to the target valuation ring being integral over the base valuation
ring.  The hard Henselian finite-extension step is therefore exactly to prove
this integrality for all extension valuations. -/
theorem valuationSubring_isIntegralClosure_iff_isIntegral
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : _root_.Valuation K ΓK) (vL : _root_.Valuation L ΓL)
    [vK.HasExtension vL] :
    IsIntegralClosure vL.valuationSubring vK.valuationSubring L ↔
      Algebra.IsIntegral vK.valuationSubring vL.valuationSubring := by
  constructor
  · intro hIntegralClosure
    let : IsIntegralClosure vL.valuationSubring vK.valuationSubring L :=
      hIntegralClosure
    exact IsIntegralClosure.isIntegral_algebra vK.valuationSubring L
  · intro hIntegral
    let : Algebra.IsIntegral vK.valuationSubring vL.valuationSubring :=
      hIntegral
    exact valuationSubring_isIntegralClosure_of_isIntegral
      (L := L) vK vL

/-- Two module-finite valuation extensions of the same base valuation have the
same valuation subring.  This is the finite-module uniqueness criterion that
the Henselian finite-extension theorem must eventually supply automatically. -/
theorem valuationSubring_eq_of_hasExtension_of_moduleFinite
    {Γ₁ : Type x} {Γ₂ : Type y}
    [LinearOrderedCommGroupWithZero Γ₁]
    [LinearOrderedCommGroupWithZero Γ₂]
    (vK : _root_.Valuation K ΓK)
    (v₁ : _root_.Valuation L Γ₁) (v₂ : _root_.Valuation L Γ₂)
    [vK.HasExtension v₁] [vK.HasExtension v₂]
    [Module.Finite vK.valuationSubring v₁.valuationSubring]
    [Module.Finite vK.valuationSubring v₂.valuationSubring] :
    v₁.valuationSubring = v₂.valuationSubring := by
  ext z
  constructor
  · intro hz
    have hz_int : z ∈ integralClosure vK.valuationSubring L :=
      valuationSubring_mem_integralClosure_of_moduleFinite
        (L := L) vK v₁ ⟨z, hz⟩
    exact integralClosure_mem_valuationSubring_of_hasExtension
      (L := L) vK v₂ ⟨z, hz_int⟩
  · intro hz
    have hz_int : z ∈ integralClosure vK.valuationSubring L :=
      valuationSubring_mem_integralClosure_of_moduleFinite
        (L := L) vK v₂ ⟨z, hz⟩
    exact integralClosure_mem_valuationSubring_of_hasExtension
      (L := L) vK v₁ ⟨z, hz_int⟩

/-- Valuation-equivalence form of the module-finite uniqueness criterion. -/
theorem valuation_isEquiv_of_hasExtension_of_moduleFinite
    {Γ₁ : Type x} {Γ₂ : Type y}
    [LinearOrderedCommGroupWithZero Γ₁]
    [LinearOrderedCommGroupWithZero Γ₂]
    (vK : _root_.Valuation K ΓK)
    (v₁ : _root_.Valuation L Γ₁) (v₂ : _root_.Valuation L Γ₂)
    [vK.HasExtension v₁] [vK.HasExtension v₂]
    [Module.Finite vK.valuationSubring v₁.valuationSubring]
    [Module.Finite vK.valuationSubring v₂.valuationSubring] :
    v₁.IsEquiv v₂ :=
  (_root_.Valuation.isEquiv_iff_valuationSubring v₁ v₂).2
    (valuationSubring_eq_of_hasExtension_of_moduleFinite
      (L := L) vK v₁ v₂)

/-- Elementwise form of module-finite valuation-extension uniqueness. -/
theorem mem_valuationSubring_iff_of_hasExtension_of_moduleFinite
    {Γ₁ : Type x} {Γ₂ : Type y}
    [LinearOrderedCommGroupWithZero Γ₁]
    [LinearOrderedCommGroupWithZero Γ₂]
    (vK : _root_.Valuation K ΓK)
    (v₁ : _root_.Valuation L Γ₁) (v₂ : _root_.Valuation L Γ₂)
    [vK.HasExtension v₁] [vK.HasExtension v₂]
    [Module.Finite vK.valuationSubring v₁.valuationSubring]
    [Module.Finite vK.valuationSubring v₂.valuationSubring]
    (z : L) :
    z ∈ v₁.valuationSubring ↔ z ∈ v₂.valuationSubring := by
  rw [valuationSubring_eq_of_hasExtension_of_moduleFinite
    (L := L) vK v₁ v₂]

/-- Chevalley's theorem in construction form, keeping the dominating valuation
subring and the `HasExtension` proof attached to its canonical valuation. -/
theorem exists_extension_valuationSubring_with_hasExtension
    (vK : _root_.Valuation K ΓK) :
    ∃ B : ValuationSubring L,
      ∃ hB : ∀ x : vK.valuationSubring,
        algebraMap vK.valuationSubring L x ∈ B.toSubring,
        IsLocalHom
          ((algebraMap vK.valuationSubring L).codRestrict B.toSubring hB) ∧
        (∀ x : K, algebraMap K L x ∈ B.toSubring ↔
          x ∈ vK.valuationSubring) ∧
        vK.HasExtension B.valuation := by
  obtain ⟨B, hB, hlocal, hpullback⟩ :=
    exists_extension_valuationSubring (L := L) vK
  refine ⟨B, hB, hlocal, hpullback, ?_⟩
  exact hasExtension_valuation_of_valuationSubring_pullback vK B hpullback

/-- Chevalley's theorem as an actual valuation extension with exact pullback
of the extension valuation ring.  This is the valuation-level form of
`exists_extension_valuationSubring_with_hasExtension`, not just the existential
predicate `HasSomeExtensionTo`. -/
theorem chevalley_exists_extension_valuation_with_pullback
    (vK : _root_.Valuation K ΓK) :
    ∃ ΓL : Type v,
      ∃ _ : LinearOrderedCommGroupWithZero ΓL,
        ∃ vL : _root_.Valuation L ΓL,
          ∃ _ : vK.HasExtension vL,
            ∀ x : K, algebraMap K L x ∈ vL.valuationSubring ↔
              x ∈ vK.valuationSubring := by
  obtain ⟨B, _hB, _hlocal, hpullback, hExt⟩ :=
    exists_extension_valuationSubring_with_hasExtension (L := L) vK
  refine ⟨B.ValueGroup, inferInstance, B.valuation, hExt, ?_⟩
  intro x
  simpa [ValuationSubring.valuationSubring_valuation] using hpullback x

/-- Chevalley's construction can be chosen with the integral-closure dominance
made explicit: the produced extension valuation ring contains the actual
integral closure of the base valuation ring in the extension field. -/
theorem exists_extension_valuationSubring_with_integralClosure
    (vK : _root_.Valuation K ΓK) :
    ∃ B : ValuationSubring L,
      ∃ hB : ∀ x : vK.valuationSubring,
        algebraMap vK.valuationSubring L x ∈ B.toSubring,
        IsLocalHom
          ((algebraMap vK.valuationSubring L).codRestrict B.toSubring hB) ∧
        (∀ x : K, algebraMap K L x ∈ B.toSubring ↔
          x ∈ vK.valuationSubring) ∧
        vK.HasExtension B.valuation ∧
        (∀ z : integralClosure vK.valuationSubring L,
          (z : L) ∈ B.toSubring) := by
  obtain ⟨B, hB, hlocal, hpullback, hExt⟩ :=
    exists_extension_valuationSubring_with_hasExtension (L := L) vK
  let : vK.HasExtension B.valuation := hExt
  refine ⟨B, hB, hlocal, hpullback, hExt, ?_⟩
  intro z
  have hz : (z : L) ∈ B.valuation.valuationSubring :=
    integralClosure_mem_valuationSubring_of_hasExtension
      (L := L) vK B.valuation z
  simpa [ValuationSubring.valuationSubring_valuation] using hz

/-- Chevalley's valuation extension can be chosen with both exact pullback of
the valuation ring and containment of the actual integral closure of the base
valuation ring. -/
theorem chevalley_exists_extension_valuation_with_pullback_integralClosure
    (vK : _root_.Valuation K ΓK) :
    ∃ ΓL : Type v,
      ∃ _ : LinearOrderedCommGroupWithZero ΓL,
        ∃ vL : _root_.Valuation L ΓL,
          ∃ _ : vK.HasExtension vL,
            (∀ x : K, algebraMap K L x ∈ vL.valuationSubring ↔
              x ∈ vK.valuationSubring) ∧
            (∀ z : integralClosure vK.valuationSubring L,
              (z : L) ∈ vL.valuationSubring) := by
  obtain ⟨B, _hB, _hlocal, hpullback, hExt, hIntegral⟩ :=
    exists_extension_valuationSubring_with_integralClosure (L := L) vK
  refine ⟨B.ValueGroup, inferInstance, B.valuation, hExt, ?_⟩
  constructor
  · intro x
    simpa [ValuationSubring.valuationSubring_valuation] using hpullback x
  · intro z
    simpa [ValuationSubring.valuationSubring_valuation] using hIntegral z

/-- Chevalley's valuation extension with all construction-level data attached
to the same witness: exact valuation-ring pullback, integral-closure
containment, lies-over for maximal ideals, local valuation-ring map, and
injective residue-field map. -/
theorem chevalley_exists_extension_valuation_with_pullback_integralClosure_local_data
    (vK : _root_.Valuation K ΓK) :
    ∃ ΓL : Type v,
      ∃ _ : LinearOrderedCommGroupWithZero ΓL,
        ∃ vL : _root_.Valuation L ΓL,
          ∃ _ : vK.HasExtension vL,
            (∀ x : K, algebraMap K L x ∈ vL.valuationSubring ↔
              x ∈ vK.valuationSubring) ∧
            (∀ z : integralClosure vK.valuationSubring L,
              (z : L) ∈ vL.valuationSubring) ∧
            (IsLocalRing.maximalIdeal vL.valuationSubring).LiesOver
              (IsLocalRing.maximalIdeal vK.valuationSubring) ∧
            IsLocalHom
              (algebraMap vK.valuationSubring vL.valuationSubring) ∧
            Function.Injective
              (IsLocalRing.ResidueField.map
                (algebraMap vK.valuationSubring vL.valuationSubring)) := by
  obtain ⟨ΓL, hΓL, vL, hExt, hpullback, hIntegral⟩ :=
    chevalley_exists_extension_valuation_with_pullback_integralClosure
      (L := L) vK
  let : LinearOrderedCommGroupWithZero ΓL := hΓL
  let : vK.HasExtension vL := hExt
  refine ⟨ΓL, inferInstance, vL, inferInstance, hpullback, hIntegral, ?_⟩
  exact ⟨inferInstance, inferInstance,
    map_algebraMap_injective
      (R := vK.valuationSubring) (S := vL.valuationSubring)⟩

/-- Chevalley's valuation extension theorem: every valuation on a field extends
to any field extension.  The extended value group is the canonical value group
of a valuation subring of the extension field supplied by mathlib's maximal
local subring theorem. -/
theorem chevalley_hasSomeExtensionTo
    (vK : _root_.Valuation K ΓK) :
    HasSomeExtensionTo (L := L) vK := by
  obtain ⟨B, _hB, _hlocal, _hpullback, hExt⟩ :=
    exists_extension_valuationSubring_with_hasExtension (L := L) vK
  exact ⟨B.ValueGroup, inferInstance, B.valuation, hExt⟩

/-- A specified valuation extension supplies existence of some extension to the target field. -/
theorem hasSomeExtensionTo_of_hasExtension
    {ΓL : Type v} [LinearOrderedCommGroupWithZero ΓL]
    (vK : _root_.Valuation K ΓK) (vL : _root_.Valuation L ΓL)
    [vK.HasExtension vL] :
    HasSomeExtensionTo (L := L) vK :=
  ⟨ΓL, inferInstance, vL, inferInstance⟩

/-- The target valuation subring lies over the source valuation subring. -/
theorem valuationSubring_liesOver_of_hasExtension
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : _root_.Valuation K ΓK) (vL : _root_.Valuation L ΓL)
    [vK.HasExtension vL] :
    (IsLocalRing.maximalIdeal vL.valuationSubring).LiesOver
      (IsLocalRing.maximalIdeal vK.valuationSubring) :=
  inferInstance

/-- The integer map induced by a valuation extension is a local ring homomorphism. -/
theorem integerMap_isLocalHom_of_hasExtension
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : _root_.Valuation K ΓK) (vL : _root_.Valuation L ΓL)
    [vK.HasExtension vL] :
    IsLocalHom (algebraMap vK.valuationSubring vL.valuationSubring) :=
  inferInstance

/-- The valuation-subring algebra maps are compatible with the ambient field
algebra map for any chosen valuation extension. -/
theorem valuationSubring_isScalarTower_of_hasExtension
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : _root_.Valuation K ΓK) (vL : _root_.Valuation L ΓL)
    [vK.HasExtension vL] :
    IsScalarTower vK.valuationSubring vL.valuationSubring L := by
  refine ⟨?_⟩
  intro a b z
  simp only [Algebra.smul_def]
  have hmap :
      (algebraMap vL.valuationSubring L)
          ((algebraMap vK.valuationSubring vL.valuationSubring) a) =
        (algebraMap vK.valuationSubring L) a := by
    rfl
  rw [map_mul, hmap, mul_assoc]

/-- The residue-field map attached to any valuation extension is injective. -/
theorem residueMap_injective_of_hasExtension
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : _root_.Valuation K ΓK) (vL : _root_.Valuation L ΓL)
    [vK.HasExtension vL] :
    Function.Injective
      (IsLocalRing.ResidueField.map
        (algebraMap vK.valuationSubring vL.valuationSubring)) := by
  exact map_algebraMap_injective
    (R := vK.valuationSubring) (S := vL.valuationSubring)

/-- The residue-field map attached to a valuation extension has trivial
kernel. -/
theorem residueMap_eq_zero_iff_of_hasExtension
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : _root_.Valuation K ΓK) (vL : _root_.Valuation L ΓL)
    [vK.HasExtension vL]
    (z : IsLocalRing.ResidueField vK.valuationSubring) :
    IsLocalRing.ResidueField.map
        (algebraMap vK.valuationSubring vL.valuationSubring) z = 0 ↔
      z = 0 :=
  map_algebraMap_eq_zero_iff
    (R := vK.valuationSubring) (S := vL.valuationSubring) z

/-- Equality of base residue classes can be checked after applying the
residue-field map attached to a valuation extension. -/
theorem residueMap_eq_iff_of_hasExtension
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : _root_.Valuation K ΓK) (vL : _root_.Valuation L ΓL)
    [vK.HasExtension vL]
    (z₁ z₂ : IsLocalRing.ResidueField vK.valuationSubring) :
    IsLocalRing.ResidueField.map
        (algebraMap vK.valuationSubring vL.valuationSubring) z₁ =
        IsLocalRing.ResidueField.map
          (algebraMap vK.valuationSubring vL.valuationSubring) z₂ ↔
      z₁ = z₂ :=
  map_eq_map_iff
    (algebraMap vK.valuationSubring vL.valuationSubring) z₁ z₂

/-- Equality between the mapped residue of a base valuation-ring element and a
target valuation-ring residue representative is congruence modulo the target
maximal ideal. -/
theorem residueMap_residue_eq_residue_iff_sub_mem_maximalIdeal_of_hasExtension
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : _root_.Valuation K ΓK) (vL : _root_.Valuation L ΓL)
    [vK.HasExtension vL]
    (a : vK.valuationSubring) (b : vL.valuationSubring) :
    IsLocalRing.ResidueField.map
        (algebraMap vK.valuationSubring vL.valuationSubring)
        (IsLocalRing.residue vK.valuationSubring a) =
        IsLocalRing.residue vL.valuationSubring b ↔
      algebraMap vK.valuationSubring vL.valuationSubring a - b ∈
        IsLocalRing.maximalIdeal vL.valuationSubring :=
  map_residue_eq_residue_iff_sub_mem_maximalIdeal
    (algebraMap vK.valuationSubring vL.valuationSubring) a b

/-- Opposite-orientation congruence criterion for the residue-field map
attached to a valuation extension. -/
theorem residue_eq_residueMap_residue_iff_sub_mem_maximalIdeal_of_hasExtension
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : _root_.Valuation K ΓK) (vL : _root_.Valuation L ΓL)
    [vK.HasExtension vL]
    (b : vL.valuationSubring) (a : vK.valuationSubring) :
    IsLocalRing.residue vL.valuationSubring b =
        IsLocalRing.ResidueField.map
          (algebraMap vK.valuationSubring vL.valuationSubring)
          (IsLocalRing.residue vK.valuationSubring a) ↔
      b - algebraMap vK.valuationSubring vL.valuationSubring a ∈
        IsLocalRing.maximalIdeal vL.valuationSubring :=
  residue_eq_map_residue_iff_sub_mem_maximalIdeal
    (algebraMap vK.valuationSubring vL.valuationSubring) b a

/-- The target residue of a mapped base valuation-ring element is zero exactly
when the base element lies in the base maximal ideal. -/
theorem residue_algebraMap_eq_zero_iff_of_hasExtension
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : _root_.Valuation K ΓK) (vL : _root_.Valuation L ΓL)
    [vK.HasExtension vL]
    (a : vK.valuationSubring) :
    IsLocalRing.residue vL.valuationSubring
        (algebraMap vK.valuationSubring vL.valuationSubring a) = 0 ↔
      a ∈ IsLocalRing.maximalIdeal vK.valuationSubring := by
  rw [residue_algebraMap_eq_zero_iff
      (R := vK.valuationSubring) (S := vL.valuationSubring) a,
    IsLocalRing.residue_eq_zero_iff]

/-- Equality of target residues of two mapped base valuation-ring elements is
equality of the corresponding base residues. -/
theorem residue_algebraMap_eq_iff_of_hasExtension
    {ΓL : Type x} [LinearOrderedCommGroupWithZero ΓL]
    (vK : _root_.Valuation K ΓK) (vL : _root_.Valuation L ΓL)
    [vK.HasExtension vL]
    (a b : vK.valuationSubring) :
    IsLocalRing.residue vL.valuationSubring
        (algebraMap vK.valuationSubring vL.valuationSubring a) =
        IsLocalRing.residue vL.valuationSubring
          (algebraMap vK.valuationSubring vL.valuationSubring b) ↔
      IsLocalRing.residue vK.valuationSubring a =
        IsLocalRing.residue vK.valuationSubring b :=
  residue_algebraMap_eq_iff
    (R := vK.valuationSubring) (S := vL.valuationSubring) a b

section Tower

variable {M : Type y} [Field M]
variable [Algebra L M] [Algebra K M] [IsScalarTower K L M]
variable {ΓL : Type x} {ΓM : Type z}
variable [LinearOrderedCommGroupWithZero ΓL]
variable [LinearOrderedCommGroupWithZero ΓM]

/-- Valuation extension is transitive in a field tower. -/
theorem hasExtension_trans
    (vK : _root_.Valuation K ΓK)
    (vL : _root_.Valuation L ΓL)
    (vM : _root_.Valuation M ΓM)
    [vK.HasExtension vL] [vL.HasExtension vM] :
    vK.HasExtension vM := by
  apply _root_.Valuation.HasExtension.ofComapInteger
  ext a
  simp only [Subring.mem_comap]
  rw [vM.mem_integer_iff, vK.mem_integer_iff]
  rw [IsScalarTower.algebraMap_apply K L M a]
  exact
    (_root_.Valuation.HasExtension.val_map_le_one_iff
      (vR := vL) (vA := vM) (algebraMap K L a)).trans
      (_root_.Valuation.HasExtension.val_map_le_one_iff
        (vR := vK) (vA := vL) a)

/-- In a tower of valuation extensions, the top valuation ring lies over the
bottom valuation ring. -/
theorem valuationSubring_liesOver_tower_of_hasExtension
    (vK : _root_.Valuation K ΓK)
    (vL : _root_.Valuation L ΓL)
    (vM : _root_.Valuation M ΓM)
    [vK.HasExtension vL] [vL.HasExtension vM] :
    letI : vK.HasExtension vM := hasExtension_trans vK vL vM
    (IsLocalRing.maximalIdeal vM.valuationSubring).LiesOver
      (IsLocalRing.maximalIdeal vK.valuationSubring) := by
  let : vK.HasExtension vM := hasExtension_trans vK vL vM
  exact valuationSubring_liesOver_of_hasExtension vK vM

/-- The valuation-ring algebra maps in a tower agree with the direct
valuation-ring algebra map.  The direct `HasExtension` instance can be supplied
by `hasExtension_trans`. -/
theorem integerMap_comp_of_hasExtension_tower
    (vK : _root_.Valuation K ΓK)
    (vL : _root_.Valuation L ΓL)
    (vM : _root_.Valuation M ΓM)
    [vK.HasExtension vL] [vL.HasExtension vM] [vK.HasExtension vM] :
    (algebraMap vL.valuationSubring vM.valuationSubring).comp
        (algebraMap vK.valuationSubring vL.valuationSubring) =
      algebraMap vK.valuationSubring vM.valuationSubring := by
  ext a
  change algebraMap L M (algebraMap K L (a : K)) =
    algebraMap K M (a : K)
  exact (IsScalarTower.algebraMap_apply K L M (a : K)).symm

/-- Residue-field maps in a tower compose to the direct residue-field map.  The
direct `HasExtension` instance can be supplied by `hasExtension_trans`. -/
theorem residueMap_comp_of_hasExtension_tower
    (vK : _root_.Valuation K ΓK)
    (vL : _root_.Valuation L ΓL)
    (vM : _root_.Valuation M ΓM)
    [vK.HasExtension vL] [vL.HasExtension vM] [vK.HasExtension vM] :
    (IsLocalRing.ResidueField.map
        (algebraMap vL.valuationSubring vM.valuationSubring)).comp
        (IsLocalRing.ResidueField.map
          (algebraMap vK.valuationSubring vL.valuationSubring)) =
      IsLocalRing.ResidueField.map
        (algebraMap vK.valuationSubring vM.valuationSubring) := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro a
  change IsLocalRing.residue vM.valuationSubring
      ((algebraMap vL.valuationSubring vM.valuationSubring)
        ((algebraMap vK.valuationSubring vL.valuationSubring) a)) =
    IsLocalRing.residue vM.valuationSubring
      ((algebraMap vK.valuationSubring vM.valuationSubring) a)
  exact congrArg (IsLocalRing.residue vM.valuationSubring)
    (congrArg (fun f : vK.valuationSubring →+* vM.valuationSubring => f a)
      (integerMap_comp_of_hasExtension_tower vK vL vM))

/-- Elementwise form of `residueMap_comp_of_hasExtension_tower`. -/
theorem residueMap_tower_apply_of_hasExtension
    (vK : _root_.Valuation K ΓK)
    (vL : _root_.Valuation L ΓL)
    (vM : _root_.Valuation M ΓM)
    [vK.HasExtension vL] [vL.HasExtension vM] [vK.HasExtension vM]
    (x : IsLocalRing.ResidueField vK.valuationSubring) :
    IsLocalRing.ResidueField.map
        (algebraMap vL.valuationSubring vM.valuationSubring)
        (IsLocalRing.ResidueField.map
          (algebraMap vK.valuationSubring vL.valuationSubring) x) =
      IsLocalRing.ResidueField.map
        (algebraMap vK.valuationSubring vM.valuationSubring) x := by
  exact DFunLike.congr_fun
    (residueMap_comp_of_hasExtension_tower vK vL vM) x

end Tower

/-- Chevalley's extension theorem with the local valuation-ring data needed by
finite-extension and residue-field arguments: the chosen extension has a
valuation-ring map whose target maximal ideal lies over the base maximal ideal,
is local, and induces an injective residue-field map. -/
theorem chevalley_exists_extension_with_local_data
    (vK : _root_.Valuation K ΓK) :
    ∃ ΓL : Type v,
      ∃ _ : LinearOrderedCommGroupWithZero ΓL,
        ∃ vL : _root_.Valuation L ΓL,
          ∃ _ : vK.HasExtension vL,
            (IsLocalRing.maximalIdeal vL.valuationSubring).LiesOver
              (IsLocalRing.maximalIdeal vK.valuationSubring) ∧
            IsLocalHom
              (algebraMap vK.valuationSubring vL.valuationSubring) ∧
            Function.Injective
              (IsLocalRing.ResidueField.map
                (algebraMap vK.valuationSubring vL.valuationSubring)) := by
  obtain ⟨ΓL, hΓL, vL, hExt⟩ := chevalley_hasSomeExtensionTo (L := L) vK
  let : LinearOrderedCommGroupWithZero ΓL := hΓL
  let : vK.HasExtension vL := hExt
  refine ⟨ΓL, inferInstance, vL, inferInstance, ?_⟩
  exact ⟨valuationSubring_liesOver_of_hasExtension vK vL,
    integerMap_isLocalHom_of_hasExtension vK vL,
    residueMap_injective_of_hasExtension vK vL⟩

end Valuation
end DiscreteValuationField

end

end ValuationTheory

end

-- Begin source: ValuedFieldTheory.Valuation.UniqueRing
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

namespace ValuationTheory

/-!
# The unique-extension characterization: automorphism invariance from unique extension

The pullback of an extension valuation ring by a ground-field automorphism is
again an extension valuation ring.  Hence uniqueness forces the chosen ring
to be fixed by every automorphism of the extension field.  This is the first
Galois-theoretic step in the converse direction of the unique-extension characterization.
-/

noncomputable section

open scoped Pointwise

namespace Valuations

/-- Translating an extension valuation ring by a `K`-automorphism preserves
the extension property. -/
theorem algEquiv_smul_valuationSubring_hasExtension
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    (hW : V.valuation.HasExtension W.valuation)
    (σ : L ≃ₐ[K] L) :
    V.valuation.HasExtension (σ • W).valuation := by
  let : V.valuation.HasExtension W.valuation := hW
  have hpullback : ∀ x : K,
      algebraMap K L x ∈ (σ • W).toSubring ↔ x ∈ V.toSubring := by
    intro x
    calc
      algebraMap K L x ∈ (σ • W).toSubring ↔
          algebraMap K L x ∈ (σ • W : ValuationSubring L) :=
        (σ • W).mem_toSubring (algebraMap K L x)
      _ ↔ σ⁻¹ • algebraMap K L x ∈ W :=
        ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem
      _ ↔ algebraMap K L x ∈ W := by
        simp
      _ ↔ x ∈ V := by
        simpa only [ValuationSubring.mem_toSubring,
          ValuationSubring.valuationSubring_valuation] using
          (ValuationTheory.DiscreteValuationField.Valuation.valuationSubring_pullback_of_hasExtension_valuation
            V.valuation W x)
      _ ↔ x ∈ V.toSubring := (V.mem_toSubring x).symm
  apply
    ValuationTheory.DiscreteValuationField.Valuation.hasExtension_valuation_of_valuationSubring_pullback
  intro x
  simpa only [ValuationSubring.mem_toSubring,
    ValuationSubring.valuationSubring_valuation] using hpullback x

/-- If the extension valuation ring is unique, every ground-field
automorphism stabilizes it. -/
theorem algEquiv_smul_valuationSubring_eq_of_unique_extension
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    (hW : V.valuation.HasExtension W.valuation)
    (huniq : ∀ W' : ValuationSubring L,
      V.valuation.HasExtension W'.valuation → W' = W)
    (σ : L ≃ₐ[K] L) :
    σ • W = W :=
  huniq (σ • W)
    (algEquiv_smul_valuationSubring_hasExtension V W hW σ)

/-- The preceding equality in elementwise form. -/
theorem algEquiv_mem_valuationSubring_iff_of_unique_extension
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    (hW : V.valuation.HasExtension W.valuation)
    (huniq : ∀ W' : ValuationSubring L,
      V.valuation.HasExtension W'.valuation → W' = W)
    (σ : L ≃ₐ[K] L) (x : L) :
    σ x ∈ W.toSubring ↔ x ∈ W.toSubring := by
  have hstable :=
    algEquiv_smul_valuationSubring_eq_of_unique_extension V W hW huniq σ
  constructor
  · intro hx
    have : σ x ∈ σ • W := by simpa [hstable] using hx
    exact (ValuationSubring.smul_mem_pointwise_smul_iff
      (g := σ) (S := W) (x := x)).1 this
  · intro hx
    have : σ x ∈ σ • W :=
      ValuationSubring.smul_mem_pointwise_smul σ x W hx
    simpa [hstable] using this

/-- A ground-field automorphism restricts to an automorphism of the unique
extension valuation ring. -/
def valuationSubringEquivOfUniqueExtension
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    (hW : V.valuation.HasExtension W.valuation)
    (huniq : ∀ W' : ValuationSubring L,
      V.valuation.HasExtension W'.valuation → W' = W)
    (σ : L ≃ₐ[K] L) : W ≃+* W where
  toFun x := ⟨σ (x : L),
    (algEquiv_mem_valuationSubring_iff_of_unique_extension
      V W hW huniq σ (x : L)).2 x.2⟩
  invFun x := ⟨σ⁻¹ (x : L),
    (algEquiv_mem_valuationSubring_iff_of_unique_extension
      V W hW huniq σ⁻¹ (x : L)).2 x.2⟩
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  map_mul' x y := by ext; simp
  map_add' x y := by ext; simp

/-- The unique-extension equivalence acts on underlying valuation-ring elements as expected. -/
@[simp]
theorem coe_valuationSubringEquivOfUniqueExtension_apply
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    (hW : V.valuation.HasExtension W.valuation)
    (huniq : ∀ W' : ValuationSubring L,
      V.valuation.HasExtension W'.valuation → W' = W)
    (σ : L ≃ₐ[K] L) (x : W) :
    ((valuationSubringEquivOfUniqueExtension V W hW huniq σ x : W) : L) =
      σ (x : L) :=
  rfl

/-- The induced automorphism of the residue field of the unique extension
valuation ring. -/
def residueFieldEquivOfUniqueExtension
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    (hW : V.valuation.HasExtension W.valuation)
    (huniq : ∀ W' : ValuationSubring L,
      V.valuation.HasExtension W'.valuation → W' = W)
    (σ : L ≃ₐ[K] L) :
    IsLocalRing.ResidueField W ≃+* IsLocalRing.ResidueField W :=
  IsLocalRing.ResidueField.mapEquiv
    (valuationSubringEquivOfUniqueExtension V W hW huniq σ)

/-- Reduction commutes with the automorphism induced on the unique
extension's residue field. -/
theorem residueFieldEquivOfUniqueExtension_residue
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    (hW : V.valuation.HasExtension W.valuation)
    (huniq : ∀ W' : ValuationSubring L,
      V.valuation.HasExtension W'.valuation → W' = W)
    (σ : L ≃ₐ[K] L) (x : W) :
    residueFieldEquivOfUniqueExtension V W hW huniq σ
        (IsLocalRing.residue W x) =
      IsLocalRing.residue W
        ⟨σ (x : L),
          (algEquiv_mem_valuationSubring_iff_of_unique_extension
            V W hW huniq σ (x : L)).2 x.2⟩ := by
  change
    IsLocalRing.ResidueField.map
        (valuationSubringEquivOfUniqueExtension V W hW huniq σ : W →+* W)
        (IsLocalRing.residue W x) = _
  rw [IsLocalRing.ResidueField.map_residue]
  congr 1

/-- The canonical homomorphism from the base valuation ring into an extension
valuation ring, without identifying either ring with the valuation subring of
its canonical valuation. -/
def valuationSubringMapOfHasExtension
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    (hW : V.valuation.HasExtension W.valuation) : V →+* W := by
  letI : V.valuation.HasExtension W.valuation := hW
  exact (algebraMap K L).restrict V.toSubring W.toSubring (by
    intro x hx
    exact
      (ValuationTheory.DiscreteValuationField.Valuation.valuationSubring_pullback_of_hasExtension_valuation
        V.valuation W x).2 (by
          simpa only [ValuationSubring.valuationSubring_valuation,
            ValuationSubring.mem_toSubring] using hx))

/-- The canonical map of valuation rings attached to an extension is local. -/
theorem valuationSubringMapOfHasExtension_isLocalHom
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    (hW : V.valuation.HasExtension W.valuation) :
    IsLocalHom (valuationSubringMapOfHasExtension V W hW) := by
  let : V.valuation.HasExtension W.valuation := hW
  apply ((IsLocalRing.local_hom_TFAE
    (valuationSubringMapOfHasExtension V W hW)).out 5 1).mp
  ext x
  rw [Ideal.mem_comap, W.valuation_lt_one_iff, V.valuation_lt_one_iff]
  change
    W.valuation (algebraMap K L (x : K)) < 1 ↔
      V.valuation (x : K) < 1
  exact
    _root_.Valuation.HasExtension.val_map_lt_one_iff
      V.valuation W.valuation (x : K)

/-- The residue-field homomorphism induced by the canonical local map of
valuation rings. -/
def residueFieldMapOfHasExtension
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    (hW : V.valuation.HasExtension W.valuation) :
    IsLocalRing.ResidueField V →+* IsLocalRing.ResidueField W := by
  letI : IsLocalHom (valuationSubringMapOfHasExtension V W hW) :=
    valuationSubringMapOfHasExtension_isLocalHom V W hW
  exact IsLocalRing.ResidueField.map
    (valuationSubringMapOfHasExtension V W hW)

/-- The induced residue-field automorphism fixes the embedded residue field
of the base valuation ring. -/
theorem residueFieldEquivOfUniqueExtension_algebraMap
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    [hW : V.valuation.HasExtension W.valuation]
    (huniq : ∀ W' : ValuationSubring L,
      V.valuation.HasExtension W'.valuation → W' = W)
    (σ : L ≃ₐ[K] L)
    (x : IsLocalRing.ResidueField V) :
    residueFieldEquivOfUniqueExtension V W hW huniq σ
        (residueFieldMapOfHasExtension V W hW x) =
      residueFieldMapOfHasExtension V W hW x := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  change
    residueFieldEquivOfUniqueExtension V W hW huniq σ
        (IsLocalRing.residue W
          (valuationSubringMapOfHasExtension V W hW a)) =
      IsLocalRing.residue W (valuationSubringMapOfHasExtension V W hW a)
  rw [residueFieldEquivOfUniqueExtension_residue]
  congr 1
  ext
  exact σ.commutes (a : K)

/-- Conjugate integral elements have conjugate reductions over the residue
field of the base valuation ring.  In particular, their reductions have the
same minimal polynomial.  This is the residue-field form of the Galois
argument used in the converse direction of the unique-extension characterization. -/
theorem minpoly_residue_eq_of_minpoly_eq_of_unique_extension
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Normal K L]
    (V : ValuationSubring K) (W : ValuationSubring L)
    [hW : V.valuation.HasExtension W.valuation]
    (huniq : ∀ W' : ValuationSubring L,
      V.valuation.HasExtension W'.valuation → W' = W)
    {x y : L} (hxy : minpoly K x = minpoly K y)
    (hx : x ∈ W.toSubring) (hy : y ∈ W.toSubring) :
    letI : Algebra (IsLocalRing.ResidueField V)
        (IsLocalRing.ResidueField W) :=
      (residueFieldMapOfHasExtension V W hW).toAlgebra
    minpoly (IsLocalRing.ResidueField V)
        (IsLocalRing.residue W ⟨x, hx⟩) =
      minpoly (IsLocalRing.ResidueField V)
        (IsLocalRing.residue W ⟨y, hy⟩) := by
  let : Algebra (IsLocalRing.ResidueField V)
      (IsLocalRing.ResidueField W) :=
    (residueFieldMapOfHasExtension V W hW).toAlgebra
  obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit L).1 hxy
  let e : IsLocalRing.ResidueField W ≃ₐ[IsLocalRing.ResidueField V]
      IsLocalRing.ResidueField W :=
    { residueFieldEquivOfUniqueExtension V W hW huniq σ with
      commutes' := fun z =>
        residueFieldEquivOfUniqueExtension_algebraMap V W huniq σ z }
  have hred :
      e (IsLocalRing.residue W ⟨y, hy⟩) =
        IsLocalRing.residue W ⟨x, hx⟩ := by
    change
      residueFieldEquivOfUniqueExtension V W hW huniq σ
          (IsLocalRing.residue W ⟨y, hy⟩) =
        IsLocalRing.residue W ⟨x, hx⟩
    rw [residueFieldEquivOfUniqueExtension_residue]
    congr 1
    exact Subtype.ext hσ
  rw [← hred]
  exact minpoly.algEquiv_eq e _

end Valuations
end

end ValuationTheory

end

-- Begin source: ValuedFieldTheory.Valuation.AbsoluteValue.AlgebraicExtension.UniqueValuationSubring
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# uniqueness from the integral-closure valuation ring

Once the actual integral closure of a valuation subring satisfies the
valuative dichotomy, it is contained in every extension valuation ring.  Its
integrality over the base then forces the center of every such overring to be
the unique maximal ideal, so the overring is the integral closure itself.
-/

noncomputable section

universe u v w

namespace DiscreteValuationField

open ValuationTheory.DiscreteValuationField.Valuation

namespace Valuation

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

/-- the finite norm-formula theorem, uniqueness source after the actual integral closure has been
shown to be a valuation ring.

No finiteness, separability, discreteness, or completeness assumption is used:
every valuation of `L` extending the canonical valuation of `V` has valuation
subring equal to the valuation subring built from the actual integral closure
of `V` in `L`. -/
theorem normFormula_extension_valuationSubring_eq_integralClosure_of_mem_or_inv
    (V : ValuationSubring K)
    (hval :
      ∀ z : L,
        z ∈
            (integralClosure V.valuation.valuationSubring L).toSubring ∨
          z⁻¹ ∈
            (integralClosure V.valuation.valuationSubring L).toSubring)
    {Γ : Type w} [LinearOrderedCommGroupWithZero Γ]
    (wL : _root_.Valuation L Γ) [V.valuation.HasExtension wL] :
    wL.valuationSubring =
      integralClosureValuationSubringOfMemOrInv
        (L := L) V.valuation hval := by
  let B : ValuationSubring L :=
    integralClosureValuationSubringOfMemOrInv
      (L := L) V.valuation hval
  change wL.valuationSubring = B
  let : V.valuation.HasExtension B.valuation :=
    integralClosureValuationSubringOfMemOrInv_hasExtension
      (L := L) V.valuation hval
  have hBW : B ≤ wL.valuationSubring :=
    integralClosureValuationSubringOfMemOrInv_le_valuationSubring_of_hasExtension
      (L := L) V.valuation wL hval
  let i : V.valuation.valuationSubring →+* B :=
    { toFun := fun a =>
        ⟨algebraMap K L (a : K),
          (integralClosureValuationSubringOfMemOrInv_pullback
            (L := L) V.valuation hval (a : K)).2 a.2⟩
      map_zero' := by ext; simp
      map_one' := by ext; simp
      map_add' := by intro a b; ext; simp
      map_mul' := by intro a b; ext; simp }
  let : Algebra V.valuation.valuationSubring B := i.toAlgebra
  let : IsScalarTower V.valuation.valuationSubring B L :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let P : Ideal B :=
    ValuationSubring.idealOfLE B wL.valuationSubring hBW
  have hPcomap :
      P.comap i =
        IsLocalRing.maximalIdeal V.valuation.valuationSubring := by
    apply Ideal.ext
    intro a
    rw [Ideal.mem_comap]
    change
      B.inclusion wL.valuationSubring hBW (i a) ∈
          IsLocalRing.maximalIdeal wL.valuationSubring ↔
        a ∈ IsLocalRing.maximalIdeal V.valuation.valuationSubring
    rw [Valuation.mem_maximalIdeal_iff (v := wL)]
    rw [Valuation.mem_maximalIdeal_iff (v := V.valuation)]
    have hcoe :
        ((B.inclusion wL.valuationSubring hBW (i a) :
          wL.valuationSubring) : L) = algebraMap K L (a : K) := by
      rfl
    rw [hcoe]
    exact
      _root_.Valuation.HasExtension.val_map_lt_one_iff
        V.valuation wL (a : K)
  have hBClosure :
      IsIntegralClosure B V.valuation.valuationSubring L := by
    simpa [B] using
      (integralClosureValuationSubringOfMemOrInv_isIntegralClosure
        (L := L) V.valuation hval)
  let : IsIntegralClosure B V.valuation.valuationSubring L := hBClosure
  have hBIntegral :
      Algebra.IsIntegral V.valuation.valuationSubring B :=
    IsIntegralClosure.isIntegral_algebra V.valuation.valuationSubring L
  let : Algebra.IsIntegral V.valuation.valuationSubring B := hBIntegral
  have hPmax : P.IsMaximal := by
    have hcomapMax :
        (P.comap (algebraMap V.valuation.valuationSubring B)).IsMaximal := by
      change (P.comap i).IsMaximal
      rw [hPcomap]
      exact
        IsLocalRing.maximalIdeal.isMaximal
          V.valuation.valuationSubring
    exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap i
      (fun x => Algebra.IsIntegral.isIntegral x) P hcomapMax
  have hP :
      ValuationSubring.idealOfLE B wL.valuationSubring hBW =
        IsLocalRing.maximalIdeal B :=
    IsLocalRing.eq_maximalIdeal hPmax
  exact
    valuationSubring_eq_of_le_of_idealOfLE_eq_maximalIdeal
      B wL.valuationSubring hBW hP

end Valuation
end DiscreteValuationField

end

end
