-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0087
public import Mathlib.MeasureTheory.Measure.Haar.DistribChar
public import DZ436.P0242
public import Mathlib.Topology.LocallyConstant.Algebra
public import DZ436.P0248
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.CompletionBallMass
section







noncomputable section
open scoped Classical nonZeroDivisors WithZero Pointwise ENNReal NNReal
open NumberField IsDedekindDomain MeasureTheory

namespace DedekindZetaZeroFree.CompletionHaarModule

variable (F : Type*) [Field F] [NumberField F]

local instance completionMeasurable (v : HeightOneSpectrum (RingOfIntegers F)) :
    MeasurableSpace (v.adicCompletion F) := borel _

local instance completionBorel (v : HeightOneSpectrum (RingOfIntegers F)) :
    BorelSpace (v.adicCompletion F) := ⟨rfl⟩

private theorem norm_lt_one_iff_le_inv_absNorm (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F)) (x : v.adicCompletion F) :
    ‖x‖ < 1 ↔ ‖x‖ ≤ (v.asIdeal.absNorm : ℝ) ^ (-1 : ℤ) := by
  have hq : (0 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast (Nat.zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v))
  by_cases hx : x = 0
  · simp [hx, (zpow_pos hq (-1)).le]
  · have hv : Valued.v x ≠ 0 :=
      (Valuation.ne_zero_iff (Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰)).mpr hx
    rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply _ hv, NNReal.coe_zpow]
    rw [← zpow_zero (v.asIdeal.absNorm : ℝ)]
    have hq1 : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
      exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
    change (v.asIdeal.absNorm : ℝ) ^ (Valued.v x).log < _ ↔
      (v.asIdeal.absNorm : ℝ) ^ (Valued.v x).log ≤ _
    rw [zpow_lt_zpow_iff_right₀ hq1, zpow_le_zpow_iff_right₀ hq1]
    omega

private theorem mem_maximalIdeal_iff_norm_lt_one (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F)) (x : v.adicCompletionIntegers F) :
    x ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) ↔
      ‖(x : v.adicCompletion F)‖ < 1 := by
  have h := Valuation.mem_maximalIdeal_iff (v.adicCompletion F)
    (Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰) (a := x)
  exact h.trans Valued.toNormedField.norm_lt_one_iff.symm

 noncomputable def residueEquiv (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F)) :
    (RingOfIntegers F ⧸ v.asIdeal) ≃+* IsLocalRing.ResidueField (v.adicCompletionIntegers F) :=
  GlobalClassFieldTheory.ClassFieldAxiom.ringOfIntegersQuotientEquivAdicResidueField v

private theorem residue_card (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers F)) =
      v.asIdeal.absNorm := by
  rw [← Nat.card_congr (residueEquiv F v).toEquiv, Ideal.absNorm_apply]
  rfl

set_option maxHeartbeats 800000 in

private theorem one_step (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F))
    (μ : Measure (v.adicCompletion F)) [μ.IsAddHaarMeasure]
    (hfinite : μ {x | ‖x‖ ≤ 1} ≠ ⊤) :
    (v.asIdeal.absNorm : ℝ) * μ.real {x | ‖x‖ ≤ (v.asIdeal.absNorm : ℝ) ^ (-1 : ℤ)} =
      μ.real {x | ‖x‖ ≤ 1} := by
  let O := v.adicCompletionIntegers F
  let κ := IsLocalRing.ResidueField O
  letI : Finite κ := Finite.of_equiv (RingOfIntegers F ⧸ v.asIdeal)
    (residueEquiv F v).toEquiv
  letI : Fintype κ := Fintype.ofFinite κ
  let r : κ → O := fun z => (IsLocalRing.residue_surjective (R := O) z).choose
  have hr (z : κ) : IsLocalRing.residue O (r z) = z :=
    (IsLocalRing.residue_surjective (R := O) z).choose_spec
  let U : Set (v.adicCompletion F) := {x | ‖x‖ < 1}
  let a : κ → v.adicCompletion F := fun z => r z
  have hU : MeasurableSet U := by
    exact (isOpen_lt continuous_norm continuous_const).measurableSet
  have hUfin : μ U ≠ ⊤ := ne_top_of_le_ne_top hfinite
    (measure_mono (by intro x hx; exact le_of_lt (show ‖x‖ < 1 from hx)))
  have hcoset (x : v.adicCompletion F) (hx : ‖x‖ ≤ 1) (z : κ) :
      x ∈ a z +ᵥ U ↔ IsLocalRing.residue O ⟨x, mem_adicCompletionIntegers_of_norm_le_one v hx⟩ = z := by
    rw [Set.mem_vadd_set]
    constructor
    · rintro ⟨y, hy, hxy⟩
      have hn : ‖x - a z‖ < 1 := by
        change ‖y‖ < 1 at hy
        have heq : x - a z = y := by change a z + y = x at hxy; rw [← hxy]; abel
        simpa only [heq] using hy
      have hm : (⟨x, mem_adicCompletionIntegers_of_norm_le_one v hx⟩ : O) - r z ∈
          IsLocalRing.maximalIdeal O :=
        (mem_maximalIdeal_iff_norm_lt_one F v _).mpr hn
      have heq := (IsLocalRing.residue_eq_zero_iff _).mpr hm
      rw [map_sub, hr, sub_eq_zero] at heq
      exact heq
    · intro heq
      have hm : (⟨x, mem_adicCompletionIntegers_of_norm_le_one v hx⟩ : O) - r z ∈
          IsLocalRing.maximalIdeal O := by
        apply (IsLocalRing.residue_eq_zero_iff _).mp
        rw [map_sub, heq, hr, sub_self]
      have hn := (mem_maximalIdeal_iff_norm_lt_one F v
        ((⟨x, mem_adicCompletionIntegers_of_norm_le_one v hx⟩ : O) - r z)).mp hm
      refine ⟨x - a z, ?_, ?_⟩
      · exact hn
      · change a z + (x - a z) = x
        abel
  have hsub (z : κ) : a z +ᵥ U ⊆ {x : v.adicCompletion F | ‖x‖ ≤ 1} := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Set.mem_vadd_set.mp hx
    change ‖a z + y‖ ≤ 1
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (norm_le_one_of_mem_adicCompletionIntegers v (r z).property) (le_of_lt hy))
  have hcover : {x : v.adicCompletion F | ‖x‖ ≤ 1} = ⋃ z : κ, a z +ᵥ U := by
    ext x
    constructor
    · intro hx
      apply Set.mem_iUnion.mpr
      exact ⟨IsLocalRing.residue O ⟨x, mem_adicCompletionIntegers_of_norm_le_one v hx⟩,
        (hcoset x hx _).mpr rfl⟩
    · intro hx
      obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hx
      exact hsub z hz
  have hdisj : Pairwise (fun z w : κ => Disjoint (a z +ᵥ U) (a w +ᵥ U)) := by
    intro z w hzw
    apply Set.disjoint_left.mpr
    intro x hxz hxw
    have hx := hsub z hxz
    exact hzw (((hcoset x hx z).mp hxz).symm.trans ((hcoset x hx w).mp hxw))
  have hmass : μ.real {x | ‖x‖ ≤ 1} = (Nat.card κ : ℝ) * μ.real U := by
    rw [hcover, measureReal_iUnion_fintype hdisj (fun z => hU.const_vadd (a z))
      (fun z => by simpa only [measure_vadd] using hUfin)]
    simp only [Measure.real, measure_vadd, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Nat.card_eq_fintype_card]
  rw [residue_card F v] at hmass
  rw [hmass]
  congr 2
  ext x
  exact (norm_lt_one_iff_le_inv_absNorm F v x).symm

private theorem smul_ball {K : Type*} [NormedField K] (d : Kˣ) :
    d • {x : K | ‖x‖ ≤ 1} = {x : K | ‖x‖ ≤ ‖(d : K)‖} := by
  ext x
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨y, hy, rfl⟩
    change ‖(d : K) * y‖ ≤ ‖(d : K)‖
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hy
  · intro hx
    refine ⟨(d : K)⁻¹ * x, ?_, ?_⟩
    · change ‖(d : K)⁻¹ * x‖ ≤ 1
      rw [norm_mul, norm_inv]
      exact (inv_mul_le_iff₀ (norm_pos_iff.mpr d.ne_zero)).mpr (by simpa using hx)
    · change (d : K) * ((d : K)⁻¹ * x) = x
      rw [← mul_assoc, mul_inv_cancel₀ d.ne_zero, one_mul]

private theorem mass_scale {K : Type*} [NormedField K] [IsUltrametricDist K]
    [MeasurableSpace K] [BorelSpace K] [LocallyCompactSpace K]
    (μ : Measure K) [μ.IsAddHaarMeasure] (d : Kˣ) :
    μ.real {x | ‖x‖ ≤ ‖(d : K)‖} = (distribHaarChar K d : ℝ) * μ.real {x | ‖x‖ ≤ 1} := by
  have hs : IsOpen {x : K | ‖x‖ ≤ 1} := by
    simpa only [Metric.closedBall, dist_zero_right] using
      (IsUltrametricDist.isOpen_closedBall (0 : K) (one_ne_zero : (1 : ℝ) ≠ 0))
  have h := Measure.measure_isAddHaarMeasure_eq_smul_of_isOpen (DomMulAct.mk d • μ) μ hs
  rw [addHaarScalarFactor_smul_eq_distribHaarChar μ d] at h
  have hm : μ {x | ‖x‖ ≤ ‖(d : K)‖} = (distribHaarChar K d : ℝ≥0∞) * μ {x | ‖x‖ ≤ 1} := by
    simpa only [Measure.domSMul_apply, Equiv.symm_apply_apply, ENNReal.smul_def, smul_eq_mul, smul_ball] using h
  exact congrArg ENNReal.toReal hm |>.trans (by simp [Measure.real, ENNReal.toReal_mul])

private theorem unit_ball_finite (v : HeightOneSpectrum (RingOfIntegers F))
    (μ : Measure (v.adicCompletion F)) [μ.IsAddHaarMeasure] :
    μ {x : v.adicCompletion F | ‖x‖ ≤ 1} ≠ ⊤ := by
  exact (show IsCompact {x : v.adicCompletion F | ‖x‖ ≤ 1} from by
    simpa only [Metric.closedBall, dist_zero_right] using
      isCompact_closedBall (0 : v.adicCompletion F) 1).measure_lt_top.ne

private theorem exists_uniformizer_norm (v : HeightOneSpectrum (RingOfIntegers F)) :
    ∃ d : (v.adicCompletion F)ˣ,
      ‖(d : v.adicCompletion F)‖ = (v.asIdeal.absNorm : ℝ) ^ (-1 : ℤ) := by
  have hq : 0 < (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast (Nat.zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v))
  obtain ⟨p, hp⟩ := v.valuation_exists_uniformizer F
  let π := FinitePlace.embedding v p
  have hnorm : ‖π‖ = (v.asIdeal.absNorm : ℝ) ^ (-1 : ℤ) := by
    have hqn : (v.asIdeal.absNorm : ℝ≥0) ≠ 0 := HeightOneSpectrum.absNorm_ne_zero v
    have hπ : (WithZero.exp (-1 : ℤ)) ≠ (0 : ℤᵐ⁰) := by simp
    rw [FinitePlace.norm_embedding', hp, WithZeroMulInt.toNNReal_neg_apply hqn hπ,
      NNReal.coe_zpow]
    rfl
  have hπ : π ≠ 0 := norm_pos_iff.mp (hnorm ▸ zpow_pos hq (-1))
  exact ⟨Units.mk0 π hπ, hnorm⟩

private theorem uniformizer_character (v : HeightOneSpectrum (RingOfIntegers F))
    (μ : Measure (v.adicCompletion F)) [μ.IsAddHaarMeasure]
    (d : (v.adicCompletion F)ˣ)
    (hd : ‖(d : v.adicCompletion F)‖ = (v.asIdeal.absNorm : ℝ) ^ (-1 : ℤ)) :
    (distribHaarChar (v.adicCompletion F) d : ℝ) = (v.asIdeal.absNorm : ℝ) ^ (-1 : ℤ) := by
  have hq : 0 < (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast (Nat.zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v))
  have hs : IsOpen {x : v.adicCompletion F | ‖x‖ ≤ 1} := by
    simpa only [Metric.closedBall, dist_zero_right] using
      (IsUltrametricDist.isOpen_closedBall (0 : v.adicCompletion F)
        (one_ne_zero : (1 : ℝ) ≠ 0))
  have hmasspos : 0 < μ.real {x : v.adicCompletion F | ‖x‖ ≤ 1} :=
    ENNReal.toReal_pos (hs.measure_ne_zero μ ⟨0, by simp⟩) (unit_ball_finite F v μ)
  have hscale := mass_scale μ d
  rw [hd] at hscale
  have hone := one_step F v μ (unit_ball_finite F v μ)
  rw [hscale] at hone
  have he : (v.asIdeal.absNorm : ℝ) * (distribHaarChar (v.adicCompletion F) d : ℝ) = 1 := by
    nlinarith
  rw [zpow_neg_one, ← one_div]
  apply (eq_div_iff hq.ne').mpr
  simpa [mul_comm] using he

private theorem character_eq_norm (v : HeightOneSpectrum (RingOfIntegers F))
    (μ : Measure (v.adicCompletion F)) [μ.IsAddHaarMeasure]
    (c : (v.adicCompletion F)ˣ) :
    (distribHaarChar (v.adicCompletion F) c : ℝ) = ‖(c : v.adicCompletion F)‖ := by
  obtain ⟨d, hd⟩ := exists_uniformizer_norm F v
  have hc := uniformizer_character F v μ d hd
  let k : ℤ := -(Valued.v (c : v.adicCompletion F)).log
  have hcnorm : ‖(c : v.adicCompletion F)‖ = (v.asIdeal.absNorm : ℝ) ^ (-k) := by
    have hv : Valued.v (c : v.adicCompletion F) ≠ 0 :=
      (Valuation.ne_zero_iff (Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰)).mpr c.ne_zero
    rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply _ hv, NNReal.coe_zpow]
    simp only [k, neg_neg]
    rfl
  have hdk : ‖((d ^ k : (v.adicCompletion F)ˣ) : v.adicCompletion F)‖ =
      (v.asIdeal.absNorm : ℝ) ^ (-k) := by
    rw [Units.val_zpow_eq_zpow_val, norm_zpow, hd, ← zpow_mul]
    congr 1
    omega
  have hs : IsOpen {x : v.adicCompletion F | ‖x‖ ≤ 1} := by
    simpa only [Metric.closedBall, dist_zero_right] using
      (IsUltrametricDist.isOpen_closedBall (0 : v.adicCompletion F)
        (one_ne_zero : (1 : ℝ) ≠ 0))
  have hmasspos : 0 < μ.real {x : v.adicCompletion F | ‖x‖ ≤ 1} :=
    ENNReal.toReal_pos (hs.measure_ne_zero μ ⟨0, by simp⟩) (unit_ball_finite F v μ)
  have hpow := mass_scale μ (d ^ k)
  rw [hdk, map_zpow, NNReal.coe_zpow, hc, ← zpow_mul] at hpow
  have hscale := mass_scale μ c
  rw [hcnorm] at hscale
  have hchar : (distribHaarChar (v.adicCompletion F) c : ℝ) =
      (v.asIdeal.absNorm : ℝ) ^ ((-1 : ℤ) * k) := by
    have heq : (distribHaarChar (v.adicCompletion F) c : ℝ) *
        μ.real {x : v.adicCompletion F | ‖x‖ ≤ 1} =
        (v.asIdeal.absNorm : ℝ) ^ ((-1 : ℤ) * k) *
        μ.real {x : v.adicCompletion F | ‖x‖ ≤ 1} := by
      simpa only [neg_one_mul] using hscale.symm.trans hpow
    exact mul_right_cancel₀ hmasspos.ne' heq
  rw [hchar, hcnorm, neg_one_mul]

theorem map_mul (v : HeightOneSpectrum (RingOfIntegers F))
    (μ : Measure (v.adicCompletion F)) [μ.IsAddHaarMeasure]
    (c : (v.adicCompletion F)ˣ) :
    Measure.map (fun x : v.adicCompletion F => (c : v.adicCompletion F) * x) μ =
      (ENNReal.ofReal ‖(c : v.adicCompletion F)‖)⁻¹ • μ := by
  have h := Measure.isAddLeftInvariant_eq_smul (DomMulAct.mk c⁻¹ • μ) μ
  rw [addHaarScalarFactor_smul_eq_distribHaarChar μ] at h
  have hchar : (distribHaarChar (v.adicCompletion F) c : ℝ≥0∞) =
      ENNReal.ofReal ‖(c : v.adicCompletion F)‖ := by
    rw [← character_eq_norm F v μ c]
    simp
  rw [(distribHaarChar (v.adicCompletion F)).map_inv] at h
  have hmap : DomMulAct.mk c⁻¹ • μ =
      Measure.map (fun x : v.adicCompletion F => (c : v.adicCompletion F) * x) μ := by
    rfl
  rw [hmap] at h
  ext s
  rw [h]
  simp only [Measure.smul_apply, NNReal.smul_def, ENNReal.smul_def, smul_eq_mul,
    ENNReal.coe_inv (ne_of_gt distribHaarChar_pos), hchar]

theorem closedBall_measure (v : HeightOneSpectrum (RingOfIntegers F))
    (μ : Measure (v.adicCompletion F)) [μ.IsAddHaarMeasure] (k : ℤ) :
    μ.real {x : v.adicCompletion F | ‖x‖ ≤ (v.asIdeal.absNorm : ℝ) ^ k} =
      (v.asIdeal.absNorm : ℝ) ^ k * μ.real {x : v.adicCompletion F | ‖x‖ ≤ 1} := by
  obtain ⟨d, hd⟩ := exists_uniformizer_norm F v
  have hdk : ‖((d ^ (-k) : (v.adicCompletion F)ˣ) : v.adicCompletion F)‖ =
      (v.asIdeal.absNorm : ℝ) ^ k := by
    rw [Units.val_zpow_eq_zpow_val, norm_zpow, hd, ← zpow_mul]
    congr 1
    omega
  have h := mass_scale μ (d ^ (-k))
  rw [character_eq_norm F v μ, hdk] at h
  exact h

end DedekindZetaZeroFree.CompletionHaarModule

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Schwartz.LocalBallsAndCosetIndicators
section








noncomputable section

open scoped NumberField Classical WithZero
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree

variable (F : Type) [Field F] [NumberField F]

def finiteCompletionBall (v : HeightOneSpectrum (𝓞 F)) (n : ℤ) :
    AddSubgroup (v.adicCompletion F) where
  carrier := {x | Valued.v x ≤ WithZero.exp (-n)}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    exact (Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰).map_add_le hx hy
  neg_mem' := by
    intro x hx
    change Valued.v (-x) ≤ WithZero.exp (-n)
    change Valued.v x ≤ WithZero.exp (-n) at hx
    simpa only [Valuation.map_neg] using hx

@[simp] theorem mem_finiteCompletionBall (v : HeightOneSpectrum (𝓞 F))
    (n : ℤ) (x : v.adicCompletion F) :
    x ∈ finiteCompletionBall F v n ↔ Valued.v x ≤ WithZero.exp (-n) :=
  Iff.rfl

def localFiniteAnnihilator (v : HeightOneSpectrum (𝓞 F))
    (U : AddSubgroup (v.adicCompletion F)) : AddSubgroup (v.adicCompletion F) where
  carrier := {y | ∀ u ∈ U, localFiniteCharacter F v (u * y) = 1}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy u hu
    rw [mul_add, AddChar.map_add_eq_mul, hx u hu, hy u hu, one_mul]
  neg_mem' := by
    intro x hx u hu
    rw [mul_neg, AddChar.map_neg_eq_inv, hx u hu, inv_one]

@[simp] theorem mem_localFiniteAnnihilator (v : HeightOneSpectrum (𝓞 F))
    (U : AddSubgroup (v.adicCompletion F)) (y : v.adicCompletion F) :
    y ∈ localFiniteAnnihilator F v U ↔
      ∀ u ∈ U, localFiniteCharacter F v (u * y) = 1 :=
  Iff.rfl

def localSchwartz (v : HeightOneSpectrum (𝓞 F)) :
    Submodule ℂ (v.adicCompletion F → ℂ) where
  carrier := {f | IsLocallyConstant f ∧ HasCompactSupport f}
  zero_mem' := ⟨IsLocallyConstant.zero, HasCompactSupport.zero⟩
  add_mem' := by
    intro f g hf hg
    exact ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' := by
    intro c f hf
    exact ⟨hf.1.comp (fun z => c • z), hf.2.smul_left (f := fun _ => c)⟩

@[simp] theorem mem_localSchwartz (v : HeightOneSpectrum (𝓞 F))
    (f : v.adicCompletion F → ℂ) :
    f ∈ localSchwartz F v ↔ IsLocallyConstant f ∧ HasCompactSupport f :=
  Iff.rfl

def localCosetIndicator (v : HeightOneSpectrum (𝓞 F))
    (b : v.adicCompletion F) (U : AddSubgroup (v.adicCompletion F)) :
    v.adicCompletion F → ℂ :=
  {x | x - b ∈ U}.indicator (fun _ => (1 : ℂ))

@[simp] theorem localCosetIndicator_apply (v : HeightOneSpectrum (𝓞 F))
    (b : v.adicCompletion F) (U : AddSubgroup (v.adicCompletion F))
    (x : v.adicCompletion F) :
    localCosetIndicator F v b U x = if x - b ∈ U then 1 else 0 := by
  simp [localCosetIndicator, Set.indicator]

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Nonvanishing.Mellin.LocalFieldHalfPlaneIntegrability
section






section

noncomputable section
namespace DedekindZetaZeroFree.KPRankOneMellin.AdditiveMellinIntegrability
open IsDedekindDomain NumberField

theorem mellin_unit_shells_cover
    (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F)) :
    (⋃ n : ℕ, {x : v.adicCompletion F |
      ‖x‖ = ((Ideal.absNorm v.asIdeal : ℝ)⁻¹) ^ n}) =
      {x : v.adicCompletion F | 0 < ‖x‖ ∧ ‖x‖ ≤ 1} := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_setOf_eq]
  have hq : (1 : ℝ) < Ideal.absNorm v.asIdeal := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  have hq0 : (0 : ℝ) < Ideal.absNorm v.asIdeal := zero_lt_one.trans hq
  have hqi0 : (0 : ℝ) < ((Ideal.absNorm v.asIdeal : ℝ))⁻¹ := inv_pos.mpr hq0
  have hqi1 : ((Ideal.absNorm v.asIdeal : ℝ))⁻¹ ≤ 1 := by
    rw [inv_le_one₀ hq0]
    exact hq.le
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨?_, ?_⟩
    · rw [hn]; exact pow_pos hqi0 n
    · rw [hn]; exact pow_le_one₀ hqi0.le hqi1
  · rintro ⟨hpos, hle⟩
    have hx : x ≠ 0 := by rintro rfl; simp at hpos
    obtain ⟨k, hk⟩ : ∃ k : ℤ, ‖x‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ k := by
      refine ⟨WithZero.log (Valued.v x), ?_⟩
      rw [FinitePlace.norm_def]
      rw [WithZeroMulInt.toNNReal_neg_apply (HeightOneSpectrum.absNorm_ne_zero v)
        (by simpa [Valued.v] using hx)]
      rw [NNReal.coe_zpow]
      rfl
    have hk0 : k ≤ 0 := by
      rw [← zpow_le_one_iff_right₀ hq]
      rw [← hk]; exact hle
    refine ⟨(-k).toNat, ?_⟩
    have key : ((Ideal.absNorm v.asIdeal : ℝ)⁻¹) ^ (-k).toNat
        = (Ideal.absNorm v.asIdeal : ℝ) ^ k := by
      rw [show ((Ideal.absNorm v.asIdeal : ℝ)⁻¹) ^ (-k).toNat
          = (Ideal.absNorm v.asIdeal : ℝ) ^ (-((-k).toNat : ℤ)) by
        rw [zpow_neg, zpow_natCast, ← inv_pow]]
      rw [Int.toNat_of_nonneg (by omega), neg_neg]
    rw [hk, key]

end DedekindZetaZeroFree.KPRankOneMellin.AdditiveMellinIntegrability

end

end

section

noncomputable section
namespace DedekindZetaZeroFree.KPRankOneMellin.AdditiveMellinIntegrability
open MeasureTheory IsDedekindDomain NumberField

theorem mellin_unit_shell_mass_bound
    (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F))
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)]
    (μ : Measure (v.adicCompletion F)) [μ.IsAddHaarMeasure] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      MeasurableSet {x : v.adicCompletion F |
        ‖x‖ = ((Ideal.absNorm v.asIdeal : ℝ)⁻¹) ^ n} ∧
      μ {x : v.adicCompletion F |
        ‖x‖ = ((Ideal.absNorm v.asIdeal : ℝ)⁻¹) ^ n} ≠ ⊤ ∧
      μ.real {x : v.adicCompletion F |
        ‖x‖ = ((Ideal.absNorm v.asIdeal : ℝ)⁻¹) ^ n} ≤
          C * ((Ideal.absNorm v.asIdeal : ℝ)⁻¹) ^ n := by
  have hm := (BorelSpace.measurable_eq (α := v.adicCompletion F))
  cases hm
  refine ⟨μ.real {x : v.adicCompletion F | ‖x‖ ≤ 1}, ENNReal.toReal_nonneg, ?_⟩
  intro n
  have hcompact : IsCompact {x : v.adicCompletion F |
      ‖x‖ ≤ ((Ideal.absNorm v.asIdeal : ℝ)⁻¹) ^ n} := by
    simpa only [Metric.closedBall, dist_zero_right] using
      isCompact_closedBall (0 : v.adicCompletion F)
        (((Ideal.absNorm v.asIdeal : ℝ)⁻¹) ^ n)
  have hfinite := hcompact.measure_lt_top (μ := μ)
  have hsub : {x : v.adicCompletion F |
      ‖x‖ = ((Ideal.absNorm v.asIdeal : ℝ)⁻¹) ^ n} ⊆
      {x : v.adicCompletion F | ‖x‖ ≤ ((Ideal.absNorm v.asIdeal : ℝ)⁻¹) ^ n} :=
    fun x hx => le_of_eq hx
  refine ⟨measurableSet_eq_fun (by fun_prop) measurable_const,
    (lt_of_le_of_lt (measure_mono hsub) hfinite).ne, ?_⟩
  have hmass := CompletionHaarModule.closedBall_measure F v μ (-(n : ℤ))
  have hpow : (Ideal.absNorm v.asIdeal : ℝ) ^ (-(n : ℤ)) =
      ((Ideal.absNorm v.asIdeal : ℝ)⁻¹) ^ n := by
    rw [zpow_neg, zpow_natCast, inv_pow]
  rw [hpow] at hmass
  calc
    _ ≤ μ.real {x : v.adicCompletion F |
        ‖x‖ ≤ ((Ideal.absNorm v.asIdeal : ℝ)⁻¹) ^ n} :=
      measureReal_mono hsub hfinite.ne
    _ = _ := by rw [hmass, mul_comm]

end DedekindZetaZeroFree.KPRankOneMellin.AdditiveMellinIntegrability

end

end

section

noncomputable section
namespace DedekindZetaZeroFree.KPRankOneMellin.AdditiveMellinIntegrability
open MeasureTheory Function

theorem mellin_integrableOn_compl_punctured_unit_ball
    {K : Type*} [NormedField K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [μ.IsAddHaarMeasure]
    (φ : K → ℂ) (hφ : Continuous φ) (hφcs : HasCompactSupport φ)
    (s : ℂ) :
    IntegrableOn (fun x : K => φ x * (‖x‖ : ℂ) ^ (s - 1))
      {x : K | 0 < ‖x‖ ∧ ‖x‖ ≤ 1}ᶜ μ := by
  let f : K → ℂ := fun x => φ x * (‖x‖ : ℂ) ^ (s - 1)

  have hset : {x : K | 0 < ‖x‖ ∧ ‖x‖ ≤ 1}ᶜ = {0} ∪ {x : K | 1 < ‖x‖} := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · intro h
      by_cases hx : x = 0
      · exact Or.inl hx
      · refine Or.inr ?_
        rw [not_and_or] at h
        rcases h with h | h
        · exact absurd (norm_pos_iff.mpr hx) h
        · exact lt_of_not_ge h
    · rintro (rfl | h)
      · simp
      · intro hc
        exact absurd hc.2 (not_le.mpr h)
  rw [hset]
  refine IntegrableOn.union ?_ ?_
  ·
    refine integrableOn_singleton ?_ ?_
    · exact enorm_ne_top
    · exact isCompact_singleton.measure_lt_top
  ·

    set B : Set K := {x : K | 1 < ‖x‖} with hBdef
    have hBmeas : MeasurableSet B := (isOpen_lt continuous_const continuous_norm).measurableSet
    have hK' : IsCompact (tsupport φ ∩ {x : K | (1:ℝ) ≤ ‖x‖}) :=
      hφcs.isCompact.inter_right (isClosed_le continuous_const continuous_norm)
    have hcont : ContinuousOn f (tsupport φ ∩ {x : K | (1:ℝ) ≤ ‖x‖}) := by
      intro x hx
      apply ContinuousAt.continuousWithinAt
      have hx1 : (1:ℝ) ≤ ‖x‖ := hx.2
      have hne : ‖x‖ ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hx1)
      refine hφ.continuousAt.mul ?_
      exact (Complex.continuousAt_ofReal_cpow_const (‖x‖) (s - 1) (Or.inr hne)).comp
        (f := fun y : K => ‖y‖) continuous_norm.continuousAt
    have hint : IntegrableOn f (tsupport φ ∩ {x : K | (1:ℝ) ≤ ‖x‖}) μ :=
      hcont.integrableOn_compact hK'
    have hsupp : support f ⊆ tsupport φ := by
      intro x hx
      rw [mem_support] at hx
      apply subset_tsupport
      intro hφ0
      exact hx (by simp [f, hφ0])
    have hsub : B ∩ support f ⊆ tsupport φ ∩ {x : K | (1:ℝ) ≤ ‖x‖} := by
      intro x hx
      have hx1 : (1:ℝ) < ‖x‖ := hx.1
      exact ⟨hsupp hx.2, hx1.le⟩
    exact IntegrableOn.of_inter_support hBmeas (hint.mono_set hsub)

end DedekindZetaZeroFree.KPRankOneMellin.AdditiveMellinIntegrability

end

end

section

noncomputable section

namespace DedekindZetaZeroFree.KPRankOneMellin.AdditiveMellinIntegrability

open MeasureTheory IsDedekindDomain NumberField

theorem additive_mellin_integrableOn_of_geometric_shells {K : Type*} [NormedField K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K)
    (φ : K → ℂ) (hφ : Continuous φ) (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ x, ‖φ x‖ ≤ B)
    (shell : ℕ → Set K) (hm : ∀ n, MeasurableSet (shell n))
    (hfinite : ∀ n, μ (shell n) ≠ ⊤)
    (R r C : ℝ) (hR : 0 < R) (hr : 0 < r) (hr1 : r < 1) (hC : 0 ≤ C)
    (hnorm : ∀ n x, x ∈ shell n → ‖x‖ = R * r ^ n)
    (hmass : ∀ n, μ.real (shell n) ≤ C * r ^ n)
    (s : ℂ) (hs : 0 < s.re) :
    IntegrableOn (fun x : K => φ x * (‖x‖ : ℂ) ^ (s - 1)) (⋃ n, shell n) μ := by
  let f : K → ℂ := fun x => φ x * (‖x‖ : ℂ) ^ (s - 1)
  have hi (n : ℕ) : IntegrableOn f (shell n) μ := by
    have hc : IntegrableOn (fun _ : K => ((R * r ^ n : ℝ) : ℂ) ^ (s - 1))
        (shell n) μ := integrableOn_const (hfinite n)
    have hd : IntegrableOn (fun x : K => φ x * ((R * r ^ n : ℝ) : ℂ) ^ (s - 1))
        (shell n) μ := hc.bdd_mul hφ.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
    exact hd.congr_fun (fun x hx => by simp [f, hnorm n x hx]) (hm n)
  have hweight (n : ℕ) :
      (R * r ^ n) ^ (s.re - 1) * (C * r ^ n) =
        (R ^ (s.re - 1) * C) * (r ^ s.re) ^ n := by
    rw [Real.mul_rpow hR.le (pow_nonneg hr.le _), ← Real.rpow_pow_comm hr.le]
    have he : (r ^ (s.re - 1)) ^ n * r ^ n = (r ^ s.re) ^ n := by
      rw [← mul_pow]
      congr 1
      calc
        r ^ (s.re - 1) * r = r ^ (s.re - 1) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = r ^ (s.re - 1 + 1) := (Real.rpow_add hr _ _).symm
        _ = r ^ s.re := by congr 1; ring
    calc
      R ^ (s.re - 1) * (r ^ (s.re - 1)) ^ n * (C * r ^ n) =
          (R ^ (s.re - 1) * C) * ((r ^ (s.re - 1)) ^ n * r ^ n) := by ring
      _ = _ := by rw [he]
  have hb (n : ℕ) : (∫ x in shell n, ‖f x‖ ∂μ) ≤
      (B * R ^ (s.re - 1) * C) * (r ^ s.re) ^ n := by
    have hk : ∀ x ∈ shell n, ‖f x‖ ≤ B * (R * r ^ n) ^ (s.re - 1) := by
      intro x hx
      change ‖φ x * (‖x‖ : ℂ) ^ (s - 1)‖ ≤ _
      rw [norm_mul, hnorm n x hx,
        Complex.norm_cpow_eq_rpow_re_of_pos (mul_pos hR (pow_pos hr _))]
      simp only [Complex.sub_re, Complex.one_re]
      exact mul_le_mul_of_nonneg_right (hbound x) (Real.rpow_nonneg (by positivity) _)
    calc
      (∫ x in shell n, ‖f x‖ ∂μ) ≤
          ∫ _ in shell n, B * (R * r ^ n) ^ (s.re - 1) ∂μ :=
        setIntegral_mono_on (hi n).norm (integrableOn_const (hfinite n)) (hm n) hk
      _ = (B * (R * r ^ n) ^ (s.re - 1)) * μ.real (shell n) := by
        simp [mul_comm]
      _ ≤ (B * (R * r ^ n) ^ (s.re - 1)) * (C * r ^ n) :=
        mul_le_mul_of_nonneg_left (hmass n) (by positivity)
      _ = (B * R ^ (s.re - 1) * C) * (r ^ s.re) ^ n := by
        rw [mul_assoc B, hweight]
        ring
  apply integrableOn_iUnion_of_summable_integral_norm hi
  exact Summable.of_nonneg_of_le (fun n => integral_nonneg (fun x => norm_nonneg _)) hb
    ((summable_geometric_of_lt_one (Real.rpow_nonneg hr.le _)
      (Real.rpow_lt_one hr.le hr1 hs)).mul_left _)

theorem additive_mellin_integrable
    (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F))
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)]
    (μ : Measure (v.adicCompletion F)) [μ.IsAddHaarMeasure]
    (φ : v.adicCompletion F → ℂ)
    (hφlc : IsLocallyConstant φ) (hφcs : HasCompactSupport φ)
    (s : ℂ) (hs : 0 < s.re) :
    Integrable (fun x : v.adicCompletion F => φ x * (‖x‖ : ℂ) ^ (s - 1)) μ := by
  let r : ℝ := (Ideal.absNorm v.asIdeal : ℝ)⁻¹
  let shell : ℕ → Set (v.adicCompletion F) := fun n => {x | ‖x‖ = r ^ n}
  have hq : 1 < (Ideal.absNorm v.asIdeal : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hr : 0 < r := inv_pos.mpr (lt_trans zero_lt_one hq)
  have hr1 : r < 1 := by
    dsimp [r]
    exact (inv_lt_one₀ (lt_trans zero_lt_one hq)).mpr hq
  obtain ⟨C, hC, hmass⟩ := mellin_unit_shell_mass_bound F v μ
  obtain ⟨B, hB⟩ := hφlc.continuous.bounded_above_of_compact_support hφcs
  have hBnonneg : 0 ≤ B := (norm_nonneg (φ 0)).trans (hB 0)
  have htail : IntegrableOn
      (fun x : v.adicCompletion F => φ x * (‖x‖ : ℂ) ^ (s - 1))
      (⋃ n, shell n) μ :=
    additive_mellin_integrableOn_of_geometric_shells μ φ hφlc.continuous B hBnonneg hB
      shell (fun n => (hmass n).1) (fun n => (hmass n).2.1)
      1 r C zero_lt_one hr hr1 hC
      (fun n x hx => by simpa only [one_mul] using (show ‖x‖ = r ^ n from hx))
      (fun n => (hmass n).2.2) s hs
  have hcover : (⋃ n, shell n) =
      {x : v.adicCompletion F | 0 < ‖x‖ ∧ ‖x‖ ≤ 1} :=
    mellin_unit_shells_cover F v
  rw [hcover] at htail
  have hout := mellin_integrableOn_compl_punctured_unit_ball μ φ hφlc.continuous hφcs s
  have hall := htail.union hout
  simpa only [Set.union_compl_self, integrableOn_univ] using hall

end DedekindZetaZeroFree.KPRankOneMellin.AdditiveMellinIntegrability

end

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.ValuationBallsAndIntegrality
section







noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical nonZeroDivisors WithZero

namespace DedekindZetaZeroFree.PoissonSLocalBalls

set_option backward.isDefEq.respectTransparency false

variable (F : Type*) [Field F] [NumberField F]

def ball (v : HeightOneSpectrum (𝓞 F)) (k : ℤ) : AddSubgroup (v.adicCompletion F) :=
  (Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰).leAddSubgroup (WithZero.exp (-k))

@[simp] theorem mem_ball (v : HeightOneSpectrum (𝓞 F)) (k : ℤ)
    (x : v.adicCompletion F) :
    x ∈ ball F v k ↔ Valued.v x ≤ WithZero.exp (-k) := Iff.rfl

@[simp] theorem ball_zero (v : HeightOneSpectrum (𝓞 F)) :
    (ball F v 0 : Set (v.adicCompletion F)) = v.adicCompletionIntegers F := by
  ext x
  simp [HeightOneSpectrum.mem_adicCompletionIntegers]

theorem ball_isOpen (v : HeightOneSpectrum (𝓞 F)) (k : ℤ) :
    IsOpen (ball F v k : Set (v.adicCompletion F)) := by
  obtain ⟨a, ha⟩ := HeightOneSpectrum.valuedAdicCompletion_surjective F v
    (WithZero.exp (-k))
  have hn : Valued.v.restrict a ≠ 0 := by
    intro h
    have ha0 : a = 0 := (Valued.v.restrict.map_eq_zero_iff).mp h
    exact WithZero.exp_ne_zero (ha.symm.trans (by simp [ha0]))
  convert Valued.isOpen_closedBall (v.adicCompletion F) hn using 1
  ext x
  simp only [ball, SetLike.mem_coe, Valuation.mem_leAddSubgroup_iff,
    Set.mem_setOf_eq, Valuation.restrict_le_iff, ha]

theorem ball_eq_normBall (v : HeightOneSpectrum (𝓞 F)) (k : ℤ) :
    (ball F v k : Set (v.adicCompletion F)) =
      {x | ‖x‖ ≤ (v.asIdeal.absNorm : ℝ) ^ (-k)} := by
  have hq : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  ext x
  simp only [SetLike.mem_coe, mem_ball, Set.mem_setOf_eq]
  by_cases hx : x = 0
  · simp only [hx, map_zero, zero_le, norm_zero, true_iff]
    exact (zpow_pos (lt_trans zero_lt_one hq) (-k)).le
  have hv : Valued.v x ≠ 0 :=
    (Valuation.ne_zero_iff (Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰)).mpr hx
  rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply _ hv, NNReal.coe_zpow]
  change Valued.v x ≤ WithZero.exp (-k) ↔
    (v.asIdeal.absNorm : ℝ) ^ (Valued.v x).log ≤ (v.asIdeal.absNorm : ℝ) ^ (-k)
  rw [zpow_le_zpow_iff_right₀ hq, ← WithZero.log_exp (-k)]
  exact (WithZero.log_le_log hv WithZero.exp_ne_zero).symm

theorem ball_isCompact (v : HeightOneSpectrum (𝓞 F)) (k : ℤ) :
    IsCompact (ball F v k : Set (v.adicCompletion F)) := by
  rw [ball_eq_normBall]
  simpa only [Metric.closedBall, dist_zero_right] using
    isCompact_closedBall (0 : v.adicCompletion F) ((v.asIdeal.absNorm : ℝ) ^ (-k))

theorem ball_basis_nat (v : HeightOneSpectrum (𝓞 F)) :
    (𝓝 (0 : v.adicCompletion F)).HasBasis (fun _ : ℕ => True)
      (fun n => (ball F v (n : ℤ) : Set (v.adicCompletion F))) := by
  refine Filter.HasBasis.mk fun U => ⟨?_, ?_⟩
  · intro hU
    obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp hU
    have hn : MonoidWithZeroHom.ValueGroup₀.embedding γ.val ≠ 0 := by
      simpa using γ.ne_zero
    obtain ⟨n, hn'⟩ := WithZero.exists_exp_neg_natCast_lt hn
    refine ⟨n, trivial, fun x hx => hγ ?_⟩
    rw [Set.mem_setOf_eq, Valuation.restrict_lt_iff_lt_embedding]
    exact hx.trans_lt hn'
  · rintro ⟨n, _, hn⟩
    exact Filter.mem_of_superset ((ball_isOpen F v n).mem_nhds (ball F v n).zero_mem) hn

theorem exists_ball_subset (v : HeightOneSpectrum (𝓞 F))
    {U : Set (v.adicCompletion F)} (hU : U ∈ 𝓝 (0 : v.adicCompletion F)) :
    ∃ k : ℤ, (ball F v k : Set (v.adicCompletion F)) ⊆ U := by
  obtain ⟨n, _, hn⟩ := (ball_basis_nat F v).mem_iff.mp hU
  exact ⟨n, hn⟩

end DedekindZetaZeroFree.PoissonSLocalBalls

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.LocalMellin.BallShellPole
section









section

noncomputable section

namespace DedekindZetaZeroFree.KPRankOneMellin.FiniteShellExpansion

theorem mellin_shell_series_eq_geometric_tail
    (q m : ℝ) (hq : 1 < q) (N : ℤ) (s : ℂ) (hs : 0 < s.re) :
    (∑' k : ℕ,
      (↑(m * (1 - q⁻¹) * q ^ (-(N + (k : ℤ)))) : ℂ) *
        ((q ^ (-(N + (k : ℤ))) : ℝ) : ℂ) ^ (s - 1)) =
      (↑(m * (1 - q⁻¹)) : ℂ) *
        (Complex.exp (-s * (Real.log q : ℂ))) ^ N /
        (1 - Complex.exp (-s * (Real.log q : ℂ))) := by
  have hqpos : 0 < q := lt_trans zero_lt_one hq
  let Q : ℂ := Complex.exp (-s * (Real.log q : ℂ))
  have hQ : ‖Q‖ < 1 := by
    dsimp [Q]
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    simpa using neg_neg_of_pos (mul_pos hs (Real.log_pos hq))
  have hterm (n : ℤ) :
      ((q ^ (-n) : ℝ) : ℂ) * ((q ^ (-n) : ℝ) : ℂ) ^ (s - 1) = Q ^ n := by
    have hxpos : 0 < q ^ (-n) := zpow_pos hqpos _
    have hx : ((q ^ (-n) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt hxpos
    have hcombine : ((q ^ (-n) : ℝ) : ℂ) *
        ((q ^ (-n) : ℝ) : ℂ) ^ (s - 1) =
        ((q ^ (-n) : ℝ) : ℂ) ^ s := by
      calc
        _ = ((q ^ (-n) : ℝ) : ℂ) ^ (1 + (s - 1)) := by
          rw [Complex.cpow_add 1 (s - 1) hx, Complex.cpow_one]
        _ = _ := by congr 1; ring
    rw [hcombine,
      Complex.cpow_def_of_ne_zero hx, ← Complex.ofReal_log hxpos.le,
      Real.log_zpow]
    dsimp [Q]
    rw [← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  have heq (k : ℕ) :
      (↑(m * (1 - q⁻¹) * q ^ (-(N + (k : ℤ)))) : ℂ) *
          ((q ^ (-(N + (k : ℤ))) : ℝ) : ℂ) ^ (s - 1) =
        ((↑(m * (1 - q⁻¹)) : ℂ) * Q ^ N) * Q ^ k := by
    rw [Complex.ofReal_mul, mul_assoc, hterm, zpow_add₀ (Complex.exp_ne_zero _)]
    simp [Q, mul_assoc]
  simp_rw [heq]
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hQ, div_eq_mul_inv]

end DedekindZetaZeroFree.KPRankOneMellin.FiniteShellExpansion

end

end

section

noncomputable section

namespace DedekindZetaZeroFree.KPRankOneMellin.FiniteShellExpansion

open MeasureTheory IsDedekindDomain NumberField
open scoped WithZero

set_option backward.isDefEq.respectTransparency false in

theorem q_shell_haar_mass
    (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F))
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)]
    (μ : Measure (v.adicCompletion F)) [μ.IsAddHaarMeasure] :
    μ {0} = 0 ∧ ∀ n : ℤ,
      μ {x : v.adicCompletion F | ‖x‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ (-n)} =
        ENNReal.ofReal
          ((μ (v.adicCompletionIntegers F : Set (v.adicCompletion F))).toReal *
            (1 - (Ideal.absNorm v.asIdeal : ℝ)⁻¹) *
            (Ideal.absNorm v.asIdeal : ℝ) ^ (-n)) := by
  constructor
  · have hq : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
      exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
    obtain ⟨p, hp⟩ := v.valuation_exists_uniformizer F
    have hn : ‖FinitePlace.embedding v p‖ = (v.asIdeal.absNorm : ℝ) ^ (-1 : ℤ) := by
      rw [FinitePlace.norm_embedding', hp,
        WithZeroMulInt.toNNReal_neg_apply (HeightOneSpectrum.absNorm_ne_zero v) (by simp),
        NNReal.coe_zpow]
      rfl
    borelize (v.adicCompletion F)
    have hp0 : FinitePlace.embedding v p ≠ 0 := by
      apply norm_pos_iff.mp
      rw [hn]
      exact zpow_pos (by linarith) _
    let d : (v.adicCompletion F)ˣ := Units.mk0 _ hp0
    have hmap := DedekindZetaZeroFree.CompletionHaarModule.map_mul F v μ d
    have heq := congrArg (fun ν : Measure (v.adicCompletion F) => ν {0}) hmap
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton 0)] at heq
    have hpre : (fun x : v.adicCompletion F => (d : v.adicCompletion F) * x) ⁻¹' {0} = {0} := by
      ext x; simp [d, hp0]
    rw [hpre, Measure.smul_apply, smul_eq_mul] at heq
    have hfin : μ {0} ≠ ⊤ := isCompact_singleton.measure_lt_top.ne
    have hr := congrArg ENNReal.toReal heq
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (norm_nonneg _)] at hr
    change (μ {0}).toReal = ‖FinitePlace.embedding v p‖⁻¹ * (μ {0}).toReal at hr
    rw [hn, zpow_neg_one, inv_inv] at hr
    have hz : (μ {0}).toReal = 0 := by nlinarith
    exact (ENNReal.toReal_eq_zero_iff _).mp hz |>.resolve_right hfin
  · intro n
    borelize (v.adicCompletion F)
    have hq1 : (1 : ℝ) < (v.asIdeal.absNorm : ℝ) := by
      exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
    have hq : (0 : ℝ) < (v.asIdeal.absNorm : ℝ) := by linarith
    have hdiscrete (x : v.adicCompletion F) :
        ‖x‖ < (v.asIdeal.absNorm : ℝ) ^ (-n) ↔
        ‖x‖ ≤ (v.asIdeal.absNorm : ℝ) ^ (-n - 1) := by
      by_cases hx : x = 0
      · simp [hx, (zpow_pos hq _).le, zpow_pos hq]
      · have hv : Valued.v x ≠ 0 :=
          (Valuation.ne_zero_iff (Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰)).mpr hx
        rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply _ hv, NNReal.coe_zpow]
        change (v.asIdeal.absNorm : ℝ) ^ (Valued.v x).log < _ ↔
          (v.asIdeal.absNorm : ℝ) ^ (Valued.v x).log ≤ _
        rw [zpow_lt_zpow_iff_right₀ hq1, zpow_le_zpow_iff_right₀ hq1]
        omega
    have hset : {x : v.adicCompletion F | ‖x‖ = (v.asIdeal.absNorm : ℝ) ^ (-n)} =
        {x : v.adicCompletion F | ‖x‖ ≤ (v.asIdeal.absNorm : ℝ) ^ (-n)} \
        {x : v.adicCompletion F | ‖x‖ ≤ (v.asIdeal.absNorm : ℝ) ^ (-n - 1)} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_diff, ← hdiscrete x, not_lt]
      exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩
    have hfinite (k : ℤ) : μ {x : v.adicCompletion F | ‖x‖ ≤ (v.asIdeal.absNorm : ℝ) ^ k} ≠ ⊤ := by
      exact (show IsCompact {x : v.adicCompletion F | ‖x‖ ≤ (v.asIdeal.absNorm : ℝ) ^ k} from by
        simpa only [Metric.closedBall, dist_zero_right] using
          isCompact_closedBall (0 : v.adicCompletion F) ((v.asIdeal.absNorm : ℝ) ^ k)).measure_lt_top.ne
    have hsubset : {x : v.adicCompletion F | ‖x‖ ≤ (v.asIdeal.absNorm : ℝ) ^ (-n - 1)} ⊆
        {x : v.adicCompletion F | ‖x‖ ≤ (v.asIdeal.absNorm : ℝ) ^ (-n)} := by
      intro x hx
      exact (hdiscrete x).mpr hx |>.le
    have hmeas : MeasurableSet {x : v.adicCompletion F | ‖x‖ ≤ (v.asIdeal.absNorm : ℝ) ^ (-n - 1)} :=
      (isClosed_le continuous_norm continuous_const).measurableSet
    have hsfin : μ {x : v.adicCompletion F | ‖x‖ = (v.asIdeal.absNorm : ℝ) ^ (-n)} ≠ ⊤ := by
      apply ne_top_of_le_ne_top (hfinite (-n))
      exact measure_mono (by intro x hx; exact (show ‖x‖ = _ from hx).le)
    have hO : (v.adicCompletionIntegers F : Set (v.adicCompletion F)) = {x | ‖x‖ ≤ 1} := by
      ext x
      exact ⟨fun hx => norm_le_one_of_mem_adicCompletionIntegers v hx,
        fun hx => mem_adicCompletionIntegers_of_norm_le_one v hx⟩
    rw [← ENNReal.ofReal_toReal hsfin]
    congr 1
    change μ.real {x : v.adicCompletion F | ‖x‖ = (v.asIdeal.absNorm : ℝ) ^ (-n)} = _
    rw [hset, measureReal_sdiff hsubset hmeas (hfinite (-n)),
      DedekindZetaZeroFree.CompletionHaarModule.closedBall_measure F v μ (-n),
      DedekindZetaZeroFree.CompletionHaarModule.closedBall_measure F v μ (-n - 1), hO,
      zpow_sub₀ hq.ne', zpow_one]
    simp only [Measure.real]
    ring

end DedekindZetaZeroFree.KPRankOneMellin.FiniteShellExpansion

end

end

section

noncomputable section

namespace DedekindZetaZeroFree.KPRankOneMellin.FiniteShellExpansion

open MeasureTheory IsDedekindDomain NumberField

theorem q_ball_mellin_integrable
    (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F))
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)]
    (μ : Measure (v.adicCompletion F)) [μ.IsAddHaarMeasure]
    (N : ℤ) (s : ℂ) (hs : 0 < s.re) :
    Integrable (fun x : v.adicCompletion F =>
      (Metric.closedBall (0 : v.adicCompletion F)
        ((Ideal.absNorm v.asIdeal : ℝ) ^ (-N))).indicator
        (fun _ => (1 : ℂ)) x * (‖x‖ : ℂ) ^ (s - 1)) μ := by
  classical
  let B := Metric.closedBall (0 : v.adicCompletion F)
    ((Ideal.absNorm v.asIdeal : ℝ) ^ (-N))
  have hq : 0 < (Ideal.absNorm v.asIdeal : ℝ) := by
    exact lt_trans zero_lt_one (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)
  have hBc : IsClopen B := IsUltrametricDist.isClopen_closedBall _ (zpow_pos hq _).ne'
  have hlc : IsLocallyConstant (B.indicator (fun _ => (1 : ℂ))) := by
    exact (LocallyConstant.charFn ℂ hBc).isLocallyConstant
  have hcs : HasCompactSupport (B.indicator (fun _ => (1 : ℂ))) := by
    rw [HasCompactSupport]
    apply (isCompact_closedBall (0 : v.adicCompletion F) _).of_isClosed_subset
    · exact isClosed_tsupport _
    · apply closure_minimal
      · exact Set.support_indicator_subset
      · exact hBc.isClosed
  exact DedekindZetaZeroFree.KPRankOneMellin.AdditiveMellinIntegrability.additive_mellin_integrable
    F v μ _ hlc hcs s hs

end DedekindZetaZeroFree.KPRankOneMellin.FiniteShellExpansion

end

end

section

noncomputable section

namespace DedekindZetaZeroFree.KPRankOneMellin.FiniteShellExpansion

open MeasureTheory IsDedekindDomain NumberField

theorem q_ball_mellin_eq_shell_series
    (F : Type*) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F))
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)]
    (μ : Measure (v.adicCompletion F)) [μ.IsAddHaarMeasure]
    (N : ℤ) (s : ℂ) (hs : 0 < s.re) :
    (∫ x : v.adicCompletion F,
      (Metric.closedBall (0 : v.adicCompletion F)
        ((Ideal.absNorm v.asIdeal : ℝ) ^ (-N))).indicator
        (fun _ => (1 : ℂ)) x * (‖x‖ : ℂ) ^ (s - 1) ∂μ) =
      ∑' k : ℕ,
        (↑((μ (v.adicCompletionIntegers F : Set (v.adicCompletion F))).toReal *
          (1 - (Ideal.absNorm v.asIdeal : ℝ)⁻¹) *
          (Ideal.absNorm v.asIdeal : ℝ) ^ (-(N + (k : ℤ)))) : ℂ) *
        (((Ideal.absNorm v.asIdeal : ℝ) ^ (-(N + (k : ℤ))) : ℝ) : ℂ) ^ (s - 1) := by
  let q : ℝ := Ideal.absNorm v.asIdeal
  let B : Set (v.adicCompletion F) := Metric.closedBall 0 (q ^ (-N))
  let A (k : ℕ) : Set (v.adicCompletion F) := {x | ‖x‖ = q ^ (-(N + (k : ℤ)))}
  let f (x : v.adicCompletion F) : ℂ := B.indicator (fun _ => (1 : ℂ)) x * (‖x‖ : ℂ) ^ (s - 1)
  have hq : 1 < q := by
    dsimp [q]
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  have hq0 : 0 < q := lt_trans (by norm_num) hq
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hA (k : ℕ) : MeasurableSet (A k) :=
    isClosed_eq continuous_norm continuous_const |>.measurableSet
  have hsingle : μ ({0} : Set (v.adicCompletion F)) = 0 :=
    (q_shell_haar_mass F v μ).1
  have hnorm (x : v.adicCompletion F) (hx : x ≠ 0) : ∃ n : ℤ, ‖x‖ = q ^ n := by
    refine ⟨WithZero.log (Valued.v x), ?_⟩
    rw [FinitePlace.norm_def]
    rw [WithZeroMulInt.toNNReal_neg_apply (HeightOneSpectrum.absNorm_ne_zero v)
      (by simpa [Valued.v] using hx)]
    rw [NNReal.coe_zpow]
    rfl
  have hsub (k : ℕ) : A k ⊆ B := by
    intro x hx
    change ‖x‖ = q ^ (-(N + (k : ℤ))) at hx
    change x ∈ Metric.closedBall 0 (q ^ (-N))
    rw [Metric.mem_closedBall, dist_zero_right, hx]
    apply zpow_le_zpow_right₀ hq.le
    omega
  have hcover : (⋃ k, A k) = B \ {0} := by
    ext x
    constructor
    · intro hx
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
      refine ⟨hsub k hk, ?_⟩
      intro hx0
      have hxpos : 0 < q ^ (-(N + (k : ℤ))) := zpow_pos hq0 _
      simp only [Set.mem_singleton_iff] at hx0
      subst x
      have : (0 : ℝ) = q ^ (-(N + (k : ℤ))) := by simpa [A] using hk
      exact (ne_of_lt hxpos) this
    · rintro ⟨hxB, hx0⟩
      have hx0' : x ≠ 0 := by simpa using hx0
      obtain ⟨n, hn⟩ := hnorm x hx0'
      have hle : n ≤ -N := by
        apply (zpow_le_zpow_iff_right₀ hq).mp
        rw [← hn]
        simpa [B, Metric.mem_closedBall] using hxB
      refine Set.mem_iUnion.mpr ⟨(-N-n).toNat, ?_⟩
      have hk : ((-N-n).toNat : ℤ) = -N-n := Int.toNat_of_nonneg (by omega)
      change ‖x‖ = q ^ (-(N + (((-N-n).toNat : ℕ) : ℤ)))
      rw [hk]
      convert hn using 1 <;> congr 1 <;> omega
  have hdis : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have heq : q ^ (-(N + (i : ℤ))) = q ^ (-(N + (j : ℤ))) :=
      (show ‖x‖ = _ from hxi).symm.trans (show ‖x‖ = _ from hxj)
    have := zpow_right_injective₀ hq0 (ne_of_gt hq) heq
    exact hij (by omega)
  have hf : Integrable f μ := q_ball_mellin_integrable F v μ N s hs
  have hset : (∫ x, f x ∂μ) = ∫ x in ⋃ k, A k, f x ∂μ := by
    rw [← integral_indicator (MeasurableSet.iUnion hA)]
    apply integral_congr_ae
    apply ae_iff.mpr
    apply measure_mono_null (t := ({0} : Set (v.adicCompletion F))) ?_ hsingle
    intro x hx
    change x ∈ ({0} : Set (v.adicCompletion F))
    by_contra hxne
    have hxne' : x ≠ 0 := by simpa using hxne
    by_cases hb : x ∈ B
    · have hmem : x ∈ ⋃ k, A k := hcover.symm ▸ ⟨hb, hxne⟩
      exact False.elim (hx (by simp [Set.indicator_of_mem hmem]))
    · have hnmem : x ∉ ⋃ k, A k := fun h => hb (hcover ▸ h).1
      exact False.elim (hx (by simp [f, Set.indicator_of_notMem hb,
        Set.indicator_of_notMem hnmem]))
  rw [hset, integral_iUnion hA hdis hf.integrableOn]
  congr 1
  ext k
  have hAk := hA k
  rw [setIntegral_congr_fun hAk (g := fun _ =>
      ((q ^ (-(N + (k : ℤ))) : ℝ) : ℂ) ^ (s - 1)) (by
    intro x hx
    have hb : x ∈ B := hsub k hx
    simp only [f, Set.indicator_of_mem hb, one_mul]
    rw [show ‖x‖ = q ^ (-(N + (k : ℤ))) from hx])]
  rw [setIntegral_const, RCLike.real_smul_eq_coe_mul]
  have hmass := (q_shell_haar_mass F v μ).2 (N + (k : ℤ))
  have hcoeff : 0 ≤ (μ (v.adicCompletionIntegers F : Set (v.adicCompletion F))).toReal *
      (1 - q⁻¹) * q ^ (-(N + (k : ℤ))) := by
    apply mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ?_) (le_of_lt (zpow_pos hq0 _))
    have : q⁻¹ ≤ 1 := inv_le_one₀ hq0 |>.mpr hq.le
    linarith
  have hmass' : (μ.real (A k)) =
      (μ (v.adicCompletionIntegers F : Set (v.adicCompletion F))).toReal *
      (1 - q⁻¹) * q ^ (-(N + (k : ℤ))) := by
    rw [measureReal_def, show μ (A k) = _ from hmass, ENNReal.toReal_ofReal hcoeff]
  rw [hmass']
  rfl

end DedekindZetaZeroFree.KPRankOneMellin.FiniteShellExpansion

end

end

section

noncomputable section

namespace DedekindZetaZeroFree.KPRankOneMellin

open MeasureTheory IsDedekindDomain NumberField Filter
open scoped Topology

variable (F : Type*) [Field F] [NumberField F]
  (v : HeightOneSpectrum (RingOfIntegers F))
  [MeasurableSpace (v.adicCompletion F)]
  [hBorel : BorelSpace (v.adicCompletion F)]

abbrev q : ℕ := Ideal.absNorm v.asIdeal

def multiplicativeMeasure (μ : Measure (v.adicCompletion F)) :
    Measure (v.adicCompletion F) :=
  (μ.restrict {0}ᶜ).withDensity (fun x => ENNReal.ofReal (‖x‖⁻¹))

def mellin (μ : Measure (v.adicCompletion F))
    (φ : v.adicCompletion F → ℂ) (s : ℂ) : ℂ :=
  ∫ x, φ x * (‖x‖ : ℂ) ^ s ∂multiplicativeMeasure F v μ

open scoped Valued

theorem completion_addHaar_nullSingletonClass (μ : Measure (v.adicCompletion F)) [μ.IsAddHaarMeasure] :
    NullSingletonClass μ := by
  obtain ⟨x, hx0, hx1⟩ := NormedField.exists_norm_lt_one (v.adicCompletion F)
  have hi : Function.Injective (fun n : ℕ => x ^ n) := by
    intro a b hab
    have hn : ‖x‖ ^ a = ‖x‖ ^ b := by simpa only [norm_pow] using congrArg norm hab
    exact (pow_right_strictAnti₀ hx0 hx1).injective hn
  have hK := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx1).isCompact_insert_range
  constructor
  intro a
  by_contra ha
  have h0 : μ {0} ≠ 0 := by simpa only [Measure.addHaar_singleton] using ha
  have ht : μ (insert 0 (Set.range fun n : ℕ => x ^ n)) = ⊤ :=
    ((Set.infinite_range_of_injective hi).mono (Set.subset_insert _ _)).meas_eq_top
      ⟨μ {0}, h0, fun a _ => (Measure.addHaar_singleton μ a).ge⟩
  exact hK.measure_lt_top.ne ht

private theorem density_smul_eq (φ : v.adicCompletion F → ℂ) (s : ℂ)
    (x : v.adicCompletion F) (hx : x ≠ 0) :
    (ENNReal.ofReal ‖x‖⁻¹).toReal • (φ x * (‖x‖ : ℂ) ^ s) =
      φ x * (‖x‖ : ℂ) ^ (s - 1) := by
  have hn : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hx)
  rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (norm_nonneg _)),
    Complex.cpow_sub _ _ hn, Complex.cpow_one, Complex.real_smul,
    Complex.ofReal_inv]
  ring

theorem mellin_eq_additive_integral (μ : Measure (v.adicCompletion F)) [NullSingletonClass μ]
    (φ : v.adicCompletion F → ℂ) (s : ℂ) :
    mellin F v μ φ s = ∫ x, φ x * (‖x‖ : ℂ) ^ (s - 1) ∂μ := by
  have hm : Measurable (fun x : v.adicCompletion F => ENNReal.ofReal ‖x‖⁻¹) := by
    fun_prop
  have ht : ∀ᵐ x ∂μ.restrict {0}ᶜ, ENNReal.ofReal ‖x‖⁻¹ < ⊤ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  have hμ : μ.restrict {0}ᶜ = μ := by simp
  unfold mellin multiplicativeMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hm ht, hμ]
  apply integral_congr_ae
  filter_upwards [show ∀ᵐ x ∂μ, x ≠ 0 from μ.ae_ne 0] with x hx
  exact density_smul_eq F v φ s x hx

theorem mellin_integrable_iff_additive (μ : Measure (v.adicCompletion F)) [NullSingletonClass μ]
    (φ : v.adicCompletion F → ℂ) (s : ℂ) :
    Integrable (fun x => φ x * (‖x‖ : ℂ) ^ s) (multiplicativeMeasure F v μ) ↔
      Integrable (fun x => φ x * (‖x‖ : ℂ) ^ (s - 1)) μ := by
  have hm : Measurable (fun x : v.adicCompletion F => ENNReal.ofReal ‖x‖⁻¹) := by
    fun_prop
  have ht : ∀ᵐ x ∂μ.restrict {0}ᶜ, ENNReal.ofReal ‖x‖⁻¹ < ⊤ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  have hμ : μ.restrict {0}ᶜ = μ := by simp
  unfold multiplicativeMeasure
  rw [integrable_withDensity_iff_integrable_smul' hm ht, hμ]
  apply integrable_congr
  filter_upwards [show ∀ᵐ x ∂μ, x ≠ 0 from μ.ae_ne 0] with x hx
  exact density_smul_eq F v φ s x hx

end DedekindZetaZeroFree.KPRankOneMellin

end

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.CubicBeta.UnramifiedLargeNormShells
section






noncomputable section

namespace DedekindZetaZeroFree.KPRankOneBetaUnramified.ShellIntegrals

open MeasureTheory IsDedekindDomain NumberField Function
open scoped Classical

theorem geometric_shell_integral {K : Type*} [MeasurableSpace K]
    (ν : Measure K) (shell : ℕ → Set K)
    (hm : ∀ j, MeasurableSet (shell j))
    (hd : Pairwise (Disjoint on shell)) (m : ℝ)
    (hfinite : ∀ j, ν (shell j) ≠ ⊤)
    (hmass : ∀ j, ν.real (shell j) = m)
    (f : K → ℂ) (r : ℂ) (hr : ‖r‖ < 1)
    (hval : ∀ j x, x ∈ shell j → f x = r ^ (j + 1)) :
    IntegrableOn f (⋃ j, shell j) ν ∧
      (∫ x in ⋃ j, shell j, f x ∂ν) = (m : ℂ) * ∑' j : ℕ, r ^ (j + 1) := by
  have hi (j : ℕ) : IntegrableOn f (shell j) ν :=
    (integrableOn_const (hfinite j) (C := r ^ (j + 1))).congr_fun
      (fun x hx => (hval j x hx).symm) (hm j)
  have hin (j : ℕ) : (∫ x in shell j, ‖f x‖ ∂ν) = m * ‖r‖ ^ (j + 1) := by
    rw [setIntegral_congr_fun (hm j) (fun x hx => congrArg norm (hval j x hx)),
      setIntegral_const, hmass, smul_eq_mul, norm_pow]
  have hs : Summable (fun j : ℕ => ‖r‖ ^ (j + 1)) := by
    simpa only [pow_succ] using (summable_geometric_of_lt_one (norm_nonneg r) hr).mul_right ‖r‖
  have hu : IntegrableOn f (⋃ j, shell j) ν :=
    integrableOn_iUnion_of_summable_integral_norm hi (by simpa only [hin] using hs.mul_left m)
  refine ⟨hu, ?_⟩
  rw [integral_iUnion hm hd hu]
  simp_rw [setIntegral_congr_fun (hm _) (hval _), setIntegral_const,
    hmass, Complex.real_smul]
  exact tsum_mul_left

end DedekindZetaZeroFree.KPRankOneBetaUnramified.ShellIntegrals

end

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.BallQuotients
section






noncomputable section

open scoped NumberField Classical WithZero
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree

variable (F : Type) [Field F] [NumberField F]

theorem finiteCompletionBall_zero (v : HeightOneSpectrum (𝓞 F)) :
    finiteCompletionBall F v 0 =
      (v.adicCompletionIntegers F).toSubring.toAddSubgroup := by
  ext x
  simp [finiteCompletionBall, HeightOneSpectrum.adicCompletionIntegers,
    Valuation.mem_valuationSubring_iff]

theorem finiteCompletion_residueCard_gt_one (v : HeightOneSpectrum (𝓞 F)) :
    1 < Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 :=
    Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 :=
    Ideal.absNorm_eq_one_iff.not.mpr v.isPrime.ne_top
  omega

theorem finiteCompletionBall_le_iff (v : HeightOneSpectrum (𝓞 F)) (m n : ℤ) :
    finiteCompletionBall F v n ≤ finiteCompletionBall F v m ↔ m ≤ n := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := v.valuedAdicCompletion_surjective F (WithZero.exp (-n))
    have hle := h (show x ∈ finiteCompletionBall F v n by simp [hx])
    simpa [hx] using hle
  · intro h x hx
    change Valued.v x ≤ WithZero.exp (-n) at hx
    exact hx.trans (by simpa using h)

theorem isCompact_finiteCompletionBall (v : HeightOneSpectrum (𝓞 F)) (n : ℤ) :
    IsCompact (finiteCompletionBall F v n : Set (v.adicCompletion F)) := by
  obtain ⟨x, hx⟩ := v.valuedAdicCompletion_surjective F (WithZero.exp (-n))
  have heq : (finiteCompletionBall F v n : Set (v.adicCompletion F)) =
      Metric.closedBall 0 ‖x‖ := by
    ext y
    simp [mem_finiteCompletionBall, ← hx, Valued.toNormedField.norm_le_iff]
  rw [heq]
  exact isCompact_closedBall 0 ‖x‖

theorem isOpen_finiteCompletionBall (v : HeightOneSpectrum (𝓞 F)) (n : ℤ) :
    IsOpen (finiteCompletionBall F v n : Set (v.adicCompletion F)) := by
  obtain ⟨x, hx⟩ := v.valuedAdicCompletion_surjective F (WithZero.exp (-n))
  have hx0 : x ≠ 0 := by intro h; exact WithZero.exp_ne_zero (hx.symm.trans (by simp [h]))
  have heq : (finiteCompletionBall F v n : Set (v.adicCompletion F)) =
      {y | Valued.v.restrict y ≤ Valued.v.restrict x} := by
    ext y
    simp [mem_finiteCompletionBall, Valuation.restrict_le_iff, hx]
  rw [heq]
  exact Valued.isOpen_closedBall _ (by simpa using hx0)

theorem isCompact_finiteCompletionBall_coset (v : HeightOneSpectrum (𝓞 F))
    (b : v.adicCompletion F) (n : ℤ) :
    IsCompact {x : v.adicCompletion F | x - b ∈ finiteCompletionBall F v n} := by
  have heq : {x : v.adicCompletion F | x - b ∈ finiteCompletionBall F v n} =
      (fun x : v.adicCompletion F => b + x) '' (finiteCompletionBall F v n) := by
    ext x
    constructor
    · intro h; exact ⟨x - b, h, by simp⟩
    · rintro ⟨y, hy, rfl⟩; simpa using hy
  rw [heq]
  exact (isCompact_finiteCompletionBall F v n).image (by fun_prop)

theorem isOpen_finiteCompletionBall_coset (v : HeightOneSpectrum (𝓞 F))
    (b : v.adicCompletion F) (n : ℤ) :
    IsOpen {x : v.adicCompletion F | x - b ∈ finiteCompletionBall F v n} := by
  exact (isOpen_finiteCompletionBall F v n).preimage (by fun_prop)

theorem finiteCompletionBall_hasBasis_nhds (v : HeightOneSpectrum (𝓞 F))
    (b : v.adicCompletion F) :
    (nhds b).HasBasis (fun _ : ℤ => True)
      (fun n => {x : v.adicCompletion F | x - b ∈ finiteCompletionBall F v n}) := by
  rw [Filter.hasBasis_iff]
  intro s
  constructor
  · intro hs
    obtain ⟨γ, hγ⟩ := Valued.mem_nhds.mp hs
    let g : ℤᵐ⁰ := MonoidWithZeroHom.ValueGroup₀.embedding γ.val
    have hg : g ≠ 0 := by simp [g]
    refine ⟨1 - WithZero.log g, trivial, fun x hx => hγ ?_⟩
    change Valued.v.restrict (x - b) < γ.val
    rw [Valuation.restrict_lt_iff_lt_embedding]
    change Valued.v (x - b) ≤ WithZero.exp (-(1 - WithZero.log g)) at hx
    apply lt_of_le_of_lt hx
    change WithZero.exp (-(1 - WithZero.log g)) < g
    nth_rw 2 [← WithZero.exp_log hg]
    rw [WithZero.exp_lt_exp]
    omega
  · rintro ⟨n, _, hn⟩
    apply Filter.mem_of_superset
      ((isOpen_finiteCompletionBall_coset F v b n).mem_nhds (by simp)) hn

theorem iUnion_finiteCompletionBall_neg_nat (v : HeightOneSpectrum (𝓞 F)) :
    (⋃ k : ℕ, (finiteCompletionBall F v (-(k : ℤ)) :
      Set (v.adicCompletion F))) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  refine Set.mem_iUnion.mpr ⟨(WithZero.log (Valued.v x)).toNat, ?_⟩
  change Valued.v x ≤ WithZero.exp (-(-((WithZero.log (Valued.v x)).toNat : ℤ)))
  apply WithZero.le_exp_of_log_le
  simpa using Int.le_toNat (WithZero.log (Valued.v x))

theorem exists_finiteCompletionUniformizer (v : HeightOneSpectrum (𝓞 F)) :
    ∃ π : v.adicCompletion F, Valued.v π = WithZero.exp (-1 : ℤ) := by
  exact v.valuedAdicCompletion_surjective F (WithZero.exp (-1 : ℤ))

def finiteCompletionUniformizer (v : HeightOneSpectrum (𝓞 F)) :
    v.adicCompletion F :=
  Classical.choose (exists_finiteCompletionUniformizer F v)

theorem finiteCompletionUniformizer_valuation (v : HeightOneSpectrum (𝓞 F)) :
    Valued.v (finiteCompletionUniformizer F v) = WithZero.exp (-1 : ℤ) := by
  exact Classical.choose_spec (exists_finiteCompletionUniformizer F v)

theorem finiteCompletionUniformizer_ne_zero (v : HeightOneSpectrum (𝓞 F)) :
    finiteCompletionUniformizer F v ≠ 0 := by
  intro h
  have hv := finiteCompletionUniformizer_valuation F v
  exact WithZero.exp_ne_zero (hv.symm.trans (by simp [h]))

theorem finiteCompletionBall_eq_uniformizer_image (v : HeightOneSpectrum (𝓞 F))
    (π : v.adicCompletion F) (hπ : Valued.v π = WithZero.exp (-1 : ℤ)) (n : ℤ) :
    (finiteCompletionBall F v n : Set (v.adicCompletion F)) =
      (fun a : v.adicCompletion F => π ^ n * a) ''
        (v.adicCompletionIntegers F : Set (v.adicCompletion F)) := by
  have hπ0 : π ≠ 0 := by
    intro h
    exact WithZero.exp_ne_zero (hπ.symm.trans (by simp [h]))
  have hvn : Valued.v (π ^ n) = WithZero.exp (-n) := by
    rw [map_zpow₀, hπ, ← WithZero.exp_zsmul]
    congr 1
    simp
  ext x
  constructor
  · intro hx
    refine ⟨(π ^ n)⁻¹ * x, ?_, by simp [zpow_ne_zero n hπ0]⟩
    change Valued.v ((π ^ n)⁻¹ * x) ≤ 1
    rw [map_mul, map_inv₀, hvn]
    exact (inv_mul_le_one₀ WithZero.exp_pos).mpr hx
  · rintro ⟨a, ha, rfl⟩
    change Valued.v (π ^ n * a) ≤ WithZero.exp (-n)
    rw [map_mul, hvn]
    change Valued.v a ≤ 1 at ha
    simpa using mul_le_mul_right ha (WithZero.exp (-n))

def finiteCompletionBallSubgroup (v : HeightOneSpectrum (𝓞 F)) (m n : ℤ) :
    AddSubgroup (finiteCompletionBall F v m) :=
  (finiteCompletionBall F v n).comap (finiteCompletionBall F v m).subtype

abbrev finiteCompletionBallQuotient (v : HeightOneSpectrum (𝓞 F)) (m n : ℤ) :=
  (finiteCompletionBall F v m) ⧸ finiteCompletionBallSubgroup F v m n

theorem finiteCompletionUniformizer_mul_mem_ball (v : HeightOneSpectrum (𝓞 F))
    (n : ℤ) (a : Valued.integer (v.adicCompletion F)) :
    finiteCompletionUniformizer F v ^ n * (a : v.adicCompletion F) ∈
      finiteCompletionBall F v n := by
  rw [← SetLike.mem_coe, finiteCompletionBall_eq_uniformizer_image F v
    _ (finiteCompletionUniformizer_valuation F v) n]
  exact ⟨a, a.property, rfl⟩

 theorem ballIntegerScale_mem (v : HeightOneSpectrum (𝓞 F)) (n : ℤ)
    (x : finiteCompletionBall F v n) :
    (finiteCompletionUniformizer F v ^ n)⁻¹ * (x : v.adicCompletion F) ∈
      Valued.integer (v.adicCompletion F) := by
  obtain ⟨a, ha, he⟩ := (Set.ext_iff.mp
    (finiteCompletionBall_eq_uniformizer_image F v _
      (finiteCompletionUniformizer_valuation F v) n) x).mp x.property
  rw [← he]
  simpa [zpow_ne_zero n (finiteCompletionUniformizer_ne_zero F v)] using (show a ∈ Valued.integer (v.adicCompletion F) from ha)

 def ballIntegerScale (v : HeightOneSpectrum (𝓞 F)) (n : ℤ) :
    finiteCompletionBall F v n ≃+ Valued.integer (v.adicCompletion F) where
  toFun x := ⟨(finiteCompletionUniformizer F v ^ n)⁻¹ * x, ballIntegerScale_mem F v n x⟩
  invFun a := ⟨finiteCompletionUniformizer F v ^ n * a,
    finiteCompletionUniformizer_mul_mem_ball F v n a⟩
  left_inv x := by ext; simp [zpow_ne_zero n (finiteCompletionUniformizer_ne_zero F v)]
  right_inv a := by ext; simp [zpow_ne_zero n (finiteCompletionUniformizer_ne_zero F v)]
  map_add' x y := by ext; simp [mul_add]

 def ballResidueMap (v : HeightOneSpectrum (𝓞 F)) (n : ℤ) :
    finiteCompletionBall F v n →+ IsLocalRing.ResidueField
      (Valued.integer (v.adicCompletion F)) :=
  (IsLocalRing.residue _).toAddMonoidHom.comp (ballIntegerScale F v n).toAddMonoidHom

 theorem ballResidueMap_surjective (v : HeightOneSpectrum (𝓞 F)) (n : ℤ) :
    Function.Surjective (ballResidueMap F v n) :=
  IsLocalRing.residue_surjective.comp (ballIntegerScale F v n).surjective

private theorem exp_le_neg_one_iff (g : ℤᵐ⁰) :
    g ≤ WithZero.exp (-1 : ℤ) ↔ g < 1 := by
  induction g using WithZero.expRecOn with
  | zero => simp
  | exp a => simp only [WithZero.exp_le_exp, WithZero.exp_lt_one_iff]; omega

 theorem ballResidueMap_ker (v : HeightOneSpectrum (𝓞 F)) (n : ℤ) :
    (ballResidueMap F v n).ker = finiteCompletionBallSubgroup F v n (n + 1) := by
  ext x
  change IsLocalRing.residue _ (ballIntegerScale F v n x) = 0 ↔
    Valued.v (x : v.adicCompletion F) ≤ WithZero.exp (-(n + 1))
  have hz : ∀ a : Valued.integer (v.adicCompletion F),
      IsLocalRing.residue _ a = 0 ↔ a ∈ IsLocalRing.maximalIdeal _ := by
    intro a
    change Ideal.Quotient.mk _ a = 0 ↔ _
    exact Ideal.Quotient.eq_zero_iff_mem
  rw [hz]
  change (ballIntegerScale F v n x) ∈ IsLocalRing.maximalIdeal
    (Valued.v.valuationSubring) ↔ _
  rw [Valuation.mem_maximalIdeal_iff]
  change Valued.v ((finiteCompletionUniformizer F v ^ n)⁻¹ *
    (x : v.adicCompletion F)) < 1 ↔ _
  rw [map_mul, map_inv₀, map_zpow₀, finiteCompletionUniformizer_valuation,
    ← WithZero.exp_zsmul]
  simp only [zsmul_eq_mul, mul_neg, mul_one]
  rw [← exp_le_neg_one_iff]
  rw [inv_mul_le_iff₀ WithZero.exp_pos]
  rw [← WithZero.exp_add]
  simp only [neg_add]
  rfl

def finiteCompletionBallResidueEquiv (v : HeightOneSpectrum (𝓞 F)) (n : ℤ) :
    finiteCompletionBallQuotient F v n (n + 1) ≃+ (𝓞 F ⧸ v.asIdeal) :=
  ((QuotientAddGroup.quotientAddEquivOfEq (ballResidueMap_ker F v n).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (ballResidueMap F v n)
      (ballResidueMap_surjective F v n))).trans
    (GlobalClassFieldTheory.ClassFieldAxiom.ringOfIntegersQuotientEquivAdicResidueField
      v).symm.toAddEquiv

theorem finite_finiteCompletionBallQuotient_succ (v : HeightOneSpectrum (𝓞 F))
    (n : ℤ) : Finite (finiteCompletionBallQuotient F v n (n + 1)) := by
  letI := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  exact Finite.of_equiv (𝓞 F ⧸ v.asIdeal) (finiteCompletionBallResidueEquiv F v n).symm.toEquiv

theorem natCard_finiteCompletionBallQuotient_succ (v : HeightOneSpectrum (𝓞 F))
    (n : ℤ) :
    Nat.card (finiteCompletionBallQuotient F v n (n + 1)) =
      Ideal.absNorm v.asIdeal := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact Nat.card_congr (finiteCompletionBallResidueEquiv F v n).toEquiv

theorem finiteCompletionBall_disjoint_coset_decomposition
    (v : HeightOneSpectrum (𝓞 F)) (n : ℤ) :
    ∃ r : Fin (Ideal.absNorm v.asIdeal) → v.adicCompletion F,
      (∀ i, r i ∈ finiteCompletionBall F v n) ∧
      (∀ i j, i ≠ j → Disjoint
        {x : v.adicCompletion F | x - r i ∈ finiteCompletionBall F v (n + 1)}
        {x : v.adicCompletion F | x - r j ∈ finiteCompletionBall F v (n + 1)}) ∧
      (finiteCompletionBall F v n : Set (v.adicCompletion F)) =
        ⋃ i, {x : v.adicCompletion F | x - r i ∈ finiteCompletionBall F v (n + 1)} := by
  letI := finite_finiteCompletionBallQuotient_succ F v n
  letI := Fintype.ofFinite (finiteCompletionBallQuotient F v n (n + 1))
  let e : finiteCompletionBallQuotient F v n (n + 1) ≃ Fin (Ideal.absNorm v.asIdeal) :=
    Fintype.equivFinOfCardEq (by
      rw [← Nat.card_eq_fintype_card, natCard_finiteCompletionBallQuotient_succ F v n])
  let a : Fin (Ideal.absNorm v.asIdeal) → finiteCompletionBall F v n :=
    fun i => Quotient.out (e.symm i)
  have ha (i) : QuotientAddGroup.mk (a i) = e.symm i := Quotient.out_eq _
  refine ⟨fun i => a i, fun i => (a i).property, ?_, ?_⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hi hj
    have hsub : (a i : v.adicCompletion F) - a j ∈ finiteCompletionBall F v (n + 1) := by
      convert (finiteCompletionBall F v (n + 1)).sub_mem hj hi using 1 <;> abel
    have heq : QuotientAddGroup.mk (a i) =
        (QuotientAddGroup.mk (a j) : finiteCompletionBallQuotient F v n (n + 1)) :=
      QuotientAddGroup.eq_iff_sub_mem.mpr hsub
    rw [ha, ha] at heq
    exact hij (e.symm.injective heq)
  · ext x
    constructor
    · intro hx
      let y : finiteCompletionBall F v n := ⟨x, hx⟩
      let i := e (QuotientAddGroup.mk y)
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      have heq : QuotientAddGroup.mk y =
          (QuotientAddGroup.mk (a i) : finiteCompletionBallQuotient F v n (n + 1)) := by
        rw [ha]
        exact (e.symm_apply_apply _).symm
      exact QuotientAddGroup.eq_iff_sub_mem.mp heq
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      have hn : finiteCompletionBall F v (n + 1) ≤ finiteCompletionBall F v n :=
        (finiteCompletionBall_le_iff F v n (n + 1)).mpr (by omega)
      change x ∈ finiteCompletionBall F v n
      have h := (finiteCompletionBall F v n).add_mem (hn hi) (a i).property
      simpa only [sub_add_cancel] using h

theorem finite_finiteCompletionBallQuotient (v : HeightOneSpectrum (𝓞 F))
    (m n : ℤ) (hmn : m ≤ n) :
    Finite (finiteCompletionBallQuotient F v m n) := by
  letI : CompactSpace (finiteCompletionBall F v m) :=
    isCompact_iff_compactSpace.mp (isCompact_finiteCompletionBall F v m)
  exact AddSubgroup.quotient_finite_of_isOpen _
    ((isOpen_finiteCompletionBall F v n).preimage continuous_subtype_val)

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Schwartz.LocalBallCosetExpansion
section






noncomputable section

open scoped NumberField Classical BigOperators
open NumberField IsDedekindDomain

namespace DedekindZetaZeroFree

variable (F : Type) [Field F] [NumberField F]

private theorem containing_ball (v : HeightOneSpectrum (𝓞 F))
    (f : v.adicCompletion F → ℂ) (hf : HasCompactSupport f) :
    ∃ r : ℤ, tsupport f ⊆ (finiteCompletionBall F v r : Set (v.adicCompletion F)) := by
  obtain ⟨k, hk⟩ := hf.elim_directed_cover
    (fun k : ℕ => (finiteCompletionBall F v (-(k : ℤ)) : Set (v.adicCompletion F)))
    (fun k => isOpen_finiteCompletionBall F v _)
    (by rw [iUnion_finiteCompletionBall_neg_nat F v]; exact Set.subset_univ _)
    (by
      intro i j
      refine ⟨max i j, ?_, ?_⟩
      · exact (finiteCompletionBall_le_iff F v _ _).2 (by omega)
      · exact (finiteCompletionBall_le_iff F v _ _).2 (by omega))
  exact ⟨_, hk⟩

private theorem uniform_ball (v : HeightOneSpectrum (𝓞 F))
    (f : v.adicCompletion F → ℂ) (hf : IsLocallyConstant f)
    (r : ℤ) (hr : tsupport f ⊆ (finiteCompletionBall F v r : Set (v.adicCompletion F))) :
    ∃ n : ℤ, r ≤ n ∧ ∀ x u, u ∈ finiteCompletionBall F v n → f (x + u) = f x := by
  have hl : ∀ b : v.adicCompletion F, ∃ n : ℤ,
      ∀ x, x - b ∈ finiteCompletionBall F v n → f x = f b := by
    intro b
    obtain ⟨n, _, hn⟩ := (finiteCompletionBall_hasBasis_nhds F v b).mem_iff.mp
      (hf.eventually_eq b)
    exact ⟨n, fun x hx => hn hx⟩
  choose d hd using hl
  let B := finiteCompletionBall F v r
  obtain ⟨T, hT⟩ := (isCompact_finiteCompletionBall F v r).elim_finite_subcover
    (fun b : B => {x : v.adicCompletion F | x - b ∈ finiteCompletionBall F v (d b)})
    (fun b => isOpen_finiteCompletionBall_coset F v b (d b))
    (by
      intro x hx
      exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, by simp⟩)
  let n : ℤ := max r ((T.sup (fun b => (d b).toNat) : ℕ) : ℤ)
  have hrn : r ≤ n := le_max_left _ _
  have hdn : ∀ b ∈ T, d b ≤ n := by
    intro b hb
    have := Finset.le_sup (f := fun b : B => (d b).toNat) hb
    dsimp [n]
    omega
  refine ⟨n, hrn, ?_⟩
  intro x u hu
  have hur : u ∈ B := (finiteCompletionBall_le_iff F v r n).2 hrn hu
  by_cases hx : x ∈ B
  · obtain ⟨b, hb⟩ := Set.mem_iUnion.mp (hT hx)
    obtain ⟨hb, hxb⟩ := Set.mem_iUnion.mp hb
    have hud : u ∈ finiteCompletionBall F v (d b) :=
      (finiteCompletionBall_le_iff F v (d b) n).2 (hdn b hb) hu
    have hxub : x + u - b ∈ finiteCompletionBall F v (d b) := by
      convert (finiteCompletionBall F v (d b)).add_mem hxb hud using 1 <;> abel
    exact (hd b (x + u) hxub).trans (hd b x hxb).symm
  · have hxu : x + u ∉ B := by
      intro h
      apply hx
      convert B.sub_mem h hur using 1 <;> abel
    rw [image_eq_zero_of_notMem_tsupport (fun h => hxu (hr h)),
      image_eq_zero_of_notMem_tsupport (fun h => hx (hr h))]

private theorem transversal (v : HeightOneSpectrum (𝓞 F)) (r n : ℤ) (hrn : r ≤ n) :
    ∃ T : Finset (v.adicCompletion F),
      (↑T : Set (v.adicCompletion F)) ⊆ (finiteCompletionBall F v r : Set (v.adicCompletion F)) ∧
      (∀ t ∈ T, ∀ s ∈ T, t ≠ s → Disjoint
        {x : v.adicCompletion F | x - t ∈ finiteCompletionBall F v n}
        {x : v.adicCompletion F | x - s ∈ finiteCompletionBall F v n}) ∧
      (finiteCompletionBall F v r : Set (v.adicCompletion F)) =
        ⋃ t ∈ T, {x : v.adicCompletion F | x - t ∈ finiteCompletionBall F v n} := by
  classical
  let B := finiteCompletionBall F v r
  let U := finiteCompletionBall F v n
  let Q := finiteCompletionBallQuotient F v r n
  letI : Finite Q := finite_finiteCompletionBallQuotient F v r n hrn
  letI : Fintype Q := Fintype.ofFinite Q
  let rep : Q → v.adicCompletion F := fun q => q.out.val
  have hrep : ∀ q : Q, (QuotientAddGroup.mk q.out : Q) = q := fun q => Quotient.out_eq' q
  let T := Finset.univ.image rep
  have hT : ∀ t ∈ T, ∃ q : Q, rep q = t := by
    intro t ht
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp ht
    exact ⟨q, hq⟩
  refine ⟨T, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨q, rfl⟩ := hT t ht
    exact q.out.property
  · intro t ht s hs hts
    obtain ⟨q, rfl⟩ := hT t ht
    obtain ⟨p, rfl⟩ := hT s hs
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hsub : rep q - rep p ∈ U := by
      convert U.sub_mem hy hx using 1 <;> abel
    have heq : q = p := by
      rw [← hrep q, ← hrep p]
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      exact hsub
    exact hts (congrArg rep heq)
  · apply Set.Subset.antisymm
    · intro x hx
      let a : B := ⟨x, hx⟩
      let q : Q := QuotientAddGroup.mk a
      apply Set.mem_iUnion.mpr
      refine ⟨rep q, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩
      · have heq : (QuotientAddGroup.mk a : Q) = QuotientAddGroup.mk q.out := (hrep q).symm
        exact QuotientAddGroup.eq_iff_sub_mem.mp heq
    · intro x hx
      obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hx
      obtain ⟨ht, hxt⟩ := Set.mem_iUnion.mp ht
      obtain ⟨q, rfl⟩ := hT t ht
      have hU : U ≤ B := (finiteCompletionBall_le_iff F v r n).2 hrn
      have h := B.add_mem (hU hxt) q.out.property
      change x - rep q + rep q ∈ B at h
      change x ∈ finiteCompletionBall F v r
      simpa only [sub_add_cancel] using h

theorem localSchwartz_finite_ball_coset_expansion
    (v : HeightOneSpectrum (𝓞 F)) (f : v.adicCompletion F → ℂ)
    (hf : f ∈ localSchwartz F v) :
    ∃ (r n : ℤ) (T : Finset (v.adicCompletion F)),
      r ≤ n ∧
      tsupport f ⊆ (finiteCompletionBall F v r : Set (v.adicCompletion F)) ∧
      (↑T : Set (v.adicCompletion F)) ⊆
        (finiteCompletionBall F v r : Set (v.adicCompletion F)) ∧
      (∀ t ∈ T, ∀ s ∈ T, t ≠ s → Disjoint
        {x : v.adicCompletion F | x - t ∈ finiteCompletionBall F v n}
        {x : v.adicCompletion F | x - s ∈ finiteCompletionBall F v n}) ∧
      (finiteCompletionBall F v r : Set (v.adicCompletion F)) =
        (⋃ t ∈ T, {x : v.adicCompletion F | x - t ∈ finiteCompletionBall F v n}) ∧
      (∀ x u : v.adicCompletion F, u ∈ finiteCompletionBall F v n →
        f (x + u) = f x) ∧
      (∀ x : v.adicCompletion F,
        f x = ∑ t ∈ T, f t * localCosetIndicator F v t (finiteCompletionBall F v n) x) := by
  classical
  obtain ⟨r, hr⟩ := containing_ball F v f hf.2
  obtain ⟨n, hrn, hinv⟩ := uniform_ball F v f hf.1 r hr
  obtain ⟨T, hT, hdisj, hcover⟩ := transversal F v r n hrn
  refine ⟨r, n, T, hrn, hr, hT, hdisj, hcover, hinv, ?_⟩
  intro x
  by_cases hx : x ∈ finiteCompletionBall F v r
  · have hx' : x ∈ (finiteCompletionBall F v r : Set (v.adicCompletion F)) := hx
    rw [hcover] at hx'
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hx'
    obtain ⟨ht, hxt⟩ := Set.mem_iUnion.mp ht
    change x - t ∈ finiteCompletionBall F v n at hxt
    have hft : f x = f t := by
      have h := hinv t (x - t) hxt
      simpa only [add_sub_cancel] using h
    rw [Finset.sum_eq_single_of_mem t ht]
    · simp only [localCosetIndicator_apply, if_pos hxt, mul_one, hft]
    · intro s hs hst
      have hxs : x - s ∉ finiteCompletionBall F v n :=
        fun h => (Set.disjoint_left.mp (hdisj t ht s hs hst.symm)) hxt h
      simp only [localCosetIndicator_apply, if_neg hxs, mul_zero]
  · have hfzero : f x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hr h))
    rw [hfzero]
    symm
    apply Finset.sum_eq_zero
    intro t ht
    have hxt : x - t ∉ finiteCompletionBall F v n := by
      intro h
      apply hx
      change x ∈ (finiteCompletionBall F v r : Set (v.adicCompletion F))
      rw [hcover]
      exact Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨ht, h⟩⟩
    simp only [localCosetIndicator_apply, if_neg hxt, mul_zero]

theorem localCosetIndicator_ball_mem_localSchwartz
    (v : HeightOneSpectrum (𝓞 F)) (b : v.adicCompletion F) (n : ℤ) :
    localCosetIndicator F v b (finiteCompletionBall F v n) ∈ localSchwartz F v := by
  let S : Set (v.adicCompletion F) :=
    {x | x - b ∈ finiteCompletionBall F v n}
  have hc : IsCompact S := isCompact_finiteCompletionBall_coset F v b n
  have hcl : IsClopen S := ⟨hc.isClosed, isOpen_finiteCompletionBall_coset F v b n⟩
  refine ⟨?_, ?_⟩
  · exact (LocallyConstant.indicator (LocallyConstant.const _ (1 : ℂ)) hcl).isLocallyConstant
  · apply hc.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ hcl.isClosed
    intro x hx
    by_contra hn
    exact hx (by simp [localCosetIndicator, S] at hn ⊢; exact hn)

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.CompactIntegrationOfLaurentFamilies
section







noncomputable section
namespace DedekindZetaZeroFree.KPTameTransposeBaseChartNumerator

open MeasureTheory
open scoped Classical

def complexUnitLaurentLinearEvaluation (u : ℂˣ) : (ℤ →₀ ℂ) →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ (fun n : ℤ => (u : ℂ) ^ n)

private lemma laurentValue_eq (u : ℂˣ) (p : ℤ →₀ ℂ) :
    complexUnitLaurentLinearEvaluation u p = p.sum (fun n c => (u : ℂ) ^ n * c) := by
  simp [complexUnitLaurentLinearEvaluation, Finsupp.linearCombination_apply, smul_eq_mul, mul_comm]

private theorem finite_family_integral {X T : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [BorelSpace X] [CompactSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    (H : X → T → ℂ) (hH : IsLocallyConstant H) (t : T) :
    ∫ x, H x t ∂μ = ∑ y ∈ hH.range_finite.toFinset, μ.real (H ⁻¹' {y}) • y t := by
  classical
  let D := hH.range_finite.toFinset
  have hm (y : T → ℂ) : MeasurableSet (H ⁻¹' {y}) := (hH.isOpen_fiber y).measurableSet
  have hi (y : T → ℂ) : Integrable ((H ⁻¹' {y}).indicator (fun _ => y t)) μ :=
    (integrable_const _).indicator (hm y)
  have he (x : X) : H x t = ∑ y ∈ D, (H ⁻¹' {y}).indicator (fun _ => y t) x := by
    rw [Finset.sum_eq_single (H x)]
    · simp
    · intro y hy hne
      simp [Set.indicator_of_notMem, hne.symm]
    · intro hx
      exact False.elim (hx (hH.range_finite.mem_toFinset.mpr ⟨x, rfl⟩))
  simp_rw [he]
  rw [integral_finsetSum D (fun y _ => hi y)]
  exact Finset.sum_congr rfl (fun y _ => integral_indicator_const _ (hm y))

theorem compact_set_integral_laurent_family
    {X T : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
    (μ : Measure X) (A : Set X) (hAc : IsCompact A) (hAm : MeasurableSet A)
    (hAf : μ A ≠ ⊤) (u : T → ℂˣ) (H : X → T → ℂ)
    (hH : IsLocallyConstant (fun x : A => H x.val))
    (hp : ∀ x ∈ A, ∃ p : ℤ →₀ ℂ, ∀ t : T,
      H x t = p.sum (fun n c => (u t : ℂ) ^ n * c)) :
    ∃ p : ℤ →₀ ℂ, ∀ t : T,
      (∫ x in A, H x t ∂μ) = p.sum (fun n c => (u t : ℂ) ^ n * c) := by
  classical
  letI : CompactSpace A := isCompact_iff_compactSpace.mp hAc
  let ν := μ.comap (Subtype.val : A → X)
  letI : IsFiniteMeasure ν := ⟨by
    change μ.comap (Subtype.val : A → X) Set.univ < ⊤
    rw [comap_subtype_coe_apply hAm μ Set.univ]
    simpa using hAf.lt_top⟩
  let G : A → T → ℂ := fun x => H x.val
  have hG : IsLocallyConstant G := hH
  let D := hG.range_finite.toFinset
  have hQ (y : T → ℂ) (hy : y ∈ D) :
      ∃ Q : ℤ →₀ ℂ, ∀ t, y t = complexUnitLaurentLinearEvaluation (u t) Q := by
    obtain ⟨x, rfl⟩ := hG.range_finite.mem_toFinset.mp hy
    obtain ⟨Q, hQ⟩ := hp x.val x.property
    exact ⟨Q, fun t => (hQ t).trans (laurentValue_eq (u t) Q).symm⟩
  choose Q hQ using hQ
  let p : ℤ →₀ ℂ := ∑ y : D, ν.real (G ⁻¹' {(y : T → ℂ)}) • Q y y.property
  refine ⟨p, fun t => ?_⟩
  rw [← laurentValue_eq]
  simp only [p, map_sum]
  have he : (∑ y : D, complexUnitLaurentLinearEvaluation (u t)
      (ν.real (G ⁻¹' {(y : T → ℂ)}) • Q y y.property)) =
      ∑ y : D, ν.real (G ⁻¹' {(y : T → ℂ)}) • (y : T → ℂ) t := by
    apply Finset.sum_congr rfl
    intro y hy
    change complexUnitLaurentLinearEvaluation (u t)
      ((ν.real (G ⁻¹' {(y : T → ℂ)}) : ℂ) • Q y y.property) = _
    rw [map_smul, ← hQ y y.property t]
    rfl
  rw [he]
  change _ = ∑ y ∈ D.attach, ν.real (G ⁻¹' {y.val}) • y.val t
  rw [Finset.sum_attach D (fun y : T → ℂ => ν.real (G ⁻¹' {y}) • y t)]
  rw [← finite_family_integral ν G hG t]
  exact (integral_subtype_comap hAm (fun x => H x t)).symm

end DedekindZetaZeroFree.KPTameTransposeBaseChartNumerator

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Fourier.RealContinuousCharacters
section









namespace DedekindZetaZeroFree

theorem kp_real_continuous_character
    (χ : AddChar ℝ Circle) (hχ : Continuous χ) :
    ∃! c : ℝ, ∀ x : ℝ, χ x = Circle.exp (2 * Real.pi * c * x) := by
  obtain ⟨g, ⟨hg0, hgexp⟩, hguniq⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
      ⟨χ, hχ⟩ 0 0 (by simp)
  have hgexp' (x : ℝ) : Circle.exp (g x) = χ x := congr_fun hgexp x

  have hgadd (x y : ℝ) : g (x + y) = g x + g y := by
    let F : C(ℝ, ℝ) := ⟨fun t => g (x + t) - g x, by fun_prop⟩
    have hF : F = g := hguniq F ⟨by simp [F], ?_⟩
    · have := DFunLike.congr_fun hF y
      dsimp [F] at this
      linarith
    · funext t
      dsimp [F]
      rw [Circle.exp_sub, hgexp', hgexp', χ.map_add_eq_mul]
      simp
  let G : ℝ →+ ℝ := { toFun := g, map_zero' := hg0, map_add' := hgadd }
  have hglin (x : ℝ) : g x = x * g 1 := by
    simpa [G] using map_real_smul G g.continuous x 1
  refine ⟨g 1 / (2 * Real.pi), ?_, ?_⟩
  · intro x
    rw [← hgexp', hglin]
    congr 1
    field_simp
  · intro c hc
    let F : C(ℝ, ℝ) := ⟨fun x => 2 * Real.pi * c * x, by fun_prop⟩
    have hF : F = g := hguniq F ⟨by simp [F], funext (fun x => (hc x).symm)⟩
    have h1 := DFunLike.congr_fun hF 1
    dsimp [F] at h1
    field_simp
    nlinarith [Real.pi_pos]

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.ComplexCharactersHaarAndSU2Splitting
section










namespace DedekindZetaZeroFree.KPCplxCharacterHaar

open MeasureTheory Set

noncomputable def euclideanArea : Measure ℂ :=
  @MeasureSpace.volume ℂ
    (@measureSpaceOfInnerProductSpace ℂ _ _ (FiniteDimensional.rclike_to_real (K := ℂ)) _ _)

noncomputable def character (β : ℂ) : AddChar ℂ Circle where
  toFun x := Circle.exp (β * x).re
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by simp [mul_add, Circle.exp_add]

theorem character_classification (ψ : AddChar ℂ Circle)
    (hψ : Continuous ψ) (hne : ψ ≠ 1) :
    ∃ β : ℂˣ, ∀ x : ℂ, ψ x = character (β : ℂ) x := by
  let ψr : AddChar ℝ Circle :=
    { toFun := fun t => ψ (t : ℂ)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := by intros; simp [ψ.map_add_eq_mul] }
  let ψi : AddChar ℝ Circle :=
    { toFun := fun t => ψ ((t : ℂ) * Complex.I)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := by intros; simp [add_mul, ψ.map_add_eq_mul] }
  obtain ⟨a, ha, _⟩ := kp_real_continuous_character ψr (hψ.comp Complex.continuous_ofReal)
  obtain ⟨b, hb, _⟩ := kp_real_continuous_character ψi
    (hψ.comp (Complex.continuous_ofReal.mul continuous_const))
  let β : ℂ := ⟨2 * Real.pi * a, -(2 * Real.pi * b)⟩
  have hβ (x : ℂ) : ψ x = character β x := by
    rw [← Complex.re_add_im x, ψ.map_add_eq_mul]
    change ψr x.re * ψi x.im = character β (↑x.re + ↑x.im * Complex.I)
    rw [ha, hb, ← Circle.exp_add]
    change Circle.exp _ = Circle.exp _
    congr 1
    simp [β, Complex.mul_re]
  have hβ0 : β ≠ 0 := by
    intro hz
    apply hne
    exact AddChar.ext _ _ (fun x => by simpa [hz, character] using hβ x)
  exact ⟨Units.mk0 β hβ0, hβ⟩

noncomputable def characterScale (β : ℂˣ) : ℝ := ‖(β : ℂ)‖

noncomputable def characterRotation (β : ℂˣ) : Circle :=
  ⟨star (β : ℂ) / (characterScale β : ℂ), by
    apply mem_sphere_zero_iff_norm.mpr
    simp [characterScale, norm_div, norm_star, Complex.norm_real,
      abs_of_nonneg (norm_nonneg _), Units.ne_zero]⟩

theorem characterScale_pos (β : ℂˣ) : 0 < characterScale β := by
  exact norm_pos_iff.mpr β.ne_zero

theorem character_rotated (β : ℂˣ) (x : ℂ) :
    character (β : ℂ) ((characterRotation β : ℂ) * x) =
      Circle.exp (characterScale β * x.re) := by
  change Circle.exp ((β : ℂ) * (star (β : ℂ) / (characterScale β : ℂ) * x)).re = _
  have h : (β : ℂ) * (star (β : ℂ) / (characterScale β : ℂ)) =
      (characterScale β : ℂ) := by
    rw [← mul_div_assoc]
    change ((β : ℂ) * (starRingEnd ℂ) (β : ℂ)) / (characterScale β : ℂ) = _
    rw [Complex.mul_conj', characterScale]
    simpa [pow_two] using
      mul_div_cancel_right₀ (‖(β : ℂ)‖ : ℂ)
        (Complex.ofReal_ne_zero.mpr (characterScale_pos β).ne')
  rw [← mul_assoc, h]
  simp

noncomputable def characterHaar (β : ℂˣ) : Measure ℂ :=
  ENNReal.ofReal (characterScale β / (2 * Real.pi)) • euclideanArea

theorem characterHaar_isAddHaarMeasure (β : ℂˣ) :
    (characterHaar β).IsAddHaarMeasure := by
  unfold characterHaar euclideanArea
  exact Measure.IsAddHaarMeasure.smul volume
    (ne_of_gt (ENNReal.ofReal_pos.mpr (div_pos (characterScale_pos β)
      (mul_pos (by norm_num) Real.pi_pos)))) ENNReal.ofReal_ne_top

theorem characterHaar_rotation (β : ℂˣ) :
    Measure.map (fun x : ℂ => (characterRotation β : ℂ) * x) (characterHaar β) =
      characterHaar β := by
  unfold characterHaar euclideanArea
  rw [Measure.map_smul _ (by fun_prop)]
  congr 1
  exact (rotation (characterRotation β)).measurePreserving.map_eq

open scoped FourierTransform RealInnerProductSpace ComplexConjugate

abbrev ComplexGL2 := Matrix.GeneralLinearGroup (Fin 2) ℂ

abbrev ComplexPGL2 := Matrix.ProjGenLinGroup (Fin 2) ℂ

noncomputable def diagonal (y : ℂˣ) : ComplexGL2 :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(y : ℂ), 0; 0, 1] (by
    simpa [Matrix.det_fin_two] using y.ne_zero)

noncomputable def upperUnipotent (x : ℂ) : ComplexGL2 :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, x; 0, 1] (by
    simp [Matrix.det_fin_two])

noncomputable def lowerUnipotent (x : ℂ) : ComplexGL2 :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; x, 1] (by
    simp [Matrix.det_fin_two])

noncomputable def weyl : ComplexGL2 :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by
    simp [Matrix.det_fin_two])

abbrev ComplexSU2 := Matrix.specialUnitaryGroup (Fin 2) ℂ

noncomputable def complexSU2Embedding : ComplexSU2 →* ComplexGL2 where
  toFun k := Matrix.GeneralLinearGroup.mkOfDetNeZero
    (k : Matrix (Fin 2) (Fin 2) ℂ) (by
      rw [(Matrix.mem_specialUnitaryGroup_iff.mp k.property).2]
      exact one_ne_zero)
  map_one' := by
    apply Units.ext
    rfl
  map_mul' _ _ := by
    apply Units.ext
    rfl

theorem complexSU2_isCompact :
    IsCompact (Set.range (fun k : ComplexSU2 => (k : Matrix (Fin 2) (Fin 2) ℂ))) := by
  have hrange : Set.range (fun k : ComplexSU2 => (k : Matrix (Fin 2) (Fin 2) ℂ)) =
      (ComplexSU2 : Set (Matrix (Fin 2) (Fin 2) ℂ)) := Subtype.range_coe
  rw [hrange]
  have hclosed : IsClosed (ComplexSU2 : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
    have heq : (ComplexSU2 : Set (Matrix (Fin 2) (Fin 2) ℂ)) =
        {A | A * star A = 1} ∩ {A | A.det = 1} := by
      ext A
      simp [ComplexSU2, Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    rw [heq]
    exact (isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have hbound (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A ∈ ComplexSU2)
      (i j : Fin 2) : ‖A i j‖ ≤ 1 := by
    have hrow := congrArg (fun B : Matrix (Fin 2) (Fin 2) ℂ => (B i i).re)
      (Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp hA).1)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
      Matrix.one_apply_eq] at hrow
    change ((A i 0 * (starRingEnd ℂ) (A i 0)) +
      (A i 1 * (starRingEnd ℂ) (A i 1))).re = 1 at hrow
    simp only [Complex.mul_conj', Complex.add_re, ← Complex.ofReal_pow,
      Complex.ofReal_re] at hrow
    fin_cases j <;> simp only [Fin.isValue, Fin.reduceFinMk, id_eq] <;>
      nlinarith [norm_nonneg (A i 0), norm_nonneg (A i 1),
        sq_nonneg ‖A i 0‖, sq_nonneg ‖A i 1‖]
  apply (isCompact_pi_infinite (fun _ : Fin 2 =>
    isCompact_pi_infinite (fun _ : Fin 2 => isCompact_closedBall (0 : ℂ) 1))).of_isClosed_subset hclosed
  intro A hA i j
  simpa [Metric.mem_closedBall, dist_zero_right] using hbound A hA i j

end DedekindZetaZeroFree.KPCplxCharacterHaar

section

namespace DedekindZetaZeroFree.KPCplxCharacterHaar

open MeasureTheory Set

open scoped FourierTransform RealInnerProductSpace ComplexConjugate

abbrev SplitComplexCover := rootsOfUnity 3 ℂ × ComplexGL2

def splitLift : ComplexGL2 →* SplitComplexCover where
  toFun g := (1, g)
  map_one' := rfl
  map_mul' _ _ := by simp

def splitScalarQuotientMap : SplitComplexCover →* (rootsOfUnity 3 ℂ × ComplexPGL2) where
  toFun g := (g.1, Matrix.ProjGenLinGroup.mk g.2)
  map_one' := by simp
  map_mul' g h := by simp

end DedekindZetaZeroFree.KPCplxCharacterHaar

end

end

-- Begin source: DedekindZetaZeroFree.Analysis.Jets.Seminorms
section







namespace DedekindZetaZeroFree.KPCplxPrincipalSeriesJets
open KPCplxCharacterHaar Set
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable def jetSup (n : ℕ) (F : ℂ → ℂ) : ℝ :=
  sSup ((fun x : ℂ => ‖iteratedFDeriv ℝ n F x‖) '' Metric.closedBall 0 1)
lemma jetBdd (n : ℕ) (F : ℂ → ℂ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    BddAbove ((fun x : ℂ => ‖iteratedFDeriv ℝ n F x‖) '' Metric.closedBall 0 1) := by
  exact ((isCompact_closedBall (0 : ℂ) 1).image
    ((hF.continuous_iteratedFDeriv (by simp)).norm)).bddAbove
lemma jetLe (n : ℕ) (F : ℂ → ℂ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (x : ℂ) (hx : x ∈ Metric.closedBall 0 1) : ‖iteratedFDeriv ℝ n F x‖ ≤ jetSup n F := by
  exact le_csSup (jetBdd n F hF) ⟨x, hx, rfl⟩
lemma jetSupLe (n : ℕ) (F : ℂ → ℂ) (r : ℝ)
    (h : ∀ x ∈ Metric.closedBall 0 1, ‖iteratedFDeriv ℝ n F x‖ ≤ r) : jetSup n F ≤ r := by
  apply csSup_le
  · exact ⟨_, 0, by simp, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact h x hx
lemma jetNonneg (n : ℕ) (F : ℂ → ℂ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) : 0 ≤ jetSup n F := by
  exact (norm_nonneg _).trans (jetLe n F hF 0 (by simp))
lemma jetZero (n : ℕ) : jetSup n (0 : ℂ → ℂ) = 0 := by
  simp [jetSup, Pi.zero_def, iteratedFDeriv_fun_zero]
lemma jetAdd (n : ℕ) (F G : ℂ → ℂ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) : jetSup n (F + G) ≤ jetSup n F + jetSup n G := by
  apply jetSupLe
  intro x hx
  rw [iteratedFDeriv_add_apply ((hF.of_le (by simp)).contDiffAt) ((hG.of_le (by simp)).contDiffAt)]
  exact (norm_add_le _ _).trans (add_le_add (jetLe n F hF x hx) (jetLe n G hG x hx))
lemma jetNeg (n : ℕ) (F : ℂ → ℂ) : jetSup n (-F) = jetSup n F := by
  simp [jetSup, iteratedFDeriv_neg_apply]
lemma jetSmul (n : ℕ) (F : ℂ → ℂ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (c : ℂ) :
    jetSup n (c • F) = ‖c‖ * jetSup n F := by
  apply le_antisymm
  · apply jetSupLe
    intro x hx
    rw [iteratedFDeriv_const_smul_apply ((hF.of_le (by simp)).contDiffAt), norm_smul]
    exact mul_le_mul_of_nonneg_left (jetLe n F hF x hx) (norm_nonneg c)
  · by_cases hc : c = 0
    · simp [hc, jetZero]
    have h : jetSup n F ≤ ‖c⁻¹‖ * jetSup n (c • F) := by
      have hsc : ContDiff ℝ (⊤ : ℕ∞) (c • F) := hF.const_smul c
      calc
        jetSup n F = jetSup n (c⁻¹ • (c • F)) := by simp [smul_smul, hc]
        _ ≤ ‖c⁻¹‖ * jetSup n (c • F) := by
          apply jetSupLe
          intro x hx
          rw [iteratedFDeriv_const_smul_apply ((hsc.of_le (by simp)).contDiffAt), norm_smul]
          exact mul_le_mul_of_nonneg_left (jetLe n (c • F) hsc x hx) (norm_nonneg c⁻¹)
    have := mul_le_mul_of_nonneg_left h (norm_nonneg c)
    simpa [norm_inv, ← mul_assoc, norm_ne_zero_iff.mpr hc] using this
end DedekindZetaZeroFree.KPCplxPrincipalSeriesJets

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.Complex.MatrixSmoothness
section








namespace DedekindZetaZeroFree.KPCplxPrincipalSeriesMatrixSmooth
open KPCplxCharacterHaar
open scoped ContDiff Matrix Matrix.Norms.Elementwise
noncomputable def upperTriangular (a d : ℂˣ) (b : ℂ) : ComplexGL2 :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(a : ℂ), b; 0, (d : ℂ)] (by
    simpa [Matrix.det_fin_two] using mul_ne_zero a.ne_zero d.ne_zero)
noncomputable def inductionWeight (s : ℝ) (a d : ℂˣ) : ℝ :=
  Real.rpow (‖(a : ℂ) / (d : ℂ)‖ ^ 2) (1 / 2 + s)
noncomputable def openCoordinate (f : ComplexGL2 → ℂ) (x : ℂ) : ℂ :=
  f (weyl * upperUnipotent x)
noncomputable def infinityCoordinate (f : ComplexGL2 → ℂ) (u : ℂ) : ℂ :=
  f (lowerUnipotent u)
noncomputable def matrixFunction (f : ComplexGL2 → ℂ)
    (g : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  if h : g.det ≠ 0 then f (Matrix.GeneralLinearGroup.mkOfDetNeZero g h) else 0
private lemma upperTriangular_coe_matrix (a d : ℂˣ) (b : ℂ) :
    (upperTriangular a d b : Matrix (Fin 2) (Fin 2) ℂ) = !![(a : ℂ), b; 0, (d : ℂ)] := rfl
private lemma chart_formula (s : ℝ) (f : ComplexGL2 → ℂ)
    (hcov : ∀ (a d : ℂˣ) (b : ℂ) (g : ComplexGL2),
      f (upperTriangular a d b * g) = (inductionWeight s a d : ℂ) * f g)
    (hopen : ContDiff ℝ (⊤ : ℕ∞) (openCoordinate f))
    (hinf : ContDiff ℝ (⊤ : ℕ∞) (infinityCoordinate f)) (g : ComplexGL2)
    (north : Bool) (h : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 (if north then 0 else 1) ≠ 0) :
    f g = (Real.rpow (‖(Matrix.GeneralLinearGroup.det g : ℂ)‖ /
      ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 (if north then 0 else 1)‖ ^ 2) (1 + 2*s) : ℂ) *
      (if north then openCoordinate f else infinityCoordinate f)
      ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 (if north then 1 else 0) /
       (g : Matrix (Fin 2) (Fin 2) ℂ) 1 (if north then 0 else 1)) := by
  let d : ℂˣ := Units.mk0 ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 (if north then 0 else 1)) h
  let a : ℂˣ := (if north then -Matrix.GeneralLinearGroup.det g else Matrix.GeneralLinearGroup.det g) / d
  have hg : g = upperTriangular a d
      ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 (if north then 0 else 1)) *
      (if north then weyl * upperUnipotent
        ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 / (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0)
       else lowerUnipotent
        ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 / (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1)) := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    cases north <;> fin_cases i <;> fin_cases j <;>
      simp [upperTriangular_coe_matrix, weyl, upperUnipotent, lowerUnipotent,
        Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        a, d, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
    all_goals simp only [Bool.false_eq_true, Bool.true_eq, if_false, if_true] at h
    all_goals field_simp [h]
    all_goals ring
  conv_lhs => rw [hg, hcov]
  have hw : inductionWeight s a d =
      Real.rpow (‖(Matrix.GeneralLinearGroup.det g : ℂ)‖ /
        ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 (if north then 0 else 1)‖ ^ 2) (1 + 2*s) := by
    unfold inductionWeight
    have he : ‖(a : ℂ) / (d : ℂ)‖ = ‖(Matrix.GeneralLinearGroup.det g : ℂ)‖ /
        ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 (if north then 0 else 1)‖ ^ 2 := by
      cases north <;> simp [a, d, norm_div, norm_neg, div_div, sq]
    rw [he]
    calc
      _ = Real.rpow (‖(Matrix.GeneralLinearGroup.det g : ℂ)‖ /
          ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 (if north then 0 else 1)‖ ^ 2)
          ((2 : ℕ) * (1/2+s)) :=
        (Real.rpow_natCast_mul (show 0 ≤ ‖(Matrix.GeneralLinearGroup.det g : ℂ)‖ /
          ‖(g : Matrix (Fin 2) (Fin 2) ℂ) 1 (if north then 0 else 1)‖ ^ 2 by positivity) 2 (1/2+s)).symm
      _ = _ := by congr 1; norm_num; ring
  rw [hw]
  cases north <;> rfl

private lemma matrix_chart_smooth (s : ℝ) (f : ComplexGL2 → ℂ)
    (hcov : ∀ (a d : ℂˣ) (b : ℂ) (g : ComplexGL2),
      f (upperTriangular a d b * g) = (inductionWeight s a d : ℂ) * f g)
    (hopen : ContDiff ℝ (⊤ : ℕ∞) (openCoordinate f))
    (hinf : ContDiff ℝ (⊤ : ℕ∞) (infinityCoordinate f))
    (m : Matrix (Fin 2) (Fin 2) ℂ) (hm : m.det ≠ 0)
    (north : Bool) (hc : m 1 (if north then 0 else 1) ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (matrixFunction f) m := by
  let c : Fin 2 := if north then 0 else 1
  let d : Fin 2 := if north then 1 else 0
  have hdet : ContDiff ℝ (⊤ : ℕ∞) (fun g : Matrix (Fin 2) (Fin 2) ℂ => g.det) := by
    simp only [Matrix.det_fin_two]
    fun_prop
  have he : ContDiff ℝ (⊤ : ℕ∞) (fun g : Matrix (Fin 2) (Fin 2) ℂ => g 1 c) := by fun_prop
  have hn : ContDiffAt ℝ (⊤ : ℕ∞) (fun g : Matrix (Fin 2) (Fin 2) ℂ =>
      ‖g.det‖ / ‖g 1 c‖ ^ 2) m :=
    ((contDiffAt_norm ℝ hm).comp m hdet.contDiffAt).div
      (((contDiffAt_norm ℝ hc).comp m he.contDiffAt).pow 2)
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))
  have hp : ‖m.det‖ / ‖m 1 c‖ ^ 2 ≠ 0 :=
    div_ne_zero (norm_ne_zero_iff.mpr hm) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))
  have hw : ContDiffAt ℝ (⊤ : ℕ∞) (fun g : Matrix (Fin 2) (Fin 2) ℂ =>
      (Real.rpow (‖g.det‖ / ‖g 1 c‖ ^ 2) (1+2*s) : ℂ)) m :=
    by
      have hr : ContDiffAt ℝ (⊤ : ℕ∞) (fun g : Matrix (Fin 2) (Fin 2) ℂ =>
          Real.rpow (‖g.det‖ / ‖g 1 c‖ ^ 2) (1+2*s)) m :=
        by
          have hr0 : ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ => Real.rpow t (1+2*s))
              (‖m.det‖ / ‖m 1 c‖ ^ 2) := Real.contDiffAt_rpow_const_of_ne hp
          have hcomp := hr0.comp m hn
          simpa only [Function.comp_def] using hcomp
      have hcomp := Complex.ofRealCLM.contDiff.contDiffAt.comp m hr
      simpa only [Function.comp_def, Complex.ofRealCLM_apply] using hcomp
  have hratio : ContDiffAt ℝ (⊤ : ℕ∞) (fun g : Matrix (Fin 2) (Fin 2) ℂ =>
      g 1 d / g 1 c) m := by
    simp only [div_eq_mul_inv]
    exact (show ContDiffAt ℝ (⊤ : ℕ∞) (fun g : Matrix (Fin 2) (Fin 2) ℂ => g 1 d) m by
      fun_prop).mul (he.contDiffAt.inv hc)
  have hf : ContDiff ℝ (⊤ : ℕ∞)
      (if north then openCoordinate f else infinityCoordinate f) := by
    cases north
    · exact hinf
    · exact hopen
  apply (hw.mul (hf.contDiffAt.comp m hratio)).congr_of_eventuallyEq
  have hmd : ∀ᶠ g : Matrix (Fin 2) (Fin 2) ℂ in nhds m, g.det ≠ 0 :=
    hdet.continuous.continuousAt (isOpen_ne.mem_nhds hm)
  have hmc : ∀ᶠ g : Matrix (Fin 2) (Fin 2) ℂ in nhds m, g 1 c ≠ 0 :=
    he.continuous.continuousAt (isOpen_ne.mem_nhds hc)
  filter_upwards [hmd, hmc] with g hg hg'
  rw [matrixFunction, dif_pos hg]
  exact chart_formula s f hcov hopen hinf (Matrix.GeneralLinearGroup.mkOfDetNeZero g hg) north hg'

theorem covariant_matrix_smooth (s : ℝ) (f : ComplexGL2 → ℂ)
    (hcov : ∀ (a d : ℂˣ) (b : ℂ) (g : ComplexGL2),
      f (upperTriangular a d b * g) = (inductionWeight s a d : ℂ) * f g)
    (hopen : ContDiff ℝ (⊤ : ℕ∞) (openCoordinate f))
    (hinf : ContDiff ℝ (⊤ : ℕ∞) (infinityCoordinate f)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (matrixFunction f)
      {g : Matrix (Fin 2) (Fin 2) ℂ | g.det ≠ 0} := by
  intro m hm
  by_cases h : m 1 0 = 0
  · have h' : m 1 1 ≠ 0 := by
      intro hz
      apply hm
      simp [Matrix.det_fin_two, h, hz]
    exact (matrix_chart_smooth s f hcov hopen hinf m hm false h').contDiffWithinAt
  · exact (matrix_chart_smooth s f hcov hopen hinf m hm true h).contDiffWithinAt

lemma matrixFunction_coe (f : ComplexGL2 → ℂ) (g : ComplexGL2) : matrixFunction f (g : Matrix (Fin 2) (Fin 2) ℂ) = f g := by
  unfold matrixFunction
  split_ifs with h
  · exact congrArg f (Units.ext rfl)
  · exact False.elim (h (Matrix.GeneralLinearGroup.det_ne_zero g))
lemma matrix_smooth_charts (f : ComplexGL2 → ℂ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (matrixFunction f)
      {g : Matrix (Fin 2) (Fin 2) ℂ | g.det ≠ 0}) :
    ContDiff ℝ (⊤ : ℕ∞) (openCoordinate f) ∧
      ContDiff ℝ (⊤ : ℕ∞) (infinityCoordinate f) := by
  have hu : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ => (upperUnipotent z : Matrix (Fin 2) (Fin 2) ℂ)) := by
    change ContDiff ℝ (⊤ : ℕ∞) ((Matrix.ofLinearEquiv ℝ : (Fin 2 → Fin 2 → ℂ) ≃ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) ∘
      (fun z : ℂ => fun i j => !![1, z; 0, 1] i j))
    apply ((Matrix.ofLinearEquiv ℝ : (Fin 2 → Fin 2 → ℂ) ≃ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ).toLinearMap.toContinuousLinearMap.contDiff).comp
    rw [contDiff_pi]; intro i; rw [contDiff_pi]; intro j
    fin_cases i <;> fin_cases j <;> simp
    all_goals first | exact contDiff_const | exact contDiff_id
  have hi : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ => (lowerUnipotent z : Matrix (Fin 2) (Fin 2) ℂ)) := by
    change ContDiff ℝ (⊤ : ℕ∞) ((Matrix.ofLinearEquiv ℝ : (Fin 2 → Fin 2 → ℂ) ≃ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) ∘
      (fun z : ℂ => fun i j => !![1, 0; z, 1] i j))
    apply ((Matrix.ofLinearEquiv ℝ : (Fin 2 → Fin 2 → ℂ) ≃ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ).toLinearMap.toContinuousLinearMap.contDiff).comp
    rw [contDiff_pi]; intro i; rw [contDiff_pi]; intro j
    fin_cases i <;> fin_cases j <;> simp
    all_goals first | exact contDiff_const | exact contDiff_id
  have ho : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ => (weyl * upperUnipotent z : Matrix (Fin 2) (Fin 2) ℂ)) := by
    exact (LinearMap.mulLeft ℝ (weyl : Matrix (Fin 2) (Fin 2) ℂ)).toContinuousLinearMap.contDiff.comp hu
  constructor
  · have h := hf.comp ho.contDiffOn (s := Set.univ) (by intro z hz; exact Matrix.GeneralLinearGroup.det_ne_zero (weyl * upperUnipotent z))
    apply contDiffOn_univ.mp
    convert h using 1
    funext z
    exact (matrixFunction_coe f _).symm
  · have h := hf.comp hi.contDiffOn (s := Set.univ) (by intro z hz; exact Matrix.GeneralLinearGroup.det_ne_zero (lowerUnipotent z))
    apply contDiffOn_univ.mp
    convert h using 1
    funext z
    exact (matrixFunction_coe f _).symm
end DedekindZetaZeroFree.KPCplxPrincipalSeriesMatrixSmooth

end
