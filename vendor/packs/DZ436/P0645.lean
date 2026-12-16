-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0545
public import Mathlib.Analysis.MellinInversion
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ReduceModChar

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Analysis.GammaStripDecay
section






namespace DedekindZetaZeroFree

theorem detector_sz_gamma_norm_le_real (z : ℂ) (hz : 0 < z.re) :
    ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  exact gamma_norm_le_real hz

theorem detector_sz_gamma_decay (a b : ℝ) (hab : a ≤ b) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ σ ∈ Set.Icc a b, ∀ t : ℝ, 1 ≤ |t| →
        ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * Real.rpow |t| (-(m : ℝ)) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-(a + m))
  have hpos : 0 < a + (m + n : ℕ) := by
    push_cast
    linarith
  obtain ⟨M, hM, hbound⟩ := gamma_real_interval_bound
    (a := a + (m + n : ℕ)) (b := b + (m + n : ℕ)) hpos
  refine ⟨M, hM, ?_⟩
  intro σ hσ t ht
  let z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have him : z.im = t := by simp [z]
  have hshift : ∀ j : ℕ, |t| ^ j * ‖Complex.Gamma z‖ ≤ ‖Complex.Gamma (z + (j : ℂ))‖ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hne : z + (j : ℂ) ≠ 0 := by
        intro h
        have : t = 0 := by
          have he := congrArg Complex.im h
          simpa [him] using he
        grind
      have hnorm : |t| ≤ ‖z + (j : ℂ)‖ := by
        simpa [him] using Complex.abs_im_le_norm (z + (j : ℂ))
      calc
        |t| ^ (j + 1) * ‖Complex.Gamma z‖ = |t| * (|t| ^ j * ‖Complex.Gamma z‖) := by ring
        _ ≤ |t| * ‖Complex.Gamma (z + (j : ℂ))‖ := mul_le_mul_of_nonneg_left ih (abs_nonneg _)
        _ ≤ ‖z + (j : ℂ)‖ * ‖Complex.Gamma (z + (j : ℂ))‖ :=
          mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
        _ = ‖Complex.Gamma (z + ((j + 1 : ℕ) : ℂ))‖ := by
          rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Complex.Gamma_add_one _ hne, norm_mul]
  have hshift2 := gamma_norm_le_add_nat (s := z + (m : ℂ)) (by simpa [him] using ht) n
  have hre : (z + ((m + n : ℕ) : ℂ)).re = σ + (m + n : ℕ) := by simp [z]
  have hreal : 0 < (z + ((m + n : ℕ) : ℂ)).re := by
    rw [hre]
    linarith [hσ.1]
  have hb : Real.Gamma (z + ((m + n : ℕ) : ℂ)).re ≤ M := by
    apply hbound
    rw [hre]
    constructor <;> linarith [hσ.1, hσ.2]
  have hfinal : |t| ^ m * ‖Complex.Gamma z‖ ≤ M := by
    calc
      _ ≤ ‖Complex.Gamma (z + (m : ℂ))‖ := hshift m
      _ ≤ ‖Complex.Gamma ((z + (m : ℂ)) + (n : ℂ))‖ := hshift2
      _ = ‖Complex.Gamma (z + ((m + n : ℕ) : ℂ))‖ := by simp [Nat.cast_add, add_assoc]
      _ ≤ Real.Gamma (z + ((m + n : ℕ) : ℂ)).re := detector_sz_gamma_norm_le_real _ hreal
      _ ≤ M := hb
  have hp : 0 < |t| ^ m := pow_pos (lt_of_lt_of_le zero_lt_one ht) _
  have hdiv : ‖Complex.Gamma z‖ ≤ M / |t| ^ m := (le_div_iff₀ hp).2 (by nlinarith [hfinal])
  change ‖Complex.Gamma z‖ ≤ M * |t| ^ (-(m : ℝ))
  rw [Real.rpow_neg (abs_nonneg t), Real.rpow_natCast]
  simpa [div_eq_mul_inv] using hdiv

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.ZeroDetection.Smoothing.GammaVerticalMoments
section






namespace DedekindZetaZeroFree

open MeasureTheory

private lemma admissible_bounds (a : ℝ)
    (ha : a ∈ Set.Icc (-(1 / 2 : ℝ)) (-(124 / 250 : ℝ)) ∪ ({2} : Set ℝ)) :
    -(1/2:ℝ) ≤ a ∧ a ≤ 2 ∧ ∀ n : ℕ, a ≠ -(n:ℝ) := by
  rcases ha with ha | ha
  · refine ⟨ha.1, by linarith [ha.2], ?_⟩
    intro n hn
    have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have hn1 : n = 0 ∨ 1 ≤ n := Nat.eq_zero_or_pos n
    rcases hn1 with hn1 | hn1
    · simp [hn1] at hn
      linarith [ha.2]
    · have : (1:ℝ) ≤ n := by exact_mod_cast hn1
      linarith [ha.1]
  · simp only [Set.mem_singleton_iff] at ha
    subst a
    refine ⟨by norm_num, le_rfl, ?_⟩
    intro n hn
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith
private lemma line_continuous (a : ℝ)
    (ha : a ∈ Set.Icc (-(1 / 2 : ℝ)) (-(124 / 250 : ℝ)) ∪ ({2} : Set ℝ)) :
    Continuous (fun t : ℝ => Complex.Gamma ((a:ℂ)+(t:ℂ)*Complex.I)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply (Complex.continuousAt_Gamma _ ?_).comp
    ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt)
  intro n hn
  have hr := congrArg Complex.re hn
  simp at hr
  exact (admissible_bounds a ha).2.2 n hr
private lemma uniform_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ a : ℝ,
    a ∈ Set.Icc (-(1 / 2 : ℝ)) (-(124 / 250 : ℝ)) ∪ ({2} : Set ℝ) →
    ∀ t : ℝ, ‖Complex.Gamma ((a:ℂ)+(t:ℂ)*Complex.I)‖ ≤ B := by
  obtain ⟨M,hM,hbound⟩ := gamma_real_interval_bound (b := 3) (by norm_num : (0:ℝ)<1/2)
  refine ⟨3*M, by positivity, ?_⟩
  intro a ha t
  rcases ha with ha | ha
  · let z : ℂ := (a:ℂ)+(t:ℂ)*Complex.I
    have hzre : z.re = a := by simp [z]
    have hz : z ≠ 0 := by
      intro he
      have : a = 0 := by simpa [hzre] using congrArg Complex.re he
      linarith [ha.2]
    have hzn : (1/3:ℝ) ≤ ‖z‖ := by
      have := Complex.abs_re_le_norm z
      rw [hzre, abs_of_neg (by linarith [ha.2])] at this
      linarith [ha.2]
    have he := gamma_norm_le_real (s := z+1) (by simp [hzre]; linarith [ha.1])
    have hb := hbound (a+1) ⟨by linarith [ha.1], by linarith [ha.2]⟩
    simp only [Complex.add_re, Complex.one_re, hzre] at he
    rw [Complex.Gamma_add_one z hz, norm_mul] at he
    have hh := he.trans hb
    have := norm_nonneg (Complex.Gamma z)
    dsimp only [z] at *
    nlinarith
  · simp only [Set.mem_singleton_iff] at ha
    subst a
    have he := gamma_norm_le_real (s := (2:ℂ)+(t:ℂ)*Complex.I) (by norm_num)
    have hb := hbound 2 (by norm_num)
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero,
      Complex.natCast_re] at he
    exact (he.trans hb).trans (by linarith : M ≤ 3*M)

private lemma envelope (A : ℝ) :
    ∃ m : ℕ, A+2 < (m:ℝ) ∧ ∃ D : ℝ, 0 < D ∧
    ∀ a : ℝ, a ∈ Set.Icc (-(1 / 2 : ℝ)) (-(124 / 250 : ℝ)) ∪ ({2} : Set ℝ) →
    ∀ t : ℝ, ‖Complex.Gamma ((a:ℂ)+(t:ℂ)*Complex.I)‖ ≤
      D * (1+|t|)^(-(m:ℝ)) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (A+2)
  obtain ⟨B,hB,hBb⟩ := uniform_bound
  obtain ⟨C,hC,hCb⟩ := detector_sz_gamma_decay (-(1/2:ℝ)) 2 (by norm_num) m
  have hp : 0 < (2:ℝ)^(m:ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hcanc : (2:ℝ)^(m:ℝ) * (2:ℝ)^(-(m:ℝ)) = 1 := by
    rw [← Real.rpow_add (by norm_num)]
    simp
  refine ⟨m,hm,(B+C)*2^(m:ℝ), by positivity, ?_⟩
  intro a ha t
  have ht : 0 < 1+|t| := by positivity
  have hn : -(m:ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg m)
  have hBC : B ≤ B+C := by linarith
  have hCC : C ≤ B+C := by linarith
  by_cases ht1 : |t| ≤ 1
  · have hr : (2:ℝ)^(-(m:ℝ)) ≤ (1+|t|)^(-(m:ℝ)) :=
      Real.rpow_le_rpow_of_nonpos ht (by linarith) hn
    have hh : 1 ≤ 2^(m:ℝ)*(1+|t|)^(-(m:ℝ)) := by
      calc
        1 = 2^(m:ℝ)*2^(-(m:ℝ)) := hcanc.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hr hp.le
    calc
      _ ≤ B := hBb a ha t
      _ ≤ B+C := hBC
      _ ≤ (B+C)*(2^(m:ℝ)*(1+|t|)^(-(m:ℝ))) :=
        le_mul_of_one_le_right (by positivity) hh
      _ = _ := by ring
  · have hu : 0 < |t| := by linarith
    have hr : (2*|t|)^(-(m:ℝ)) ≤ (1+|t|)^(-(m:ℝ)) :=
      Real.rpow_le_rpow_of_nonpos ht (by linarith) hn
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (abs_nonneg t)] at hr
    have hh : |t|^(-(m:ℝ)) ≤ 2^(m:ℝ)*(1+|t|)^(-(m:ℝ)) := by
      calc
        _ = (2^(m:ℝ)*2^(-(m:ℝ)))*|t|^(-(m:ℝ)) := by rw [hcanc]; ring
        _ = 2^(m:ℝ)*(2^(-(m:ℝ))*|t|^(-(m:ℝ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hr hp.le
    calc
      _ ≤ C*|t|^(-(m:ℝ)) := hCb a ⟨(admissible_bounds a ha).1, (admissible_bounds a ha).2.1⟩ t (by linarith)
      _ ≤ C*(2^(m:ℝ)*(1+|t|)^(-(m:ℝ))) := mul_le_mul_of_nonneg_left hh hC.le
      _ ≤ (B+C)*(2^(m:ℝ)*(1+|t|)^(-(m:ℝ))) :=
        mul_le_mul_of_nonneg_right hCC (by positivity)
      _ = _ := by ring

private lemma weighted_bound (A : ℝ) (hA : 0 ≤ A) (m : ℕ) (D a γ : ℝ)
    (hD : 0 < D)
    (he : ∀ t : ℝ, ‖Complex.Gamma ((a:ℂ)+(t:ℂ)*Complex.I)‖ ≤
      D*(1+|t|)^(-(m:ℝ))) :
    ∀ t : ℝ, ‖Complex.Gamma ((a:ℂ)+(t:ℂ)*Complex.I)‖ * (2+|γ+t|)^A ≤
      (D*(2+|γ|)^A) * (1+|t|)^(A-(m:ℝ)) := by
  intro t
  have htri : 2+|γ+t| ≤ (2+|γ|)*(1+|t|) := by
    have := abs_add_le γ t
    have : 0 ≤ |γ| * |t| := mul_nonneg (abs_nonneg γ) (abs_nonneg t)
    nlinarith [abs_nonneg t]
  have hp : (2+|γ+t|)^A ≤ (2+|γ|)^A * (1+|t|)^A := by
    calc
      _ ≤ ((2+|γ|)*(1+|t|))^A := Real.rpow_le_rpow (by positivity) htri hA
      _ = _ := Real.mul_rpow (by positivity) (by positivity)
  calc
    _ ≤ (D*(1+|t|)^(-(m:ℝ))) * ((2+|γ|)^A * (1+|t|)^A) :=
      mul_le_mul (he t) hp (by positivity) (by positivity)
    _ = (D*(2+|γ|)^A) * ((1+|t|)^A * (1+|t|)^(-(m:ℝ))) := by ring
    _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 2

theorem detector_sz_gamma_moments (A : ℝ) (hA : 0 ≤ A) :
    ∃ C_A : ℝ, 0 < C_A ∧
      ∀ a : ℝ, a ∈ Set.Icc (-(1 / 2 : ℝ)) (-(124 / 250 : ℝ)) ∪ ({2} : Set ℝ) →
        ∀ γ : ℝ,
          Integrable (fun t : ℝ =>
            ‖Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I)‖ *
              (2 + |γ + t|) ^ A) ∧
          (∫ t : ℝ, ‖Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I)‖ *
              (2 + |γ + t|) ^ A) ≤ C_A * (2 + |γ|) ^ A := by
  obtain ⟨m,hm,D,hD,he⟩ := envelope A
  let w : ℝ → ℝ := fun t => (1+|t|)^(A-(m:ℝ))
  have hw : Integrable w := by
    have hi := integrable_one_add_norm (E := ℝ) (μ := volume)
      (r := (m:ℝ)-A) (by simp; linarith : (Module.finrank ℝ ℝ : ℝ) < (m:ℝ)-A)
    simpa [w, Real.norm_eq_abs, neg_sub] using hi
  have hI : 0 ≤ ∫ t, w t := integral_nonneg (fun t => by dsimp [w]; positivity)
  refine ⟨D*((∫ t, w t)+1), by positivity, ?_⟩
  intro a ha γ
  have hb := weighted_bound A hA m D a γ hD (he a ha)
  have hf : Continuous (fun t : ℝ =>
      ‖Complex.Gamma ((a:ℂ)+(t:ℂ)*Complex.I)‖ * (2+|γ+t|)^A) :=
    (line_continuous a ha).norm.mul
      ((continuous_const.add (continuous_const.add continuous_id).abs).rpow_const
        (fun t => Or.inr hA))
  have hg : Integrable (fun t => (D*(2+|γ|)^A)*w t) := hw.const_mul _
  have hi : Integrable (fun t : ℝ =>
      ‖Complex.Gamma ((a:ℂ)+(t:ℂ)*Complex.I)‖ * (2+|γ+t|)^A) := by
    apply hg.mono' hf.aestronglyMeasurable
    filter_upwards [] with t
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hb t
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ t, (D*(2+|γ|)^A)*w t := integral_mono hi hg hb
    _ = (D*(2+|γ|)^A)*(∫ t, w t) := integral_const_mul _ _
    _ ≤ (D*(2+|γ|)^A)*((∫ t, w t)+1) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Analysis.ExponentialMellinInversion
section







namespace DedekindZetaZeroFree

open MeasureTheory

private lemma exp_inversion_gamma_continuous :
    Continuous (fun t : ℝ => Complex.Gamma (2 + (t : ℂ) * Complex.I)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply (Complex.continuousAt_Gamma _ ?_).comp
    ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt)
  intro n hn
  have hr := congrArg Complex.re hn
  simp at hr
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

private lemma exp_inversion_gamma_integrable :
    Integrable (fun t : ℝ => Complex.Gamma (2 + (t : ℂ) * Complex.I)) := by
  obtain ⟨C, hC, h⟩ := detector_sz_gamma_moments 0 le_rfl
  have hi := (h 2 (Set.mem_union_right _ (by simp)) 0).1
  have hn : Integrable (fun t : ℝ => ‖Complex.Gamma (2 + (t : ℂ) * Complex.I)‖) := by
    simpa using hi
  exact (integrable_norm_iff exp_inversion_gamma_continuous.aestronglyMeasurable).mp hn

theorem detector_sz_exp_inversion_integrable
    (x : ℝ) (hx : 0 < x) :
    Integrable (fun t : ℝ =>
      Complex.Gamma (2 + (t : ℂ) * Complex.I) *
        (x : ℂ) ^ (-(2 + (t : ℂ) * Complex.I))) := by
  have hp : Continuous (fun t : ℝ =>
      (x : ℂ) ^ (-(2 + (t : ℂ) * Complex.I))) :=
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg.const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
  have hi := exp_inversion_gamma_integrable.norm.mul_const (x ^ (-2 : ℝ))
  apply hi.mono' (exp_inversion_gamma_continuous.mul hp).aestronglyMeasurable
  filter_upwards [] with t
  dsimp only [Pi.mul_apply]
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

theorem detector_sz_exp_inversion
    (x : ℝ) (hx : 0 < x) :
    (Real.exp (-x) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ t : ℝ, Complex.Gamma (2 + (t : ℂ) * Complex.I) *
        (x : ℂ) ^ (-(2 + (t : ℂ) * Complex.I)) := by
  have hline (t : ℝ) :
      mellin (fun y : ℝ => (Real.exp (-y) : ℂ)) (2 + (t : ℂ) * Complex.I) =
        Complex.Gamma (2 + (t : ℂ) * Complex.I) := by
    rw [← Complex.GammaIntegral_eq_mellin, Complex.Gamma_eq_integral (by simp)]
  have hf : MellinConvergent (fun y : ℝ => (Real.exp (-y) : ℂ)) 2 := by
    simpa [MellinConvergent, smul_eq_mul, mul_comm] using
      (Complex.GammaIntegral_convergent (s := 2) (by norm_num))
  have hF : Complex.VerticalIntegrable
      (mellin (fun y : ℝ => (Real.exp (-y) : ℂ))) 2 := by
    simpa only [Complex.VerticalIntegrable, Complex.ofReal_ofNat, hline] using
      exp_inversion_gamma_integrable
  have hfx : ContinuousAt (fun y : ℝ => (Real.exp (-y) : ℂ)) x := by
    fun_prop
  have hi := (mellinInv_mellin_eq 2 (fun y : ℝ => (Real.exp (-y) : ℂ)) hx hf hF hfx).symm
  simp only [mellinInv, Complex.ofReal_ofNat, smul_eq_mul, Complex.real_smul] at hi
  simp_rw [hline] at hi
  simpa only [mul_comm] using hi

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.ZeroDetection.Smoothing.GammaWeightedZeroShift
section







namespace DedekindZetaZeroFree

section Helpers
open Set Filter MeasureTheory Complex
open scoped Topology

private lemma gammaZeroShift_regularized_holomorphic (X : ℝ) (f : ℂ → ℂ) (hX : 0 < X)
 (hf : DifferentiableOn ℂ f {v : ℂ | (-3 / 4 : ℝ) < v.re}) :
 DifferentiableOn ℂ (fun z => Gamma (z+1) * dslope f 0 z * (X : ℂ)^z)
 {v : ℂ | (-3 / 4 : ℝ) < v.re} := by
 have ho : IsOpen {v : ℂ | (-3 / 4 : ℝ) < v.re} := isOpen_lt continuous_const Complex.continuous_re
 have hd := (Complex.differentiableOn_dslope (c := (0 : ℂ)) (ho.mem_nhds (by norm_num))).mpr hf
 apply DifferentiableOn.mul (DifferentiableOn.mul ?_ hd)
   (differentiable_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hX.ne'))).differentiableOn
 intro z hz
 apply DifferentiableAt.differentiableWithinAt
 apply DifferentiableAt.comp z (Complex.differentiableAt_Gamma (z+1) ?_) (differentiableAt_id.add_const 1)
 intro m he
 have hh := congrArg Complex.re he
 simp only [add_re, one_re, neg_re, natCast_re] at hh
 have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
 dsimp at hz
 linarith
private lemma gammaZeroShift_regularized_eq (X : ℝ) (f : ℂ → ℂ) (hf0 : f 0 = 0) (z : ℂ) (hz : z ≠ 0) :
 Gamma (z+1) * dslope f 0 z * (X : ℂ)^z = Gamma z * f z * (X : ℂ)^z := by
 rw [Gamma_add_one z hz, dslope_of_ne f hz, slope]
 simp only [sub_zero, hf0, smul_eq_mul, vsub_eq_sub]
 field_simp
private lemma gammaZeroShift_polynomial_tail (B : ℝ) (hB : 0 ≤ B) (m : ℕ) (hm : B + 2 ≤ m)
 (t : ℝ) (ht : 1 ≤ |t|) :
 |t| ^ (-(m : ℝ)) * (2 + |t|) ^ B ≤
 (3 ^ B * 4) * (1 + |t|) ^ (-2 : ℝ) := by
 have hp : 0 < |t| := by linarith
 have h1 : (2 + |t|) ^ B ≤ 3 ^ B * |t| ^ B := by
  rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (abs_nonneg t)]
  apply Real.rpow_le_rpow (by positivity) (by linarith) hB
 have h2 : |t| ^ (-(m : ℝ)) * |t| ^ B ≤ |t| ^ (-2 : ℝ) := by
  rw [← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le ht (by linarith)
 have h3 : |t| ^ (-2 : ℝ) ≤ 4 * (1 + |t|) ^ (-2 : ℝ) := by
  rw [Real.rpow_neg (abs_nonneg t), Real.rpow_two,
   Real.rpow_neg (by positivity : 0 ≤ 1 + |t|), Real.rpow_two]
  have hden : 0 < (1 + |t|)^2 := by positivity
  rw [← one_div, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity : 0 < |t|^2) hden).2
  nlinarith [sq_nonneg (|t| - 1)]
 calc
  _ ≤ |t| ^ (-(m : ℝ)) * (3 ^ B * |t| ^ B) :=
   mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (abs_nonneg t) _)
  _ = 3 ^ B * (|t| ^ (-(m : ℝ)) * |t| ^ B) := by ring
  _ ≤ 3 ^ B * |t| ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left h2 (by positivity)
  _ ≤ 3 ^ B * (4 * (1 + |t|) ^ (-2 : ℝ)) := mul_le_mul_of_nonneg_left h3 (by positivity)
  _ = _ := by ring

private lemma gammaZeroShift_rectangle_limits (G : ℂ → ℂ) {a b : ℝ} (hab : a≤b)
    (hG : DifferentiableOn ℂ G {z : ℂ | a≤z.re ∧ z.re≤b})
    {Va Vb : ℂ}
    (ha : Tendsto (fun T : ℝ => ∫ t : ℝ in -T..T, G ((a:ℂ)+t*I)) atTop (𝓝 Va))
    (hb : Tendsto (fun T : ℝ => ∫ t : ℝ in -T..T, G ((b:ℂ)+t*I)) atTop (𝓝 Vb))
    (hbot : Tendsto (fun T : ℝ => ∫ x : ℝ in a..b, G ((x:ℂ)+(-T)*I)) atTop (𝓝 0))
    (htop : Tendsto (fun T : ℝ => ∫ x : ℝ in a..b, G ((x:ℂ)+T*I)) atTop (𝓝 0)) :
    Va = Vb := by
  have hrect (T : ℝ) :
      (∫ x : ℝ in a..b, G ((x:ℂ)+(-T)*I)) -
      (∫ x : ℝ in a..b, G ((x:ℂ)+T*I)) +
      I*(∫ t : ℝ in -T..T, G ((b:ℂ)+t*I)) -
      I*(∫ t : ℝ in -T..T, G ((a:ℂ)+t*I)) = 0 := by
    have h := integral_boundary_rect_eq_zero_of_differentiableOn G
      ((a:ℂ)+(-T)*I) ((b:ℂ)+T*I) (hG.mono ?_)
    · simpa [smul_eq_mul] using h
    · intro z hz
      simpa [uIcc_of_le hab] using hz.1
  have hlim := ((hbot.sub htop).add (hb.const_mul I)).sub (ha.const_mul I)
  have hz : (0:ℂ)-0+I*Vb-I*Va=0 := tendsto_nhds_unique hlim
    (by simpa only [hrect] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0:ℂ)) atTop (𝓝 0)))
  exact (mul_left_cancel₀ I_ne_zero (show I*Vb=I*Va by simpa using sub_eq_zero.mp hz)).symm

private lemma gammaZeroShift_integrable_tail (g : ℝ → ℂ) (C : ℝ) (hg : Continuous g)
    (hbound : ∀ t : ℝ, 1 ≤ |t| → ‖g t‖ ≤ C * (1 + |t|) ^ (-2 : ℝ)) :
    Integrable g := by
  have hi : Integrable (fun t : ℝ => C * (1 + |t|) ^ (-2 : ℝ)) := by
    simpa [Real.norm_eq_abs] using
      (integrable_one_add_norm (E := ℝ) (r := 2) (μ := volume) (by simp)).const_mul C
  have hc : IntegrableOn g (Icc (-1) 1) := hg.integrableOn_Icc
  have ht : IntegrableOn g (Icc (-1) 1)ᶜ := by
    apply hi.integrableOn.mono' hg.aestronglyMeasurable.restrict
    apply ae_restrict_of_forall_mem measurableSet_Icc.compl
    intro t ht
    apply hbound t
    simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at ht
    rcases ht with ht | ht
    · rw [abs_of_neg (by linarith)]
      linarith
    · exact (le_abs_self t).trans' ht.le
  simpa only [union_compl_self, integrableOn_univ] using hc.union ht

private lemma gammaZeroShift_horizontal_decay_limit (F : ℂ → ℂ) (a b C ε : ℝ) (hab : a ≤ b)
    (hε : |ε| = 1)
    (hbound : ∀ x ∈ Icc a b, ∀ y : ℝ, 1 ≤ |y| →
      ‖F ((x : ℂ) + y * I)‖ ≤ C * (1 + |y|) ^ (-2 : ℝ)) :
    Tendsto (fun T : ℝ => ∫ x : ℝ in a..b, F ((x : ℂ) + (ε*T) * I)) atTop (𝓝 0) := by
  have hr : Tendsto (fun T : ℝ => (1 + T) ^ (-2 : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
    (by simpa using (hr.const_mul C).mul_const |b-a|)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  have he : |ε*T| = T := by rw [abs_mul, hε, one_mul, abs_of_nonneg (by linarith)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  have hh := hbound x (by simpa [uIcc_of_le hab] using uIoc_subset_uIcc hx)
    (ε*T) (by simpa [he] using hT)
  rw [he, ofReal_mul, Real.rpow_neg (by linarith : 0 ≤ 1 + T), Real.rpow_two] at hh
  exact hh

end Helpers

theorem gamma_zero_shift (a X : ℝ) (f : ℂ → ℂ)
    (ha : a ∈ Set.Icc (-1 / 2 : ℝ) (-124 / 250 : ℝ))
    (hX : 0 < X)
    (hf : DifferentiableOn ℂ f {v : ℂ | (-3 / 4 : ℝ) < v.re})
    (hf0 : f 0 = 0)
    (hGrowth : ∃ M B : ℝ, 0 < M ∧ 0 ≤ B ∧
      ∀ (σ : ℝ), σ ∈ Set.Icc a 2 → ∀ (t : ℝ),
        ‖f ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M * (2 + |t|) ^ B) :
    MeasureTheory.Integrable (fun t : ℝ =>
      Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I) *
        f ((a : ℂ) + (t : ℂ) * Complex.I) *
        (X : ℂ) ^ ((a : ℂ) + (t : ℂ) * Complex.I)) ∧
    MeasureTheory.Integrable (fun t : ℝ =>
      Complex.Gamma ((2 : ℂ) + (t : ℂ) * Complex.I) *
        f ((2 : ℂ) + (t : ℂ) * Complex.I) *
        (X : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) ∧
    (∫ t : ℝ, Complex.Gamma ((2 : ℂ) + (t : ℂ) * Complex.I) *
        f ((2 : ℂ) + (t : ℂ) * Complex.I) *
        (X : ℂ) ^ ((2 : ℂ) + (t : ℂ) * Complex.I)) =
    (∫ t : ℝ, Complex.Gamma ((a : ℂ) + (t : ℂ) * Complex.I) *
        f ((a : ℂ) + (t : ℂ) * Complex.I) *
        (X : ℂ) ^ ((a : ℂ) + (t : ℂ) * Complex.I)) := open Set Filter MeasureTheory Complex in by
  obtain ⟨M, B, hM, hB, hg⟩ := hGrowth
  have hab : a ≤ 2 := by linarith [ha.2]
  have ho : IsOpen {v : ℂ | (-3 / 4 : ℝ) < v.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  let H : ℂ → ℂ := fun z => Gamma (z + 1) * dslope f 0 z * (X : ℂ)^z
  have hH : DifferentiableOn ℂ H {v : ℂ | (-3 / 4 : ℝ) < v.re} := gammaZeroShift_regularized_holomorphic X f hX hf
  have hstrip : {z : ℂ | a ≤ z.re ∧ z.re ≤ 2} ⊆ {v : ℂ | (-3 / 4 : ℝ) < v.re} := by
    intro z hz
    dsimp at hz ⊢
    linarith [ha.1]
  have hHs := hH.mono hstrip
  have hHeq (z : ℂ) (hz : z ≠ 0) :
      H z = Gamma z * f z * (X : ℂ)^z := gammaZeroShift_regularized_eq X f hf0 z hz
  obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image
    (Real.continuous_const_rpow hX.ne').continuousOn
  have hKbound (σ : ℝ) (hσ : σ ∈ Icc a 2) : X ^ σ ≤ K := hK ⟨σ, hσ, rfl⟩
  have hKpos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos hX a) (hKbound a ⟨le_rfl, hab⟩)
  obtain ⟨m, hm⟩ := exists_nat_gt (B + 2)
  obtain ⟨C, hC, hd⟩ := detector_sz_gamma_decay a 2 hab m
  let D : ℝ := C * M * K * (3 ^ B * 4)
  have hbound : ∀ σ ∈ Icc a 2, ∀ t : ℝ, 1 ≤ |t| →
      ‖H ((σ : ℂ) + (t : ℂ)*I)‖ ≤ D * (1 + |t|) ^ (-2 : ℝ) := by
    intro σ hσ t ht
    have hz : (σ : ℂ) + (t : ℂ)*I ≠ 0 := by
      intro he
      have he' : t = 0 := by simpa using congrArg Complex.im he
      norm_num [he'] at ht
    rw [hHeq _ hz, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX]
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero,
      zero_mul, sub_self, add_zero]
    calc
      ‖Gamma ((σ : ℂ) + (t : ℂ)*I)‖ * ‖f ((σ : ℂ) + (t : ℂ)*I)‖ * X ^ σ
          ≤ (C * |t| ^ (-(m : ℝ))) * (M * (2 + |t|)^B) * K := by
            apply mul_le_mul (mul_le_mul (hd σ hσ t ht) (hg σ hσ t) (norm_nonneg _)
              (mul_nonneg hC.le (Real.rpow_nonneg (abs_nonneg t) _)))
              (hKbound σ hσ) (Real.rpow_nonneg hX.le σ)
              (mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg (abs_nonneg t) _))
                (mul_nonneg hM.le (Real.rpow_nonneg (by positivity) _)))
      _ = C * M * K * (|t| ^ (-(m : ℝ)) * (2 + |t|)^B) := by ring
      _ ≤ C * M * K * ((3 ^ B * 4) * (1 + |t|)^(-2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (gammaZeroShift_polynomial_tail B hB m hm.le t ht) (by positivity)
      _ = D * (1 + |t|)^(-2 : ℝ) := by dsimp [D]; ring
  have hi : ∀ σ ∈ Icc a 2, Integrable (fun t : ℝ => H ((σ : ℂ) + (t : ℂ)*I)) := by
    intro σ hσ
    apply gammaZeroShift_integrable_tail _ D
    · apply hH.continuousOn.comp_continuous (by fun_prop)
      intro t
      apply hstrip
      simpa using hσ
    · exact hbound σ hσ
  have hia := hi a ⟨le_rfl, hab⟩
  have hi2 := hi 2 ⟨hab, le_rfl⟩
  have heqa (t : ℝ) : H ((a : ℂ) + (t : ℂ)*I) =
      Gamma ((a : ℂ) + (t : ℂ)*I) * f ((a : ℂ) + (t : ℂ)*I) * (X : ℂ)^((a : ℂ) + (t : ℂ)*I) := by
    apply hHeq
    intro he
    have he' : a = 0 := by simpa using congrArg Complex.re he
    linarith [ha.2]
  have heq2 (t : ℝ) : H ((2 : ℂ) + (t : ℂ)*I) =
      Gamma ((2 : ℂ) + (t : ℂ)*I) * f ((2 : ℂ) + (t : ℂ)*I) * (X : ℂ)^((2 : ℂ) + (t : ℂ)*I) := by
    apply hHeq
    intro he
    have he' := congrArg Complex.re he
    norm_num at he'
  simp only [Complex.ofReal_ofNat] at hi2 heq2
  refine ⟨by simpa only [heqa] using hia, by simpa only [heq2] using hi2, ?_⟩
  have he := gammaZeroShift_rectangle_limits H hab hHs
    (intervalIntegral_tendsto_integral hia tendsto_neg_atTop_atBot tendsto_id)
    (intervalIntegral_tendsto_integral hi2 tendsto_neg_atTop_atBot tendsto_id)
    (by simpa using gammaZeroShift_horizontal_decay_limit H a 2 D (-1) hab (by norm_num) hbound)
    (by simpa using gammaZeroShift_horizontal_decay_limit H a 2 D 1 hab (by norm_num) hbound)
  simpa only [Complex.ofReal_ofNat, heqa, heq2] using he.symm

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Analysis.Gamma.ShiftAndReflectedRatioBounds
section







/- The beta comparison proofs below are adapted (namespace and explicit shift
binder changed) from openai/math, adc7f1241b42e322a6451854ab7e4b4c146bf78a,
lean/OAI/NumberTheory/CubicMoment/Estimates/GammaBetaComparison.lean.
Apache-2.0; the full upstream license is included in the imported elementary
vendor module. -/

open MeasureTheory Set

namespace DedekindZetaZeroFree

private lemma beta_real_integral_eq (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (∫ t : ℝ in (0:ℝ)..1, t^(x-1)*(1-t)^(y-1)) =
      Real.Gamma x*Real.Gamma y/Real.Gamma (x+y) := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have he : (∫ t : ℝ in (0:ℝ)..1, ((t^(x-1)*(1-t)^(y-1):ℝ):ℂ)) =
      Complex.betaIntegral (x:ℂ) (y:ℂ) := by
    unfold Complex.betaIntegral
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
    simp only [Complex.ofReal_mul,Complex.ofReal_cpow ht.1,
      Complex.ofReal_cpow (sub_nonneg.mpr ht.2),Complex.ofReal_sub,Complex.ofReal_one]
  rw [he,Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa using hx) (by simpa using hy)]
  simp only [Complex.ofReal_div,Complex.ofReal_mul,← Complex.ofReal_add,Complex.Gamma_ofReal]

private lemma beta_norm_le_real (s : ℂ) {d : ℝ} (hs : 0 < s.re) (hd : 0 < d) :
    ‖Complex.betaIntegral s (d:ℂ)‖ ≤
      Real.Gamma s.re*Real.Gamma d/Real.Gamma (s.re+d) := by
  rw [← beta_real_integral_eq s.re d hs hd]
  unfold Complex.betaIntegral
  apply (intervalIntegral.norm_integral_le_integral_norm (by norm_num : (0:ℝ) ≤ 1)).trans_eq
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  dsimp only
  rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
  have hp : 0 < 1-t := sub_pos.mpr ht.2
  rw [show (1:ℂ)-(t:ℂ) = ((1-t:ℝ):ℂ) by push_cast; rfl,
    Complex.norm_cpow_eq_rpow_re_of_pos hp]
  simp

theorem gamma_real_shift_ratio_bound (s : ℂ) (d : ℝ)
    (hs : 0 < s.re) (hd : 0 < d) :
    ‖Complex.Gamma s‖ / ‖Complex.Gamma (s + (d : ℂ))‖ ≤
      Real.Gamma s.re / Real.Gamma (s.re + d) := by
  have h := beta_norm_le_real s hs hd
  have hg : 0 < Real.Gamma d := Real.Gamma_pos_of_pos hd
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ hs (by simpa using hd),
    norm_div,norm_mul,Complex.Gamma_ofReal,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hg] at h
  apply (mul_le_mul_iff_right₀ hg).mp
  convert h using 1 <;> ring

theorem gammaC_reflected_ratio_left_bound (δ : ℝ)
    (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 10) :
    ∃ Kδ : ℝ, 0 < Kδ ∧ ∀ s : ℂ, s.re = -δ →
      ‖Complex.Gammaℂ (1 - s) * (Complex.Gammaℂ s)⁻¹‖ ≤
        Kδ * (2 + |s.im|) ^ 2 := by
  have hgap : 0 < 1 - 2 * δ := by linarith
  have hx : 0 < 1 + δ := by linarith
  have hy : 0 < 2 - δ := by linarith
  let A : ℝ := Real.Gamma (1 + δ) / Real.Gamma (2 - δ)
  let B : ℝ := (2 * Real.pi) ^ (- (1 + δ)) / (2 * Real.pi) ^ δ
  have hA : 0 < A := div_pos (Real.Gamma_pos_of_pos hx) (Real.Gamma_pos_of_pos hy)
  have hbase : 0 < 2 * Real.pi := by positivity
  have hB : 0 < B := div_pos (Real.rpow_pos_of_pos hbase _) (Real.rpow_pos_of_pos hbase _)
  refine ⟨B * A, mul_pos hB hA, ?_⟩
  intro s hs
  have hw : (1 - s).re = 1 + δ := by simp [hs]
  have hshift : 1 - s + ((1 - 2 * δ : ℝ) : ℂ) = star (s + 2) := by
    apply Complex.ext <;> simp [hs] <;> ring
  have hb := gamma_real_shift_ratio_bound (1 - s) (1 - 2 * δ) (by rw [hw]; exact hx) hgap
  rw [hshift] at hb
  change ‖Complex.Gamma (1 - s)‖ / ‖Complex.Gamma ((starRingEnd ℂ) (s + 2))‖ ≤ _ at hb
  rw [Complex.Gamma_conj, Complex.norm_conj, hw] at hb
  have hb' : ‖Complex.Gamma (1 - s)‖ / ‖Complex.Gamma (s + 2)‖ ≤ A := by
    convert hb using 1 <;> dsimp [A] <;> congr 2 <;> ring
  have hn : ‖s‖ ≤ 2 + |s.im| := by
    calc
      ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
      _ ≤ 2 + |s.im| := by rw [hs, abs_neg, abs_of_pos hδ]; linarith
  have hn1 : ‖s + 1‖ ≤ 2 + |s.im| := by
    calc
      ‖s + 1‖ ≤ |(s + 1).re| + |(s + 1).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 2 + |s.im| := by
        simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero, hs]
        rw [abs_of_pos (by linarith : 0 < -δ + 1)]
        linarith
  have hpoly : ‖s‖ * ‖s + 1‖ ≤ (2 + |s.im|) ^ 2 := by
    simpa [pow_two] using mul_le_mul hn hn1 (norm_nonneg _) (by positivity)
  have hrec : (Complex.Gamma s)⁻¹ = s * (s + 1) * (Complex.Gamma (s + 2))⁻¹ := by
    rw [Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one s,
      Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (s + 1)]
    ring_nf
  have hg : ‖Complex.Gamma (1 - s) * (Complex.Gamma s)⁻¹‖ ≤ A * (2 + |s.im|) ^ 2 := by
    rw [hrec, norm_mul, norm_mul, norm_mul, norm_inv]
    calc
      _ = (‖Complex.Gamma (1 - s)‖ / ‖Complex.Gamma (s + 2)‖) *
          (‖s‖ * ‖s + 1‖) := by ring
      _ ≤ A * (2 + |s.im|) ^ 2 :=
        mul_le_mul hb' hpoly (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hA.le
  have hnorm : ‖Complex.Gammaℂ (1 - s) * (Complex.Gammaℂ s)⁻¹‖ =
      B * ‖Complex.Gamma (1 - s) * (Complex.Gamma s)⁻¹‖ := by
    simp only [Complex.Gammaℂ_def, norm_mul, norm_inv]
    have he1 : ‖(2 * (Real.pi : ℂ)) ^ (-(1 - s))‖ = (2 * Real.pi) ^ (-(1 + δ)) := by
      rw [show 2 * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos hbase]
      simp [hs]
      congr 1 <;> ring
    have he2 : ‖(2 * (Real.pi : ℂ)) ^ (-s)‖ = (2 * Real.pi) ^ δ := by
      rw [show 2 * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos hbase]
      simp [hs]
    rw [he1, he2]
    norm_num
    dsimp [B]
    ring
  rw [hnorm]
  calc
    B * ‖Complex.Gamma (1 - s) * (Complex.Gamma s)⁻¹‖ ≤
        B * (A * (2 + |s.im|) ^ 2) := mul_le_mul_of_nonneg_left hg hB.le
    _ = _ := by ring

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Analysis.PhragmenLindelof.QuadraticGrowthStripBounds
section






namespace DedekindZetaZeroFree

open scoped Asymptotics Topology

theorem quadratic_exp_growth_isBigO_double_exp (a b : ℝ) (hab : a < b)
    (f : ℂ → ℂ)
    (hgrowth : ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧
      ∀ s : ℂ, a < s.re ∧ s.re < b →
        ‖f s‖ ≤ M * Real.exp (B * (1 + |s.im|) ^ 2)) :
    ∃ c : ℝ, c < Real.pi / (b - a) ∧ ∃ D : ℝ,
      f =O[Filter.comap (fun s : ℂ => |s.im|) Filter.atTop ⊓
        Filter.principal {s : ℂ | a < s.re ∧ s.re < b}]
        (fun s : ℂ => Real.exp (D * Real.exp (c * |s.im|))) := by
  obtain ⟨M, B, hM, hB, hg⟩ := hgrowth
  let c : ℝ := (Real.pi / (b - a)) / 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hclt : c < Real.pi / (b - a) := by
    dsimp [c]
    linarith [div_pos Real.pi_pos (sub_pos.mpr hab)]
  let D : ℝ := (2 * B / c ^ 2) * Real.exp c
  have hpoly (t : ℝ) (ht : 0 ≤ t) :
      B * (1 + t) ^ 2 ≤ D * Real.exp (c * t) := by
    have hct : 0 ≤ c * (1 + t) := mul_nonneg hc.le (by linarith)
    have hquad := Real.quadratic_le_exp_of_nonneg hct
    have hsq : (1 + t) ^ 2 ≤ 2 * Real.exp (c * (1 + t)) / c ^ 2 := by
      apply (le_div_iff₀ (sq_pos_of_pos hc)).mpr
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hsq hB
    dsimp [D]
    calc
      B * (1 + t) ^ 2 ≤ B * (2 * Real.exp (c * (1 + t)) / c ^ 2) := hmul
      _ = (2 * B / c ^ 2 * Real.exp c) * Real.exp (c * t) := by
        rw [mul_add, mul_one, Real.exp_add]
        ring
  refine ⟨c, hclt, D, Asymptotics.IsBigO.of_bound M ?_⟩
  filter_upwards [Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall
    (fun s : ℂ => fun hs : a < s.re ∧ s.re < b => hs))] with s hs
  simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
    (hg s hs).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (hpoly |s.im| (abs_nonneg _))) hM)

theorem norm_le_on_closed_strip_of_quadratic_exp_growth (a b C : ℝ)
    (hab : a < b) (f : ℂ → ℂ)
    (hhol : DiffContOnCl ℂ f {s : ℂ | a < s.re ∧ s.re < b})
    (hgrowth : ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧
      ∀ s : ℂ, a < s.re ∧ s.re < b →
        ‖f s‖ ≤ M * Real.exp (B * (1 + |s.im|) ^ 2))
    (hleft : ∀ s : ℂ, s.re = a → ‖f s‖ ≤ C)
    (hright : ∀ s : ℂ, s.re = b → ‖f s‖ ≤ C) :
    ∀ s : ℂ, a ≤ s.re ∧ s.re ≤ b → ‖f s‖ ≤ C := by
  intro s hs
  exact PhragmenLindelof.vertical_strip hhol
    (quadratic_exp_growth_isBigO_double_exp a b hab f hgrowth)
    hleft hright hs.1 hs.2

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Analysis.PhragmenLindelof.PolynomialBoundaryBounds
section






namespace DedekindZetaZeroFree

theorem norm_le_on_closed_strip_of_polynomial_boundary
    (δ : ℝ) (hδpos : 0 < δ) (hδle : δ ≤ 1 / 10)
    (k : ℕ) (H : ℝ) (hH : 0 ≤ H) (f : ℂ → ℂ)
    (hhol : DiffContOnCl ℂ f {s : ℂ | -δ < s.re ∧ s.re < 1 + δ})
    (hgrowth : ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧
      ∀ s : ℂ, -δ < s.re ∧ s.re < 1 + δ →
        ‖f s‖ ≤ M * Real.exp (B * (1 + |s.im|) ^ 2))
    (hboundary : ∀ s : ℂ, (s.re = -δ ∨ s.re = 1 + δ) →
      ‖f s‖ ≤ H * (2 + |s.im|) ^ k) :
    ∀ s : ℂ, -δ ≤ s.re ∧ s.re ≤ 1 + δ →
      ‖f s‖ ≤ 6 ^ k * H * (2 + |s.im|) ^ k := by

  have hden : ∀ s : ℂ, -δ ≤ s.re → 1 ≤ ‖s + 2‖ := by
    intro s hs
    have h1 : (s + 2).re = s.re + 2 := by simp [Complex.add_re]
    have h2 : 1 ≤ (s + 2).re := by rw [h1]; linarith
    exact le_trans h2 (Complex.re_le_norm (s + 2))
  have hden_ne : ∀ s : ℂ, -δ ≤ s.re → (s + 2) ^ k ≠ 0 := by
    intro s hs
    refine pow_ne_zero k ?_
    exact norm_pos_iff.mp (lt_of_lt_of_le one_pos (hden s hs))
  have hcl : closure {s : ℂ | -δ < s.re ∧ s.re < 1 + δ} ⊆ {s : ℂ | -δ ≤ s.re} :=
    closure_minimal (fun s hs => le_of_lt hs.1) (isClosed_Ici.preimage Complex.continuous_re)
  set g : ℂ → ℂ := fun s => f s / (s + 2) ^ k with hgdef
  have hg_apply : ∀ s : ℂ, g s = f s / (s + 2) ^ k := fun s => by rw [hgdef]
  have hgdiff : DiffContOnCl ℂ g {s : ℂ | -δ < s.re ∧ s.re < 1 + δ} := by
    refine ⟨?_, ?_⟩
    · exact (hhol.1.div ((differentiableOn_id.add_const 2).pow k)
        (fun s hs => hden_ne s (le_of_lt hs.1)))
    · exact (hhol.2.div (((continuous_id.add continuous_const).pow k).continuousOn)
        (fun s hs => hden_ne s (hcl hs)))

  have hgrowth_g : ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧
      ∀ s : ℂ, -δ < s.re ∧ s.re < 1 + δ →
        ‖g s‖ ≤ M * Real.exp (B * (1 + |s.im|) ^ 2) := by
    obtain ⟨M, B, hM, hB, hgr⟩ := hgrowth
    refine ⟨M, B, hM, hB, ?_⟩
    intro s hs
    have hden1 : 1 ≤ ‖s + 2‖ := hden s (le_of_lt hs.1)
    have hdiv : ‖g s‖ ≤ ‖f s‖ := by
      rw [hg_apply, norm_div, norm_pow]
      exact div_le_self (norm_nonneg _) (one_le_pow₀ hden1)
    exact le_trans hdiv (hgr s hs)

  have hbound_g : ∀ s : ℂ, (s.re = -δ ∨ s.re = 1 + δ) → ‖g s‖ ≤ 3 ^ k * H := by
    intro s hs
    have hre : -δ ≤ s.re := by rcases hs with h | h <;> linarith
    have hden1 : 1 ≤ ‖s + 2‖ := hden s hre
    have him : |s.im| ≤ ‖s + 2‖ := by
      simpa using Complex.abs_im_le_norm (s + 2)
    have h3 : 2 + |s.im| ≤ 3 * ‖s + 2‖ := by
      have h2 : (2 : ℝ) ≤ 2 * ‖s + 2‖ := by linarith
      linarith [him, h2, norm_nonneg (s + 2)]
    have hfb := hboundary s hs
    have hpos : 0 < ‖s + 2‖ ^ k := pow_pos (lt_of_lt_of_le one_pos hden1) k
    rw [hg_apply, norm_div, norm_pow, div_le_iff₀ hpos]
    calc ‖f s‖ ≤ H * (2 + |s.im|) ^ k := hfb
      _ ≤ H * (3 * ‖s + 2‖) ^ k := by
          refine mul_le_mul_of_nonneg_left ?_ hH
          exact pow_le_pow_left₀ (by positivity) h3 k
      _ = 3 ^ k * H * ‖s + 2‖ ^ k := by rw [mul_pow]; ring
  have hab : -δ < 1 + δ := by linarith
  have hquad := norm_le_on_closed_strip_of_quadratic_exp_growth (-δ) (1 + δ) (3 ^ k * H)
    hab g hgdiff hgrowth_g
    (fun s hs => hbound_g s (Or.inl hs)) (fun s hs => hbound_g s (Or.inr hs))
  intro s hs
  have hgb : ‖g s‖ ≤ 3 ^ k * H := hquad s hs
  have hden1 : 1 ≤ ‖s + 2‖ := hden s hs.1
  have hnorm : ‖f s‖ = ‖g s‖ * ‖s + 2‖ ^ k := by
    have hne : (s + 2) ^ k ≠ 0 := hden_ne s hs.1
    have h2 : g s * (s + 2) ^ k = f s := by rw [hg_apply, div_mul_cancel₀ _ hne]
    calc ‖f s‖ = ‖g s * (s + 2) ^ k‖ := by rw [h2]
      _ = ‖g s‖ * ‖s + 2‖ ^ k := by rw [norm_mul, norm_pow]
  have h3 : ‖s + 2‖ ≤ 2 * (2 + |s.im|) := by
    have hnormle := Complex.norm_le_abs_re_add_abs_im (s + 2)
    have hre2 : (s + 2).re = s.re + 2 := by simp [Complex.add_re]
    have him2 : (s + 2).im = s.im := by simp [Complex.add_im]
    have hrepos : 0 ≤ s.re + 2 := by linarith [hs.1, hδpos]
    rw [hre2, him2, abs_of_nonneg hrepos] at hnormle
    have hle : s.re + 2 ≤ 3.1 := by linarith [hs.2, hδle]
    linarith [hnormle, hle, abs_nonneg s.im]
  calc ‖f s‖ = ‖g s‖ * ‖s + 2‖ ^ k := hnorm
    _ ≤ (3 ^ k * H) * (2 * (2 + |s.im|)) ^ k := by
        refine mul_le_mul hgb ?_ (by positivity) (by positivity)
        exact pow_le_pow_left₀ (norm_nonneg _) h3 k
    _ = 6 ^ k * H * (2 + |s.im|) ^ k := by
        have h36 : (3 : ℝ) ^ k * 2 ^ k = 6 ^ k := by rw [← mul_pow]; norm_num
        rw [mul_pow, ← h36]; ring

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Analysis.Complex.ThreeCircles
section










































namespace DedekindZetaZeroFree.Quantitative.ThreeCircles

open Complex Set Metric
open Complex.HadamardThreeLines

theorem three_circles (ℓ : ℂ → ℂ) (c : ℂ) (R r₀ r₁ r₂ : ℝ) (hr₀ : 0 < r₀) (hr₀₂ : r₀ < r₂)
    (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ < R)
    (hℓ : DifferentiableOn ℂ ℓ (Metric.ball c R)) (A L : ℝ) (hA : 0 < A) (hL : 1 ≤ L)
    (hsmall : ∀ s ∈ closedBall c r₀, ‖ℓ s‖ ≤ A)
    (hbig : ∀ s ∈ closedBall c r₂, ‖ℓ s‖ ≤ A * L)
    (w : ℝ) (hw0 : r₀ < |w|) (hw : |w| ≤ r₁) :
    ‖ℓ (c + w)‖ ≤ A * L ^ ((Real.log r₁ - Real.log r₀) / (Real.log r₂ - Real.log r₀)) := by
  have hlu : Real.log r₀ < Real.log r₂ := Real.log_lt_log hr₀ hr₀₂
  have hsub : 0 < Real.log r₂ - Real.log r₀ := by linarith
  have hexp_le : ∀ z : ℂ, z.re ≤ Real.log r₂ → ‖Complex.exp z‖ ≤ r₂ := by
    intro z hz
    rw [Complex.norm_exp]
    calc Real.exp z.re ≤ Real.exp (Real.log r₂) := Real.exp_le_exp.mpr hz
      _ = r₂ := Real.exp_log (by linarith)
  have hmem : ∀ z : ℂ, z.re ≤ Real.log r₂ → c + Complex.exp z ∈ closedBall c r₂ := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact hexp_le z hz
  let f : ℂ → ℂ := fun z => ℓ (c + Complex.exp z)
  have hd : DiffContOnCl ℂ f (verticalStrip (Real.log r₀) (Real.log r₂)) := by
    apply DifferentiableOn.diffContOnCl
    have hcl : closure (verticalStrip (Real.log r₀) (Real.log r₂)) =
        verticalClosedStrip (Real.log r₀) (Real.log r₂) := by
      rw [verticalStrip, verticalClosedStrip, Complex.closure_preimage_re, closure_Ioo hlu.ne]
    rw [hcl]
    intro z hz
    have hz2 : z.re ≤ Real.log r₂ := hz.2
    have h1 : c + Complex.exp z ∈ Metric.ball c R := by
      have := hmem z hz2
      rw [mem_closedBall] at this
      rw [mem_ball]; linarith
    have h2 : DifferentiableAt ℂ (fun z => c + Complex.exp z) z := by fun_prop
    exact (DifferentiableAt.comp z (hℓ.differentiableAt (isOpen_ball.mem_nhds h1)) h2
      ).differentiableWithinAt
  have hB : BddAbove ((norm ∘ f) '' verticalClosedStrip (Real.log r₀) (Real.log r₂)) := by
    refine ⟨A * L, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hbig _ (hmem z hz.2)
  have ha : ∀ z ∈ re ⁻¹' {Real.log r₀}, ‖f z‖ ≤ A := by
    intro z hz
    have hz' : z.re = Real.log r₀ := hz
    show ‖ℓ (c + Complex.exp z)‖ ≤ A
    apply hsmall
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp, hz',
      Real.exp_log hr₀]
  have hb : ∀ z ∈ re ⁻¹' {Real.log r₂}, ‖f z‖ ≤ A * L := by
    intro z hz
    have hz' : z.re = Real.log r₂ := hz
    exact hbig _ (hmem z hz'.le)
  have hw0' : (w : ℂ) ≠ 0 := by
    intro h
    have : w = 0 := by exact_mod_cast h
    rw [this] at hw0
    simp at hw0
    linarith
  have hre : (Complex.log (w : ℂ)).re = Real.log |w| := by
    rw [Complex.log_re, Complex.norm_real, Real.norm_eq_abs]
  have hr₁pos : 0 < |w| := by linarith
  have hlog1 : Real.log |w| ≤ Real.log r₁ := Real.log_le_log hr₁pos hw
  have hlog2 : Real.log r₁ ≤ Real.log r₂ :=
    Real.log_le_log (by linarith) hr₁₂
  have hlog0 : Real.log r₀ ≤ Real.log |w| := Real.log_le_log hr₀ hw0.le
  have hz0 : Complex.log (w : ℂ) ∈ verticalClosedStrip (Real.log r₀) (Real.log r₂) := by
    show (Complex.log (w : ℂ)).re ∈ Icc (Real.log r₀) (Real.log r₂)
    rw [hre]
    exact ⟨hlog0, hlog1.trans hlog2⟩
  have key := norm_le_interp_of_mem_verticalClosedStrip' (f := f) (z := Complex.log (w : ℂ))
    (a := A) (b := A * L) hlu hz0 hd hB ha hb
  have hfz : f (Complex.log (w : ℂ)) = ℓ (c + w) := by
    show ℓ (c + Complex.exp (Complex.log (w : ℂ))) = ℓ (c + w)
    rw [Complex.exp_log hw0']
  rw [hfz, hre] at key
  have hx0 : 0 ≤ (Real.log |w| - Real.log r₀) / (Real.log r₂ - Real.log r₀) :=
    div_nonneg (by linarith) hsub.le
  have hx1 : (Real.log |w| - Real.log r₀) / (Real.log r₂ - Real.log r₀) ≤
      (Real.log r₁ - Real.log r₀) / (Real.log r₂ - Real.log r₀) :=
    div_le_div_of_nonneg_right (by linarith) hsub.le
  have hL0 : 0 ≤ L := by linarith
  have heq : ∀ x : ℝ, A ^ (1 - x) * (A * L) ^ x = A * L ^ x := by
    intro x
    rw [Real.mul_rpow hA.le hL0, ← mul_assoc, ← Real.rpow_add hA]
    simp
  refine key.trans ?_
  rw [heq]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL hx1) hA.le

theorem absorb (C θ ε : ℝ) (hC : 0 < C) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 1 ≤ x → C * x ^ θ ≤ ε * x + K := by
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (C / ε) ^ (1 / (1 - θ)) := ⟨_, rfl⟩
  have hXpos : 0 < X := by rw [hX]; exact Real.rpow_pos_of_pos (div_pos hC hε) _
  have hXθ : X ^ (1 - θ) = C / ε := by
    rw [hX, ← Real.rpow_mul (div_pos hC hε).le, one_div, inv_mul_cancel₀ (by linarith),
      Real.rpow_one]
  refine ⟨C * X, by positivity, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hεx : 0 ≤ ε * x := by positivity
  by_cases hxX : x ≤ X
  · have h1 : x ^ θ ≤ x := by
      calc x ^ θ ≤ x ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hx hθ1.le
        _ = x := Real.rpow_one x
    have h2 := mul_le_mul_of_nonneg_left h1 hC.le
    have h3 := mul_le_mul_of_nonneg_left hxX hC.le
    linarith
  · push_neg at hxX
    have h2 : X ^ (1 - θ) ≤ x ^ (1 - θ) := Real.rpow_le_rpow hXpos.le hxX.le (by linarith)
    have h3 : x ^ (1 - θ) * x ^ θ = x := by
      rw [← Real.rpow_add hx0]; simp
    rw [hXθ, div_le_iff₀ hε] at h2
    have h4 : C ≤ ε * x ^ (1 - θ) := by rw [mul_comm]; exact h2
    have h5 : C * x ^ θ ≤ ε * x ^ (1 - θ) * x ^ θ :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    have h6 : 0 ≤ C * X := by positivity
    calc C * x ^ θ ≤ ε * x ^ (1 - θ) * x ^ θ := h5
      _ = ε * x := by rw [mul_assoc, h3]
      _ ≤ ε * x + C * X := by linarith

end DedekindZetaZeroFree.Quantitative.ThreeCircles

end

-- Begin source: DedekindZetaZeroFree.Analysis.Integration.HolomorphicDominatedIntegral
section











































namespace DedekindZetaZeroFree.Quantitative

open MeasureTheory Metric Set Filter Topology

namespace HolomorphicDominatedIntegral

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem hasDerivAt_integral_of_locally_dominated
    {U : Set ℂ} (hU : IsOpen U) {G : ℂ → α → E}
    (hmeas : ∀ z ∈ U, AEStronglyMeasurable (G z) μ)
    (hdiff : ∀ p, DifferentiableOn ℂ (fun z => G z p) U)
    (hdom : ∀ z0 ∈ U, ∃ r > 0, Metric.ball z0 r ⊆ U ∧
      ∃ g : α → ℝ, Integrable g μ ∧ ∀ z ∈ Metric.ball z0 r, ∀ p, ‖G z p‖ ≤ g p)
    {z0 : ℂ} (hz0 : z0 ∈ U) :
    Integrable (fun p => deriv (fun z => G z p) z0) μ ∧
      HasDerivAt (fun z => ∫ p, G z p ∂μ) (∫ p, deriv (fun z => G z p) z0 ∂μ) z0 := by
  obtain ⟨r, hr, hrU, g, hg, hbd⟩ := hdom z0 hz0
  have hr2 : 0 < r / 2 := by positivity
  have hsub : Metric.ball z0 (r / 2) ⊆ Metric.ball z0 r := ball_subset_ball (by linarith)
  have hdiffAt : ∀ p, ∀ z ∈ U, DifferentiableAt ℂ (fun z => G z p) z :=
    fun p z hz => (hdiff p z hz).differentiableAt (hU.mem_nhds hz)

  have hder_bd : ∀ p, ∀ z ∈ Metric.ball z0 (r / 2), ‖deriv (fun z => G z p) z‖ ≤ g p / (r / 2) := by
    intro p z hz
    have hcl : closedBall z (r / 2) ⊆ Metric.ball z0 r := by
      intro w hw
      rw [mem_ball] at hz ⊢
      rw [mem_closedBall] at hw
      have := dist_triangle w z z0
      linarith
    have hdc : DiffContOnCl ℂ (fun z => G z p) (Metric.ball z (r / 2)) :=
      DifferentiableOn.diffContOnCl
        ((hdiff p).mono ((closure_ball_subset_closedBall.trans hcl).trans hrU))
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr2 hdc
      (fun w hw => hbd w (hcl (sphere_subset_closedBall hw)) p)
  have hFmeas : ∀ᶠ z in 𝓝 z0, AEStronglyMeasurable (G z) μ :=
    Filter.mem_of_superset (ball_mem_nhds z0 hr) (fun z hz => hmeas z (hrU hz))
  have hFint : Integrable (G z0) μ :=
    hg.mono' (hmeas z0 hz0) (Filter.Eventually.of_forall fun p =>
      hbd z0 (mem_ball_self hr) p)

  have hF'meas : AEStronglyMeasurable (fun p => deriv (fun z => G z p) z0) μ := by
    let h : ℕ → ℂ := fun n => ((r / 4 / ((n : ℝ) + 1) : ℝ) : ℂ)
    have hh0 : ∀ n, h n ≠ 0 := by
      intro n
      have : (0 : ℝ) < r / 4 / ((n : ℝ) + 1) := by positivity
      exact Complex.ofReal_ne_zero.2 this.ne'
    have hhlim : Tendsto h atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.Eventually.of_forall hh0⟩
      have : Tendsto (fun n : ℕ => r / 4 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat (r / 4) |>.comp (tendsto_add_atTop_nat 1) |>.congr
          (fun n => by simp [Function.comp])
      have := (Complex.continuous_ofReal.tendsto 0).comp this
      have h0 : (𝓝 (0 : ℂ)) = 𝓝 ((0 : ℝ) : ℂ) := by simp
      rw [h0]
      exact this
    have hmem : ∀ n, z0 + h n ∈ U := by
      intro n
      apply hrU
      rw [mem_ball, dist_eq_norm]
      have hn : (0 : ℝ) < r / 4 / ((n : ℝ) + 1) := by positivity
      have hle : r / 4 / ((n : ℝ) + 1) ≤ r / 4 := by
        apply div_le_self (by positivity)
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      simp only [h, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn]
      linarith
    refine aestronglyMeasurable_of_tendsto_ae (u := atTop) (f := fun n p =>
      (h n)⁻¹ • (G (z0 + h n) p - G z0 p)) ?_ ?_
    · intro n
      exact ((hmeas _ (hmem n)).sub (hmeas z0 hz0)).const_smul _
    · refine Filter.Eventually.of_forall fun p => ?_
      have hd := (hdiffAt p z0 hz0).hasDerivAt
      have := hd.tendsto_slope_zero.comp hhlim
      refine this.congr fun n => ?_
      simp [Function.comp]
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := G) (x₀ := z0) (s := Metric.ball z0 (r / 2)) (ball_mem_nhds z0 hr2) hFmeas hFint
    (F' := fun z p => deriv (fun z => G z p) z) hF'meas
    (bound := fun p => g p / (r / 2))
    (Filter.Eventually.of_forall fun p z hz => hder_bd p z hz)
    (hg.div_const _)
    (Filter.Eventually.of_forall fun p z hz =>
      (hdiffAt p z (hrU (hsub hz))).hasDerivAt)
  exact key

theorem differentiableOn_integral_of_locally_dominated
    {U : Set ℂ} (hU : IsOpen U) {G : ℂ → α → E}
    (hmeas : ∀ z ∈ U, AEStronglyMeasurable (G z) μ)
    (hdiff : ∀ p, DifferentiableOn ℂ (fun z => G z p) U)
    (hdom : ∀ z0 ∈ U, ∃ r > 0, Metric.ball z0 r ⊆ U ∧
      ∃ g : α → ℝ, Integrable g μ ∧ ∀ z ∈ Metric.ball z0 r, ∀ p, ‖G z p‖ ≤ g p) :
    DifferentiableOn ℂ (fun z => ∫ p, G z p ∂μ) U := fun z hz =>
  (hasDerivAt_integral_of_locally_dominated hU hmeas hdiff hdom hz).2.differentiableAt
    |>.differentiableWithinAt

theorem integrable_of_locally_dominated
    {U : Set ℂ} {G : ℂ → α → E}
    (hmeas : ∀ z ∈ U, AEStronglyMeasurable (G z) μ)
    (hdom : ∀ z0 ∈ U, ∃ r > 0, Metric.ball z0 r ⊆ U ∧
      ∃ g : α → ℝ, Integrable g μ ∧ ∀ z ∈ Metric.ball z0 r, ∀ p, ‖G z p‖ ≤ g p)
    {z : ℂ} (hz : z ∈ U) : Integrable (G z) μ := by
  obtain ⟨r, hr, -, g, hg, hbd⟩ := hdom z hz
  exact hg.mono' (hmeas z hz) (Filter.Eventually.of_forall fun p =>
    hbd z (mem_ball_self hr) p)

theorem differentiableOn_integral_prod_real
    {U : Set ℂ} (hU : IsOpen U) {G : ℂ → ℝ × ℝ → ℂ}
    (hmeas : ∀ z ∈ U, AEStronglyMeasurable (G z) (volume : Measure (ℝ × ℝ)))
    (hdiff : ∀ p, DifferentiableOn ℂ (fun z => G z p) U)
    (hdom : ∀ z0 ∈ U, ∃ r > 0, Metric.ball z0 r ⊆ U ∧
      ∃ g : ℝ × ℝ → ℝ, Integrable g (volume : Measure (ℝ × ℝ)) ∧
        ∀ z ∈ Metric.ball z0 r, ∀ p, ‖G z p‖ ≤ g p) :
    DifferentiableOn ℂ (fun z => ∫ p, G z p) U :=
  differentiableOn_integral_of_locally_dominated hU hmeas hdiff hdom

end HolomorphicDominatedIntegral

end DedekindZetaZeroFree.Quantitative

end

-- Begin source: DedekindZetaZeroFree.Analysis.Integration.NormalizedFubiniMajorant
section










































open MeasureTheory

namespace DedekindZetaZeroFree.Quantitative
namespace NormalizedFubiniMajorant

noncomputable def c : ℂ := (2 * (Real.pi : ℂ))⁻¹

lemma norm_c : ‖c‖ = (2 * Real.pi)⁻¹ := by
  simp [c, Real.pi_pos.le, abs_of_pos Real.pi_pos]

theorem integrable_of_majorant2 (Fn : ℝ × ℝ → ℂ) (hF : AEStronglyMeasurable Fn volume)
    (g : ℝ × ℝ → ℝ) (hg : Integrable g volume) (A : ℝ)
    (hb : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), ‖Fn p‖ ≤ A * g p) :
    Integrable Fn volume :=
  Integrable.mono' (hg.const_mul A) hF hb

theorem integrable_of_majorant2_continuous (Fn : ℝ × ℝ → ℂ) (hF : Continuous Fn)
    (g : ℝ × ℝ → ℝ) (hg : Integrable g volume) (A : ℝ)
    (hb : ∀ p, ‖Fn p‖ ≤ A * g p) :
    Integrable Fn volume :=
  integrable_of_majorant2 Fn hF.aestronglyMeasurable g hg A (Filter.Eventually.of_forall hb)

theorem outer_integrable2 (Fn : ℝ × ℝ → ℂ) (hF : AEStronglyMeasurable Fn volume)
    (g : ℝ × ℝ → ℝ) (hg : Integrable g volume) (A : ℝ)
    (hb : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), ‖Fn p‖ ≤ A * g p) :
    Integrable (fun t : ℝ => c * ∫ s : ℝ, Fn (t, s)) volume :=
  (integrable_of_majorant2 Fn hF g hg A hb).integral_prod_left.const_mul c

theorem norm_double_le (Fn : ℝ × ℝ → ℂ) (hF : AEStronglyMeasurable Fn volume)
    (g : ℝ × ℝ → ℝ) (hg : Integrable g volume) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), ‖Fn p‖ ≤ A * g p) :
    ‖c * ∫ t : ℝ, c * ∫ s : ℝ, Fn (t, s)‖
      ≤ ((2 * Real.pi)⁻¹) ^ 2 * A * ∫ p : ℝ × ℝ, g p := by
  have hI := integrable_of_majorant2 Fn hF g hg A hb
  have h1 : ∫ t : ℝ, c * ∫ s : ℝ, Fn (t, s) = c * ∫ p, Fn p := by
    rw [integral_const_mul, ← integral_prod (fun p : ℝ × ℝ => Fn p) hI]
    rfl
  rw [h1, ← mul_assoc, norm_mul, norm_mul, norm_c]
  have h2 : ‖∫ p, Fn p‖ ≤ A * ∫ p, g p := by
    calc ‖∫ p, Fn p‖ ≤ ∫ p, ‖Fn p‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ p, A * g p := integral_mono_ae hI.norm (hg.const_mul A) hb
      _ = A * ∫ p, g p := integral_const_mul _ _
  have := norm_nonneg c
  calc (2 * Real.pi)⁻¹ * (2 * Real.pi)⁻¹ * ‖∫ p, Fn p‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi)⁻¹ * (A * ∫ p, g p) := by
        gcongr
    _ = _ := by ring

private lemma reassoc_integrable (Fn : ℝ × ℝ × ℝ → ℂ) (hI : Integrable Fn volume) :
    Integrable (fun q : (ℝ × ℝ) × ℝ => Fn (q.1.1, q.1.2, q.2)) volume := by
  have hm : MeasurePreserving (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ)
      (volume : Measure ((ℝ × ℝ) × ℝ)) volume :=
    MeasureTheory.measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure ℝ)
      (volume : Measure ℝ)
  exact hm.integrable_comp_of_integrable hI

theorem integrable_of_majorant3 (Fn : ℝ × ℝ × ℝ → ℂ) (hF : AEStronglyMeasurable Fn volume)
    (g : ℝ × ℝ × ℝ → ℝ) (hg : Integrable g volume) (A : ℝ)
    (hb : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ × ℝ)), ‖Fn p‖ ≤ A * g p) :
    Integrable Fn volume :=
  Integrable.mono' (hg.const_mul A) hF hb

theorem integrable_of_majorant3_continuous (Fn : ℝ × ℝ × ℝ → ℂ) (hF : Continuous Fn)
    (g : ℝ × ℝ × ℝ → ℝ) (hg : Integrable g volume) (A : ℝ)
    (hb : ∀ p, ‖Fn p‖ ≤ A * g p) :
    Integrable Fn volume :=
  integrable_of_majorant3 Fn hF.aestronglyMeasurable g hg A (Filter.Eventually.of_forall hb)

theorem outer_integrable3 (Fn : ℝ × ℝ × ℝ → ℂ) (hF : AEStronglyMeasurable Fn volume)
    (g : ℝ × ℝ × ℝ → ℝ) (hg : Integrable g volume) (A : ℝ)
    (hb : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ × ℝ)), ‖Fn p‖ ≤ A * g p) :
    Integrable (fun ξ : ℝ => c * ∫ w : ℝ, c * ∫ z : ℝ, Fn (ξ, w, z)) volume := by
  have hI := reassoc_integrable Fn (integrable_of_majorant3 Fn hF g hg A hb)
  have hG : Integrable (fun p : ℝ × ℝ => ∫ z : ℝ, Fn (p.1, p.2, z)) volume :=
    hI.integral_prod_left
  have hG2 : Integrable (fun p : ℝ × ℝ => c * ∫ z : ℝ, Fn (p.1, p.2, z)) volume :=
    hG.const_mul c
  exact hG2.integral_prod_left.const_mul c

theorem norm_triple_le (Fn : ℝ × ℝ × ℝ → ℂ) (hF : AEStronglyMeasurable Fn volume)
    (g : ℝ × ℝ × ℝ → ℝ) (hg : Integrable g volume) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ × ℝ)), ‖Fn p‖ ≤ A * g p) :
    ‖c * ∫ ξ : ℝ, c * ∫ w : ℝ, c * ∫ z : ℝ, Fn (ξ, w, z)‖
      ≤ ((2 * Real.pi)⁻¹) ^ 3 * A * ∫ p : ℝ × ℝ × ℝ, g p := by
  have hI0 := integrable_of_majorant3 Fn hF g hg A hb
  have hI := reassoc_integrable Fn hI0
  have h1 : ∫ ξ : ℝ, c * ∫ w : ℝ, c * ∫ z : ℝ, Fn (ξ, w, z) = c * c * ∫ p, Fn p := by
    have hG : Integrable (fun p : ℝ × ℝ => ∫ z : ℝ, Fn (p.1, p.2, z)) volume :=
      hI.integral_prod_left
    have hm : MeasurePreserving (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ)
        (volume : Measure ((ℝ × ℝ) × ℝ)) volume :=
      MeasureTheory.measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure ℝ)
        (volume : Measure ℝ)
    have h3 : ∫ q : (ℝ × ℝ) × ℝ, Fn (q.1.1, q.1.2, q.2) = ∫ p, Fn p :=
      (hm.integral_comp' Fn)
    have h4 : ∫ q : (ℝ × ℝ) × ℝ, Fn (q.1.1, q.1.2, q.2)
        = ∫ p : ℝ × ℝ, ∫ z : ℝ, Fn (p.1, p.2, z) :=
      integral_prod (fun q : (ℝ × ℝ) × ℝ => Fn (q.1.1, q.1.2, q.2)) hI
    have e1 : ∫ p : ℝ × ℝ, ∫ z : ℝ, Fn (p.1, p.2, z) = ∫ p, Fn p := h4.symm.trans h3
    have e2 : ∫ ξ : ℝ, ∫ w : ℝ, ∫ z : ℝ, Fn (ξ, w, z) = ∫ p, Fn p := by
      rw [← e1]
      exact (integral_prod (fun p : ℝ × ℝ => ∫ z : ℝ, Fn (p.1, p.2, z)) hG).symm
    simp only [integral_const_mul]
    rw [e2]; ring
  rw [h1, norm_mul, norm_mul, norm_mul, norm_c]
  have h2 : ‖∫ p, Fn p‖ ≤ A * ∫ p, g p := by
    calc ‖∫ p, Fn p‖ ≤ ∫ p, ‖Fn p‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ p, A * g p := integral_mono_ae hI0.norm (hg.const_mul A) hb
      _ = A * ∫ p, g p := integral_const_mul _ _
  have hc : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
  calc (2 * Real.pi)⁻¹ * ((2 * Real.pi)⁻¹ * (2 * Real.pi)⁻¹ * ‖∫ p, Fn p‖)
      = ((2 * Real.pi)⁻¹) ^ 3 * ‖∫ p, Fn p‖ := by ring
    _ ≤ ((2 * Real.pi)⁻¹) ^ 3 * (A * ∫ p, g p) := by gcongr
    _ = _ := by ring

end NormalizedFubiniMajorant
end DedekindZetaZeroFree.Quantitative

end

-- Begin source: DedekindZetaZeroFree.Analysis.DyadicGeometricPowerSums
section










































namespace DedekindZetaZeroFree.Quantitative
namespace DyadicPowerSums

open Finset

lemma mem_dyadicRange_iff {X : ℝ} (hX : 1 ≤ X) (k : ℕ) :
    k ∈ Finset.range (Nat.log 2 ⌊X⌋₊ + 1) ↔ (2 : ℝ) ^ k ≤ X := by
  have hfl : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hX)
  rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_log_iff_pow_le (by norm_num) (by omega),
    Nat.le_floor_iff (by linarith)]
  norm_cast

theorem sum_dyadic_pos (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      ∑ k ∈ Finset.range (Nat.log 2 ⌊X⌋₊ + 1), ((2 : ℝ) ^ k) ^ a ≤ C * X ^ a := by
  have hr : (1 : ℝ) < (2 : ℝ) ^ a := Real.one_lt_rpow (by norm_num) ha
  refine ⟨(2 : ℝ) ^ a / ((2 : ℝ) ^ a - 1), div_pos (by linarith) (by linarith), fun X hX => ?_⟩
  set n := Nat.log 2 ⌊X⌋₊ with hn
  have hnX : (2 : ℝ) ^ n ≤ X := (mem_dyadicRange_iff hX n).1 (by simp [hn])
  have hterm : ∀ k : ℕ, ((2 : ℝ) ^ k) ^ a = ((2 : ℝ) ^ a) ^ k := fun k => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
      Real.rpow_natCast]
  simp_rw [hterm]
  rw [geom_sum_eq hr.ne']
  have h1 : ((2 : ℝ) ^ a) ^ n ≤ X ^ a := by
    rw [← hterm]; exact Real.rpow_le_rpow (by positivity) hnX ha.le
  have hpos : 0 < (2 : ℝ) ^ a - 1 := by linarith
  have : ((2 : ℝ) ^ a) ^ (n + 1) = (2 : ℝ) ^ a * ((2 : ℝ) ^ a) ^ n := by ring
  have hXa : 0 ≤ X ^ a := by positivity
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hpos.le
  calc ((2 : ℝ) ^ a) ^ (n + 1) - 1 ≤ ((2 : ℝ) ^ a) ^ (n + 1) := by linarith
    _ = (2 : ℝ) ^ a * ((2 : ℝ) ^ a) ^ n := this
    _ ≤ (2 : ℝ) ^ a * X ^ a := by gcongr

theorem sum_dyadic_pos_interval (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y : ℝ, 1 ≤ Y →
      ∑ k ∈ (Finset.range (Nat.log 2 ⌊Y⌋₊ + 1)).filter (fun k => X ≤ (2 : ℝ) ^ k),
        ((2 : ℝ) ^ k) ^ a ≤ C * Y ^ a := by
  obtain ⟨C, hC, h⟩ := sum_dyadic_pos a ha
  refine ⟨C, hC, fun X Y hY => le_trans ?_ (h Y hY)⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun k _ _ => by positivity)

theorem summable_tail_dyadic_neg (a : ℝ) (ha : a < 0) (X : ℝ) :
    Summable (fun k : ℕ => if X ≤ (2 : ℝ) ^ k then ((2 : ℝ) ^ k) ^ a else 0) := by
  have hr0 : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
  have hr1 : (2 : ℝ) ^ a < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ha
  have hterm : ∀ k : ℕ, ((2 : ℝ) ^ k) ^ a = ((2 : ℝ) ^ a) ^ k := fun k => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
      Real.rpow_natCast]
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
    (summable_geometric_of_lt_one hr0.le hr1)
  · split_ifs <;> positivity
  · split_ifs
    · rw [hterm]
    · positivity

theorem tsum_tail_dyadic_neg (a : ℝ) (ha : a < 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      ∑' k : ℕ, (if X ≤ (2 : ℝ) ^ k then ((2 : ℝ) ^ k) ^ a else 0) ≤ C * X ^ a := by
  have hr0 : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
  have hr1 : (2 : ℝ) ^ a < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ha
  have hterm : ∀ k : ℕ, ((2 : ℝ) ^ k) ^ a = ((2 : ℝ) ^ a) ^ k := fun k => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
      Real.rpow_natCast]
  refine ⟨1 / (1 - (2 : ℝ) ^ a), div_pos one_pos (by linarith), fun X hX => ?_⟩
  have hex : ∃ k : ℕ, X ≤ (2 : ℝ) ^ k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt X (by norm_num : (1 : ℝ) < 2)
    exact ⟨k, hk.le⟩
  classical
  set m := Nat.find hex with hm
  have hmX : X ≤ (2 : ℝ) ^ m := Nat.find_spec hex
  set f : ℕ → ℝ := fun k => if X ≤ (2 : ℝ) ^ k then ((2 : ℝ) ^ k) ^ a else 0 with hf
  have hsum : Summable f := summable_tail_dyadic_neg a ha X
  have hzero : ∀ k ∈ Finset.range m, f k = 0 := by
    intro k hk
    have := Nat.find_min hex (Finset.mem_range.1 hk)
    simp [hf, this]
  have hshift : ∀ k, f (k + m) = ((2 : ℝ) ^ a) ^ (k + m) := by
    intro k
    have : X ≤ (2 : ℝ) ^ (k + m) := hmX.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    simp only [hf, if_pos this, hterm]
  have h := hsum.sum_add_tsum_nat_add m
  rw [Finset.sum_eq_zero hzero, zero_add] at h
  rw [← h]
  simp_rw [hshift, pow_add]
  rw [tsum_mul_right, tsum_geometric_of_lt_one hr0.le hr1]
  have h1 : ((2 : ℝ) ^ a) ^ m ≤ X ^ a := by
    rw [← hterm]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) hmX ha.le
  calc (1 - (2 : ℝ) ^ a)⁻¹ * ((2 : ℝ) ^ a) ^ m ≤ (1 - (2 : ℝ) ^ a)⁻¹ * X ^ a := by
        gcongr
    _ = _ := by ring

theorem sum_dyadic_neg_interval (a : ℝ) (ha : a < 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y : ℝ, 1 ≤ X →
      ∑ k ∈ (Finset.range (Nat.log 2 ⌊Y⌋₊ + 1)).filter (fun k => X ≤ (2 : ℝ) ^ k),
        ((2 : ℝ) ^ k) ^ a ≤ C * X ^ a := by
  obtain ⟨C, hC, h⟩ := tsum_tail_dyadic_neg a ha
  refine ⟨C, hC, fun X Y hX => le_trans ?_ (h X hX)⟩
  have hs := summable_tail_dyadic_neg a ha X
  calc _ = ∑ k ∈ (Finset.range (Nat.log 2 ⌊Y⌋₊ + 1)),
        (if X ≤ (2 : ℝ) ^ k then ((2 : ℝ) ^ k) ^ a else 0) := by
        rw [Finset.sum_filter]
    _ ≤ _ := hs.sum_le_tsum _ (fun k _ => by split_ifs <;> positivity)

end DyadicPowerSums
end DedekindZetaZeroFree.Quantitative

end

-- Begin source: DedekindZetaZeroFree.Analysis.FrequencyPowerTails
section













































open scoped ENNReal
open Filter

namespace DedekindZetaZeroFree.Quantitative
namespace FrequencyPowerTails

variable {α : Type*}

private lemma shell_term_le (q : α → ℝ) (p K X : ℝ) (hp : 1 < p) (hX : 1 ≤ X)
    (hfin : ∀ Y : ℝ, {a | q a ≤ Y}.Finite)
    (hK : ∀ Y : ℝ, 1 ≤ Y → ((({a | q a ≤ Y} : Set α).ncard : ℕ) : ℝ) ≤ K * Y) (k : ℕ) (n : α → ℕ)
    (hn : ∀ a, X < q a → (2:ℝ)^(n a) * X ≤ q a ∧ q a < (2:ℝ)^(n a + 1) * X) :
    ∑' a, (if n a = k then (if X < q a then ENNReal.ofReal (q a ^ (-p)) else 0) else 0)
      ≤ ENNReal.ofReal (2 * max K 1 * X ^ (1 - p) * ((2:ℝ) ^ (1 - p)) ^ k) := by
  classical
  set Y : ℝ := (2:ℝ)^(k+1) * X with hY
  have hX0 : 0 < X := by linarith
  have hY1 : 1 ≤ Y := by
    have : (1:ℝ) ≤ 2^(k+1) := one_le_pow₀ (by norm_num)
    rw [hY]; nlinarith
  set s := (hfin Y).toFinset with hs
  have hsupp : ∀ a ∉ s, (if n a = k then (if X < q a then ENNReal.ofReal (q a ^ (-p)) else 0) else 0) = 0 := by
    intro a ha
    by_cases h1 : n a = k
    · by_cases h2 : X < q a
      · exfalso; apply ha
        rw [hs, Set.Finite.mem_toFinset]
        have := (hn a h2).2
        rw [h1] at this
        exact le_of_lt this
      · simp [h2]
    · simp [h1]
  rw [tsum_eq_sum hsupp]
  have hterm : ∀ a ∈ s, (if n a = k then (if X < q a then ENNReal.ofReal (q a ^ (-p)) else 0) else 0)
      ≤ ENNReal.ofReal (((2:ℝ)^k * X) ^ (-p)) := by
    intro a _
    by_cases h1 : n a = k
    · by_cases h2 : X < q a
      · simp only [h1, h2, if_true]
        apply ENNReal.ofReal_le_ofReal
        have := (hn a h2).1
        rw [h1] at this
        apply Real.rpow_le_rpow_of_nonpos (by positivity) this (by linarith)
      · simp [h2]
    · simp [h1]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (s.card : ℝ) ≤ max K 1 * Y := by
    have h1 : s.card = ({a | q a ≤ Y} : Set α).ncard := by
      rw [hs, Set.ncard_eq_toFinset_card _ (hfin Y)]
    rw [h1]
    exact (hK Y hY1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have heq : max K 1 * Y * (((2:ℝ)^k * X) ^ (-p))
      = 2 * max K 1 * X ^ (1 - p) * ((2:ℝ) ^ (1 - p)) ^ k := by
    have h2k : ((2:ℝ)^k) ^ (-p) * ((2:ℝ)^(k:ℕ)) = ((2:ℝ) ^ (1 - p)) ^ k := by
      rw [← Real.rpow_natCast (2:ℝ) k, ← Real.rpow_natCast ((2:ℝ)^(1-p)) k,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1; ring
    have hX' : X * X ^ (-p) = X ^ (1 - p) := by
      rw [sub_eq_add_neg, Real.rpow_add hX0, Real.rpow_one]
    rw [Real.mul_rpow (by positivity) hX0.le, hY, ← h2k, ← hX']
    ring
  rw [← heq]
  exact mul_le_mul_of_nonneg_right hcard (by positivity)

private lemma dyadic_index (q : α → ℝ) (X : ℝ) (hX : 0 < X) (a : α) (h : X < q a) :
    (2:ℝ)^(Nat.log 2 ⌊q a / X⌋₊) * X ≤ q a ∧ q a < (2:ℝ)^(Nat.log 2 ⌊q a / X⌋₊ + 1) * X := by
  have h1 : 1 ≤ q a / X := by rw [le_div_iff₀ hX]; linarith
  have hm : ⌊q a / X⌋₊ ≠ 0 := (Nat.floor_pos.2 h1).ne'
  set m := ⌊q a / X⌋₊ with hm_def
  have hle : (2:ℕ)^(Nat.log 2 m) ≤ m := Nat.pow_log_le_self 2 hm
  have hlt : m < (2:ℕ)^(Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hfl : (m : ℝ) ≤ q a / X := Nat.floor_le (by positivity)
  have hfl2 : q a / X < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hle' : (2:ℝ)^(Nat.log 2 m) ≤ m := by exact_mod_cast hle
  have hlt' : (m : ℝ) + 1 ≤ (2:ℝ)^(Nat.log 2 m + 1) := by exact_mod_cast hlt
  constructor
  · have := hle'.trans hfl
    rwa [le_div_iff₀ hX] at this
  · have : q a / X < (2:ℝ)^(Nat.log 2 m + 1) := lt_of_lt_of_le hfl2 hlt'
    rwa [div_lt_iff₀ hX] at this

theorem tail_tsum_enn_le (q : α → ℝ) (p K : ℝ) (hp : 1 < p)
    (hfin : ∀ Y : ℝ, {a | q a ≤ Y}.Finite)
    (hK : ∀ Y : ℝ, 1 ≤ Y → ((({a | q a ≤ Y} : Set α).ncard : ℕ) : ℝ) ≤ K * Y)
    (X : ℝ) (hX : 1 ≤ X) :
    ∑' a, (if X < q a then ENNReal.ofReal (q a ^ (-p)) else 0)
      ≤ ENNReal.ofReal (2 * max K 1 / (1 - (2:ℝ) ^ (1 - p)) * X ^ (1 - p)) := by
  classical
  have hX0 : 0 < X := by linarith
  set n : α → ℕ := fun a => Nat.log 2 ⌊q a / X⌋₊ with hn_def
  have hn : ∀ a, X < q a → (2:ℝ)^(n a) * X ≤ q a ∧ q a < (2:ℝ)^(n a + 1) * X :=
    fun a h => dyadic_index q X hX0 a h
  set f : α → ℝ≥0∞ := fun a => if X < q a then ENNReal.ofReal (q a ^ (-p)) else 0 with hf
  have h1 : ∀ a, ∑' k : ℕ, (if n a = k then f a else 0) = f a := fun a =>
    (tsum_eq_single (n a) (fun k hk => if_neg (Ne.symm hk))).trans (if_pos rfl)
  set r : ℝ := (2:ℝ) ^ (1 - p) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set c : ℝ := 2 * max K 1 * X ^ (1 - p) with hc
  have hc0 : 0 ≤ c := by positivity
  have hsum : Summable (fun k : ℕ => c * r ^ k) := (summable_geometric_of_lt_one hr0.le hr1).mul_left c
  calc ∑' a, f a = ∑' a, ∑' k : ℕ, (if n a = k then f a else 0) := tsum_congr (fun a => (h1 a).symm)
    _ = ∑' k : ℕ, ∑' a, (if n a = k then f a else 0) := ENNReal.tsum_comm
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (c * r ^ k) :=
        ENNReal.tsum_le_tsum (fun k => shell_term_le q p K X hp hX hfin hK k n hn)
    _ = ENNReal.ofReal (∑' k : ℕ, c * r ^ k) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum).symm
    _ = _ := by
        congr 1
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1, hc]
        have : 1 - r ≠ 0 := by linarith
        field_simp

theorem tail_dominated (q : α → ℝ) (p K : ℝ) (hp : 1 < p)
    (hfin : ∀ Y : ℝ, {a | q a ≤ Y}.Finite)
    (hK : ∀ Y : ℝ, 1 ≤ Y → ((({a | q a ≤ Y} : Set α).ncard : ℕ) : ℝ) ≤ K * Y) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X → ∀ (B : ℝ), 0 ≤ B → ∀ (S : Set α) (w : α → ℝ),
      (∀ a ∈ S, X < q a) → (∀ a ∈ S, 0 ≤ w a ∧ w a ≤ B * q a ^ (-p)) →
      Summable (fun a : S => w a) ∧ ∑' a : S, w a ≤ B * C * X ^ (1 - p) := by
  have hr1 : (2:ℝ) ^ (1 - p) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hd : 0 < 1 - (2:ℝ) ^ (1 - p) := by linarith
  refine ⟨2 * max K 1 / (1 - (2:ℝ) ^ (1 - p)), by positivity, ?_⟩
  intro X hX B hB S w hS hw
  classical
  have hX0 : 0 < X := by linarith
  set C : ℝ := 2 * max K 1 / (1 - (2:ℝ) ^ (1 - p)) with hC
  have hC0 : 0 < C := by positivity
  have hcore := tail_tsum_enn_le q p K hp hfin hK X hX
  have hbound : ∑' a : S, ENNReal.ofReal (w a) ≤ ENNReal.ofReal (B * (C * X ^ (1 - p))) := by
    rw [tsum_subtype S (fun a => ENNReal.ofReal (w a))]
    calc ∑' a, S.indicator (fun a => ENNReal.ofReal (w a)) a
        ≤ ∑' a, ENNReal.ofReal B * (if X < q a then ENNReal.ofReal (q a ^ (-p)) else 0) := by
          refine ENNReal.tsum_le_tsum (fun a => ?_)
          by_cases ha : a ∈ S
          · rw [Set.indicator_of_mem ha, if_pos (hS a ha), ← ENNReal.ofReal_mul hB]
            exact ENNReal.ofReal_le_ofReal (hw a ha).2
          · rw [Set.indicator_of_notMem ha]; exact bot_le
      _ = ENNReal.ofReal B * ∑' a, (if X < q a then ENNReal.ofReal (q a ^ (-p)) else 0) :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal B * ENNReal.ofReal (C * X ^ (1 - p)) := by gcongr
      _ = _ := (ENNReal.ofReal_mul hB).symm
  have hne : ∑' a : S, ENNReal.ofReal (w a) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound
  have hsm : Summable (fun a : S => w a) := by
    have := ENNReal.summable_toReal hne
    refine this.congr (fun a => ?_)
    exact ENNReal.toReal_ofReal (hw a a.2).1
  refine ⟨hsm, ?_⟩
  have h2 : ENNReal.ofReal (∑' a : S, w a) = ∑' a : S, ENNReal.ofReal (w a) :=
    ENNReal.ofReal_tsum_of_nonneg (fun a => (hw a a.2).1) hsm
  rw [← h2] at hbound
  have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hbound
  linarith [this]

theorem summable_tail_rpow (q : α → ℝ) (p K : ℝ) (hp : 1 < p)
    (hfin : ∀ Y : ℝ, {a | q a ≤ Y}.Finite)
    (hK : ∀ Y : ℝ, 1 ≤ Y → ((({a | q a ≤ Y} : Set α).ncard : ℕ) : ℝ) ≤ K * Y) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      Summable (fun a : {a | X < q a} => q a ^ (-p)) ∧
      ∑' a : {a | X < q a}, q a ^ (-p) ≤ C * X ^ (1 - p) := by
  obtain ⟨C, hC, h⟩ := tail_dominated q p K hp hfin hK
  refine ⟨C, hC, fun X hX => ?_⟩
  have hX0 : 0 < X := by linarith
  have := h X hX 1 zero_le_one {a | X < q a} (fun a => q a ^ (-p)) (fun a ha => ha)
    (fun a ha => ⟨by
      have : 0 < q a := hX0.trans ha
      positivity, by rw [one_mul]⟩)
  simpa using this

end FrequencyPowerTails
end DedekindZetaZeroFree.Quantitative

end
