-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0434
public import DZ436.P0442
public import DZ436.P0417
public import DZ436.P0284
public import DZ436.P0430
public import DZ436.P0367
public import DZ436.P0379
public import DZ436.P0296
public import DZ436.P0270
public import DZ436.P0323
public import DZ436.P0292
public import DZ436.P0228
public import DZ436.P0422
public import Mathlib
public import DZ436.P0380
public import DZ436.P0394
public import DZ436.P0388
public import DZ436.P0362
public import DZ436.P0385
public import DZ436.P0331
public import DZ436.P0252
public import DZ436.P0299
public import DZ436.P0454
public import DZ436.P0318

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Moments.Principal.MellinContourDecomposition
section






namespace DedekindZetaZeroFree
noncomputable section
open MeasureTheory Complex

namespace PrincipalZShift

def zLine : ℝ := 4 / 25

def c₀ (RS : ℂ) (M W : ℂ → ℂ) : ℂ :=
  RS ^ 2 / 6 * M (1 / 6) * W 1

def transformKernel (Z : ℝ) (L Hη : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  comparisonRealPower Z (comparisonC ξ) *
    Complex.exp ((ξ - 5 / 6) ^ 2) * (Hη ξ / L ξ)

def f (Z : ℝ) (L Hη : ℂ → ℂ) : ℂ :=
  comparisonVerticalIntegral 2 (transformKernel Z L Hη)

def Rw (Z : ℝ) (M W ζ L : ℂ → ℂ) (H : ℂ → ℂ → ℂ → ℂ) : ℂ :=
  PrincipalWShift.J Z M W ζ L H comparisonSigma₁ (19 / 20) comparisonZeta₁

def Rz (Z : ℝ) (RS : ℂ) (M W ζ L : ℂ → ℂ)
    (H : ℂ → ℂ → ℂ → ℂ) : ℂ :=
  RS * PrincipalWShift.doubleVerticalIntegral comparisonSigma₁ zLine
    (PrincipalWShift.residueKernel Z M W ζ L H)

def clearedKernel (Z : ℝ) (M W L R : ℂ → ℂ)
    (H : ℂ → ℂ → ℂ → ℂ) (ξ z : ℂ) : ℂ :=
  comparisonRealPower (comparisonX Z) (1 / 2 - z) *
    comparisonRealPower Z (ξ + z - 1) *
    Complex.exp ((ξ + z - 1) ^ 2) * M z * W 1 *
    (R (6 * z) / 6 / L ξ) * H ξ 1 z

theorem clearedKernel_off_pole (Z : ℝ) (M W ζ L R : ℂ → ℂ)
    (H : ℂ → ℂ → ℂ → ℂ) (ξ z : ℂ) (hz : z ≠ 1 / 6)
    (hR : R (6 * z) = (6 * z - 1) * ζ (6 * z)) :
    clearedKernel Z M W L R H ξ z =
      (z - 1 / 6) * PrincipalWShift.residueKernel Z M W ζ L H ξ z := by
  unfold clearedKernel PrincipalWShift.residueKernel
  rw [hR]
  ring

theorem c₀_ne_zero (RS : ℂ) (M W : ℂ → ℂ)
    (hRS : RS ≠ 0) (hM : M (1 / 6) ≠ 0) (hW : W 1 ≠ 0) :
    c₀ RS M W ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero (div_ne_zero (pow_ne_zero 2 hRS) (by norm_num)) hM) hW

structure ZContourConditions (Z : ℝ) (M W ζ L R Hη : ℂ → ℂ)
    (H : ℂ → ℂ → ℂ → ℂ) where
  U : Set ℂ
  C : ℝ
  C_nonneg : 0 ≤ C
  open_U : IsOpen U
  strip : comparisonClosedStrip zLine comparisonZeta₁ ⊆ U
  regularization : ∀ z ∈ U, z ≠ 1 / 6 →
    R (6 * z) = (6 * z - 1) * ζ (6 * z)
  holomorphic : ∀ ξ : ℂ, ξ.re = comparisonSigma₁ →
    DifferentiableOn ℂ (fun z => clearedKernel Z M W L R H ξ z) U
  decay : ∀ ξ z : ℂ, ξ.re = comparisonSigma₁ →
    z ∈ comparisonClosedStrip zLine comparisonZeta₁ → 1 ≤ |z.im| →
    ‖PrincipalWShift.residueKernel Z M W ζ L H ξ z‖ ≤
      C * (1 + |ξ.im|) ^ (-2 : ℝ) * (1 + |z.im|) ^ (-2 : ℝ)
  endpoints : ∀ σz ∈ ({zLine, comparisonZeta₁} : Set ℝ),
    Integrable (fun t : ℝ × ℝ =>
      PrincipalWShift.residueKernel Z M W ζ L H
        ((comparisonSigma₁ : ℂ) + (t.1 : ℂ) * I)
        ((σz : ℂ) + (t.2 : ℂ) * I))
  residue : Integrable (fun t : ℝ =>
    transformKernel Z L Hη ((comparisonSigma₁ : ℂ) + (t : ℂ) * I))

structure XiContourConditions (Z : ℝ) (L Hη : ℂ → ℂ) where
  U : Set ℂ
  C : ℝ
  C_nonneg : 0 ≤ C
  open_U : IsOpen U
  strip : comparisonClosedStrip comparisonSigma₁ 2 ⊆ U
  holomorphic : DifferentiableOn ℂ (transformKernel Z L Hη) U
  decay : ∀ ξ ∈ comparisonClosedStrip comparisonSigma₁ 2,
    ‖transformKernel Z L Hη ξ‖ ≤ C * (1 + |ξ.im|) ^ (-2 : ℝ)

theorem xi_shift (Z : ℝ) (L Hη : ℂ → ℂ)
    (hcontour : XiContourConditions Z L Hη) :
    Integrable (fun t : ℝ =>
      transformKernel Z L Hη ((comparisonSigma₁ : ℂ) + (t : ℂ) * I)) ∧
    Integrable (fun t : ℝ => transformKernel Z L Hη (2 + (t : ℂ) * I)) ∧
    comparisonVerticalIntegral comparisonSigma₁ (transformKernel Z L Hη) =
      f Z L Hη := by
  have hab : comparisonSigma₁ < (2 : ℝ) := by
    norm_num [comparisonSigma₁, comparisonDelta]
  have hi := verticalIntegral_integrable_of_strip_decay comparisonSigma₁ 2
    hcontour.C (transformKernel Z L Hη) hcontour.U hab hcontour.C_nonneg
    hcontour.open_U hcontour.strip hcontour.holomorphic hcontour.decay
  refine ⟨hi comparisonSigma₁ ⟨le_rfl, hab.le⟩, ?_, ?_⟩
  · simpa using hi 2 ⟨hab.le, le_rfl⟩
  · unfold f comparisonVerticalIntegral
    congr 1
    exact verticalIntegral_eq_of_strip_decay comparisonSigma₁ 2 hcontour.C
      (transformKernel Z L Hη) hcontour.U hab hcontour.C_nonneg
      hcontour.open_U hcontour.strip hcontour.holomorphic hcontour.decay

structure InitialContourConditions (Z : ℝ) (M W ζ L : ℂ → ℂ)
    (H : ℂ → ℂ → ℂ → ℂ) where
  U : Set (ℂ × ℂ × ℂ)
  C : ℝ
  C_nonneg : 0 ≤ C
  open_U : IsOpen U
  corridor : ∀ ξ w z : ℂ,
    ξ.re ∈ Set.Icc comparisonSigma₁ 4 →
    w.re ∈ Set.Icc comparisonSigma₁ 4 →
    z.re ∈ Set.Icc comparisonZeta₁ 2 → (ξ, w, z) ∈ U
  holomorphic_xi : ∀ w z : ℂ,
    DifferentiableOn ℂ (fun ξ => PrincipalWShift.kernel Z M W ζ L H ξ w z)
      {ξ | (ξ, w, z) ∈ U}
  holomorphic_w : ∀ ξ z : ℂ,
    DifferentiableOn ℂ (fun w => PrincipalWShift.kernel Z M W ζ L H ξ w z)
      {w | (ξ, w, z) ∈ U}
  holomorphic_z : ∀ ξ w : ℂ,
    DifferentiableOn ℂ (fun z => PrincipalWShift.kernel Z M W ζ L H ξ w z)
      {z | (ξ, w, z) ∈ U}
  decay : ∀ ξ w z : ℂ, (ξ, w, z) ∈ U →
    ‖PrincipalWShift.kernel Z M W ζ L H ξ w z‖ ≤
      C * (1 + |ξ.im|) ^ (-2 : ℝ) *
        (1 + |w.im|) ^ (-2 : ℝ) * (1 + |z.im|) ^ (-2 : ℝ)

structure WContourConditions (Z : ℝ) (M W ζ L R : ℂ → ℂ)
    (H : ℂ → ℂ → ℂ → ℂ) where
  U : Set ℂ
  C : ℝ
  C_nonneg : 0 ≤ C
  open_U : IsOpen U
  strip : comparisonClosedStrip (19 / 20) comparisonSigma₁ ⊆ U
  regularization : ∀ w ∈ U, w ≠ 1 → R w = (w - 1) * ζ w
  holomorphic : ∀ ξ z : ℂ, ξ.re = comparisonSigma₁ → z.re = comparisonZeta₁ →
    DifferentiableOn ℂ (fun w => PrincipalWShift.clearedKernel Z M W ζ L R H ξ w z) U
  decay : ∀ ξ w z : ℂ,
    ξ.re = comparisonSigma₁ → z.re = comparisonZeta₁ →
    w ∈ comparisonClosedStrip (19 / 20) comparisonSigma₁ → 1 ≤ |w.im| →
    ‖PrincipalWShift.kernel Z M W ζ L H ξ w z‖ ≤
      C * (1 + |ξ.im|) ^ (-2 : ℝ) *
        (1 + |z.im|) ^ (-2 : ℝ) * (1 + |w.im|) ^ (-2 : ℝ)
  endpoints : ∀ σw ∈ ({(19 / 20 : ℝ), comparisonSigma₁} : Set ℝ),
    Integrable (fun t : ℝ × ℝ × ℝ =>
      PrincipalWShift.kernel Z M W ζ L H
        ((comparisonSigma₁ : ℂ) + (t.1 : ℂ) * I)
        ((σw : ℂ) + (t.2.1 : ℂ) * I)
        ((comparisonZeta₁ : ℂ) + (t.2.2 : ℂ) * I))
  residue : Integrable (fun t : ℝ × ℝ =>
    PrincipalWShift.residueKernel Z M W ζ L H
      ((comparisonSigma₁ : ℂ) + (t.1 : ℂ) * I)
      ((comparisonZeta₁ : ℂ) + (t.2 : ℂ) * I))

end PrincipalZShift
end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Nonvanishing.Mellin.PrincipalContourRemainderDecomposition
section






namespace DedekindZetaZeroFree.PrincipalMellinComparison.PrincipalResidueInputs
noncomputable section

open MeasureTheory Complex

private lemma one_div_six_cast : ((((1 : ℝ) / 6 : ℝ)) : ℂ) = (1 / 6 : ℂ) := by norm_num

private theorem clearedKernel_at_pole
    (Z : ℝ) (hZ : 1 ≤ Z)
    (M W L R Hη : ℂ → ℂ) (H : ℂ → ℂ → ℂ → ℂ) (ξ : ℂ)
    (hcorrection : H ξ 1 (1 / 6) = Hη ξ) :
    PrincipalZShift.clearedKernel Z M W L R H ξ (1 / 6) =
      (R 1 / 6 * M (1 / 6) * W 1) * PrincipalZShift.transformKernel Z L Hη ξ := by
  have hpos : 0 < Z := by linarith
  have hpower : comparisonRealPower (comparisonX Z) (1 / 2 - (1 / 6 : ℂ)) *
      comparisonRealPower Z (ξ + 1 / 6 - 1) =
        comparisonRealPower Z (comparisonC ξ) := by
    unfold comparisonRealPower comparisonX comparisonC
    rw [Real.log_rpow hpos, Complex.ofReal_mul, ← Complex.exp_add]
    congr 1
    norm_num [comparisonA]
    ring
  unfold PrincipalZShift.clearedKernel PrincipalZShift.transformKernel
  rw [hcorrection, hpower]
  norm_num
  have hexp : ξ + (1 / 6 : ℂ) - 1 = ξ - 5 / 6 := by ring
  rw [hexp]
  ring

private theorem residueKernel_slice_integrable
    (Z : ℝ) (M W ζ L R Hη : ℂ → ℂ) (H : ℂ → ℂ → ℂ → ℂ)
    (hcontour : PrincipalZShift.ZContourConditions Z M W ζ L R Hη H)
    (ξ : ℂ) (hξ : ξ.re = comparisonSigma₁) {σz : ℝ}
    (hσz : σz ∈ ({PrincipalZShift.zLine, comparisonZeta₁} : Set ℝ)) :
    Integrable (fun t : ℝ =>
      PrincipalWShift.residueKernel Z M W ζ L H ξ ((σz : ℂ) + (t : ℂ) * I)) := by
  have hmem : σz ∈ Set.Icc PrincipalZShift.zLine comparisonZeta₁ := by
    rcases hσz with h | h
    · rw [h]; exact ⟨le_refl _, by norm_num [PrincipalZShift.zLine, comparisonZeta₁, comparisonDelta]⟩
    · rw [h]; exact ⟨by norm_num [PrincipalZShift.zLine, comparisonZeta₁, comparisonDelta], le_refl _⟩
  have hσp : σz ≠ (1 : ℝ) / 6 := by
    rcases hσz with h | h
    · rw [h]; norm_num [PrincipalZShift.zLine]
    · rw [h]; norm_num [comparisonZeta₁, comparisonDelta]
  have hline (t : ℝ) :
      ((σz : ℂ) + (t : ℂ) * I) ∈ comparisonClosedStrip PrincipalZShift.zLine comparisonZeta₁ := by
    show PrincipalZShift.zLine ≤ (((σz : ℂ) + (t : ℂ) * I)).re ∧
      (((σz : ℂ) + (t : ℂ) * I)).re ≤ comparisonZeta₁
    rw [show (((σz : ℂ) + (t : ℂ) * I)).re = σz by simp]
    exact hmem
  have hU (t : ℝ) : ((σz : ℂ) + (t : ℂ) * I) ∈ hcontour.U :=
    hcontour.strip (hline t)
  have hne (t : ℝ) : ((σz : ℂ) + (t : ℂ) * I) ≠ ((((1 : ℝ) / 6 : ℝ)) : ℂ) := by
    intro h
    exact hσp (by simpa using congrArg Complex.re h)
  have hne' (t : ℝ) : ((σz : ℂ) + (t : ℂ) * I) ≠ (1 / 6 : ℂ) := by
    rw [← one_div_six_cast]; exact hne t
  have hpt (t : ℝ) :
      PrincipalWShift.residueKernel Z M W ζ L H ξ ((σz : ℂ) + (t : ℂ) * I) =
        PrincipalZShift.clearedKernel Z M W L R H ξ ((σz : ℂ) + (t : ℂ) * I) /
          (((σz : ℂ) + (t : ℂ) * I) - 1 / 6) := by
    have h := PrincipalZShift.clearedKernel_off_pole Z M W ζ L R H ξ ((σz : ℂ) + (t : ℂ) * I) (hne' t)
      (hcontour.regularization _ (hU t) (hne' t))
    exact eq_div_of_mul_eq (sub_ne_zero.mpr (hne' t)) (by rw [h]; ring)
  have hcont : Continuous (fun t : ℝ =>
      PrincipalWShift.residueKernel Z M W ζ L H ξ ((σz : ℂ) + (t : ℂ) * I)) := by
    simp_rw [hpt]
    exact Continuous.div
      ((hcontour.holomorphic ξ hξ).continuousOn.comp_continuous (by fun_prop) hU)
      (by fun_prop) (fun t => sub_ne_zero.mpr (hne' t))
  refine ComparisonShiftProof.integrable_tail _ (hcontour.C * (1 + |ξ.im|) ^ (-2 : ℝ))
    hcont ?_
  intro t ht
  have him : (((σz : ℂ) + (t : ℂ) * I)).im = t := by simp
  have hd := hcontour.decay ξ ((σz : ℂ) + (t : ℂ) * I) hξ (hline t) (by rw [him]; exact ht)
  rw [him] at hd
  calc ‖PrincipalWShift.residueKernel Z M W ζ L H ξ ((σz : ℂ) + (t : ℂ) * I)‖
      ≤ hcontour.C * (1 + |ξ.im|) ^ (-2 : ℝ) * (1 + |t|) ^ (-2 : ℝ) := hd
    _ = (hcontour.C * (1 + |ξ.im|) ^ (-2 : ℝ)) * (1 + |t|) ^ (-2 : ℝ) := by ring

private theorem zShift_one
    (Z : ℝ) (hZ : 1 ≤ Z)
    (M W ζ L R Hη : ℂ → ℂ) (H : ℂ → ℂ → ℂ → ℂ)
    (hcorrection : ∀ ξ : ℂ, ξ.re = comparisonSigma₁ → H ξ 1 (1 / 6) = Hη ξ)
    (hcontour : PrincipalZShift.ZContourConditions Z M W ζ L R Hη H)
    (ξ : ℂ) (hξ : ξ.re = comparisonSigma₁) :
    comparisonVerticalIntegral comparisonZeta₁
        (PrincipalWShift.residueKernel Z M W ζ L H ξ) =
      comparisonVerticalIntegral PrincipalZShift.zLine
        (PrincipalWShift.residueKernel Z M W ζ L H ξ) +
        (R 1 / 6 * M (1 / 6) * W 1) * PrincipalZShift.transformKernel Z L Hη ξ := by
  have hap : PrincipalZShift.zLine < (1 : ℝ) / 6 := by norm_num [PrincipalZShift.zLine]
  have hpb : (1 : ℝ) / 6 < comparisonZeta₁ := by norm_num [comparisonZeta₁, comparisonDelta]
  have hle : PrincipalZShift.zLine ≤ comparisonZeta₁ := hap.le.trans hpb.le
  have hA : DifferentiableOn ℂ (fun z => PrincipalZShift.clearedKernel Z M W L R H ξ z)
      {z : ℂ | PrincipalZShift.zLine ≤ z.re ∧ z.re ≤ comparisonZeta₁} :=
    (hcontour.holomorphic ξ hξ).mono hcontour.strip
  have hF : ∀ z : ℂ, PrincipalZShift.zLine ≤ z.re → z.re ≤ comparisonZeta₁ →
      z ≠ ((((1 : ℝ) / 6 : ℝ)) : ℂ) →
      PrincipalWShift.residueKernel Z M W ζ L H ξ z =
        PrincipalZShift.clearedKernel Z M W L R H ξ z / (z - ((((1 : ℝ) / 6 : ℝ)) : ℂ)) := by
    intro z h1 h2 hz
    have hz' : z ≠ (1 / 6 : ℂ) := by rw [← one_div_six_cast]; exact hz
    have hzU : z ∈ hcontour.U := hcontour.strip ⟨h1, h2⟩
    have h := PrincipalZShift.clearedKernel_off_pole Z M W ζ L R H ξ z hz'
      (hcontour.regularization z hzU hz')
    rw [← one_div_six_cast] at h
    exact eq_div_of_mul_eq (sub_ne_zero.mpr hz) (by rw [h]; ring)
  have ha : Integrable (fun t : ℝ =>
      PrincipalWShift.residueKernel Z M W ζ L H ξ ((PrincipalZShift.zLine : ℂ) + (t : ℂ) * I)) :=
    residueKernel_slice_integrable Z M W ζ L R Hη H hcontour ξ hξ (by simp)
  have hb : Integrable (fun t : ℝ =>
      PrincipalWShift.residueKernel Z M W ζ L H ξ ((comparisonZeta₁ : ℂ) + (t : ℂ) * I)) :=
    residueKernel_slice_integrable Z M W ζ L R Hη H hcontour ξ hξ (by simp)
  have hbound : ∀ x ∈ Set.Icc PrincipalZShift.zLine comparisonZeta₁, ∀ y : ℝ, 1 ≤ |y| →
      ‖PrincipalWShift.residueKernel Z M W ζ L H ξ ((x : ℂ) + y * I)‖ ≤
        (hcontour.C * (1 + |ξ.im|) ^ (-2 : ℝ)) * (1 + |y|) ^ (-2 : ℝ) := by
    intro x hx y hy
    have hstrip : ((x : ℂ) + y * I) ∈ comparisonClosedStrip PrincipalZShift.zLine comparisonZeta₁ := by
      show PrincipalZShift.zLine ≤ (((x : ℂ) + y * I)).re ∧ (((x : ℂ) + y * I)).re ≤ comparisonZeta₁
      rw [show (((x : ℂ) + y * I)).re = x by simp]
      exact hx
    have him : (((x : ℂ) + y * I)).im = y := by simp
    have hd := hcontour.decay ξ ((x : ℂ) + y * I) hξ hstrip (by rw [him]; exact hy)
    rw [him] at hd
    calc ‖PrincipalWShift.residueKernel Z M W ζ L H ξ ((x : ℂ) + y * I)‖
        ≤ hcontour.C * (1 + |ξ.im|) ^ (-2 : ℝ) * (1 + |y|) ^ (-2 : ℝ) := hd
      _ = (hcontour.C * (1 + |ξ.im|) ^ (-2 : ℝ)) * (1 + |y|) ^ (-2 : ℝ) := by ring
  have hbot : Filter.Tendsto (fun T : ℝ => ∫ x : ℝ in PrincipalZShift.zLine..comparisonZeta₁,
      PrincipalWShift.residueKernel Z M W ζ L H ξ ((x : ℂ) + (-T) * I)) Filter.atTop (nhds 0) := by
    simpa using ComparisonShiftProof.horizontal_decay_limit
      (PrincipalWShift.residueKernel Z M W ζ L H ξ) PrincipalZShift.zLine comparisonZeta₁
      (hcontour.C * (1 + |ξ.im|) ^ (-2 : ℝ)) (-1) hle (by norm_num) hbound
  have htop : Filter.Tendsto (fun T : ℝ => ∫ x : ℝ in PrincipalZShift.zLine..comparisonZeta₁,
      PrincipalWShift.residueKernel Z M W ζ L H ξ ((x : ℂ) + T * I)) Filter.atTop (nhds 0) := by
    simpa using ComparisonShiftProof.horizontal_decay_limit
      (PrincipalWShift.residueKernel Z M W ζ L H ξ) PrincipalZShift.zLine comparisonZeta₁
      (hcontour.C * (1 + |ξ.im|) ^ (-2 : ℝ)) 1 hle (by norm_num) hbound
  have h := ComparisonShiftProof.simple_pole_of_boundary_control
    (fun z => PrincipalZShift.clearedKernel Z M W L R H ξ z)
    (PrincipalWShift.residueKernel Z M W ζ L H ξ)
    hap hpb hA hF ha hb hbot htop
  rw [h, one_div_six_cast,
    clearedKernel_at_pole Z hZ M W L R Hη H ξ (hcorrection ξ hξ)]

private theorem doubleVerticalIntegral_z_shift
    (Z : ℝ) (hZ : 1 ≤ Z) (M W ζ L R Hη : ℂ → ℂ) (H : ℂ → ℂ → ℂ → ℂ)
    (hcorrection : ∀ ξ : ℂ, ξ.re = comparisonSigma₁ → H ξ 1 (1 / 6) = Hη ξ)
    (hcontour : PrincipalZShift.ZContourConditions Z M W ζ L R Hη H) :
    PrincipalWShift.doubleVerticalIntegral comparisonSigma₁ comparisonZeta₁
        (PrincipalWShift.residueKernel Z M W ζ L H) =
      (R 1 / 6 * M (1 / 6) * W 1) *
        comparisonVerticalIntegral comparisonSigma₁ (PrincipalZShift.transformKernel Z L Hη) +
      PrincipalWShift.doubleVerticalIntegral comparisonSigma₁ PrincipalZShift.zLine
        (PrincipalWShift.residueKernel Z M W ζ L H) := by
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hJζ : Integrable (fun q : ℝ × ℝ => PrincipalWShift.residueKernel Z M W ζ L H
      ((comparisonSigma₁ : ℂ) + (q.1 : ℂ) * I) ((comparisonZeta₁ : ℂ) + (q.2 : ℂ) * I)) :=
    hcontour.endpoints comparisonZeta₁ (by simp)
  have hJz : Integrable (fun q : ℝ × ℝ => PrincipalWShift.residueKernel Z M W ζ L H
      ((comparisonSigma₁ : ℂ) + (q.1 : ℂ) * I) ((PrincipalZShift.zLine : ℂ) + (q.2 : ℂ) * I)) :=
    hcontour.endpoints PrincipalZShift.zLine (by simp)
  have hinner (t1 : ℝ) :
      (∫ t2 : ℝ, (PrincipalWShift.residueKernel Z M W ζ L H
          ((comparisonSigma₁ : ℂ) + (t1 : ℂ) * I) ((comparisonZeta₁ : ℂ) + (t2 : ℂ) * I) -
        PrincipalWShift.residueKernel Z M W ζ L H
          ((comparisonSigma₁ : ℂ) + (t1 : ℂ) * I) ((PrincipalZShift.zLine : ℂ) + (t2 : ℂ) * I))) =
      (2 * (Real.pi : ℂ)) * ((R 1 / 6 * M (1 / 6) * W 1) *
        PrincipalZShift.transformKernel Z L Hη ((comparisonSigma₁ : ℂ) + (t1 : ℂ) * I)) := by
    have hξre : (((comparisonSigma₁ : ℂ) + (t1 : ℂ) * I)).re = comparisonSigma₁ := by simp
    rw [MeasureTheory.integral_sub
      (residueKernel_slice_integrable Z M W ζ L R Hη H hcontour _ hξre (by simp))
      (residueKernel_slice_integrable Z M W ζ L R Hη H hcontour _ hξre (by simp))]
    have e1 : (∫ t2 : ℝ, PrincipalWShift.residueKernel Z M W ζ L H
          ((comparisonSigma₁ : ℂ) + (t1 : ℂ) * I) ((comparisonZeta₁ : ℂ) + (t2 : ℂ) * I)) =
        (2 * (Real.pi : ℂ)) * comparisonVerticalIntegral comparisonZeta₁
          (PrincipalWShift.residueKernel Z M W ζ L H
            ((comparisonSigma₁ : ℂ) + (t1 : ℂ) * I)) := by
      unfold comparisonVerticalIntegral
      rw [← mul_assoc, mul_inv_cancel₀ h2pi, one_mul]
    have e2 : (∫ t2 : ℝ, PrincipalWShift.residueKernel Z M W ζ L H
          ((comparisonSigma₁ : ℂ) + (t1 : ℂ) * I) ((PrincipalZShift.zLine : ℂ) + (t2 : ℂ) * I)) =
        (2 * (Real.pi : ℂ)) * comparisonVerticalIntegral PrincipalZShift.zLine
          (PrincipalWShift.residueKernel Z M W ζ L H
            ((comparisonSigma₁ : ℂ) + (t1 : ℂ) * I)) := by
      unfold comparisonVerticalIntegral
      rw [← mul_assoc, mul_inv_cancel₀ h2pi, one_mul]
    rw [e1, e2, zShift_one Z hZ M W ζ L R Hη H hcorrection hcontour _ hξre]
    ring
  have hkey : (∫ q : ℝ × ℝ, PrincipalWShift.residueKernel Z M W ζ L H
        ((comparisonSigma₁ : ℂ) + (q.1 : ℂ) * I) ((comparisonZeta₁ : ℂ) + (q.2 : ℂ) * I)) -
      (∫ q : ℝ × ℝ, PrincipalWShift.residueKernel Z M W ζ L H
        ((comparisonSigma₁ : ℂ) + (q.1 : ℂ) * I) ((PrincipalZShift.zLine : ℂ) + (q.2 : ℂ) * I)) =
      (2 * (Real.pi : ℂ)) ^ 2 * ((R 1 / 6 * M (1 / 6) * W 1) *
        comparisonVerticalIntegral comparisonSigma₁ (PrincipalZShift.transformKernel Z L Hη)) := by
    rw [← MeasureTheory.integral_sub hJζ hJz]
    rw [MeasureTheory.Measure.volume_eq_prod ℝ ℝ]
    rw [MeasureTheory.integral_prod
      (fun q : ℝ × ℝ => PrincipalWShift.residueKernel Z M W ζ L H
        ((comparisonSigma₁ : ℂ) + (q.1 : ℂ) * I) ((comparisonZeta₁ : ℂ) + (q.2 : ℂ) * I) -
        PrincipalWShift.residueKernel Z M W ζ L H
        ((comparisonSigma₁ : ℂ) + (q.1 : ℂ) * I) ((PrincipalZShift.zLine : ℂ) + (q.2 : ℂ) * I))
      (hJζ.sub hJz)]
    have hfun : (fun t1 : ℝ => ∫ t2 : ℝ, (PrincipalWShift.residueKernel Z M W ζ L H
          ((comparisonSigma₁ : ℂ) + (t1 : ℂ) * I) ((comparisonZeta₁ : ℂ) + (t2 : ℂ) * I) -
        PrincipalWShift.residueKernel Z M W ζ L H
          ((comparisonSigma₁ : ℂ) + (t1 : ℂ) * I) ((PrincipalZShift.zLine : ℂ) + (t2 : ℂ) * I))) =
      (fun t1 : ℝ => (2 * (Real.pi : ℂ)) * ((R 1 / 6 * M (1 / 6) * W 1) *
        PrincipalZShift.transformKernel Z L Hη ((comparisonSigma₁ : ℂ) + (t1 : ℂ) * I))) := by
      funext t1
      exact hinner t1
    rw [hfun, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    have e3 : (∫ t : ℝ, PrincipalZShift.transformKernel Z L Hη
          ((comparisonSigma₁ : ℂ) + (t : ℂ) * I)) =
        (2 * (Real.pi : ℂ)) * comparisonVerticalIntegral comparisonSigma₁
          (PrincipalZShift.transformKernel Z L Hη) := by
      unfold comparisonVerticalIntegral
      rw [← mul_assoc, mul_inv_cancel₀ h2pi, one_mul]
    rw [e3]
    ring
  have hJrel : (∫ q : ℝ × ℝ, PrincipalWShift.residueKernel Z M W ζ L H
        ((comparisonSigma₁ : ℂ) + (q.1 : ℂ) * I) ((comparisonZeta₁ : ℂ) + (q.2 : ℂ) * I)) =
      (∫ q : ℝ × ℝ, PrincipalWShift.residueKernel Z M W ζ L H
        ((comparisonSigma₁ : ℂ) + (q.1 : ℂ) * I) ((PrincipalZShift.zLine : ℂ) + (q.2 : ℂ) * I)) +
      (2 * (Real.pi : ℂ)) ^ 2 * ((R 1 / 6 * M (1 / 6) * W 1) *
        comparisonVerticalIntegral comparisonSigma₁ (PrincipalZShift.transformKernel Z L Hη)) := by
    rw [← hkey]
    ring
  unfold PrincipalWShift.doubleVerticalIntegral
  rw [hJrel, mul_add]
  rw [show (2 * (Real.pi : ℂ))⁻¹ ^ 2 * ((2 * (Real.pi : ℂ)) ^ 2 *
        ((R 1 / 6 * M (1 / 6) * W 1) *
          comparisonVerticalIntegral comparisonSigma₁ (PrincipalZShift.transformKernel Z L Hη))) =
      (R 1 / 6 * M (1 / 6) * W 1) *
        comparisonVerticalIntegral comparisonSigma₁ (PrincipalZShift.transformKernel Z L Hη) by
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ h2pi, one_pow, one_mul]]
  ring

private theorem numerator_pole
    (Z : ℝ) (hZ : 1 ≤ Z)
    (M W ζ L R Hη : ℂ → ℂ) (H : ℂ → ℂ → ℂ → ℂ)
    (hcorrection : ∀ ξ : ℂ, ξ.re = comparisonSigma₁ → H ξ 1 (1 / 6) = Hη ξ)
    (hcontour : PrincipalZShift.ZContourConditions Z M W ζ L R Hη H) :
    R 1 * PrincipalWShift.doubleVerticalIntegral comparisonSigma₁ comparisonZeta₁
        (PrincipalWShift.residueKernel Z M W ζ L H) =
      PrincipalZShift.c₀ (R 1) M W * comparisonVerticalIntegral comparisonSigma₁
        (PrincipalZShift.transformKernel Z L Hη) +
      PrincipalZShift.Rz Z (R 1) M W ζ L H := by
  rw [doubleVerticalIntegral_z_shift Z hZ M W ζ L R Hη H hcorrection hcontour]
  unfold PrincipalZShift.c₀ PrincipalZShift.Rz
  ring

theorem decomposition_of_local_correction
    (Z : ℝ) (hZ : 1 ≤ Z)
    (M W ζ L R Hη : ℂ → ℂ) (H : ℂ → ℂ → ℂ → ℂ)
    (hcorrection : ∀ ξ : ℂ, ξ.re = comparisonSigma₁ → H ξ 1 (1 / 6) = Hη ξ)
    (hinitial : PrincipalZShift.InitialContourConditions Z M W ζ L H)
    (hw : PrincipalZShift.WContourConditions Z M W ζ L R H)
    (hz : PrincipalZShift.ZContourConditions Z M W ζ L R Hη H)
    (hxi : PrincipalZShift.XiContourConditions Z L Hη) :
    PrincipalWShift.J Z M W ζ L H 4 4 2 =
      PrincipalZShift.c₀ (R 1) M W * PrincipalZShift.f Z L Hη +
        PrincipalZShift.Rw Z M W ζ L H +
        PrincipalZShift.Rz Z (R 1) M W ζ L H := by
  have hi := PrincipalWShift.initial_corridor Z hZ M W ζ L H
    hinitial.U hinitial.C hinitial.C_nonneg hinitial.open_U hinitial.corridor
    hinitial.holomorphic_xi hinitial.holomorphic_w hinitial.holomorphic_z hinitial.decay
  have hw' := PrincipalWShift.numerator_pole Z hZ M W ζ L R H
    hw.U hw.C hw.C_nonneg hw.open_U hw.strip hw.regularization
    hw.holomorphic hw.decay hw.endpoints hw.residue
  have hz' := numerator_pole Z hZ M W ζ L R Hη H hcorrection hz
  have hx' := (PrincipalZShift.xi_shift Z L Hη hxi).2.2
  rw [hi, hw', hz', hx']
  unfold PrincipalZShift.Rw
  ring

end
end DedekindZetaZeroFree.PrincipalMellinComparison.PrincipalResidueInputs

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.AnnularWeightsAndCancellingProfiles
section







section
namespace DedekindZetaZeroFree
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace RadialCancellingProfile
 def bump : ContDiffBump (9 / 4 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
 def phi (z : ℂ) : ℂ := (bump (Complex.normSq z) : ℂ)
private theorem phi_smooth : ContDiff ℝ (⊤ : ℕ∞) phi := by
  apply Complex.ofRealCLM.contDiff.comp
  apply bump.contDiff.comp
  change ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ => z.re * z.re + z.im * z.im)
  exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
    (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
private theorem phi_annulus : tsupport phi ⊆ {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} := by
  apply closure_minimal
  · intro z hz
    have hb : bump (Complex.normSq z) ≠ 0 := by simpa [Function.mem_support, phi] using hz
    have hb' := (bump.support_eq ▸ hb : Complex.normSq z ∈ Metric.ball (9 / 4 : ℝ) 1)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hb'
    rw [Complex.normSq_eq_norm_sq] at hb'
    dsimp [bump] at hb'
    have hn := norm_nonneg z
    constructor <;> nlinarith
  · exact isClosed_le continuous_const continuous_norm |>.inter
      (isClosed_le continuous_norm continuous_const)
private theorem phi_annular : IsComplexAnnular phi := by
  refine ⟨phi_smooth, ?_, 1, 2, by norm_num, by norm_num, phi_annulus⟩
  apply IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) 2) isClosed_closure
  intro z hz
  simpa using (phi_annulus hz).2
private theorem phi_radial (z w : ℂ) (h : ‖z‖ = ‖w‖) : phi z = phi w := by
  simp [phi, Complex.normSq_eq_norm_sq, h]
private theorem phi_mellin_ne : complexNormMellin phi (5 / 6) ≠ 0 := by
  let w : ℂ → ℝ := fun z => (max (‖z‖ ^ 2) 1) ^ (-1 / 6 : ℝ)
  have hw : Continuous w := by
    apply Continuous.rpow_const ((continuous_norm.pow 2).max continuous_const)
    intro z
    left
    exact ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right _ _))
  let g : ℂ → ℝ := fun z => (phi z).re * w z
  have hc : Continuous g := (Complex.reCLM.continuous.comp phi_smooth.continuous).mul hw
  have hk : HasCompactSupport g := phi_annular.2.1.comp_left (g := Complex.reCLM) (by simp) |>.mul_right
  have hp : 0 < ∫ z : ℂ, g z := by
    apply hc.integral_pos_of_hasCompactSupport_nonneg_nonzero hk
    · intro z; exact mul_nonneg bump.nonneg (Real.rpow_nonneg (le_max_right _ _ |>.trans' (by norm_num)) _)
    · show g ((3 / 2 : ℝ) : ℂ) ≠ 0
      have hb : bump (Complex.normSq ((3 / 2 : ℝ) : ℂ)) = 1 := by
        apply bump.one_of_mem_closedBall
        norm_num [bump, Complex.normSq_apply, Metric.mem_closedBall, Real.dist_eq]
      dsimp [g, phi, w]
      rw [hb]
      simp only [Complex.ofReal_re, one_mul]
      exact (Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right _ _)) _).ne'
  have he : complexNormMellinIntegrand phi (5 / 6) = fun z => (g z : ℂ) := by
    funext z
    by_cases hz : phi z = 0
    · simp [complexNormMellinIntegrand, hz, g]
    · have ha := (phi_annulus (subset_tsupport phi hz)).1
      have hz0 : z ≠ 0 := by intro h; have := ha; norm_num [h] at this
      have hsq : 1 ≤ ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      simp [complexNormMellinIntegrand, hz0, g, w, max_eq_left hsq, phi]
      norm_num
  rw [complexNormMellin, he]
  change (Real.pi : ℂ)⁻¹ * (∫ x : ℂ, (g x : ℂ)) ≠ 0
  rw [integral_complex_ofReal]
  exact mul_ne_zero (inv_ne_zero (by exact_mod_cast Real.pi_ne_zero))
    (by exact_mod_cast hp.ne')
 def dil (z : ℂ) : ℂ := phi ((1 / 2 : ℝ) • z)
private theorem dil_annular : IsComplexAnnular dil := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) dil := phi_smooth.comp (contDiff_id.const_smul (1 / 2 : ℝ))
  have ha : tsupport dil ⊆ {z : ℂ | 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 4} := by
    apply closure_minimal
    · intro z hz
      have h := phi_annulus (subset_tsupport phi (by simpa [Function.mem_support, dil] using hz))
      norm_num [norm_smul, Real.norm_eq_abs] at h
      constructor <;> linarith [h.1, h.2]
    · exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  refine ⟨hs, ?_, 2, 4, by norm_num, by norm_num, ha⟩
  apply IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) 4) isClosed_closure
  intro z hz
  simpa using (ha hz).2
 def f (z : ℂ) : ℂ := phi z - (1 / 4 : ℂ) * dil z
private theorem f_annular : IsComplexAnnular f := by
  refine ⟨phi_smooth.sub (contDiff_const.mul dil_annular.1),
    phi_annular.2.1.sub (dil_annular.2.1.mul_left), 1, 4, by norm_num, by norm_num, ?_⟩
  apply closure_minimal
  · intro z hz
    have hn : phi z ≠ 0 ∨ dil z ≠ 0 := by
      by_contra h
      simp only [not_or, not_not] at h
      simp [Function.mem_support, f, h.1, h.2] at hz
    rcases hn with h | h
    · have h := phi_annulus (subset_tsupport phi h)
      exact ⟨h.1, h.2.trans (by norm_num)⟩
    · have h' := phi_annulus (subset_tsupport phi h)
      norm_num [norm_smul, Real.norm_eq_abs] at h'
      constructor <;> linarith [h'.1, h'.2]
  · exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
private theorem f_integral_zero : (∫ z : ℂ, f z) = 0 := by
  have hi : Integrable phi volume := phi_smooth.continuous.integrable_of_hasCompactSupport phi_annular.2.1
  have hj : Integrable dil volume := dil_annular.1.continuous.integrable_of_hasCompactSupport dil_annular.2.1
  change (∫ z : ℂ, phi z - (1 / 4 : ℂ) * dil z) = 0
  rw [integral_sub hi (hj.const_mul _), integral_const_mul]
  have he : (∫ z : ℂ, dil z) = (4 : ℂ) * ∫ z : ℂ, phi z := by
    have h := Measure.integral_comp_smul volume phi (1 / 2 : ℝ)
    norm_num [dil, Complex.finrank_real_complex, Complex.real_smul] at h ⊢
    exact h
  rw [he]
  ring
private theorem dil_mellin : complexNormMellin dil (5 / 6) =
    ((2 : ℝ) ^ (5 / 3 : ℝ) : ℝ) * complexNormMellin phi (5 / 6) := by
  have he : complexNormMellinIntegrand dil (5 / 6) = fun z =>
      (((2 : ℝ) ^ (-1 / 3 : ℝ) : ℝ) : ℂ) * complexNormMellinIntegrand phi (5 / 6) ((1 / 2 : ℝ) • z) := by
    funext z
    by_cases hz : z = 0
    · simp [complexNormMellinIntegrand, hz]
    have hz' : (1 / 2 : ℝ) • z ≠ 0 := smul_ne_zero (by norm_num) hz
    simp only [complexNormMellinIntegrand, if_neg hz, if_neg hz', dil]
    norm_num only [norm_smul, Real.norm_eq_abs, abs_div, abs_one, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [mul_pow, Real.mul_rpow (by positivity) (sq_nonneg _)]
    have hp : ((1 / 2 : ℝ) ^ 2) ^ ((5 / 6 : ℝ) - 1) = 2 ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
      congr 1
      norm_num
    convert_to phi ((1 / 2 : ℝ) • z) * ↑((‖z‖ ^ 2) ^ (-(1 / 6 : ℝ))) =
      ↑((2 : ℝ) ^ (-1 / 3 : ℝ)) * (phi ((1 / 2 : ℝ) • z) *
        ↑(((1 / 2 : ℝ) ^ 2) ^ (-(1 / 6 : ℝ)) * ((‖z‖ ^ 2) ^ (-(1 / 6 : ℝ))))) using 1 <;> norm_num
    have hp' : (1 / 4 : ℝ) ^ (-(1 / 6 : ℝ)) = 2 ^ (1 / 3 : ℝ) := by
      convert hp using 1 <;> norm_num
    rw [hp']
    have hh : (2 : ℝ) ^ (-1 / 3 : ℝ) * 2 ^ (1 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add (by positivity)]
      norm_num
    have hh' : (((2 : ℝ) ^ (-1 / 3 : ℝ) : ℝ) : ℂ) * (((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) = 1 := by exact_mod_cast hh
    simp only [Complex.real_smul] at *
    norm_num at hh'
    linear_combination -(phi ((1 / 2 : ℂ) * z) * ↑((‖z‖ ^ 2) ^ (-(1 / 6 : ℝ)))) * hh'
  rw [complexNormMellin, he, integral_const_mul]
  have hd := Measure.integral_comp_smul volume (complexNormMellinIntegrand phi (5 / 6)) (1 / 2 : ℝ)
  simp only [Complex.finrank_real_complex] at hd
  norm_num only [one_div, inv_pow, inv_inv, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2), Complex.real_smul] at hd
  change (Real.pi : ℂ)⁻¹ * ((((2 : ℝ) ^ (-1 / 3 : ℝ) : ℝ) : ℂ) * ∫ a : ℂ, complexNormMellinIntegrand phi (5 / 6) ((1 / 2 : ℝ) • a)) = _
  simp only [Complex.real_smul]
  rw [hd]
  have hp : (2 : ℝ) ^ (-1 / 3 : ℝ) * 4 = 2 ^ (5 / 3 : ℝ) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_add (by positivity)]
    congr 1
    norm_num
  have hp' : (((2 : ℝ) ^ (-1 / 3 : ℝ) : ℝ) : ℂ) * 4 = (((2 : ℝ) ^ (5 / 3 : ℝ) : ℝ) : ℂ) := by exact_mod_cast hp
  unfold complexNormMellin
  push_cast
  linear_combination (Real.pi : ℂ)⁻¹ * (∫ x : ℂ, complexNormMellinIntegrand phi (5 / 6) x) * hp'
private theorem f_mellin_ne : complexNormMellin f (5 / 6) ≠ 0 := by
  have hi := complexAnnular_normMellin_integrable phi phi_annular (1 / 6) (by norm_num) (by norm_num)
  have hj := complexAnnular_normMellin_integrable dil dil_annular (1 / 6) (by norm_num) (by norm_num)
  norm_num at hi hj
  have he : complexNormMellin f (5 / 6) = complexNormMellin phi (5 / 6) -
      (1 / 4 : ℂ) * complexNormMellin dil (5 / 6) := by
    have he' : complexNormMellinIntegrand f (5 / 6) = fun z =>
        complexNormMellinIntegrand phi (5 / 6) z - (1 / 4 : ℂ) * complexNormMellinIntegrand dil (5 / 6) z := by
      funext z
      by_cases hz : z = 0
      · simp [complexNormMellinIntegrand, hz]
      · simp only [complexNormMellinIntegrand, if_neg hz, f]
        ring
    rw [complexNormMellin, he', integral_sub hi (hj.const_mul _), integral_const_mul]
    unfold complexNormMellin
    ring
  rw [he, dil_mellin]
  have hlt : (2 : ℝ) ^ (5 / 3 : ℝ) < 4 := by
    calc
      _ < (2 : ℝ) ^ (2 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
      _ = 4 := by norm_num
  have hn : (1 : ℂ) - (1 / 4 : ℂ) * (((2 : ℝ) ^ (5 / 3 : ℝ) : ℝ) : ℂ) ≠ 0 := by
    have h : (1 : ℝ) - (1 / 4 : ℝ) * (2 : ℝ) ^ (5 / 3 : ℝ) ≠ 0 := by linarith
    have hc : ((1 - (1 / 4 : ℝ) * (2 : ℝ) ^ (5 / 3 : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h
    push_cast at hc
    norm_num at hc ⊢
    exact hc
  rw [show complexNormMellin phi (5 / 6) -
    (1 / 4 : ℂ) * (↑((2 : ℝ) ^ (5 / 3 : ℝ)) * complexNormMellin phi (5 / 6)) =
    (1 - (1 / 4 : ℂ) * ↑((2 : ℝ) ^ (5 / 3 : ℝ))) * complexNormMellin phi (5 / 6) by ring]
  exact mul_ne_zero hn phi_mellin_ne
private theorem profile_exists : ∃ f : ℂ → ℂ, IsComplexAnnular f ∧
    (∀ z w : ℂ, ‖z‖ = ‖w‖ → f z = f w) ∧
    (∫ z : ℂ, f z) = 0 ∧ complexNormMellin (complexTraceFourier f) (1 / 6 : ℝ) ≠ 0 := by
  refine ⟨f, f_annular, ?_, f_integral_zero, ?_⟩
  · intro z w h
    dsimp [f, dil]
    rw [phi_radial z w h]
    congr 2
    apply phi_radial
    simp [norm_mul, h]
  · rw [complexTraceFourier_normMellin f f_annular (1 / 6) (by norm_num) (by norm_num)]
    convert mul_ne_zero (complexGamma_ratio_ne_zero (1 / 6) (by norm_num) (by norm_num)) f_mellin_ne using 1 <;> norm_num
end RadialCancellingProfile

 def radialBumpProfile : ContDiffBump (3 / 2 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

theorem exists_radial_complex_cancelling_profile :
    ∃ f : ℂ → ℂ, IsComplexAnnular f ∧
      (∀ z w : ℂ, ‖z‖ = ‖w‖ → f z = f w) ∧
      (∫ z : ℂ, f z ∂(volume : Measure ℂ)) = 0 ∧
      complexNormMellin (complexTraceFourier f) (1 / 6 : ℝ) ≠ 0 := by
  exact RadialCancellingProfile.profile_exists

end
end DedekindZetaZeroFree

end

section

namespace DedekindZetaZeroFree.ProbeAnnularTensorWeights
noncomputable section
open scoped Classical NumberField
open NumberField IsDedekindDomain MeasureTheory

variable (F : Type) [Field F] [NumberField F]
variable (S : Finset (HeightOneSpectrum (𝓞 F)))

structure AnnularCoordinates where
  fReal : (v : {v : InfinitePlace F // v.IsReal}) → ℝ → ℂ
  fComplex : (v : {v : InfinitePlace F // v.IsComplex}) → ℂ → ℂ
  fFinite : (v : ↥S) → v.val.adicCompletion F → ℂ
  real_regular : ∀ v, ContDiff ℝ (⊤ : ℕ∞) (fReal v) ∧
    HasCompactSupport (fReal v) ∧ (0 : ℝ) ∉ tsupport (fReal v)
  complex_regular : ∀ v, ContDiff ℝ (⊤ : ℕ∞) (fComplex v) ∧
    HasCompactSupport (fComplex v) ∧ (0 : ℂ) ∉ tsupport (fComplex v) ∧
    ∀ z w, ‖z‖ = ‖w‖ → fComplex v z = fComplex v w
  finite_regular : ∀ v, IsLocallyConstant (fFinite v) ∧
    HasCompactSupport (fFinite v) ∧
    (0 : v.val.adicCompletion F) ∉ tsupport (fFinite v)

def tensor (c : AnnularCoordinates F S) (x : SLocalProduct F S) : ℂ :=
  (∏ v, c.fReal v ((InfiniteAdeleRing.ringEquiv_mixedSpace F x.1).1 v)) *
    (∏ v, c.fComplex v ((InfiniteAdeleRing.ringEquiv_mixedSpace F x.1).2 v)) *
    ∏ v : ↥S, c.fFinite v (x.2 v)

def modulus (y : (SLocalProduct F S)ˣ) : ℝ :=
  (∏ v : InfinitePlace F, ‖(y.val.1 v)‖ ^ (2 : ℕ)) *
    ∏ v : ↥S, ‖y.val.2 v‖

def fourierMellin (e : (v : ↥S) → AddChar (v.val.adicCompletion F) Circle)
    (μ : @Measure (SLocalProduct F S) (borel _))
    (ν : @Measure (SLocalProduct F S)ˣ
      (@Units.instMeasurableSpace (SLocalProduct F S) _ (borel _)))
    (W : SLocalProduct F S → ℂ) (z : ℂ) : ℂ :=
  ∫ y, (∫ x, W x * ProbeAdditive.phase F S e (-x * y.val) ∂μ) *
    (modulus F S y : ℂ) ^ z ∂ν

theorem complex_profile_ne_zero (f : ℂ → ℂ)
    (hm : complexNormMellin (complexTraceFourier f) (1 / 6 : ℝ) ≠ 0) : f ≠ 0 := by
  intro h
  subst f
  apply hm
  simp [complexNormMellin, complexNormMellinIntegrand, complexTraceFourier]

theorem arithmetic_complex_place (A : SArithmeticData F) :
    Nonempty {v : InfinitePlace F // v.IsComplex} := by
  exact ⟨⟨Classical.arbitrary (InfinitePlace F), A.infinite_isComplex _⟩⟩

def shellCoordinates (A : SArithmeticData F) (f : ℂ → ℂ) (hf : IsComplexAnnular f)
    (hrad : ∀ z w : ℂ, ‖z‖ = ‖w‖ → f z = f w) : AnnularCoordinates F A.Sf where
  fReal := fun _ _ => 0
  fComplex := fun _ => f
  fFinite := fun v => TateFiniteShell.annularTest F v.val
  real_regular := fun v => False.elim
    ((InfinitePlace.not_isReal_iff_isComplex.mpr (A.infinite_isComplex v.1)) v.2)
  complex_regular := fun _ => ⟨hf.1, hf.2.1,
    TateTensorProfile.complexAnnular_zero_not_tsupport f hf, hrad⟩
  finite_regular := fun v => by
    have hs := TateFiniteShell.annularTest_mem_localSchwartz F v.val
    refine ⟨hs.1, hs.2, ?_⟩
    let U := TateFiniteShell.unitShell F v.val
    have hU : IsClosed U :=
      (isCompact_finiteCompletionBall F v.val 0).isClosed.inter
        (isOpen_finiteCompletionBall F v.val 1).isClosed_compl
    have ht : tsupport (TateFiniteShell.annularTest F v.val) ⊆ U := by
      apply closure_minimal _ hU
      intro x hx
      by_contra h
      exact hx (by simp [TateFiniteShell.annularTest, U, h])
    intro h
    have := (TateFiniteShell.mem_unitShell_iff F v.val 0).mp (ht h)
    simpa using this

theorem shellCoordinates_tensor_eq (A : SArithmeticData F) (f : ℂ → ℂ)
    (hf : IsComplexAnnular f) (hrad : ∀ z w : ℂ, ‖z‖ = ‖w‖ → f z = f w)
    [NumberField.IsTotallyComplex F] :
    tensor F A.Sf (shellCoordinates F A f hf hrad) =
      TateTensorProfile.coordinateTensor F A.Sf (fun _ => f) := by
  haveI : IsEmpty {v : InfinitePlace F // v.IsReal} :=
    ⟨fun v => (InfinitePlace.not_isReal_iff_isComplex.mpr (A.infinite_isComplex v.1)) v.2⟩
  funext x
  simp [tensor, shellCoordinates, TateTensorProfile.coordinateTensor,
    TateTensorProfile.archTensor, PoissonArch.infiniteAdeleToSpace_coordinates]

theorem shellCoordinates_canonical_pairings (A : SArithmeticData F)
    (f : ℂ → ℂ) (hf : IsComplexAnnular f)
    (hrad : ∀ z w : ℂ, ‖z‖ = ‖w‖ → f z = f w)
    (hcancel : (∫ z : ℂ, f z) = 0)
    (hmoment : complexNormMellin (complexTraceFourier f) (1 / 6 : ℝ) ≠ 0)
    [NumberField.IsTotallyComplex F] :
    (∫ x, tensor F A.Sf (shellCoordinates F A f hf hrad) x
      ∂TateTensorProfile.additiveMeasure F A.Sf) = 0 ∧
    tensor F A.Sf (shellCoordinates F A f hf hrad) ≠ 0 ∧
    TateTensorProfile.normMellin F A.Sf
      (tensor F A.Sf (shellCoordinates F A f hf hrad)) (1 / 6) ≠ 0 := by
  rw [shellCoordinates_tensor_eq]
  refine ⟨?_, TateTensorProfile.coordinateTensor_ne_zero F A.Sf (fun _ => f)
    (fun _ => complex_profile_ne_zero f hmoment), ?_⟩
  · have hz := TateTensorProfile.coordinateTensor_fourier_zero F A.Sf (fun _ => f)
      (Classical.choice (arithmetic_complex_place F A)) hcancel
    simpa [TateTensorProfile.fourier] using hz
  · exact TateTensorProfile.coordinateTensor_normMellin_ne_zero_of_factors F A.Sf
      (fun _ => f) (1 / 6) (by norm_num) (fun _ => hmoment)
      (fun v => TateFiniteShellFourierIntegrals.finiteShell_weighted_fourier_integral_ne_zero F v.val
        (1 / 6) (by norm_num) (by norm_num))

 instance instMeasurableSpaceAnnularTensorInfiniteAdeleRing : MeasurableSpace (InfiniteAdeleRing F) := borel _
 instance instBorelSpaceAnnularTensorInfiniteAdeleRing : BorelSpace (InfiniteAdeleRing F) := ⟨rfl⟩
 instance instMeasurableSpaceAnnularTensorAdicCompletion (v : HeightOneSpectrum (𝓞 F)) : MeasurableSpace (v.adicCompletion F) := borel _
 instance instBorelSpaceAnnularTensorAdicCompletion (v : HeightOneSpectrum (𝓞 F)) : BorelSpace (v.adicCompletion F) := ⟨rfl⟩

theorem tensorAdditiveHaar [NumberField.IsTotallyComplex F] :
    (TateTensorProfile.additiveMeasure F S).IsAddHaarMeasure := by
  letI := PoissonArch.traceMeasure_isAddHaarMeasure F
  letI : ∀ v : S, (localNormalizedHaar F v.val).IsAddHaarMeasure :=
    fun v => localNormalizedHaar_isAddHaarMeasure F v.val
  letI := (PoissonArch.infiniteAdeleToSpace F).symm.isAddHaarMeasure_map
    (PoissonArch.traceMeasure F)
  unfold TateTensorProfile.additiveMeasure
  infer_instance

theorem shellCoordinates_additive_cancel (A : SArithmeticData F)
    (f : ℂ → ℂ) (hf : IsComplexAnnular f)
    (hrad : ∀ z w : ℂ, ‖z‖ = ‖w‖ → f z = f w)
    (hcancel : (∫ z : ℂ, f z) = 0)
    (hmoment : complexNormMellin (complexTraceFourier f) (1 / 6 : ℝ) ≠ 0)
    [NumberField.IsTotallyComplex F]
    (μ : @Measure (SLocalProduct F A.Sf) (borel _))
    (hμ : @Measure.IsAddHaarMeasure (SLocalProduct F A.Sf) _ _ (borel _) μ) :
    (∫ x, tensor F A.Sf (shellCoordinates F A f hf hrad) x ∂μ) = 0 := by
  letI := tensorAdditiveHaar F A.Sf
  letI : ∀ v : A.Sf, SecondCountableTopology (v.val.adicCompletion F) :=
    fun v => PoissonS.completion_secondCountable F v.val
  letI : SecondCountableTopology (InfiniteAdeleRing F) :=
    (PoissonArch.infiniteAdeleToSpace F).toHomeomorph.secondCountableTopology
  have heq := BorelSpace.measurable_eq (α := SLocalProduct F A.Sf)
  revert μ hμ
  rw [← heq]
  intro μ hμ
  letI := hμ
  rw [Measure.isAddLeftInvariant_eq_smul μ (TateTensorProfile.additiveMeasure F A.Sf)]
  rw [integral_smul_nnreal_measure,
    (shellCoordinates_canonical_pairings F A f hf hrad hcancel hmoment).1, smul_zero]

theorem modulus_eq_canonical (S : Finset (HeightOneSpectrum (𝓞 F)))
    [NumberField.IsTotallyComplex F] (y : (SLocalProduct F S)ˣ) :
    modulus F S y = TateTensorProfile.modulus F S y.val := by
  unfold modulus TateTensorProfile.modulus
  congr 1
  rw [InfiniteAdeleRing.norm_def]
  apply Finset.prod_congr rfl
  intro v hv
  rw [(NumberField.IsTotallyComplex.isComplex v).mult_eq_two]

theorem exists_tensor_from_haar_comparison (A : SArithmeticData F)
    (e : (v : ↥A.Sf) → AddChar (v.val.adicCompletion F) Circle)
    (he : ∀ v, Continuous (e v))
    (htrace : ProbeAdditive.TraceCompatible F A.Sf e)
    (μ : @Measure (SLocalProduct F A.Sf) (borel _))
    (ν : @Measure (SLocalProduct F A.Sf)ˣ
      (@Units.instMeasurableSpace (SLocalProduct F A.Sf) _ (borel _)))
    (hμ : @Measure.IsAddHaarMeasure (SLocalProduct F A.Sf) _ _ (borel _) μ)
    (hν : @Measure.IsHaarMeasure (SLocalProduct F A.Sf)ˣ _ _
      (@Units.instMeasurableSpace (SLocalProduct F A.Sf) _ (borel _)) ν)
    (f : ℂ → ℂ) (hf : IsComplexAnnular f)
    (hrad : ∀ z w : ℂ, ‖z‖ = ‖w‖ → f z = f w)
    (hcancel : (∫ z : ℂ, f z ∂(volume : Measure ℂ)) = 0)
    (hmoment : complexNormMellin (complexTraceFourier f) (1 / 6 : ℝ) ≠ 0)
    (hphase : ∀ x, ProbeAdditive.phase F A.Sf e x =
      (sLocalTraceCharacter F A.Sf x : ℂ))
    (hcomparison : ∃ a : ℝ, 0 < a ∧ ∀ (W : SLocalProduct F A.Sf → ℂ) (s : ℝ),
      (∫ y, (∫ x, W x * (sLocalTraceCharacter F A.Sf (-x * y.val) : ℂ) ∂μ) *
        (TateTensorProfile.modulus F A.Sf y.val : ℂ) ^ (s : ℂ) ∂ν) =
        (a : ℂ) * TateTensorProfile.normMellin F A.Sf W s) :
    ∃ (c : AnnularCoordinates F A.Sf)
      (vc : {v : InfinitePlace F // v.IsComplex}),
      c.fComplex vc = f ∧
      (∫ x, tensor F A.Sf c x ∂μ) = 0 ∧
      tensor F A.Sf c ≠ 0 ∧
      fourierMellin F A.Sf e μ ν (tensor F A.Sf c) (1 / 6) ≠ 0 := by
  letI : NumberField.IsTotallyComplex F := ⟨A.infinite_isComplex⟩
  let c := shellCoordinates F A f hf hrad
  let vc := Classical.choice (arithmetic_complex_place F A)
  refine ⟨c, vc, rfl,
    shellCoordinates_additive_cancel F A f hf hrad hcancel hmoment μ hμ,
    (shellCoordinates_canonical_pairings F A f hf hrad hcancel hmoment).2.1, ?_⟩
  obtain ⟨a, ha, hcomp⟩ := hcomparison
  have heq : fourierMellin F A.Sf e μ ν (tensor F A.Sf c) (1 / 6) =
      (a : ℂ) * TateTensorProfile.normMellin F A.Sf (tensor F A.Sf c) (1 / 6) := by
    unfold fourierMellin
    simp_rw [hphase, modulus_eq_canonical]
    convert hcomp (tensor F A.Sf c) (1 / 6) using 1 <;> norm_num
  rw [heq]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne')
    (shellCoordinates_canonical_pairings F A f hf hrad hcancel hmoment).2.2

theorem exists_tensor_from_complex_profile (A : SArithmeticData F)
    (e : (v : ↥A.Sf) → AddChar (v.val.adicCompletion F) Circle)
    (he : ∀ v, Continuous (e v))
    (htrace : ProbeAdditive.TraceCompatible F A.Sf e)
    (μ : @Measure (SLocalProduct F A.Sf) (borel _))
    (ν : @Measure (SLocalProduct F A.Sf)ˣ
      (@Units.instMeasurableSpace (SLocalProduct F A.Sf) _ (borel _)))
    (hμ : @Measure.IsAddHaarMeasure (SLocalProduct F A.Sf) _ _ (borel _) μ)
    (hν : @Measure.IsHaarMeasure (SLocalProduct F A.Sf)ˣ _ _
      (@Units.instMeasurableSpace (SLocalProduct F A.Sf) _ (borel _)) ν)
    (f : ℂ → ℂ) (hf : IsComplexAnnular f)
    (hrad : ∀ z w : ℂ, ‖z‖ = ‖w‖ → f z = f w)
    (hcancel : (∫ z : ℂ, f z ∂(volume : Measure ℂ)) = 0)
    (hmoment : complexNormMellin (complexTraceFourier f) (1 / 6 : ℝ) ≠ 0) :
    ∃ (c : AnnularCoordinates F A.Sf)
      (vc : {v : InfinitePlace F // v.IsComplex}),
      c.fComplex vc = f ∧
      (∫ x, tensor F A.Sf c x ∂μ) = 0 ∧
      tensor F A.Sf c ≠ 0 ∧
      fourierMellin F A.Sf e μ ν (tensor F A.Sf c) (1 / 6) ≠ 0 := by
  letI : NumberField.IsTotallyComplex F := ⟨A.infinite_isComplex⟩
  exact exists_tensor_from_haar_comparison F A e he htrace μ ν hμ hν f hf hrad
    hcancel hmoment
    (TateSLocalComparison.compatible_phase_eq_trace F A e he htrace)
    (TateSLocalComparison.haar_fourierMellin_comparison F A.Sf μ ν hμ hν)

end
end DedekindZetaZeroFree.ProbeAnnularTensorWeights

end

section

namespace DedekindZetaZeroFree.ProbeAnnularTensorWeights
noncomputable section
open scoped Classical NumberField
open NumberField IsDedekindDomain NumberField.InfinitePlace

 def supportMixedHomeo (F : Type) [Field F] [NumberField F] :
    InfiniteAdeleRing F ≃ₜ mixedEmbedding.mixedSpace F :=
  (Homeomorph.piEquivPiSubtypeProd (fun v : InfinitePlace F => IsReal v)
    (fun v => v.Completion)).trans
    ((Homeomorph.prodCongr
      (Homeomorph.piCongrRight (fun v =>
        (InfinitePlace.Completion.isometryEquivRealOfIsReal v.2).toHomeomorph))
      ((Homeomorph.piCongrRight (fun v =>
        (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
          (not_isReal_iff_isComplex.mp v.2)).toHomeomorph)).trans
        (Homeomorph.piCongrLeft (Y := fun _ => ℂ)
          (Equiv.subtypeEquivRight (fun _ => not_isReal_iff_isComplex))))))

theorem tensor_compactSupport_and_unit_support
    (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (c : AnnularCoordinates F S) :
    HasCompactSupport (tensor F S c) ∧
      tsupport (tensor F S c) ⊆ {x | IsUnit x} := by
  classical
  let Kr := Set.pi Set.univ (fun v => tsupport (c.fReal v))
  let Kc := Set.pi Set.univ (fun v => tsupport (c.fComplex v))
  let Kf := Set.pi Set.univ (fun v => tsupport (c.fFinite v))
  let e := (supportMixedHomeo F).prodCongr
    (Homeomorph.refl ((v : ↥S) → v.val.adicCompletion F))
  let K := e ⁻¹' ((Kr ×ˢ Kc) ×ˢ Kf)
  have hr : IsCompact Kr := isCompact_univ_pi (fun v => (c.real_regular v).2.1)
  have hc : IsCompact Kc := isCompact_univ_pi (fun v => (c.complex_regular v).2.1)
  have hf : IsCompact Kf := isCompact_univ_pi (fun v => (c.finite_regular v).2.1)
  have hK : IsCompact K := e.isCompact_preimage.mpr ((hr.prod hc).prod hf)
  have hs : Function.support (tensor F S c) ⊆ K := by
    intro x hx
    have hn : tensor F S c x ≠ 0 := hx
    unfold tensor at hn
    have hrn := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1).1
    have hcn := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1).2
    have hfn := (mul_ne_zero_iff.mp hn).2
    change ((InfiniteAdeleRing.ringEquiv_mixedSpace F x.1).1 ∈ Kr ∧
      (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1).2 ∈ Kc) ∧ x.2 ∈ Kf
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro v hv
      exact subset_tsupport _ ((Finset.prod_ne_zero_iff.mp hrn) v (Finset.mem_univ v))
    · intro v hv
      exact subset_tsupport _ ((Finset.prod_ne_zero_iff.mp hcn) v (Finset.mem_univ v))
    · intro v hv
      exact subset_tsupport _ ((Finset.prod_ne_zero_iff.mp hfn) v (Finset.mem_univ v))
  have ht : tsupport (tensor F S c) ⊆ K :=
    closure_minimal hs hK.isClosed
  refine ⟨hK.of_isClosed_subset (isClosed_tsupport _) ht, ?_⟩
  intro x hx
  have hxK := ht hx
  change ((InfiniteAdeleRing.ringEquiv_mixedSpace F x.1).1 ∈ Kr ∧
    (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1).2 ∈ Kc) ∧ x.2 ∈ Kf at hxK
  apply Prod.isUnit_iff.mpr
  constructor
  · have hu : IsUnit (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1) := by
      apply Prod.isUnit_iff.mpr
      constructor
      · apply Pi.isUnit_iff.mpr
        intro v
        apply isUnit_iff_ne_zero.mpr
        intro hz
        exact (c.real_regular v).2.2 (hz ▸ hxK.1.1 v (Set.mem_univ v))
      · apply Pi.isUnit_iff.mpr
        intro v
        apply isUnit_iff_ne_zero.mpr
        intro hz
        exact (c.complex_regular v).2.2.1 (hz ▸ hxK.1.2 v (Set.mem_univ v))
    have hu' := hu.map (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm.toMonoidHom
    change IsUnit ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm
      (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1)) at hu'
    rw [RingEquiv.symm_apply_apply] at hu'
    exact hu'
  · apply Pi.isUnit_iff.mpr
    intro v
    apply isUnit_iff_ne_zero.mpr
    intro hz
    exact (c.finite_regular v).2.2 (hz ▸ hxK.2 v (Set.mem_univ v))

end
end DedekindZetaZeroFree.ProbeAnnularTensorWeights

end

section

namespace DedekindZetaZeroFree
noncomputable section
open scoped Classical NumberField
open NumberField IsDedekindDomain MeasureTheory

structure ProbeRealAnnularWeight where
  toFun : ℝ → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) toFun
  compactSupport : HasCompactSupport toFun
  support_positive : tsupport toFun ⊆ Set.Ioi 0
  nonnegative : ∀ v, 0 ≤ toFun v
  nonzero : toFun ≠ 0

instance : CoeFun ProbeRealAnnularWeight (fun _ => ℝ → ℝ) :=
  ⟨ProbeRealAnnularWeight.toFun⟩

def probeRealWeightMellin (W : ProbeRealAnnularWeight) (w : ℂ) : ℂ :=
  ∫ v in Set.Ioi (0 : ℝ), (W v : ℂ) * (v : ℂ) ^ w / (v : ℂ)

theorem probeRealWeightMellin_one (W : ProbeRealAnnularWeight) :
    probeRealWeightMellin W 1 = (∫ v, W v : ℝ) := by
  have hfun : ∀ v : ℝ,
      (W v : ℂ) * (v : ℂ) ^ (1 : ℂ) / (v : ℂ) = (W v : ℂ) := by
    intro v
    by_cases hv : 0 < v
    · simp [Complex.cpow_one, ne_of_gt hv,
        Complex.ofReal_ne_zero.mpr (ne_of_gt hv)]
    · have hz : W v = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro he
        exact hv (W.support_positive he)
      simp [hz]
  simp only [probeRealWeightMellin, hfun]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact integral_ofReal
  · intro v hv
    have hz : W v = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro he
      exact hv (W.support_positive he)
    simp [hz]

theorem probeRealWeightMellin_one_ne_zero (W : ProbeRealAnnularWeight) :
    probeRealWeightMellin W 1 ≠ 0 := by
  rw [probeRealWeightMellin_one]
  obtain ⟨x, hx⟩ : ∃ x : ℝ, W x ≠ 0 := by
    by_contra h
    apply W.nonzero
    ext x
    simpa using not_exists.mp h x
  have hp : 0 < ∫ v : ℝ, W v :=
    W.smooth.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      W.compactSupport W.nonnegative hx
  exact_mod_cast (ne_of_gt hp)

def probeBump : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

theorem probeBump_tsupport_subset : tsupport (probeBump : ℝ → ℝ) ⊆ Set.Ioi 0 := by
  intro x hx
  rw [ContDiffBump.tsupport_eq] at hx
  have hr : probeBump.rOut = 1 / 2 := rfl
  rw [hr, Metric.mem_closedBall, Real.dist_eq] at hx
  have h := (abs_le.mp hx).1
  simp only [Set.mem_Ioi]
  linarith

theorem probeBump_contDiff : ContDiff ℝ (⊤ : ℕ∞) (probeBump : ℝ → ℝ) :=
  probeBump.contDiff

theorem probeBump_nonneg (x : ℝ) : 0 ≤ probeBump x := probeBump.nonneg

theorem probeBump_nonzero : (probeBump : ℝ → ℝ) ≠ 0 := by
  intro h
  have h1 : probeBump (1 : ℝ) = 1 :=
    ContDiffBump.one_of_mem_closedBall (f := probeBump) (x := (1 : ℝ)) (by
      rw [Metric.mem_closedBall, dist_self]
      exact probeBump.rIn_pos.le)
  have h2 : probeBump (1 : ℝ) = 0 := congrFun h 1
  rw [h1] at h2
  exact one_ne_zero h2

def probeRealBumpWeight : ProbeRealAnnularWeight where
  toFun := probeBump
  smooth := probeBump_contDiff
  compactSupport := probeBump.hasCompactSupport
  support_positive := probeBump_tsupport_subset
  nonnegative := probeBump_nonneg
  nonzero := probeBump_nonzero

namespace ProbeWeight
variable (F : Type) [Field F] [NumberField F]
variable (S : Finset (HeightOneSpectrum (𝓞 F)))

local instance : MeasurableSpace (SLocalProduct F S) := borel _

local instance : BorelSpace (SLocalProduct F S) := ⟨rfl⟩

def IsAnnularTensor (W : SLocalProduct F S → ℂ) : Prop :=
  ∃ (fReal : (v : {v : InfinitePlace F // v.IsReal}) → ℝ → ℂ)
    (fComplex : (v : {v : InfinitePlace F // v.IsComplex}) → ℂ → ℂ)
    (fFinite : (v : ↥S) → v.val.adicCompletion F → ℂ),
    (∀ v, ContDiff ℝ (⊤ : ℕ∞) (fReal v) ∧ HasCompactSupport (fReal v) ∧
      (0 : ℝ) ∉ tsupport (fReal v)) ∧
    (∀ v, ContDiff ℝ (⊤ : ℕ∞) (fComplex v) ∧ HasCompactSupport (fComplex v) ∧
      (0 : ℂ) ∉ tsupport (fComplex v) ∧
      ∀ z w, ‖z‖ = ‖w‖ → fComplex v z = fComplex v w) ∧
    (∀ v, IsLocallyConstant (fFinite v) ∧ HasCompactSupport (fFinite v) ∧
      (0 : v.val.adicCompletion F) ∉ tsupport (fFinite v)) ∧
    ∀ x, W x =
      (∏ v, fReal v ((InfiniteAdeleRing.ringEquiv_mixedSpace F x.1).1 v)) *
      (∏ v, fComplex v ((InfiniteAdeleRing.ringEquiv_mixedSpace F x.1).2 v)) *
      ∏ v : ↥S, fFinite v (x.2 v)

def fourier (e : (v : ↥S) → AddChar (v.val.adicCompletion F) Circle)
    (μ : Measure (SLocalProduct F S)) (W : SLocalProduct F S → ℂ)
    (y : SLocalProduct F S) : ℂ :=
  ∫ x, W x * ProbeAdditive.phase F S e (-x * y) ∂μ

def modulus (y : (SLocalProduct F S)ˣ) : ℝ :=
  (∏ v : InfinitePlace F, ‖(y.val.1 v)‖ ^ (2 : ℕ)) *
    ∏ v : ↥S, ‖y.val.2 v‖

def fourierMellin (e : (v : ↥S) → AddChar (v.val.adicCompletion F) Circle)
    (μ : Measure (SLocalProduct F S)) (ν : Measure (SLocalProduct F S)ˣ)
    (W : SLocalProduct F S → ℂ) (z : ℂ) : ℂ :=
  ∫ y, fourier F S e μ W y.val * (modulus F S y : ℂ) ^ z ∂ν

end ProbeWeight

theorem ProbeWeight.fourier_zero (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (e : (v : ↥S) → AddChar (v.val.adicCompletion F) Circle)
    (μ : @Measure (SLocalProduct F S) (borel _))
    (W : SLocalProduct F S → ℂ) :
    ProbeWeight.fourier F S e μ W 0 = ∫ x, W x ∂μ := by
  have hx : ∀ x : InfinitePlace F, (0 : InfiniteAdeleRing F) x = 0 := fun x => rfl
  have h0 : ProbeAdditive.phase F S e (0 : SLocalProduct F S) = 1 := by
    unfold ProbeAdditive.phase ProbeAdditive.archPhase
    simp only [Prod.fst_zero, Prod.snd_zero]
    simp [AddChar.map_zero_eq_one, NumberField.InfiniteAdeleRing, hx]
  rw [ProbeWeight.fourier]
  simp only [mul_zero, neg_zero, h0, mul_one]

theorem probe_fixed_weight_construction (F : Type) [Field F] [NumberField F]
    (A : SArithmeticData F)
    (e : (v : ↥A.Sf) → AddChar (v.val.adicCompletion F) Circle)
    (he : ∀ v, Continuous (e v)) (htrace : ProbeAdditive.TraceCompatible F A.Sf e)
    (μ : @Measure (SLocalProduct F A.Sf) (borel _))
    (ν : @Measure (SLocalProduct F A.Sf)ˣ
      (@Units.instMeasurableSpace (SLocalProduct F A.Sf) _ (borel _)))
    (hμ : @Measure.IsAddHaarMeasure (SLocalProduct F A.Sf) _ _ (borel _) μ)
    (hν : @Measure.IsHaarMeasure (SLocalProduct F A.Sf)ˣ _ _
      (@Units.instMeasurableSpace (SLocalProduct F A.Sf) _ (borel _)) ν) :
    ∃ (W1 : ProbeRealAnnularWeight) (W0 : SLocalProduct F A.Sf → ℂ),
      ProbeWeight.IsAnnularTensor F A.Sf W0 ∧ HasCompactSupport W0 ∧
      tsupport W0 ⊆ {x | IsUnit x} ∧ W0 ≠ 0 ∧
      ProbeWeight.fourier F A.Sf e μ W0 0 = 0 ∧
      ProbeWeight.fourierMellin F A.Sf e μ ν W0 (1 / 6) ≠ 0 ∧
      probeRealWeightMellin W1 1 ≠ 0 := by
  obtain ⟨f, hf, hrad, hcancel, hmoment⟩ := exists_radial_complex_cancelling_profile
  obtain ⟨c, vc, hvc, hmass, hnonzero, hmellin⟩ :=
    ProbeAnnularTensorWeights.exists_tensor_from_complex_profile F A e he htrace μ ν hμ hν
      f hf hrad hcancel hmoment
  obtain ⟨hcompact, hunit⟩ :=
    ProbeAnnularTensorWeights.tensor_compactSupport_and_unit_support F A.Sf c
  refine ⟨probeRealBumpWeight, ProbeAnnularTensorWeights.tensor F A.Sf c, ?_, hcompact,
    hunit, hnonzero, ?_, ?_, probeRealWeightMellin_one_ne_zero probeRealBumpWeight⟩
  · exact ⟨c.fReal, c.fComplex, c.fFinite, c.real_regular, c.complex_regular,
      c.finite_regular, fun x => rfl⟩
  · rw [ProbeWeight.fourier_zero]
    exact hmass
  · exact hmellin

end
end DedekindZetaZeroFree

end

section

namespace DedekindZetaZeroFree.ProbeAnnularTensorWeights
noncomputable section
open scoped Classical NumberField
open NumberField IsDedekindDomain MeasureTheory

variable (F : Type) [Field F] [NumberField F]
variable (S : Finset (HeightOneSpectrum (𝓞 F)))

theorem tensor_ne_zero_of_coordinates (c : AnnularCoordinates F S)
    (hr : ∀ v, c.fReal v ≠ 0) (hc : ∀ v, c.fComplex v ≠ 0)
    (hf : ∀ v, c.fFinite v ≠ 0) : tensor F S c ≠ 0 := by
  have hreal : ∀ v, ∃ x, c.fReal v x ≠ 0 := by
    intro v
    by_contra h
    exact hr v (funext (by simpa using not_exists.mp h))
  have hcomplex : ∀ v, ∃ x, c.fComplex v x ≠ 0 := by
    intro v
    by_contra h
    exact hc v (funext (by simpa using not_exists.mp h))
  have hfinite : ∀ v, ∃ x, c.fFinite v x ≠ 0 := by
    intro v
    by_contra h
    exact hf v (funext (by simpa using not_exists.mp h))
  choose xr hxr using hreal
  choose xc hxc using hcomplex
  choose xf hxf using hfinite
  let x : SLocalProduct F S :=
    ⟨(InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (xr, xc), xf⟩
  have hx : tensor F S c x ≠ 0 := by
    simp only [tensor, x, RingEquiv.apply_symm_apply]
    exact mul_ne_zero
      (mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun v _ => hxr v))
        (Finset.prod_ne_zero_iff.mpr (fun v _ => hxc v)))
      (Finset.prod_ne_zero_iff.mpr (fun v _ => hxf v))
  intro h
  exact hx (congrFun h x)

theorem exists_coordinates_from_complex_profile (A : SArithmeticData F)
    (f : ℂ → ℂ) (hf : IsComplexAnnular f)
    (hrad : ∀ z w : ℂ, ‖z‖ = ‖w‖ → f z = f w)
    (hmoment : complexNormMellin (complexTraceFourier f) (1 / 6 : ℝ) ≠ 0)
    (φ : (v : ↥A.Sf) → v.val.adicCompletion F → ℂ)
    (hφ : ∀ v, IsLocallyConstant (φ v) ∧ HasCompactSupport (φ v) ∧
      (0 : v.val.adicCompletion F) ∉ tsupport (φ v))
    (hφnz : ∀ v, φ v ≠ 0) :
    ∃ (c : AnnularCoordinates F A.Sf)
      (vc : {v : InfinitePlace F // v.IsComplex}),
      c.fComplex vc = f ∧ tensor F A.Sf c ≠ 0 := by
  classical
  have h0 : (0 : ℂ) ∉ tsupport f := by
    obtain ⟨a, b, ha, _, hs⟩ := hf.2.2
    intro h
    have hh := (hs h).1
    simp only [norm_zero] at hh
    linarith
  haveI : Nonempty {v : InfinitePlace F // v.IsComplex} := arithmetic_complex_place F A
  haveI : IsEmpty {v : InfinitePlace F // v.IsReal} :=
    ⟨fun v => (InfinitePlace.not_isReal_iff_isComplex.mpr (A.infinite_isComplex v.1)) v.2⟩
  let c : AnnularCoordinates F A.Sf := {
    fReal := fun _ _ => 0
    fComplex := fun _ => f
    fFinite := φ
    real_regular := fun v => isEmptyElim v
    complex_regular := fun _ => ⟨hf.1, hf.2.1, h0, hrad⟩
    finite_regular := hφ }
  have hc : c.fComplex (Classical.arbitrary {v : InfinitePlace F // v.IsComplex}) = f := rfl
  refine ⟨c, Classical.arbitrary _, hc, ?_⟩
  apply tensor_ne_zero_of_coordinates F A.Sf c
  · intro v; exact isEmptyElim v
  · intro v; exact complex_profile_ne_zero f hmoment
  · intro v; exact hφnz v

def finiteAnnularProfile (v : HeightOneSpectrum (𝓞 F)) (x : v.adicCompletion F) : ℂ :=
  if x - 1 ∈ finiteCompletionBall F v 1 then 1 else 0

theorem finiteAnnularProfile_regular (v : HeightOneSpectrum (𝓞 F)) :
    IsLocallyConstant (finiteAnnularProfile F v) ∧
    HasCompactSupport (finiteAnnularProfile F v) ∧
    (0 : v.adicCompletion F) ∉ tsupport (finiteAnnularProfile F v) := by
  let U : Set (v.adicCompletion F) := {x | x - 1 ∈ finiteCompletionBall F v 1}
  have hc : IsCompact U := isCompact_finiteCompletionBall_coset F v 1 1
  have ho : IsOpen U := isOpen_finiteCompletionBall_coset F v 1 1
  have hl : IsLocallyConstant (finiteAnnularProfile F v) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    by_cases hx : x ∈ U
    · filter_upwards [ho.mem_nhds hx] with y hy
      simp [finiteAnnularProfile, show y - 1 ∈ finiteCompletionBall F v 1 from hy,
        show x - 1 ∈ finiteCompletionBall F v 1 from hx]
    · filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hx] with y hy
      simp [finiteAnnularProfile, show y - 1 ∉ finiteCompletionBall F v 1 from hy,
        show x - 1 ∉ finiteCompletionBall F v 1 from hx]
  have hs : tsupport (finiteAnnularProfile F v) ⊆ U := by
    apply closure_minimal _ hc.isClosed
    intro x hx
    by_contra h
    exact hx (by simp [finiteAnnularProfile, show x - 1 ∉ finiteCompletionBall F v 1 from h])
  refine ⟨hl, hc.of_isClosed_subset (isClosed_tsupport _) hs, ?_⟩
  intro hz
  have h := hs hz
  change Valued.v ((0 : v.adicCompletion F) - 1) ≤ WithZero.exp (-(1 : ℤ)) at h
  norm_num at h

theorem finiteAnnularProfile_ne_zero (v : HeightOneSpectrum (𝓞 F)) :
    finiteAnnularProfile F v ≠ 0 := by
  intro h
  have hh := congrFun h 1
  simpa [finiteAnnularProfile] using hh

theorem exists_annular_tensor_from_complex_profile (A : SArithmeticData F)
    (f : ℂ → ℂ) (hf : IsComplexAnnular f)
    (hrad : ∀ z w : ℂ, ‖z‖ = ‖w‖ → f z = f w)
    (hmoment : complexNormMellin (complexTraceFourier f) (1 / 6 : ℝ) ≠ 0) :
    ∃ (c : AnnularCoordinates F A.Sf)
      (vc : {v : InfinitePlace F // v.IsComplex}),
      c.fComplex vc = f ∧ tensor F A.Sf c ≠ 0 := by
  exact exists_coordinates_from_complex_profile F A f hf hrad hmoment
    (fun v => finiteAnnularProfile F v.val)
    (fun v => finiteAnnularProfile_regular F v.val)
    (fun v => finiteAnnularProfile_ne_zero F v.val)

theorem fourierMellin_smul_measures
    (e : (v : ↥S) → AddChar (v.val.adicCompletion F) Circle)
    (μ : @Measure (SLocalProduct F S) (borel _))
    (ν : @Measure (SLocalProduct F S)ˣ
      (@Units.instMeasurableSpace (SLocalProduct F S) _ (borel _)))
    (W : SLocalProduct F S → ℂ) (z : ℂ) (a b : ENNReal) :
    fourierMellin F S e (a • μ) (b • ν) W z =
      (b.toReal * a.toReal) • fourierMellin F S e μ ν W z := by
  simp only [fourierMellin, integral_smul_measure]
  simp_rw [smul_mul_assoc]
  rw [integral_smul]
  rw [smul_smul]

theorem fourierMellin_smul_measures_ne_zero_iff
    (e : (v : ↥S) → AddChar (v.val.adicCompletion F) Circle)
    (μ : @Measure (SLocalProduct F S) (borel _))
    (ν : @Measure (SLocalProduct F S)ˣ
      (@Units.instMeasurableSpace (SLocalProduct F S) _ (borel _)))
    (W : SLocalProduct F S → ℂ) (z : ℂ) (a b : ENNReal)
    (ha : a ≠ 0) (hat : a ≠ ⊤) (hb : b ≠ 0) (hbt : b ≠ ⊤) :
    fourierMellin F S e (a • μ) (b • ν) W z ≠ 0 ↔
      fourierMellin F S e μ ν W z ≠ 0 := by
  rw [fourierMellin_smul_measures]
  exact smul_ne_zero_iff_right (mul_ne_zero
    (ENNReal.toReal_ne_zero.mpr ⟨hb, hbt⟩) (ENNReal.toReal_ne_zero.mpr ⟨ha, hat⟩))

end
end DedekindZetaZeroFree.ProbeAnnularTensorWeights

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Fourier.TraceSchwartzTensors
section







namespace DedekindZetaZeroFree.ProbeSheetVerticalDecay
noncomputable section
open scoped Classical NumberField
open NumberField IsDedekindDomain MeasureTheory NumberField.InfinitePlace

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 512

local instance (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) : MeasurableSpace (v.adicCompletion F) := borel _
local instance (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) : BorelSpace (v.adicCompletion F) := ⟨rfl⟩

 def mixedHomeo (F : Type) [Field F] [NumberField F] : InfiniteAdeleRing F ≃ₜ mixedEmbedding.mixedSpace F :=
  (Homeomorph.piEquivPiSubtypeProd (fun v : InfinitePlace F => IsReal v)
    (fun v => v.Completion)).trans
    ((Homeomorph.prodCongr
      (Homeomorph.piCongrRight (fun v =>
        (InfinitePlace.Completion.isometryEquivRealOfIsReal v.2).toHomeomorph))
      ((Homeomorph.piCongrRight (fun v =>
        (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
          (InfinitePlace.not_isReal_iff_isComplex.mp v.2)).toHomeomorph)).trans
        (Homeomorph.piCongrLeft (Y := fun _ => ℂ)
          (Equiv.subtypeEquivRight (fun _ => InfinitePlace.not_isReal_iff_isComplex))))))
 def coord (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) :
    SLocalProduct F S ≃ₜ+ (mixedEmbedding.mixedSpace F × ((v : S) → v.val.adicCompletion F)) where
  toAddEquiv := ((InfiniteAdeleRing.ringEquiv_mixedSpace F).toAddEquiv).prodCongr (AddEquiv.refl _)
  continuous_toFun := ((mixedHomeo F).prodCongr (Homeomorph.refl _)).continuous
  continuous_invFun := ((mixedHomeo F).prodCongr (Homeomorph.refl _)).symm.continuous

private theorem unique_fourier (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (RingOfIntegers F))) [Unique S]
    (e : (v : S) → AddChar (v.val.adicCompletion F) Circle)
    (μ : (v : S) → Measure (v.val.adicCompletion F)) [∀ v, (μ v).IsAddHaarMeasure]
    (he : ∀ v, Continuous (e v)) (hne : ∀ v, ∃ x, e v x ≠ 1)
    (φ : (default : S).val.adicCompletion F → ℂ) (hlocal : IsLocallyConstant φ)
    (hsupport : HasCompactSupport φ) :
    IsLocallyConstant (fun y => ∫ x, φ x * (e default (-x*y) : ℂ) ∂μ default) ∧
    HasCompactSupport (fun y => ∫ x, φ x * (e default (-x*y) : ℂ) ∂μ default) := by
  let h : PoissonFinite.Space F S ≃ₜ (default : S).val.adicCompletion F := Homeomorph.piUnique _
  let Φ : PoissonFinite.Space F S → ℂ := φ ∘ h
  have hΦlocal : IsLocallyConstant Φ := hlocal.comp_continuous h.continuous
  have hΦsupport : HasCompactSupport Φ := hsupport.comp_homeomorph h
  obtain ⟨U, hoU, hpU⟩ := PoissonFinite.BallExpansion.exists_open_phase_annihilator F S e he
    (tsupport Φ) hΦsupport.isCompact
  have hf := PoissonFinite.fourierIntegral_isLocallyConstant_of_open_phase F S e μ Φ U hoU
    (fun u hu x hx => hpU u hu x (subset_tsupport Φ hx))
  obtain ⟨V, hoV, hpV⟩ := PoissonFinite.BallExpansion.exists_open_period_subgroup F S Φ hΦlocal hΦsupport
  letI : ∀ v : S, SigmaCompactSpace (v.val.adicCompletion F) :=
    fun v => PoissonFinite.BallExpansion.finite_completion_sigmaCompact F v.val
  have hg := PoissonFinite.fourierIntegral_hasCompactSupport_of_period F S e μ Φ V hpV
    (PoissonFinite.BallExpansion.isCompact_phase_annihilator F S e he hne V hoV)
  have heq : (PoissonFinite.fourierIntegral F S e μ Φ) ∘ h.symm =
      (fun y => ∫ x, φ x * (e default (-x*y) : ℂ) ∂μ default) := by
    funext y
    unfold PoissonFinite.fourierIntegral
    simp only [Function.comp_apply, Fintype.prod_unique]
    exact (measurePreserving_piUnique μ).integral_comp
      (MeasurableEquiv.piUnique _).measurableEmbedding
      (fun x => φ x * (e default (-x*y) : ℂ))
  rw [← heq]
  exact ⟨hf.comp_continuous h.symm.continuous, hg.comp_homeomorph h.symm⟩
private theorem local_fourier (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (RingOfIntegers F))
    (e : AddChar (v.adicCompletion F) Circle)
    (μ : Measure (v.adicCompletion F)) [μ.IsAddHaarMeasure]
    (he : Continuous e) (hne : ∃ x, e x ≠ 1)
    (φ : v.adicCompletion F → ℂ) (hlocal : IsLocallyConstant φ)
    (hsupport : HasCompactSupport φ) :
    IsLocallyConstant (fun y => ∫ x, φ x * (e (-x*y) : ℂ) ∂μ) ∧
    HasCompactSupport (fun y => ∫ x, φ x * (e (-x*y) : ℂ) ∂μ) := by
  let S : Finset (HeightOneSpectrum (RingOfIntegers F)) := {v}
  letI : Unique S := ⟨⟨⟨v, Finset.mem_singleton_self v⟩⟩,
    fun w => Subtype.ext (Finset.mem_singleton.mp w.property)⟩
  have hw (w : S) : w.val = v := Finset.mem_singleton.mp w.property
  let e' : (w : S) → AddChar (w.val.adicCompletion F) Circle :=
    fun w => (hw w) ▸ e
  let μ' : (w : S) → Measure (w.val.adicCompletion F) :=
    fun w => (hw w) ▸ μ
  let φ' : (default : S).val.adicCompletion F → ℂ := (hw default) ▸ φ
  letI (w : S) : (μ' w).IsAddHaarMeasure := by
    rcases w with ⟨w, hwm⟩
    have h : w = v := Finset.mem_singleton.mp hwm
    subst w
    exact inferInstance
  have he' (w : S) : Continuous (e' w) := by
    rcases w with ⟨w, hwm⟩
    have h : w = v := Finset.mem_singleton.mp hwm
    subst w
    exact he
  have hne' (w : S) : ∃ x, e' w x ≠ 1 := by
    rcases w with ⟨w, hwm⟩
    have h : w = v := Finset.mem_singleton.mp hwm
    subst w
    exact hne
  have hl : IsLocallyConstant φ' := by dsimp [φ']; cases hw default; exact hlocal
  have hs : HasCompactSupport φ' := by dsimp [φ']; cases hw default; exact hsupport
  have h := unique_fourier F S e' μ' he' hne' φ' hl hs
  have hv : (default : S).val = v := rfl
  change IsLocallyConstant (fun y : v.adicCompletion F =>
    ∫ x, φ x * (e (-x*y) : ℂ) ∂μ) ∧
    HasCompactSupport (fun y : v.adicCompletion F =>
    ∫ x, φ x * (e (-x*y) : ℂ) ∂μ)
  at h
  exact h

private lemma archPhase_coordinates {F : Type} [Field F] [NumberField F]
    (x : InfiniteAdeleRing F) :
    ProbeAdditive.archPhase F x =
      (∏ v : {v : InfinitePlace F // v.IsReal},
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (2 * (InfiniteAdeleRing.ringEquiv_mixedSpace F x).1 v))) *
      ∏ v : {v : InfinitePlace F // v.IsComplex},
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (2 * ((InfiniteAdeleRing.ringEquiv_mixedSpace F x).2 v).re)) := by
  unfold ProbeAdditive.archPhase
  rw [Finset.mul_sum, Complex.exp_sum]
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun v : InfinitePlace F => v.IsReal)]
  congr 1
  · apply Finset.prod_congr rfl
    intro v _
    simp only [InfiniteAdeleRing.ringEquiv_mixedSpace_apply,
      ← InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply v.2,
      Complex.ofReal_re, Complex.ofReal_mul, Complex.ofReal_ofNat]
  · apply Fintype.prod_equiv
      (Equiv.subtypeEquivRight (fun _ => InfinitePlace.not_isReal_iff_isComplex))
    intro v
    rfl

private lemma local_schwartz_transforms
    (fR : SchwartzMap ℝ ℂ) (fC : SchwartzMap ℂ ℂ) :
    (∃ g : SchwartzMap ℝ ℂ, ∀ y,
      g y = ∫ x : ℝ, fR x * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (2 * (-x * y)))) ∧
    (∃ g : SchwartzMap ℂ ℂ, ∀ y,
      g y = ∫ x : ℂ, fC x * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (2 * (-x * y).re))) := by
  obtain ⟨gR, hgR⟩ := ArchSelfDual.realFourier_schwartz fR
  obtain ⟨gC, hgC⟩ := ArchSelfDual.complexTraceFourier_schwartz fC
  constructor
  · refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      ((LinearEquiv.smulOfNeZero ℝ ℝ 2 (by norm_num)).toContinuousLinearEquiv) gR, ?_⟩
    intro y
    simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      LinearEquiv.coe_toContinuousLinearEquiv, LinearEquiv.smulOfNeZero_apply, smul_eq_mul,
      hgR, ArchSelfDual.realFourier, ArchSelfDual.realMeasure]
    apply integral_congr_ae
    filter_upwards with x
    congr 2
    change ((-2 * Real.pi * (x * (2 * y)) : ℝ) : ℂ) * Complex.I = _
    push_cast
    ring
  · refine ⟨(2 : ℂ)⁻¹ • gC, ?_⟩
    intro y
    simp only [SchwartzMap.smul_apply, hgC, ArchSelfDual.complexTraceFourier_eq_integral,
      ArchSelfDual.complexMeasure, integral_smul_measure, ENNReal.toReal_ofNat, smul_eq_mul]
    simp only [Complex.real_smul, Complex.ofReal_ofNat]
    rw [← mul_assoc]
    norm_num
    apply integral_congr_ae
    filter_upwards with x
    congr 2
    ring

def IsSchwartzTensor (F : Type) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (h : SLocalProduct F S → ℂ) : Prop :=
  ∃ (c : ℂ)
    (gReal : (v : {v : InfinitePlace F // v.IsReal}) → SchwartzMap ℝ ℂ)
    (gComplex : (v : {v : InfinitePlace F // v.IsComplex}) → SchwartzMap ℂ ℂ)
    (gFinite : (v : ↥S) → v.val.adicCompletion F → ℂ),
    (∀ v, IsLocallyConstant (gFinite v) ∧ HasCompactSupport (gFinite v)) ∧
    ∀ x, h x = c *
      ((∏ v, gReal v ((InfiniteAdeleRing.ringEquiv_mixedSpace F x.1).1 v)) *
       (∏ v, gComplex v ((InfiniteAdeleRing.ringEquiv_mixedSpace F x.1).2 v)) *
       ∏ v : ↥S, gFinite v (x.2 v))

theorem fourier_isSchwartzTensor
    {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (e : (v : ↥S) → AddChar (v.val.adicCompletion F) Circle)
    (he : ∀ v, Continuous (e v)) (hne : ∀ v, e v ≠ 1)
    (μ : @Measure (SLocalProduct F S) (borel _))
    (hμ : @Measure.IsAddHaarMeasure (SLocalProduct F S) _ _ (borel _) μ)
    (W : SLocalProduct F S → ℂ)
    (hW : ProbeWeight.IsAnnularTensor F S W)
    (hcompact : HasCompactSupport W) :
    IsSchwartzTensor F S (ProbeWeight.fourier F S e μ W) := by
  classical
  letI : MeasurableSpace (SLocalProduct F S) := borel _
  letI : BorelSpace (SLocalProduct F S) := ⟨rfl⟩
  letI : μ.IsAddHaarMeasure := hμ
  obtain ⟨fR, fC, fF, hR, hC, hF, hW⟩ := hW
  let μf := fun v : S => Measure.addHaarMeasure (finiteCompletionIntegersPositiveCompacts F v.val)
  letI (v : S) : SigmaCompactSpace (v.val.adicCompletion F) :=
    PoissonFinite.BallExpansion.finite_completion_sigmaCompact F v.val
  letI (v : S) : SigmaFinite (μf v) := inferInstance
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI (v : S) : TopologicalSpace.SeparableSpace (v.val.adicCompletion F) :=
    TopologicalSpace.SeparableSpace.of_denseRange _ (v.val.denseRange_algebraMap F)
  letI (v : S) : SecondCountableTopology (v.val.adicCompletion F) := inferInstance
  let νr := Measure.pi (fun _ : {v : InfinitePlace F // v.IsReal} => (volume : Measure ℝ))
  let νc := Measure.pi (fun _ : {v : InfinitePlace F // v.IsComplex} => (volume : Measure ℂ))
  let ν := (νr.prod νc).prod (Measure.pi μf)
  let E := coord F S
  let μ' := Measure.map E μ
  letI : μ'.IsAddHaarMeasure := E.isAddHaarMeasure_map μ
  letI : ν.IsAddHaarMeasure := by dsimp [ν, νr, νc]; infer_instance
  have hμ' := Measure.isAddLeftInvariant_eq_smul μ' ν
  let a := μ'.addHaarScalarFactor ν
  have hr (v : {v : InfinitePlace F // v.IsReal}) :=
    (local_schwartz_transforms ((hR v).2.1.toSchwartzMap (hR v).1)
      (0 : SchwartzMap ℂ ℂ)).1
  have hc (v : {v : InfinitePlace F // v.IsComplex}) :=
    (local_schwartz_transforms (0 : SchwartzMap ℝ ℂ)
      ((hC v).2.1.toSchwartzMap (hC v).1)).2
  choose gR hgR using hr
  choose gC hgC using hc
  let gF := fun v : S => fun y => ∫ x, fF v x * (e v (-x * y) : ℂ) ∂μf v
  refine ⟨(a : ℂ), gR, gC, gF, ?_, ?_⟩
  · intro v
    exact local_fourier F v.val (e v) (μf v) (he v)
      (AddChar.ne_one_iff.mp (hne v)) (fF v) (hF v).1 (hF v).2.1
  · intro y
    have hmap := integral_map_equiv (μ := μ) E.toHomeomorph.toMeasurableEquiv
      (fun x => W (E.symm x) * ProbeAdditive.phase F S e (-E.symm x * y))
    have hi : ProbeWeight.fourier F S e μ W y =
        (a : ℂ) * ∫ x, W (E.symm x) * ProbeAdditive.phase F S e (-E.symm x * y) ∂ν := by
      unfold ProbeWeight.fourier
      have hmap' : (∫ x, W (E.symm x) * ProbeAdditive.phase F S e (-E.symm x * y) ∂μ') =
          ∫ x, W x * ProbeAdditive.phase F S e (-x * y) ∂μ := by
        change (∫ x, W (E.symm x) * ProbeAdditive.phase F S e (-E.symm x * y) ∂μ') =
          ∫ x, W (E.symm (E x)) * ProbeAdditive.phase F S e (-E.symm (E x) * y) ∂μ at hmap
        simpa only [ContinuousAddEquiv.symm_apply_apply] using hmap
      rw [← hmap', hμ']
      simp only [integral_smul_nnreal_measure, a, NNReal.smul_def, Complex.real_smul]
    rw [hi]
    congr 1
    have hfac (x : mixedEmbedding.mixedSpace F × ((v : S) → v.val.adicCompletion F)) :
        W (E.symm x) * ProbeAdditive.phase F S e (-E.symm x * y) =
        ((∏ v, fR v (x.1.1 v) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (2 * (-x.1.1 v * (E y).1.1 v)))) *
         (∏ v, fC v (x.1.2 v) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (2 * (-x.1.2 v * (E y).1.2 v).re)))) *
         ∏ v : S, fF v (x.2 v) * (e v (-x.2 v * y.2 v) : ℂ) := by
      rw [hW, ProbeAdditive.phase, archPhase_coordinates]
      have hx : InfiniteAdeleRing.ringEquiv_mixedSpace F (E.symm x).1 = x.1 := by
        exact (InfiniteAdeleRing.ringEquiv_mixedSpace F).apply_symm_apply x.1
      have hxy : InfiniteAdeleRing.ringEquiv_mixedSpace F (-E.symm x * y).1 =
          -x.1 * (E y).1 := by
        change InfiniteAdeleRing.ringEquiv_mixedSpace F (-(E.symm x).1 * y.1) = _
        rw [map_mul, map_neg, hx]
        rfl
      rw [hx, hxy]
      have hxf : (E.symm x).2 = x.2 := rfl
      simp only [hxf, Prod.fst_mul, Prod.snd_mul, Prod.fst_neg, Prod.snd_neg,
        Pi.mul_apply, Pi.neg_apply, Finset.prod_mul_distrib,
        Complex.ofReal_neg, Complex.ofReal_mul]
      ring
    let kR := fun v (t : ℝ) => fR v t * Complex.exp
      (2 * (Real.pi : ℂ) * Complex.I * (2 * (-t * (E y).1.1 v)))
    let kC := fun v (t : ℂ) => fC v t * Complex.exp
      (2 * (Real.pi : ℂ) * Complex.I * (2 * (-t * (E y).1.2 v).re))
    let kF := fun v (t : v.val.adicCompletion F) => fF v t * (e v (-t * y.2 v) : ℂ)
    have hh : (∫ x, W (E.symm x) * ProbeAdditive.phase F S e (-E.symm x * y) ∂ν) =
        (∫ x, ((∏ v, kR v (x.1.1 v)) * ∏ v, kC v (x.1.2 v)) *
          ∏ v, kF v (x.2 v) ∂ν) := integral_congr_ae (Filter.Eventually.of_forall hfac)
    rw [hh]
    have hp := integral_prod_mul (μ := νr.prod νc) (ν := Measure.pi μf)
      (fun x => (∏ v, kR v (x.1 v)) * ∏ v, kC v (x.2 v))
      (fun x => ∏ v, kF v (x v))
    change (∫ x, ((∏ v, kR v (x.1.1 v)) * ∏ v, kC v (x.1.2 v)) *
        ∏ v, kF v (x.2 v) ∂(νr.prod νc).prod (Measure.pi μf)) = _
    rw [hp]
    have hp' := integral_prod_mul (μ := νr) (ν := νc)
      (fun x => ∏ v, kR v (x v)) (fun x => ∏ v, kC v (x v))
    rw [hp']
    have hpR := integral_fintype_prod_eq_prod (μ := fun _ => (volume : Measure ℝ)) kR
    have hpC := integral_fintype_prod_eq_prod (μ := fun _ => (volume : Measure ℂ)) kC
    have hpF := integral_fintype_prod_eq_prod (μ := μf) kF
    rw [hpR, hpC, hpF]
    simp only [hgR, hgC, gF, kR, kC, kF]
    rfl

end
end DedekindZetaZeroFree.ProbeSheetVerticalDecay

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Mellin.FiniteLocalUnitsIntegrability
section






namespace DedekindZetaZeroFree.ProbeSheetGlobalIntegrability
noncomputable section
open scoped Classical NumberField WithZero
open NumberField IsDedekindDomain MeasureTheory Set

variable {K : Type*} [NontriviallyNormedField K] [ProperSpace K]
private theorem compact_annulus (a R : ℝ) (ha : 0 < a) :
    IsCompact {x : Kˣ | a ≤ ‖x.val‖ ∧ ‖x.val‖ ≤ R} := by
  apply Units.isOpenEmbedding_val.isEmbedding.isCompact_iff.mpr
  have he : Units.val '' {x : Kˣ | a ≤ ‖x.val‖ ∧ ‖x.val‖ ≤ R} =
      Metric.closedBall (0 : K) R ∩ {x | a ≤ ‖x‖} := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      simpa [Metric.mem_closedBall, dist_zero_right] using And.intro hu.2 hu.1
    · rintro ⟨hx, ha'⟩
      have hn : x ≠ 0 := by intro h; simp [h] at ha'; linarith
      exact ⟨Units.mk0 x hn, ⟨ha', by simpa [Metric.mem_closedBall, dist_zero_right] using hx⟩, rfl⟩
  rw [he]
  exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)

private theorem finite_generic [MeasurableSpace K] [BorelSpace K]
    (g : K → ℂ) (hg : Continuous g) (hc : HasCompactSupport g)
    (ν : Measure Kˣ) [ν.IsHaarMeasure] (z : ℂ) (hz : 0 < z.re) :
    Integrable (fun x : Kˣ => g x.val * (‖x.val‖ : ℂ) ^ z) ν := by
  letI : BorelSpace Kˣ := ⟨by
    change (‹MeasurableSpace K›).comap Units.val = borel _
    rw [BorelSpace.measurable_eq (α := K)]
    rw [← borel_comap, ← Units.isOpenEmbedding_val.isEmbedding.isInducing.eq_induced]⟩
  obtain ⟨p, hp, hp1⟩ := NormedField.exists_norm_lt_one K
  let u : Kˣ := Units.mk0 p (norm_pos_iff.mp hp)
  let r : ℝ := ‖p‖
  have hr : 0 < r := hp
  have hr1 : r < 1 := hp1
  obtain ⟨R, hR, hRg⟩ := hc.exists_pos_le_norm
  obtain ⟨C, hC⟩ := hg.norm.bddAbove_range_of_hasCompactSupport hc.norm
  have hC' : ∀ x, ‖g x‖ ≤ C := fun x => hC (mem_range_self x)
  have hC0 : 0 ≤ C := (norm_nonneg (g 0)).trans (hC' 0)
  let s : ℕ → Set Kˣ := fun n => {x | r ^ (n+1) * R ≤ ‖x.val‖ ∧ ‖x.val‖ ≤ r^n * R}
  have hs (n : ℕ) : IsCompact (s n) := compact_annulus _ _ (mul_pos (pow_pos hr _) hR)
  have hmeasure (n : ℕ) : ν (s n) = ν (s 0) := by
    have he : (fun x : Kˣ => u ^ n * x) ⁻¹' s n = s 0 := by
      ext x
      simp only [s, mem_preimage, mem_setOf_eq, Units.val_mul, Units.val_pow_eq_pow_val, norm_mul, norm_pow]
      change (r^(n+1)*R ≤ r^n*‖x.val‖ ∧ r^n*‖x.val‖ ≤ r^n*R) ↔ _
      rw [pow_succ]
      simp only [pow_zero, pow_one, one_mul]
      rw [mul_assoc, mul_le_mul_iff_right₀ (pow_pos hr n), mul_le_mul_iff_right₀ (pow_pos hr n)]
      simp
    rw [← measure_preimage_mul ν (u ^ n) (s n), he]
  let f : Kˣ → ℂ := fun x => g x.val * (‖x.val‖ : ℂ) ^ z
  have hfc : Continuous f := by
    apply (hg.comp Units.continuous_val).mul
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (Complex.continuousAt_ofReal_cpow ‖x.val‖ z (Or.inl hz)).comp
      (x := x) ((continuous_norm.comp Units.continuous_val).continuousAt.prodMk continuousAt_const)
  have hbound (n : ℕ) (x : Kˣ) (hx : x ∈ s n) :
      ‖f x‖ ≤ C * R ^ z.re * (r ^ z.re) ^ n := by
    dsimp [f]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.mpr x.ne_zero)]
    calc
      ‖g x.val‖ * ‖x.val‖ ^ z.re ≤ C * (r^n * R) ^ z.re :=
        mul_le_mul (hC' _) (Real.rpow_le_rpow (norm_nonneg _) hx.2 hz.le)
          (Real.rpow_nonneg (norm_nonneg _) _) hC0
      _ = _ := by
        rw [Real.mul_rpow (pow_nonneg hr.le _) hR.le,
          ← Real.rpow_natCast_mul hr.le, mul_comm (n : ℝ) z.re,
          Real.rpow_mul_natCast hr.le]
        ring
  have hi (n : ℕ) : IntegrableOn f (s n) ν := hfc.continuousOn.integrableOn_compact (hs n)
  have hsum : Summable (fun n : ℕ => ∫ x in s n, ‖f x‖ ∂ν) := by
    apply Summable.of_nonneg_of_le (fun n => integral_nonneg (fun x => norm_nonneg _))
      (fun n => ?_)
      ((summable_geometric_of_norm_lt_one (x := r ^ z.re)
        (by rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hr.le _)]; exact Real.rpow_lt_one hr.le hr1 hz)).mul_left
        (C * R ^ z.re * ν.real (s 0)))
    have hb := norm_setIntegral_le_of_norm_le_const (μ := ν) (f := fun x => ‖f x‖) (hs n).measure_lt_top
      (fun x hx => by simpa only [norm_norm] using hbound n x hx)
    rw [Real.norm_of_nonneg (integral_nonneg (fun x => norm_nonneg _))] at hb
    simpa [Measure.real, hmeasure n, mul_assoc, mul_comm, mul_left_comm] using hb
  have hu : IntegrableOn f (⋃ n, s n) ν := integrableOn_iUnion_of_summable_integral_norm hi hsum
  apply (integrableOn_iff_integrable_of_support_subset ?_).mp hu
  intro x hx
  have hsmall : ‖x.val‖ < R := by
    by_contra h
    have hg0 := hRg x.val (le_of_not_gt h)
    exact hx (by simp [f, hg0])
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near_of_lt_one
    (div_pos (norm_pos_iff.mpr x.ne_zero) hR) (by rw [div_le_one₀ hR]; exact hsmall.le) hr hr1
  apply mem_iUnion.mpr
  refine ⟨n, ?_, ?_⟩
  · exact (le_div_iff₀ hR).mp hn.le
  · exact (div_le_iff₀ hR).mp hn'

variable (F : Type) [Field F] [NumberField F]
 local instance adicCompletionMeasurableSpaceFiniteLocalUnitsIntegrability (v : HeightOneSpectrum (𝓞 F)) :
    MeasurableSpace (v.adicCompletion F) := borel _
 local instance adicCompletionBorelSpaceFiniteLocalUnitsIntegrability (v : HeightOneSpectrum (𝓞 F)) :
    BorelSpace (v.adicCompletion F) := ⟨rfl⟩

theorem finiteUnitsMellin_integrable
    (v : HeightOneSpectrum (𝓞 F))
    (g : v.adicCompletion F → ℂ)
    (hlc : IsLocallyConstant g) (hc : HasCompactSupport g)
    (ν : Measure (v.adicCompletion F)ˣ) [ν.IsHaarMeasure]
    (z : ℂ) (hz : 0 < z.re) :
    Integrable (fun x : (v.adicCompletion F)ˣ =>
      g x.val * (‖x.val‖ : ℂ) ^ z) ν := by
  letI : NontriviallyNormedField (v.adicCompletion F) :=
    Valued.toNontriviallyNormedField (v.adicCompletion F) ℤᵐ⁰
  exact finite_generic g hlc.continuous hc ν z hz

end
end DedekindZetaZeroFree.ProbeSheetGlobalIntegrability

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Mellin.LocalUnitsTensorIntegrability
section








section

namespace DedekindZetaZeroFree.ProbeSheetGlobalIntegrability
noncomputable section
open MeasureTheory Set

local instance : BorelSpace ℝˣ := ⟨by
  change MeasurableSpace.comap Units.val (borel ℝ) = borel ℝˣ
  rw [Units.isEmbedding_val₀.isInducing.eq_induced, borel_comap]⟩

 def shell (a : ℝ) (n : ℕ) : Set ℝˣ :=
  {x | a ^ n ≤ ‖x.val‖ ∧ ‖x.val‖ ≤ 2 * a ^ n}

private lemma compact_shell (a : ℝ) (ha : 0 < a) (n : ℕ) : IsCompact (shell a n) := by
  apply Units.isEmbedding_val₀.isCompact_iff.mpr
  have he : Units.val '' shell a n = {x : ℝ | a ^ n ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * a ^ n} := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩; exact hu
    · intro hx
      have hx0 : x ≠ 0 := by
        intro h; simp [h] at hx
        exact (not_le_of_gt (pow_pos ha n)) hx.1
      exact ⟨Units.mk0 x hx0, hx, rfl⟩
  rw [he]
  have h := (isCompact_closedBall (0 : ℝ) (2 * a ^ n)).inter_left
    (isClosed_le continuous_const continuous_norm : IsClosed {x : ℝ | a ^ n ≤ ‖x‖})
  simpa only [Metric.closedBall, dist_zero_right, setOf_and] using h

private lemma measure_shell (ν : Measure ℝˣ) [ν.IsHaarMeasure]
    (a : ℝ) (ha : 0 < a) (n : ℕ) : ν (shell a n) = ν (shell a 0) := by
  let u : ℝˣ := Units.mk0 (a ^ n) (ne_of_gt (pow_pos ha n))
  have he : (fun x : ℝˣ => u * x) ⁻¹' shell a n = shell a 0 := by
    ext x
    simp only [shell, mem_preimage, mem_setOf_eq, Units.val_mul, u, Units.val_mk0,
      norm_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos ha n), pow_zero, mul_one]
    constructor
    · intro h
      exact ⟨(le_mul_iff_one_le_right (pow_pos ha n)).mp h.1,
        (mul_le_mul_iff_right₀ (pow_pos ha n)).mp (by simpa [mul_comm] using h.2)⟩
    · intro h
      constructor
      · exact (le_mul_iff_one_le_right (pow_pos ha n)).mpr h.1
      · simpa [mul_comm] using (mul_le_mul_of_nonneg_right h.2 (pow_pos ha n).le)
  rw [← he, measure_preimage_mul]

private lemma shell_integrable (ν : Measure ℝˣ) [ν.IsHaarMeasure]
    (f : ℝˣ → ℂ) (hf : Continuous f)
    (a : ℝ) (ha : 0 < a) (B r : ℝ) (hB : 0 ≤ B) (hr0 : 0 ≤ r) (hr : r < 1)
    (hb : ∀ n, ∀ x ∈ shell a n, ‖f x‖ ≤ B * r ^ n) :
    IntegrableOn f (⋃ n, shell a n) ν := by
  have hc := compact_shell a ha
  have hi : ∀ n, IntegrableOn f (shell a n) ν :=
    fun n => hf.continuousOn.integrableOn_compact (hc n)
  apply integrableOn_iUnion_of_summable_integral_norm hi
  apply Summable.of_nonneg_of_le (fun n => integral_nonneg (fun x => norm_nonneg _))
    (fun n => ?_) ((summable_geometric_of_lt_one hr0 hr).mul_left (ν.real (shell a 0) * B))
  calc
    (∫ x in shell a n, ‖f x‖ ∂ν) ≤ ∫ _ in shell a n, B * r ^ n ∂ν :=
      integral_mono_ae (hi n).norm (integrableOn_const (hc n).measure_lt_top.ne)
        ((ae_restrict_mem (hc n).measurableSet).mono (fun x hx => hb n x hx))
    _ = (ν.real (shell a 0) * B) * r ^ n := by
      simp [measureReal_def, measure_shell ν a ha n, mul_assoc]

private lemma weight_norm (g : SchwartzMap ℝ ℂ) (z : ℂ) (x : ℝˣ) :
    ‖g x.val * ((‖x.val‖ ^ 2 : ℝ) : ℂ) ^ z‖ = ‖g x.val‖ * ‖x.val‖ ^ (2 * z.re) := by
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (pow_pos (norm_pos_iff.mpr x.ne_zero) 2)]
  congr 1
  exact (Real.rpow_natCast_mul (norm_nonneg _) 2 z.re).symm

private lemma weighted_bound (g : SchwartzMap ℝ ℂ) (z : ℂ) (x : ℝˣ) (k : ℕ) :
    ‖g x.val * ((‖x.val‖ ^ 2 : ℝ) : ℂ) ^ z‖ ≤
      SchwartzMap.seminorm ℝ k 0 g * ‖x.val‖ ^ (2 * z.re - k) := by
  rw [weight_norm]
  have hx : 0 < ‖x.val‖ := norm_pos_iff.mpr x.ne_zero
  have h := mul_le_mul_of_nonneg_right (g.norm_pow_mul_le_seminorm ℝ k x.val)
    (Real.rpow_nonneg hx.le (2 * z.re - k))
  calc
    ‖g x.val‖ * ‖x.val‖ ^ (2 * z.re) =
        (‖x.val‖ ^ k * ‖g x.val‖) * ‖x.val‖ ^ (2 * z.re - k) := by
      rw [← Real.rpow_natCast, mul_right_comm, ← Real.rpow_add hx,
        show (k : ℝ) + (2 * z.re - k) = 2 * z.re by ring]
      exact mul_comm _ _
    _ ≤ _ := h

private lemma cover : (⋃ n, shell (1/2) n) ∪ (⋃ n, shell 2 n) = (univ : Set ℝˣ) := by
  apply eq_univ_of_forall
  intro x
  have hx : 0 < ‖x.val‖ := norm_pos_iff.mpr x.ne_zero
  by_cases hx1 : 1 ≤ ‖x.val‖
  · obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near hx1 (by norm_num : (1 : ℝ) < 2)
    exact Or.inr (mem_iUnion.mpr ⟨n, hn, by simpa [pow_succ, mul_comm] using hn'.le⟩)
  · obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near_of_lt_one hx (le_of_not_ge hx1)
      (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (1/2 : ℝ) < 1)
    exact Or.inl (mem_iUnion.mpr ⟨n+1, hn.le, by
      have he : (2 : ℝ) * (1/2) ^ (n+1) = (1/2) ^ n := by rw [pow_succ]; ring
      rwa [he]⟩)

theorem schwartz_realUnitsMellin_integrable
    (g : SchwartzMap ℝ ℂ) (ν : Measure ℝˣ) [ν.IsHaarMeasure]
    (z : ℂ) (hz : 0 < z.re) :
    Integrable (fun x : ℝˣ => g x.val * ((‖x.val‖ ^ 2 : ℝ) : ℂ) ^ z) ν := by
  let f : ℝˣ → ℂ := fun x => g x.val * ((‖x.val‖ ^ 2 : ℝ) : ℂ) ^ z
  have hf : Continuous f := g.continuous.comp Units.continuous_val |>.mul
    ((Complex.continuous_ofReal_cpow_const hz).comp (Units.continuous_val.norm.pow 2))
  have hs : 0 < 2 * z.re := by positivity
  have hsmall : IntegrableOn f (⋃ n, shell (1/2) n) ν := by
    apply shell_integrable ν f hf (1/2) (by norm_num)
      (SchwartzMap.seminorm ℝ 0 0 g * 2 ^ (2 * z.re)) ((1/2) ^ (2 * z.re))
      (by positivity) (by positivity) (Real.rpow_lt_one (by norm_num) (by norm_num) hs)
    intro n x hx
    change (1/2 : ℝ) ^ n ≤ ‖x.val‖ ∧ ‖x.val‖ ≤ 2 * (1/2) ^ n at hx
    change ‖g x.val * ((‖x.val‖ ^ 2 : ℝ) : ℂ) ^ z‖ ≤ _
    rw [weight_norm]
    calc
      ‖g x.val‖ * ‖x.val‖ ^ (2 * z.re) ≤
          SchwartzMap.seminorm ℝ 0 0 g * (2 * (1/2 : ℝ) ^ n) ^ (2 * z.re) :=
        mul_le_mul (g.norm_le_seminorm ℝ x.val)
          (Real.rpow_le_rpow (norm_nonneg _) hx.2 hs.le) (by positivity) (by positivity)
      _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity),
        ← Real.rpow_pow_comm (by norm_num)]; ring
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * z.re)
  have hlarge : IntegrableOn f (⋃ n, shell 2 n) ν := by
    apply shell_integrable ν f hf 2 (by norm_num)
      (SchwartzMap.seminorm ℝ k 0 g) (2 ^ (2 * z.re - k))
      (by positivity) (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hk))
    intro n x hx
    change (2 : ℝ) ^ n ≤ ‖x.val‖ ∧ ‖x.val‖ ≤ 2 * 2 ^ n at hx
    apply (weighted_bound g z x k).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.rpow_pow_comm (by norm_num)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hx.1 (sub_nonpos.mpr hk.le)
  have hi := hsmall.union hlarge
  rwa [cover, integrableOn_univ] at hi

end
end DedekindZetaZeroFree.ProbeSheetGlobalIntegrability

end

section

namespace DedekindZetaZeroFree.ProbeSheetGlobalIntegrability
noncomputable section
open scoped Classical NumberField
open NumberField IsDedekindDomain MeasureTheory

variable (F : Type) [Field F] [NumberField F]
 local instance adicCompletionMeasurableSpaceLocalUnitsTensorIntegrability (v : HeightOneSpectrum (𝓞 F)) :
    MeasurableSpace (v.adicCompletion F) := borel _
 local instance adicCompletionBorelSpaceLocalUnitsTensorIntegrability (v : HeightOneSpectrum (𝓞 F)) :
    BorelSpace (v.adicCompletion F) := ⟨rfl⟩

 def prodUnitsC (M N : Type*) [Monoid M] [Monoid N]
    [TopologicalSpace M] [TopologicalSpace N] : (M × N)ˣ ≃ₜ* Mˣ × Nˣ where
  __ := MulEquiv.prodUnits
  continuous_toFun := Homeomorph.prodUnits.continuous
  continuous_invFun := Homeomorph.prodUnits.symm.continuous

 def prodCongrC {M N P Q : Type*} [Monoid M] [Monoid N] [Monoid P] [Monoid Q]
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P] [TopologicalSpace Q]
    (e : M ≃ₜ* N) (f : P ≃ₜ* Q) : M × P ≃ₜ* N × Q where
  __ := e.toMulEquiv.prodCongr f.toMulEquiv
  continuous_toFun := e.continuous.prodMap f.continuous
  continuous_invFun := e.symm.continuous.prodMap f.symm.continuous

 def archC : InfiniteAdeleRing F ≃ₜ* mixedEmbedding.mixedSpace F where
  __ := (InfiniteAdeleRing.ringEquiv_mixedSpace F).toMulEquiv
  continuous_toFun := (sArchModel_comparison F).1
  continuous_invFun := (sArchModel_comparison F).2.1

 def coordinates (S : Finset (HeightOneSpectrum (𝓞 F))) :
    (SLocalProduct F S)ˣ ≃ₜ*
      ((({v : InfinitePlace F // v.IsReal} → ℝˣ) ×
        ({v : InfinitePlace F // v.IsComplex} → ℂˣ)) ×
        ((v : S) → (v.val.adicCompletion F)ˣ)) :=
  (prodUnitsC _ _).trans (prodCongrC
    ((Units.mapContinuousMulEquiv (archC F)).trans
      ((prodUnitsC _ _).trans
        (prodCongrC ContinuousMulEquiv.piUnits ContinuousMulEquiv.piUnits)))
    ContinuousMulEquiv.piUnits)

 lemma unitsBorel {K : Type*} [Monoid K] [TopologicalSpace K]
    [MeasurableSpace K] [BorelSpace K]
    (he : Topology.IsEmbedding (Units.val : Kˣ → K)) : BorelSpace Kˣ := ⟨by
  change MeasurableSpace.comap Units.val ‹MeasurableSpace K› = borel Kˣ
  rw [BorelSpace.measurable_eq (α := K), he.isInducing.eq_induced, borel_comap]⟩

 local instance fieldUnitsBorel {K : Type*} [Field K] [TopologicalSpace K]
    [ContinuousInv₀ K] [MeasurableSpace K] [BorelSpace K] : BorelSpace Kˣ :=
  unitsBorel Units.isEmbedding_val₀

private lemma cpow_prod {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (z : ℂ) :
    ((∏ i ∈ s, a i : ℝ) : ℂ) ^ z = ∏ i ∈ s, (a i : ℂ) ^ z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (ha i (by simp))
      (Finset.prod_nonneg (s := s) (fun j hj => ha j (by simp [hj]))),
      ih (fun j hj => ha j (by simp [hj])), Finset.prod_insert hi]

private lemma archNormProd (a : InfiniteAdeleRing F) :
    (∏ v : InfinitePlace F, ‖a v‖ ^ 2) =
      (∏ v : {v : InfinitePlace F // v.IsReal},
        ‖((InfiniteAdeleRing.ringEquiv_mixedSpace F a).1 v)‖ ^ 2) *
      (∏ v : {v : InfinitePlace F // v.IsComplex},
        ‖((InfiniteAdeleRing.ringEquiv_mixedSpace F a).2 v)‖ ^ 2) := by
  classical
  have hr (v : {v : InfinitePlace F // v.IsReal}) :
      ‖(InfiniteAdeleRing.ringEquiv_mixedSpace F a).1 v‖ = ‖a v‖ :=
    (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal v.prop).norm_map_of_map_zero
      (map_zero _) _
  have hc (v : {v : InfinitePlace F // v.IsComplex}) :
      ‖(InfiniteAdeleRing.ringEquiv_mixedSpace F a).2 v‖ = ‖a v‖ :=
    (InfinitePlace.Completion.isometry_extensionEmbedding v.val).norm_map_of_map_zero
      (map_zero _) _
  simp_rw [hr, hc]
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun v : InfinitePlace F => v.IsReal)]
  congr 1
  exact Fintype.prod_equiv (Equiv.subtypeEquivRight (fun v : InfinitePlace F =>
    v.not_isReal_iff_isComplex)) _ _ (fun _ => rfl)

theorem tensor_units_mellin_integrable
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (h : SLocalProduct F S → ℂ) (c : ℂ)
    (gReal : (v : {v : InfinitePlace F // v.IsReal}) → ℝ → ℂ)
    (gComplex : (v : {v : InfinitePlace F // v.IsComplex}) → ℂ → ℂ)
    (gFinite : (v : ↥S) → v.val.adicCompletion F → ℂ)
    (htensor : ∀ x, h x = c *
      ((∏ v, gReal v ((InfiniteAdeleRing.ringEquiv_mixedSpace F x.1).1 v)) *
       (∏ v, gComplex v ((InfiniteAdeleRing.ringEquiv_mixedSpace F x.1).2 v)) *
       ∏ v : ↥S, gFinite v (x.2 v)))
    (z : ℂ)
    (hReal : ∀ v (ν : Measure ℝˣ), ν.IsHaarMeasure →
      Integrable (fun x : ℝˣ => gReal v x.val * ((‖x.val‖ ^ 2 : ℝ) : ℂ) ^ z) ν)
    (hComplex : ∀ v (ν : Measure ℂˣ), ν.IsHaarMeasure →
      Integrable (fun x : ℂˣ => gComplex v x.val * ((‖x.val‖ ^ 2 : ℝ) : ℂ) ^ z) ν)
    (hFinite : ∀ v (ν : Measure (v.val.adicCompletion F)ˣ), ν.IsHaarMeasure →
      Integrable (fun x : (v.val.adicCompletion F)ˣ =>
        gFinite v x.val * (‖x.val‖ : ℂ) ^ z) ν)
    (ν : @Measure (SLocalProduct F S)ˣ
      (@Units.instMeasurableSpace (SLocalProduct F S) _ (borel _)))
    (hν : @Measure.IsHaarMeasure (SLocalProduct F S)ˣ _ _
      (@Units.instMeasurableSpace (SLocalProduct F S) _ (borel _)) ν) :
    Integrable (fun y : (SLocalProduct F S)ˣ =>
      h y.val * (ProbeWeight.modulus F S y : ℂ) ^ z) ν := by
  classical
  letI : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  letI : ∀ v : S, TopologicalSpace.SeparableSpace (v.val.adicCompletion F) :=
    fun v => TopologicalSpace.SeparableSpace.of_denseRange _ (v.val.denseRange_algebraMap F)
  letI : ∀ v : S, SecondCountableTopology (v.val.adicCompletion F) := fun _ => inferInstance
  letI : SecondCountableTopology ℝˣ := Units.isEmbedding_val₀.secondCountableTopology
  letI : SecondCountableTopology ℂˣ := Units.isEmbedding_val₀.secondCountableTopology
  letI : ∀ v : S, SecondCountableTopology (v.val.adicCompletion F)ˣ := fun _ =>
    Units.isEmbedding_val₀.secondCountableTopology
  let e := coordinates F S
  letI : SecondCountableTopology (SLocalProduct F S)ˣ :=
    e.toHomeomorph.secondCountableTopology
  letI : MeasurableSpace (SLocalProduct F S) := borel _
  letI : BorelSpace (SLocalProduct F S) := ⟨rfl⟩
  have hb : BorelSpace (SLocalProduct F S)ˣ := by
    apply unitsBorel
    let e0 := (prodUnitsC (InfiniteAdeleRing F) ((v : S) → v.val.adicCompletion F)).trans
      (prodCongrC ContinuousMulEquiv.piUnits ContinuousMulEquiv.piUnits)
    have hi := ((Topology.IsEmbedding.piMap (fun v : InfinitePlace F =>
      (Units.isEmbedding_val₀ (G₀ := v.Completion)))).prodMap
      (Topology.IsEmbedding.piMap (fun v : S =>
        (Units.isEmbedding_val₀ (G₀ := v.val.adicCompletion F)))))
    exact hi.comp e0.toHomeomorph.isEmbedding
  letI := hb
  letI := hν
  let μR : Measure ℝˣ := Measure.haar
  let μC : Measure ℂˣ := Measure.haar
  let μF : (v : S) → Measure (v.val.adicCompletion F)ˣ := fun _ => Measure.haar
  let μ := ((Measure.pi (fun _ : {v : InfinitePlace F // v.IsReal} => μR)).prod
    (Measure.pi (fun _ : {v : InfinitePlace F // v.IsComplex} => μC))).prod
      (Measure.pi μF)
  let kR := fun (v : {v : InfinitePlace F // v.IsReal}) (x : ℝˣ) =>
    gReal v x.val * ((‖x.val‖ ^ 2 : ℝ) : ℂ) ^ z
  let kC := fun (v : {v : InfinitePlace F // v.IsComplex}) (x : ℂˣ) =>
    gComplex v x.val * ((‖x.val‖ ^ 2 : ℝ) : ℂ) ^ z
  let kF := fun (v : S) (x : (v.val.adicCompletion F)ˣ) =>
    gFinite v x.val * (‖x.val‖ : ℂ) ^ z
  let k := fun p : (({v : InfinitePlace F // v.IsReal} → ℝˣ) ×
    ({v : InfinitePlace F // v.IsComplex} → ℂˣ)) ×
      ((v : S) → (v.val.adicCompletion F)ˣ) => c * (((∏ v, kR v (p.1.1 v)) * (∏ v, kC v (p.1.2 v))) *
    ∏ v : S, kF v (p.2 v))
  have hk : Integrable k μ := by
    exact (((Integrable.fintype_prod (fun v => hReal v μR inferInstance)).mul_prod
      (Integrable.fintype_prod (fun v => hComplex v μC inferInstance))).mul_prod
        (Integrable.fintype_prod_dep (fun v => hFinite v (μF v) inferInstance))).const_mul c
  have hμR : μR.IsHaarMeasure := by dsimp [μR]; infer_instance
  have hμC : μC.IsHaarMeasure := by dsimp [μC]; infer_instance
  have hμF : ∀ v, (μF v).IsHaarMeasure := by intro v; dsimp [μF]; infer_instance
  letI := hμR
  letI := hμC
  letI := hμF
  have hmulR : MeasurableMul ℝˣ := inferInstance
  have hmulC : MeasurableMul ℂˣ := inferInstance
  have hmulF : ∀ v : S, MeasurableMul (v.val.adicCompletion F)ˣ := fun _ => inferInstance
  have hμ : μ.IsHaarMeasure := by
    dsimp only [μ]
    exact Measure.prod.instIsHaarMeasure _ _
  letI := hμ
  let ν' := Measure.map e ν
  have hν' : ν'.IsHaarMeasure := e.isHaarMeasure_map ν
  letI := hν'
  have hk' : Integrable k ν' := by
    rw [Measure.isMulLeftInvariant_eq_smul ν' μ]
    exact hk.smul_measure_nnreal
  have hcomp := e.toHomeomorph.measurableEmbedding.integrable_map_iff.mp hk'
  apply hcomp.congr
  filter_upwards [] with y
  dsimp [Function.comp_def, k, kR, kC, kF]
  change c * (((∏ v, gReal v ((InfiniteAdeleRing.ringEquiv_mixedSpace F y.val.1).1 v) *
    ((‖(InfiniteAdeleRing.ringEquiv_mixedSpace F y.val.1).1 v‖ ^ 2 : ℝ) : ℂ) ^ z) *
    (∏ v, gComplex v ((InfiniteAdeleRing.ringEquiv_mixedSpace F y.val.1).2 v) *
    ((‖(InfiniteAdeleRing.ringEquiv_mixedSpace F y.val.1).2 v‖ ^ 2 : ℝ) : ℂ) ^ z)) *
    ∏ v : S, gFinite v (y.val.2 v) * (‖y.val.2 v‖ : ℂ) ^ z) = _
  rw [htensor]
  simp only [Finset.prod_mul_distrib]
  rw [ProbeWeight.modulus, archNormProd F]
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg
    (mul_nonneg (Finset.prod_nonneg (fun _ _ => sq_nonneg _))
      (Finset.prod_nonneg (fun _ _ => sq_nonneg _)))
    (Finset.prod_nonneg (fun _ _ => norm_nonneg _)),
    Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg
    (Finset.prod_nonneg (fun _ _ => sq_nonneg _))
    (Finset.prod_nonneg (fun _ _ => sq_nonneg _))]
  rw [cpow_prod _ _ (fun _ _ => sq_nonneg _) z,
    cpow_prod _ _ (fun _ _ => sq_nonneg _) z,
    cpow_prod _ _ (fun _ _ => norm_nonneg _) z]
  ring

end
end DedekindZetaZeroFree.ProbeSheetGlobalIntegrability

end

section
namespace DedekindZetaZeroFree.ProbeSheetFourierMellinBounds
noncomputable section
open scoped Classical NumberField
open NumberField IsDedekindDomain MeasureTheory
variable {F : Type} [Field F] [NumberField F]

theorem schwartz_complexNormMellin_integrable
    (g : SchwartzMap ℂ ℂ) (μ : Measure ℂ) [μ.IsAddHaarMeasure]
    (s : ℝ) (hs : 0 < s) :
    Integrable (complexNormMellinIntegrand g s) μ := by
  have hmeas : AEStronglyMeasurable (complexNormMellinIntegrand g s) μ := by
    apply Measurable.aestronglyMeasurable
    exact Measurable.ite (measurableSet_singleton 0) measurable_const
      (g.continuous.measurable.mul (Complex.measurable_ofReal.comp
        ((measurable_norm.pow_const 2).pow_const _)))
  have hnorm (x : ℂ) (hx : x ≠ 0) :
      ‖complexNormMellinIntegrand g s x‖ = ‖g x‖ * ‖x‖ ^ (2 * (s - 1)) := by
    simp only [complexNormMellinIntegrand, if_neg hx, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (sq_nonneg _) _)]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg x)]
    norm_num
  have hnear : IntegrableOn (complexNormMellinIntegrand g s)
      (Metric.ball 0 1) μ := by
    apply integrableOn_ball_of_norm_le_rpow (by simp)
      (C := SchwartzMap.seminorm ℂ 0 0 g) (α := 2 * (1 - s))
      (by simp; linarith) _ hmeas
    apply Filter.Eventually.of_forall
    intro x
    by_cases hx : x = 0
    · simp only [hx, complexNormMellinIntegrand, ↓reduceIte, norm_zero]
      exact mul_nonneg (apply_nonneg _ _) (Real.rpow_nonneg (by norm_num) _)
    · rw [hnorm x hx]
      rw [show -(2 * (1 - s)) = 2 * (s - 1) by ring]
      exact mul_le_mul_of_nonneg_right (g.norm_le_seminorm ℂ x)
        (Real.rpow_nonneg (norm_nonneg x) _)
  obtain ⟨k, hk⟩ := exists_nat_ge (2 * (s - 1))
  have hfar : IntegrableOn (complexNormMellinIntegrand g s)
      (Metric.ball 0 1)ᶜ μ := by
    apply (g.integrable_pow_mul μ k).restrict.mono' hmeas.restrict
    filter_upwards [self_mem_ae_restrict (measurableSet_ball.compl)] with x hx
    have hnx : 1 ≤ ‖x‖ := by simpa using hx
    have hx0 : x ≠ 0 := by intro h; norm_num [h] at hnx
    rw [hnorm x hx0, mul_comm (‖x‖ ^ k)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg (g x))
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hnx hk
  simpa using hnear.union hfar

theorem schwartz_complexMellin_withDensity_integrable
    (g : SchwartzMap ℂ ℂ) (μ : Measure ℂ) [μ.IsAddHaarMeasure]
    (z : ℂ) (hz : 0 < z.re) :
    Integrable (fun x : ℂ => g x * ((‖x‖ ^ 2 : ℝ) : ℂ) ^ z)
      ((μ : Measure ℂ).withDensity
        (fun x => ENNReal.ofReal ((Real.pi * ‖x‖ ^ 2)⁻¹))) := by
  have hd : Measurable (fun x : ℂ => ENNReal.ofReal ((Real.pi * ‖x‖ ^ 2)⁻¹)) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  rw [integrable_withDensity_iff_integrable_smul₀' hd.aemeasurable
    (Filter.Eventually.of_forall (fun x => ENNReal.ofReal_lt_top))]
  have hm : AEStronglyMeasurable (fun x : ℂ =>
      (Real.pi * ‖x‖ ^ 2)⁻¹ • (g x * ((‖x‖ ^ 2 : ℝ) : ℂ) ^ z)) μ := by
    apply Measurable.aestronglyMeasurable
    exact (by fun_prop : Measurable (fun x : ℂ => (Real.pi * ‖x‖ ^ 2)⁻¹)).smul
      (g.continuous.mul ((Complex.continuous_ofReal_cpow_const hz).comp
        (continuous_norm.pow 2))).measurable
  have hbound := (schwartz_complexNormMellin_integrable g μ z.re hz).norm.const_mul Real.pi⁻¹
  apply hbound.mono' ?_ ?_
  · convert hm using 1
    funext x
    rw [ENNReal.toReal_ofReal (by positivity)]
  · apply Filter.Eventually.of_forall
    intro x
    rw [ENNReal.toReal_ofReal (by positivity)]
    by_cases hx : x = 0
    · subst x
      simp [complexNormMellinIntegrand]
    · have hn : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
      simp only [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ (Real.pi * ‖x‖ ^ 2)⁻¹), norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos hn, complexNormMellinIntegrand,
        if_neg hx, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hn.le _)]
      rw [mul_inv_rev, Real.rpow_sub hn, Real.rpow_one]
      exact le_of_eq (by ring)

theorem schwartz_complexUnitsMellin_integrable
    (g : SchwartzMap ℂ ℂ) (μ : Measure ℂ) [μ.IsAddHaarMeasure]
    (z : ℂ) (hz : 0 < z.re) :
    Integrable (fun x : ℂˣ => g x.val * ((‖x.val‖ ^ 2 : ℝ) : ℂ) ^ z)
      (Measure.comap Units.val
        (μ.withDensity (fun x => ENNReal.ofReal ((Real.pi * ‖x‖ ^ 2)⁻¹)))) := by
  letI : BorelSpace ℂˣ := ⟨by
    change MeasurableSpace.comap Units.val (inferInstance : MeasurableSpace ℂ) = borel ℂˣ
    rw [(Units.isEmbedding_val₀ (G₀ := ℂ)).eq_induced, borel_comap]
    rfl⟩
  have he : MeasurableEmbedding (Units.val : ℂˣ → ℂ) :=
    IsOpenUnits.isOpenEmbedding_unitsVal.measurableEmbedding
  exact he.integrableOn_range_iff_comap.mp
    (schwartz_complexMellin_withDensity_integrable g μ z hz).integrableOn

theorem integrable_of_isHaarMeasure
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G]
    [SecondCountableTopology G] (μ ν : Measure G) [μ.IsHaarMeasure] [ν.IsHaarMeasure]
    {f : G → ℂ} (hf : Integrable f μ) : Integrable f ν := by
  rw [Measure.isMulLeftInvariant_eq_smul ν μ]
  exact hf.smul_measure ENNReal.coe_ne_top

private theorem complex_addHaar_map_mul (μ : Measure ℂ) [μ.IsAddHaarMeasure] (c : ℂ) (hc : c ≠ 0) :
    μ.map (fun x => c*x) = (ENNReal.ofReal (‖c‖ ^ 2))⁻¹ • μ := by
  let L : ℂ →ₗ[ℝ] ℂ := Algebra.lmul ℝ ℂ c
  have hdet : L.det = ‖c‖ ^ 2 := by
    rw [← LinearMap.det_toMatrix Complex.basisOneI]
    have hmat : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L =
        !![c.re, -c.im; c.im, c.re] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [LinearMap.toMatrix_apply, L, Complex.basisOneI]
    rw [hmat, Matrix.det_fin_two, Complex.sq_norm]
    simp [Complex.normSq_apply]
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar μ
    (f := L) (by rw [hdet]; positivity)
  convert hmap using 1
  · rfl
  · rw [hdet, abs_of_nonneg (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]

private theorem complexUnits_density_left (μ : Measure ℂ) [μ.IsAddHaarMeasure] :
    (Measure.comap Units.val
      (μ.withDensity (fun x : ℂ => ENNReal.ofReal ((Real.pi * ‖x‖ ^ 2)⁻¹)))).IsMulLeftInvariant := by
  letI : BorelSpace ℂˣ := ⟨by
    change MeasurableSpace.comap Units.val (inferInstance : MeasurableSpace ℂ) = borel ℂˣ
    rw [(Units.isEmbedding_val₀ (G₀ := ℂ)).eq_induced, borel_comap]
    rfl⟩
  let ev := (IsOpenUnits.isOpenEmbedding_unitsVal (M := ℂ)).measurableEmbedding
  let D := fun x : ℂ => ENNReal.ofReal ((Real.pi * ‖x‖ ^ 2)⁻¹)
  have hD : Measurable D := by dsimp [D]; fun_prop
  constructor
  intro g
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs]
  change (μ.withDensity D).comap Units.val ((fun x => g * x) ⁻¹' s) =
    (μ.withDensity D).comap Units.val s
  rw [ev.comap_apply, ev.comap_apply]
  have hpre : Units.val '' ((fun x => g * x) ⁻¹' s) =
      (fun x : ℂ => (g : ℂ) * x) ⁻¹' (Units.val '' s) := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨g * u, hu, by simp⟩
    · rintro ⟨u, hu, he⟩
      refine ⟨g⁻¹ * u, ?_, ?_⟩
      · simpa using hu
      · change ((g⁻¹ * u : ℂˣ) : ℂ) = x
        simp only [Units.val_mul]
        rw [he]; simp
  rw [hpre, withDensity_apply _ (by exact (ev.measurableSet_image.mpr hs).preimage (by fun_prop)),
    withDensity_apply _ (ev.measurableSet_image.mpr hs)]
  have hscale := complex_addHaar_map_mul μ (g : ℂ) g.ne_zero
  have hmul (x : ℂ) : D ((g : ℂ) * x) = (ENNReal.ofReal (‖(g : ℂ)‖ ^ 2))⁻¹ * D x := by
    dsimp [D]
    rw [norm_mul, mul_pow, show Real.pi * (‖(g : ℂ)‖ ^ 2 * ‖x‖ ^ 2) =
      ‖(g : ℂ)‖ ^ 2 * (Real.pi * ‖x‖ ^ 2) by ring, mul_inv,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos
        (pow_pos (norm_pos_iff.mpr g.ne_zero) 2)]
  have hm := setLIntegral_map (μ := μ) (g := fun x : ℂ => (g : ℂ) * x)
    (s := Units.val '' s) (ev.measurableSet_image.mpr hs) hD (by fun_prop)
  rw [hscale, Measure.restrict_smul, lintegral_smul_measure] at hm
  simp only [ENNReal.smul_def, smul_eq_mul] at hm
  simp_rw [hmul] at hm
  rw [lintegral_const_mul _ hD] at hm
  exact (ENNReal.mul_right_inj (by simp) (by simp [norm_pos_iff.mpr g.ne_zero])).mp hm.symm

theorem complexUnits_density_isHaarMeasure (μ : Measure ℂ) [μ.IsAddHaarMeasure] :
    (Measure.comap Units.val
      (μ.withDensity (fun x : ℂ => ENNReal.ofReal ((Real.pi * ‖x‖ ^ 2)⁻¹)))).IsHaarMeasure := by
  letI : BorelSpace ℂˣ := ⟨by
    change MeasurableSpace.comap Units.val (inferInstance : MeasurableSpace ℂ) = borel ℂˣ
    rw [(Units.isEmbedding_val₀ (G₀ := ℂ)).eq_induced, borel_comap]
    rfl⟩
  let ev := (IsOpenUnits.isOpenEmbedding_unitsVal (M := ℂ)).measurableEmbedding
  let D := fun x : ℂ => ENNReal.ofReal ((Real.pi * ‖x‖ ^ 2)⁻¹)
  have hD : Measurable D := by dsimp [D]; fun_prop
  letI := complexUnits_density_left μ
  obtain ⟨K, hK, hKmem⟩ := exists_compact_mem_nhds (1 : ℂˣ)
  have hint : (interior K).Nonempty := ⟨1, mem_interior_iff_mem_nhds.mpr hKmem⟩
  apply Measure.isHaarMeasure_of_isCompact_nonempty_interior _ K hK hint
  · rw [ev.comap_apply]
    change (μ.withDensity D) (Units.val '' K) ≠ 0
    apply mt (withDensity_apply_eq_zero (μ := μ) (s := Units.val '' K) hD).mp
    have heq : {x | D x ≠ 0} ∩ (Units.val '' K) = Units.val '' K := by
      apply Set.inter_eq_right.mpr
      rintro x ⟨u, hu, rfl⟩
      exact (ENNReal.ofReal_pos.mpr (inv_pos.mpr (mul_pos Real.pi_pos
        (pow_pos (norm_pos_iff.mpr u.ne_zero) 2)))).ne'
    rw [heq]
    have hpos : 0 < μ (Units.val '' interior K) :=
      (IsOpenUnits.isOpenEmbedding_unitsVal.isOpenMap _ isOpen_interior).measure_pos μ
        (hint.image _)
    exact (hpos.trans_le (measure_mono (Set.image_mono interior_subset))).ne'
  · rw [ev.comap_apply, withDensity_apply _ ((hK.image Units.continuous_val).measurableSet)]
    have hc : ContinuousOn (fun x : ℂ => (Real.pi * ‖x‖ ^ 2)⁻¹) (Units.val '' K) := by
      apply ContinuousOn.inv₀ (by fun_prop)
      rintro x ⟨u, hu, rfl⟩
      exact (mul_pos Real.pi_pos (pow_pos (norm_pos_iff.mpr u.ne_zero) 2)).ne'
    have hi := ContinuousOn.integrableOn_compact (μ := μ) (hK.image Units.continuous_val) hc
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (fun x => by positivity))]
    exact ENNReal.ofReal_ne_top

theorem schwartz_complexUnitsMellin_integrable_of_isHaarMeasure
    (g : SchwartzMap ℂ ℂ) (ν : Measure ℂˣ) [ν.IsHaarMeasure]
    (z : ℂ) (hz : 0 < z.re) :
    Integrable (fun x : ℂˣ => g x.val * ((‖x.val‖ ^ 2 : ℝ) : ℂ) ^ z) ν := by
  letI : BorelSpace ℂˣ := ⟨by
    change MeasurableSpace.comap Units.val (inferInstance : MeasurableSpace ℂ) = borel ℂˣ
    rw [(Units.isEmbedding_val₀ (G₀ := ℂ)).eq_induced, borel_comap]
    rfl⟩
  letI : SecondCountableTopology ℂˣ :=
    (Units.isEmbedding_val₀ (G₀ := ℂ)).secondCountableTopology
  let μ₀ : Measure ℂˣ := Measure.comap Units.val
    (volume.withDensity (fun x : ℂ => ENNReal.ofReal ((Real.pi * ‖x‖ ^ 2)⁻¹)))
  letI : μ₀.IsHaarMeasure := complexUnits_density_isHaarMeasure volume
  exact integrable_of_isHaarMeasure μ₀ ν
    (schwartz_complexUnitsMellin_integrable g volume z hz)

theorem fourier_mellin_integrable
    (A : SArithmeticData F)
    (e : (v : ↥A.Sf) → AddChar (v.val.adicCompletion F) Circle)
    (he : ∀ v, Continuous (e v)) (hne : ∀ v, e v ≠ 1)
    (μ : @Measure (SLocalProduct F A.Sf) (borel _))
    (ν : @Measure (SLocalProduct F A.Sf)ˣ
      (@Units.instMeasurableSpace (SLocalProduct F A.Sf) _ (borel _)))
    (hμ : @Measure.IsAddHaarMeasure (SLocalProduct F A.Sf) _ _ (borel _) μ)
    (hν : @Measure.IsHaarMeasure (SLocalProduct F A.Sf)ˣ _ _
      (@Units.instMeasurableSpace (SLocalProduct F A.Sf) _ (borel _)) ν)
    (W0 : SLocalProduct F A.Sf → ℂ)
    (hW0 : ProbeWeight.IsAnnularTensor F A.Sf W0)
    (hcompact : HasCompactSupport W0) (hannular : tsupport W0 ⊆ {x | IsUnit x})
    (z : ℂ) (hz : 0 < z.re) :
    Integrable (fun y : (SLocalProduct F A.Sf)ˣ =>
      ProbeWeight.fourier F A.Sf e μ W0 y.val *
        (ProbeWeight.modulus F A.Sf y : ℂ) ^ z) ν := by
  obtain ⟨c, gReal, gComplex, gFinite, hFinite, htensor⟩ :=
    ProbeSheetVerticalDecay.fourier_isSchwartzTensor A.Sf e he hne μ hμ W0 hW0 hcompact
  apply ProbeSheetGlobalIntegrability.tensor_units_mellin_integrable F A.Sf
    (ProbeWeight.fourier F A.Sf e μ W0) c
    (fun v => (gReal v : ℝ → ℂ)) (fun v => (gComplex v : ℂ → ℂ)) gFinite
    htensor z _ _ _ ν hν
  · intro v νv hνv
    letI := hνv
    exact ProbeSheetGlobalIntegrability.schwartz_realUnitsMellin_integrable
      (gReal v) νv z hz
  · intro v νv hνv
    letI := hνv
    exact schwartz_complexUnitsMellin_integrable_of_isHaarMeasure (gComplex v) νv z hz
  · intro v νv hνv
    letI := hνv
    exact ProbeSheetGlobalIntegrability.finiteUnitsMellin_integrable F v.val
      (gFinite v) (hFinite v).1 (hFinite v).2 νv z hz

end
end DedekindZetaZeroFree.ProbeSheetFourierMellinBounds

end

end

-- Begin source: DedekindZetaZeroFree.ZeroDetection.Conductors.FrequencyDyadCounts
section







open scoped NumberField
open IsDedekindDomain
namespace DedekindZetaZeroFree.Detector

noncomputable def frequencyNorm (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (u : S.integer F) : ℕ :=
  Nat.card ((S.integer F) ⧸ Ideal.span ({u} : Set (S.integer F)))

def frequencyDyad (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (U : FrequencyRepresentatives F S)
    (X : ℝ) : Set U.carrier :=
  {u | let q : ℝ := (frequencyNorm F S
        ⟨(u.val : F), (U.power_free u.val u.property).1⟩ : ℝ)
    X ≤ q ∧ q < 2 * X}

theorem frequency_dyad_row_count
    (F : Type) [Field F] [NumberField F]
    (ζ12 : F) (hζ12 : IsPrimitiveRoot ζ12 12)
    (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite)
    (hSix : ∀ v : HeightOneSpectrum (𝓞 F),
      ¬ (Ideal.absNorm v.asIdeal).Coprime 6 → v ∈ S)
    [IsPrincipalIdealRing (S.integer F)] :
    ∃ C : ℝ, 0 < C ∧ ∀ U : FrequencyRepresentatives F S,
      ∀ X : ℝ, 2 ≤ X →
        (frequencyDyad F S U X).Finite ∧
        ((frequencyDyad F S U X).ncard : ℝ) ≤ C * X := by
  classical
  obtain ⟨Sf, rfl⟩ := hS.exists_finset_coe
  obtain ⟨C, hC, hcount⟩ := ProbeExteriorIdealCount.representative_count_linear F Sf
  refine ⟨2 * C + 1, by positivity, ?_⟩
  intro U X hX
  have hnorm (u : U.carrier) :
      ProbeExteriorIdealCount.elementNorm F Sf u.val =
        (frequencyNorm F (Sf : Set (HeightOneSpectrum (𝓞 F)))
          ⟨(u.val : F), (U.power_free u.val u.property).1⟩ : ℝ) := by
    let a : (Sf : Set (HeightOneSpectrum (𝓞 F))).integer F :=
      ⟨(u.val : F), (U.power_free u.val u.property).1⟩
    have ha : a ≠ 0 := by
      intro h
      have hz := congrArg (fun z : (Sf : Set (HeightOneSpectrum (𝓞 F))).integer F =>
        (z : F)) h
      exact u.val.ne_zero hz
    exact (sProductModulus_eq_principalIdeal_index F Sf a ha).2
  obtain ⟨hfin, hcard⟩ := hcount U (2 * X) (by linarith)
  have hsub : frequencyDyad F (Sf : Set (HeightOneSpectrum (𝓞 F))) U X ⊆
      {u : U.carrier | ProbeExteriorIdealCount.elementNorm F Sf u.val ≤ 2 * X} := by
    intro u hu
    change ProbeExteriorIdealCount.elementNorm F Sf u.val ≤ 2 * X
    rw [hnorm]
    exact le_of_lt hu.2
  refine ⟨hfin.subset hsub, ?_⟩
  have hn := Set.ncard_le_ncard hsub hfin
  have hn' : ((frequencyDyad F (Sf : Set (HeightOneSpectrum (𝓞 F))) U X).ncard : ℝ) ≤
      (Nat.card {u : U.carrier //
        ProbeExteriorIdealCount.elementNorm F Sf u.val ≤ 2 * X} : ℝ) := by
    exact_mod_cast hn
  calc
    _ ≤ _ := hn'
    _ ≤ C * (2 * X) := hcard
    _ ≤ (2 * C + 1) * X := by nlinarith

end DedekindZetaZeroFree.Detector

end

-- Begin source: DedekindZetaZeroFree.Moments.Comparison.PoissonMellinKernelData
section











namespace DedekindZetaZeroFree
noncomputable section
open scoped NumberField Classical
open MeasureTheory Complex
set_option maxHeartbeats 1600000

structure ComparisonPoissonCoefficientData (F : Type) [Field F] [NumberField F]
    (A : SArithmeticData F) where
  generator : A.Exterior → A.R
  generates : ∀ I, A.Generates I (generator I)
  finiteResidue : ∀ a : A.R, a ≠ 0 → Fintype (FiniteTransform.Residue A.R.toSubring a)
  character : (a : A.R) → MulChar (FiniteTransform.Residue A.R.toSubring a) ℂ
  additiveCharacter : AddChar F ℂ
  gammaTwo : ExteriorSquarefreeIdeal A.cS → ℂ
  theta : A.R → ℂ

def comparisonPoissonFiniteCoefficient
    (F : Type) [Field F] [NumberField F] (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A)
    (c : ExteriorSquarefreeIdeal A.cS) (n s : A.Exterior) (h : A.R) : ℂ := by
  let a := D.generator c.val * D.generator n ^ 3
  have ha : a ≠ 0 := mul_ne_zero (D.generates c.val).1 (pow_ne_zero _ (D.generates n).1)
  letI := D.finiteResidue (D.generator s) (D.generates s).1
  letI := D.finiteResidue a ha
  exact FiniteTransform.finiteCoefficient A.R.toSubring (D.generator s) a h
    (D.character (D.generator s)) (D.character a) D.additiveCharacter

def comparisonEulerPoissonSummand
    (F : Type) [Field F] [NumberField F] (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A) (u : A.R)
    (ξ w z : ℂ) (c : ExteriorSquarefreeIdeal A.cS) (n s r : A.Exterior) : ℂ :=
  D.gammaTwo c * D.theta (D.generator c.val * D.generator n ^ 3) *
    comparisonPoissonFiniteCoefficient F A D c n s (u * D.generator r ^ 6) *
    comparisonRealPower (A.exteriorNorm c.val) (-1 / 2 - ξ) *
    comparisonRealPower (A.exteriorNorm n) (-1 - 3 * ξ) *
    comparisonRealPower (A.exteriorNorm s) (-w) *
    comparisonRealPower (A.exteriorNorm r) (-6 * z)

def comparisonEulerPoissonSeries
    (F : Type) [Field F] [NumberField F] (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A) (u : A.R) (ξ w z : ℂ) : ℂ :=
  ∑' i : ExteriorSquarefreeIdeal A.cS × A.Exterior × A.Exterior × A.Exterior,
    comparisonEulerPoissonSummand F A D u ξ w z i.1 i.2.1 i.2.2.1 i.2.2.2

structure ComparisonMellinWeights where
  M : ℂ → ℂ
  W1Hat : ℂ → ℂ

def comparisonPrincipalIncompleteL
    (F : Type) [Field F] [NumberField F] (A : SArithmeticData F)
    (η : RayClassCharacter F A.modulus) (hη : η.IsPrincipal)
    (P : PrincipalRayHeckeData F A.modulus η) (s : ℂ) : ℂ :=
  P.L s * ∏ v ∈ A.Sf,
    (1 - η v.asIdeal * comparisonRealPower (idealNorm v.asIdeal) (-s))

def comparisonPrincipalResidue
    (F : Type) [Field F] [NumberField F] (A : SArithmeticData F)
    (η : RayClassCharacter F A.modulus) (hη : η.IsPrincipal)
    (P : PrincipalRayHeckeData F A.modulus η) : ℂ :=
  P.R 1 * ∏ v ∈ A.Sf,
    (1 - η v.asIdeal * comparisonRealPower (idealNorm v.asIdeal) (-1))

def comparisonPrincipalSpectralTransform
    (F : Type) [Field F] [NumberField F] (A : SArithmeticData F)
    (η : RayClassCharacter F A.modulus) (hη : η.IsPrincipal)
    (P : PrincipalRayHeckeData F A.modulus η) (Hη : ℂ → ℂ) (Z : ℝ) : ℂ :=
  comparisonVerticalIntegral 2 (fun s =>
    comparisonRealPower Z (comparisonC s) * Complex.exp ((s - 5 / 6) ^ 2) *
      Hη s / comparisonPrincipalIncompleteL F A η hη P s)

def comparisonPrincipalConstant
    (F : Type) [Field F] [NumberField F] (A : SArithmeticData F)
    (η : RayClassCharacter F A.modulus) (hη : η.IsPrincipal)
    (P : PrincipalRayHeckeData F A.modulus η) (W : ComparisonMellinWeights) : ℂ :=
  (comparisonPrincipalResidue F A η hη P ^ 2 / 6) * W.M (1 / 6) * W.W1Hat 1

def comparisonMellinWeightsFromProbe
    (F : Type) [Field F] [NumberField F] (A : SArithmeticData F)
    (e : (v : ↥A.Sf) → AddChar (v.val.adicCompletion F) Circle)
    (μ : @Measure (SLocalProduct F A.Sf) (borel _))
    (ν : @Measure (SLocalProduct F A.Sf)ˣ
      (@Units.instMeasurableSpace (SLocalProduct F A.Sf) _ (borel _)))
    (W0 : SLocalProduct F A.Sf → ℂ) (W1 : ProbeRealAnnularWeight) :
    ComparisonMellinWeights :=
  { M := @ProbeWeight.fourierMellin F _ _ A.Sf e μ ν W0
    W1Hat := probeRealWeightMellin W1 }

theorem comparisonPrincipalSpectralTransform_eq_f
    (F : Type) [Field F] [NumberField F] (A : SArithmeticData F)
    (η : RayClassCharacter F A.modulus) (hη : η.IsPrincipal)
    (P : PrincipalRayHeckeData F A.modulus η) (Hη : ℂ → ℂ) (Z : ℝ) :
    comparisonPrincipalSpectralTransform F A η hη P Hη Z =
      PrincipalZShift.f Z (comparisonPrincipalIncompleteL F A η hη P) Hη := by
  unfold comparisonPrincipalSpectralTransform PrincipalZShift.f
    PrincipalZShift.transformKernel
  congr 1
  funext s
  ring

theorem comparisonPrincipalConstant_eq_c₀
    (F : Type) [Field F] [NumberField F] (A : SArithmeticData F)
    (η : RayClassCharacter F A.modulus) (hη : η.IsPrincipal)
    (P : PrincipalRayHeckeData F A.modulus η) (W : ComparisonMellinWeights) :
    comparisonPrincipalConstant F A η hη P W =
      PrincipalZShift.c₀ (comparisonPrincipalResidue F A η hη P) W.M W.W1Hat := rfl

theorem comparisonPrincipalConstant_ne_zero
    (F : Type) [Field F] [NumberField F] (A : SArithmeticData F)
    (η : RayClassCharacter F A.modulus) (hη : η.IsPrincipal)
    (P : PrincipalRayHeckeData F A.modulus η) (W : ComparisonMellinWeights)
    (hRS : comparisonPrincipalResidue F A η hη P ≠ 0)
    (hM : W.M (1 / 6) ≠ 0) (hW : W.W1Hat 1 ≠ 0) :
    comparisonPrincipalConstant F A η hη P W ≠ 0 := by
  rw [comparisonPrincipalConstant_eq_c₀]
  exact PrincipalZShift.c₀_ne_zero _ _ _ hRS hM hW

end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Theta.Profiles.ReflectionGaussianAndSixthUnitInvariance
section








namespace DedekindZetaZeroFree
noncomputable section
open scoped NumberField Classical

def thetaReflectionGaussian (x : ℝ) : ℝ :=
  if 0 < x then Real.exp (-(Real.log x) ^ 2 / 4) / (2 * Real.sqrt Real.pi) else 0

theorem thetaReflectionGaussian_of_pos (x : ℝ) (hx : 0 < x) :
    thetaReflectionGaussian x =
      Real.exp (-(Real.log x) ^ 2 / 4) / (2 * Real.sqrt Real.pi) := by
  simp [thetaReflectionGaussian, hx]

namespace ThetaReflectionData

variable {F : Type} [Field F] [NumberField F]

def rationalGamma (A : SArithmeticData F) : Subgroup Fˣ :=
  A.U.map (powMonoidHom 6)

abbrev Frequency (A : SArithmeticData F) := Fˣ ⧸ rationalGamma A

abbrev Row (A : SArithmeticData F) := {m : A.R // m ≠ 0}

def rowUnit (A : SArithmeticData F) (m : Row A) : Fˣ :=
  Units.mk0 (m.val : F) (by
    intro h
    apply m.property
    apply Subtype.ext
    exact h)

def rationalNorm (A : SArithmeticData F) (ν : Fˣ) : ℝ :=
  A.norm (A.diagonal ν)

def rationalClass (A : SArithmeticData F) : Fˣ →* A.V :=
  (QuotientGroup.mk' A.sixthPowers).comp A.diagonal

private theorem norm_mul' (A : SArithmeticData F) (x y : A.G) :
    A.norm (x * y) = A.norm x * A.norm y := by
  simp only [SArithmeticData.norm, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, Units.val_mul,
    norm_mul, mul_pow, Finset.prod_mul_distrib]
  ring

private theorem norm_pos_diagonal (A : SArithmeticData F) (ν : Fˣ) :
    0 < A.norm (A.diagonal ν) := by
  simp only [SArithmeticData.norm]
  apply mul_pos
  · apply Finset.prod_pos
    intro w _
    apply pow_pos
    exact norm_pos_iff.mpr (Units.ne_zero ((A.diagonal ν).1 w))
  · apply Finset.prod_pos
    intro v _
    exact norm_pos_iff.mpr (Units.ne_zero ((A.diagonal ν).2 v))

theorem rationalGamma_le_class_ker (A : SArithmeticData F) :
    rationalGamma A ≤ (rationalClass A).ker := by
  intro x hx
  rw [MonoidHom.mem_ker]
  show QuotientGroup.mk' A.sixthPowers (A.diagonal x) = 1
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.mp hx
  exact ⟨A.diagonal u, by simp only [powMonoidHom_apply]; rw [map_pow]⟩

def frequencyClass (A : SArithmeticData F) : Frequency A →* A.V :=
  QuotientGroup.lift (rationalGamma A) (rationalClass A)
    (rationalGamma_le_class_ker A)

@[simp] theorem frequencyClass_mk (A : SArithmeticData F) (ν : Fˣ) :
    frequencyClass A (QuotientGroup.mk ν) = rationalClass A ν := by
  rfl

theorem rationalNorm_eq_of_rel (A : SArithmeticData F) (ν ν' : Fˣ)
    (h : QuotientGroup.leftRel (rationalGamma A) ν ν') :
    rationalNorm A ν = rationalNorm A ν' := by
  rw [QuotientGroup.leftRel_apply] at h
  obtain ⟨u, hu, hu6⟩ := Subgroup.mem_map.mp h
  have hmem : A.diagonal (ν⁻¹ * ν') ∈ A.Gamma := by
    rw [← hu6]
    exact Subgroup.mem_map_of_mem A.diagonal
      (Subgroup.mem_map_of_mem (powMonoidHom 6) hu)
  have h1 : A.norm (A.diagonal (ν⁻¹ * ν')) = 1 := SArithmeticData.Gamma_le_G1 A hmem
  have hd : A.diagonal ν' = A.diagonal ν * A.diagonal (ν⁻¹ * ν') := by
    rw [← map_mul, mul_inv_cancel_left]
  rw [rationalNorm, rationalNorm, hd, norm_mul', h1, mul_one]

def frequencyNorm (A : SArithmeticData F) : Frequency A → ℝ :=
  Quotient.lift (rationalNorm A) (rationalNorm_eq_of_rel A)

@[simp] theorem frequencyNorm_mk (A : SArithmeticData F) (ν : Fˣ) :
    frequencyNorm A (QuotientGroup.mk ν) = A.norm (A.diagonal ν) := rfl

theorem frequencyNorm_pos (A : SArithmeticData F) (ν : Frequency A) :
    0 < frequencyNorm A ν := by
  induction ν using QuotientGroup.induction_on with
  | _ ν' =>
    rw [frequencyNorm_mk]
    exact norm_pos_diagonal A ν'

def forwardModulus (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A)
    (c : ExteriorSquarefreeIdeal A.cS) (n : A.Exterior) : A.R :=
  D.generator c.val * D.generator n ^ 3

def forwardArithmeticWeight (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A)
    (c : ExteriorSquarefreeIdeal A.cS) (n : A.Exterior) : ℂ :=
  D.gammaTwo c * D.theta (forwardModulus A D c n)

def forwardRowCharacter (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A)
    (c : ExteriorSquarefreeIdeal A.cS) (n : A.Exterior) (m : A.R) : ℂ :=
  D.character (forwardModulus A D c n)
    (FiniteTransform.residueMap A.R.toSubring (forwardModulus A D c n) m)

def forwardSummand (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A) (m : Row A) (Z : ℝ)
    (c : ExteriorSquarefreeIdeal A.cS) (n : A.Exterior) : ℂ :=
  forwardArithmeticWeight A D c n * forwardRowCharacter A D c n m.val *
    (thetaReflectionGaussian (A.exteriorNorm c.val * A.exteriorNorm n ^ 3 / Z) : ℂ) /
    ((Real.sqrt (A.exteriorNorm c.val) : ℂ) * (A.exteriorNorm n : ℂ))

def forwardB (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A) (m : Row A) (Z : ℝ) : ℂ :=
  ∑' i : ExteriorSquarefreeIdeal A.cS × A.Exterior,
    forwardSummand A D m Z i.1 i.2

def gammaTwoRecipe (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A)
    (c : ExteriorSquarefreeIdeal A.cS) : ℂ := by
  letI := D.finiteResidue (D.generator c.val) (D.generates c.val).1
  exact (Real.sqrt (A.exteriorNorm c.val) : ℂ)⁻¹ *
    FiniteTransform.gaussSum A.R.toSubring (D.generator c.val)
      (D.character (D.generator c.val) ^ 2) D.additiveCharacter 1

def GammaTwoCompatibility (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A) : Prop :=
  ∀ c, D.gammaTwo c = gammaTwoRecipe A D c

def SixthUnitCharacterCompatibility (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A) : Prop :=
  ∀ (c : ExteriorSquarefreeIdeal A.cS) (n : A.Exterior) (u : A.Rˣ),
    D.character (forwardModulus A D c n)
      (FiniteTransform.residueMap A.R.toSubring (forwardModulus A D c n)
        ((u : A.R) ^ 6)) = 1

def sixthTranslate (A : SArithmeticData F) (u : A.Rˣ) (m : Row A) : Row A :=
  ⟨(u : A.R) ^ 6 * m.val, mul_ne_zero (pow_ne_zero _ u.ne_zero) m.property⟩

theorem forwardSummand_sixthTranslate (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A)
    (hD : SixthUnitCharacterCompatibility A D) (u : A.Rˣ) (m : Row A) (Z : ℝ)
    (c : ExteriorSquarefreeIdeal A.cS) (n : A.Exterior) :
    forwardSummand A D (sixthTranslate A u m) Z c n =
      forwardSummand A D m Z c n := by
  have hc : forwardRowCharacter A D c n (sixthTranslate A u m).val =
      forwardRowCharacter A D c n m.val := by
    simp only [forwardRowCharacter, sixthTranslate, map_mul, hD c n u, one_mul]
  simp only [forwardSummand, hc]

theorem forwardB_sixthTranslate (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A)
    (hD : SixthUnitCharacterCompatibility A D) (u : A.Rˣ) (m : Row A) (Z : ℝ) :
    forwardB A D (sixthTranslate A u m) Z = forwardB A D m Z := by
  apply tsum_congr
  intro i
  exact forwardSummand_sixthTranslate A D hD u m Z i.1 i.2

end ThetaReflectionData
end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.CharacterSums.Gauss.GeneratorInvariance
section







open scoped NumberField nonZeroDivisors Classical

namespace DedekindZetaZeroFree
noncomputable section

namespace GeneratorInvariance

def transportCharacter {T : Type*} [CommRing T] (I J : Ideal T)
    (h : I = J) (χ : MulChar (T ⧸ I) ℂ) : MulChar (T ⧸ J) ℂ :=
  h ▸ χ

 def quotientEq {T : Type*} [CommRing T] (I J : Ideal T)
    (h : I = J) : T ⧸ I ≃+* T ⧸ J := h ▸ RingEquiv.refl _

private theorem quotientEq_mk {T : Type*} [CommRing T] (I J : Ideal T)
    (h : I = J) (x : T) :
    quotientEq I J h (Ideal.Quotient.mk I x) = Ideal.Quotient.mk J x := by
  subst J
  rfl

private theorem transport_apply {T : Type*} [CommRing T] (I J : Ideal T)
    (h : I = J) (χ : MulChar (T ⧸ I) ℂ) (x : T ⧸ I) :
    transportCharacter I J h χ (quotientEq I J h x) = χ x := by
  subst J
  rfl

private theorem sixth_character {T : Type*} [CommRing T]
    (χ : MulChar T ℂ) (hχ : χ ^ 6 = 1) (u : Tˣ) :
    χ ((u ^ 6 : Tˣ) : T) = 1 := by
  rw [Units.val_pow_eq_pow_val, map_pow, ← χ.pow_apply_coe 6 u, hχ,
    MulChar.one_apply_coe]

variable {K : Type*} [Field K]

theorem finiteCoefficient_first_sixth_unit (R : Subring K) (s a h : R)
    (hs : s ≠ 0) (ha : a ≠ 0) (ε : Rˣ)
    [Fintype (FiniteTransform.Residue R s)]
    [Fintype (FiniteTransform.Residue R a)]
    [Fintype (FiniteTransform.Residue R (((ε ^ 6 : Rˣ) : R) * s))]
    (χs : MulChar (FiniteTransform.Residue R s) ℂ)
    (χa : MulChar (FiniteTransform.Residue R a) ℂ)
    (hχs : χs ^ 6 = 1) (hχa : χa ^ 6 = 1)
    (e : AddChar K ℂ) (he : FiniteTransform.IsTrivialOn R e) :
    FiniteTransform.finiteCoefficient R (((ε ^ 6 : Rˣ) : R) * s) a h
      (transportCharacter _ _
        (Ideal.span_singleton_mul_left_unit (ε ^ 6).isUnit s).symm χs) χa e =
      FiniteTransform.finiteCoefficient R s a h χs χa e := by
  let c := ε ^ 6
  let E := quotientEq _ _ (Ideal.span_singleton_mul_left_unit c.isUnit s).symm
  let ca : (FiniteTransform.Residue R a)ˣ :=
    Units.map (FiniteTransform.residueMap R a).toMonoidHom c
  let ds : FiniteTransform.ResidueLifts R ((c : R) * s) :=
    ⟨fun d => (FiniteTransform.canonicalLifts R s).val (E.symm d), by
      intro d
      change Ideal.Quotient.mk _ _ = d
      rw [← quotientEq_mk _ _ (Ideal.span_singleton_mul_left_unit c.isUnit s).symm]
      change E (FiniteTransform.residueMap R s
        ((FiniteTransform.canonicalLifts R s).val (E.symm d))) = d
      rw [(FiniteTransform.canonicalLifts R s).property, E.apply_symm_apply]⟩
  let va : FiniteTransform.ResidueLifts R a :=
    ⟨fun v => (c : R) * (FiniteTransform.canonicalLifts R a).val (ca.mulLeft.symm v), by
      intro v
      rw [map_mul, (FiniteTransform.canonicalLifts R a).property]
      exact ca.mulLeft.apply_symm_apply v⟩
  rw [← FiniteTransform.finiteCoefficient_lifts_independent R _ a h
    (mul_ne_zero c.ne_zero hs) ha _ χa e he ds va]
  unfold FiniteTransform.finiteCoefficient FiniteTransform.finiteCoefficientWithLifts
  symm
  apply Fintype.sum_equiv E.toEquiv
  intro d
  simp only [RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv]
  have hm (x : R) : FiniteTransform.residueMap R ((c : R) * s) x =
      E (FiniteTransform.residueMap R s x) :=
    (quotientEq_mk _ _ (Ideal.span_singleton_mul_left_unit c.isUnit s).symm x).symm
  have hc : FiniteTransform.residueMap R ((c : R) * s) h =
      FiniteTransform.residueMap R ((c : R) * s) a * E d ↔
      FiniteTransform.residueMap R s h = FiniteTransform.residueMap R s a * d := by
    rw [hm, hm, ← map_mul]
    exact E.injective.eq_iff
  by_cases hd : FiniteTransform.residueMap R s h = FiniteTransform.residueMap R s a * d
  · rw [if_pos hd, if_pos (hc.mpr hd)]
    rw [transport_apply]
    congr 1
    apply Fintype.sum_equiv ca.mulLeft
    intro v
    have hca : χa (ca : FiniteTransform.Residue R a) = 1 := by
      have H := sixth_character χa hχa
        (Units.map (FiniteTransform.residueMap R a).toMonoidHom ε)
      simpa only [ca, c, map_pow] using H
    change χa v * e _ = χa ((ca : FiniteTransform.Residue R a) * v) * e _
    rw [map_mul, hca, one_mul]
    congr 1
    apply congrArg e
    change _ = (((h : K) - (a : K) *
      ((FiniteTransform.canonicalLifts R s).val (E.symm (E d)) : K)) *
      (((c : R) * (FiniteTransform.canonicalLifts R a).val
        (ca.mulLeft.symm (ca.mulLeft v)) : R) : K) /
      ((((c : R) * s : R) : K) * (a : K)))
    rw [E.symm_apply_apply, ca.mulLeft.symm_apply_apply]
    push_cast
    have hc0 : ((c : R) : K) ≠ 0 := by exact_mod_cast c.ne_zero
    field_simp
    <;> ring
  · rw [if_neg hd, if_neg (fun hn => hd (hc.mp hn))]

theorem finiteCoefficient_second_sixth_unit (R : Subring K) (s a h : R)
    (hs : s ≠ 0) (ha : a ≠ 0) (ε : Rˣ)
    [Fintype (FiniteTransform.Residue R s)]
    [Fintype (FiniteTransform.Residue R a)]
    [Fintype (FiniteTransform.Residue R (((ε ^ 6 : Rˣ) : R) * a))]
    (χs : MulChar (FiniteTransform.Residue R s) ℂ)
    (χa : MulChar (FiniteTransform.Residue R a) ℂ)
    (hχs : χs ^ 6 = 1) (hχa : χa ^ 6 = 1)
    (e : AddChar K ℂ) (he : FiniteTransform.IsTrivialOn R e) :
    FiniteTransform.finiteCoefficient R s (((ε ^ 6 : Rˣ) : R) * a) h χs
      (transportCharacter _ _
        (Ideal.span_singleton_mul_left_unit (ε ^ 6).isUnit a).symm χa) e =
      FiniteTransform.finiteCoefficient R s a h χs χa e := by
  let c := ε ^ 6
  let E := quotientEq _ _ (Ideal.span_singleton_mul_left_unit c.isUnit a).symm
  let cs : (FiniteTransform.Residue R s)ˣ :=
    Units.map (FiniteTransform.residueMap R s).toMonoidHom c⁻¹
  let ca : (FiniteTransform.Residue R a)ˣ :=
    Units.map (FiniteTransform.residueMap R a).toMonoidHom c
  let ds : FiniteTransform.ResidueLifts R s :=
    ⟨fun d => ((c⁻¹ : Rˣ) : R) *
      (FiniteTransform.canonicalLifts R s).val (cs.mulLeft.symm d), by
      intro d
      rw [map_mul, (FiniteTransform.canonicalLifts R s).property]
      exact cs.mulLeft.apply_symm_apply d⟩
  let va : FiniteTransform.ResidueLifts R ((c : R) * a) :=
    ⟨fun v => (c : R) * (FiniteTransform.canonicalLifts R a).val
      (ca.mulLeft.symm (E.symm v)), by
      intro v
      change Ideal.Quotient.mk _ _ = v
      rw [← quotientEq_mk _ _ (Ideal.span_singleton_mul_left_unit c.isUnit a).symm]
      change E (FiniteTransform.residueMap R a ((c : R) * _)) = v
      rw [map_mul, (FiniteTransform.canonicalLifts R a).property]
      change E (ca.mulLeft (ca.mulLeft.symm (E.symm v))) = v
      rw [ca.mulLeft.apply_symm_apply, E.apply_symm_apply]⟩
  rw [← FiniteTransform.finiteCoefficient_lifts_independent R s _ h hs
    (mul_ne_zero c.ne_zero ha) χs _ e he ds va]
  unfold FiniteTransform.finiteCoefficient FiniteTransform.finiteCoefficientWithLifts
  symm
  apply Fintype.sum_equiv cs.mulLeft
  intro d
  have hc : FiniteTransform.residueMap R s h =
      FiniteTransform.residueMap R s ((c : R) * a) * cs.mulLeft d ↔
      FiniteTransform.residueMap R s h = FiniteTransform.residueMap R s a * d := by
    simp only [map_mul, Units.mulLeft_apply]
    have hi : FiniteTransform.residueMap R s (c : R) *
        (cs : FiniteTransform.Residue R s) = 1 := by
      change FiniteTransform.residueMap R s (c : R) *
        FiniteTransform.residueMap R s ((c⁻¹ : Rˣ) : R) = 1
      rw [← map_mul, c.mul_inv, map_one]
    rw [mul_mul_mul_comm, hi, one_mul]
  by_cases hd : FiniteTransform.residueMap R s h = FiniteTransform.residueMap R s a * d
  · rw [if_pos hd, if_pos (hc.mpr hd)]
    have hcs : χs (cs : FiniteTransform.Residue R s) = 1 := by
      have H := sixth_character χs hχs
        (Units.map (FiniteTransform.residueMap R s).toMonoidHom ε⁻¹)
      simpa only [cs, c, map_inv, map_pow, inv_pow] using H
    simp only [Units.mulLeft_apply, map_mul, hcs, one_mul]
    congr 1
    apply Fintype.sum_equiv (ca.mulLeft.trans E.toEquiv)
    intro v
    simp only [Equiv.trans_apply, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv]
    rw [transport_apply]
    have hca : χa (ca : FiniteTransform.Residue R a) = 1 := by
      have H := sixth_character χa hχa
        (Units.map (FiniteTransform.residueMap R a).toMonoidHom ε)
      simpa only [ca, c, map_pow] using H
    simp only [Units.mulLeft_apply, map_mul, hca, one_mul]
    congr 1
    apply congrArg e
    rw [← E.map_mul]
    change _ = (((h : K) - (((c : R) * a : R) : K) *
      ((((c⁻¹ : Rˣ) : R) * (FiniteTransform.canonicalLifts R s).val
        (cs.mulLeft.symm (cs.mulLeft d)) : R) : K)) *
      (((c : R) * (FiniteTransform.canonicalLifts R a).val
        (ca.mulLeft.symm (E.symm (E (ca.mulLeft v)))) : R) : K) /
      ((s : K) * (((c : R) * a : R) : K)))
    rw [cs.mulLeft.symm_apply_apply, E.symm_apply_apply, ca.mulLeft.symm_apply_apply]
    push_cast
    have hi : ((c : R) : K) * (((c⁻¹ : Rˣ) : R) : K) = 1 := by
      exact_mod_cast c.mul_inv
    have hc0 : ((c : R) : K) ≠ 0 := by exact_mod_cast c.ne_zero
    have hs0 : (s : K) ≠ 0 := by exact_mod_cast hs
    have ha0 : (a : K) ≠ 0 := by exact_mod_cast ha
    field_simp
    linear_combination ((a : K) *
      ((FiniteTransform.canonicalLifts R s).val d : K) *
      ((FiniteTransform.canonicalLifts R a).val v : K)) * hi
  · rw [if_neg hd, if_neg (fun hn => hd (hc.mp hn))]

variable {F : Type} [Field F] [NumberField F]

def HasCompatibleCharacters (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A) : Prop :=
  FiniteTransform.IsTrivialOn A.R.toSubring D.additiveCharacter ∧
  (∀ (a : A.R), a ≠ 0 → D.character a ^ 6 = 1) ∧
  (∀ (a b : A.R) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : Ideal.span ({a} : Set A.R) = Ideal.span {b}),
      D.character b = transportCharacter _ _ hab (D.character a))

def coefficient (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (s a h : A.R) (hs : s ≠ 0) (ha : a ≠ 0) : ℂ := by
  letI := D.finiteResidue s hs
  letI := D.finiteResidue a ha
  exact FiniteTransform.finiteCoefficient A.R.toSubring s a h
    (D.character s) (D.character a) D.additiveCharacter

theorem coefficient_sixth_sUnit_invariant (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A) (hD : HasCompatibleCharacters A D)
    (s a h : A.R) (hs : s ≠ 0) (ha : a ≠ 0) (ε : A.U) :
    let v : A.Rˣ := A.unitEquiv ε ^ 6
    coefficient A D ((v : A.R) * s) a h (mul_ne_zero v.ne_zero hs) ha =
        coefficient A D s a h hs ha ∧
    coefficient A D s ((v : A.R) * a) h hs (mul_ne_zero v.ne_zero ha) =
        coefficient A D s a h hs ha ∧
    coefficient A D s a ((v : A.R) * h) hs ha =
        coefficient A D s a h hs ha := by
  dsimp only
  let v : A.Rˣ := A.unitEquiv ε ^ 6
  letI := D.finiteResidue s hs
  letI := D.finiteResidue a ha
  letI := D.finiteResidue ((v : A.R) * s) (mul_ne_zero v.ne_zero hs)
  letI := D.finiteResidue ((v : A.R) * a) (mul_ne_zero v.ne_zero ha)
  have cs := hD.2.2 s ((v : A.R) * s) hs (mul_ne_zero v.ne_zero hs)
    (Ideal.span_singleton_mul_left_unit v.isUnit s).symm
  have ca := hD.2.2 a ((v : A.R) * a) ha (mul_ne_zero v.ne_zero ha)
    (Ideal.span_singleton_mul_left_unit v.isUnit a).symm
  unfold coefficient
  refine ⟨?_, ?_, ?_⟩
  · rw [cs]
    exact finiteCoefficient_first_sixth_unit A.R.toSubring s a h hs ha
      (A.unitEquiv ε) (D.character s) (D.character a) (hD.2.1 s hs)
      (hD.2.1 a ha) D.additiveCharacter hD.1
  · rw [ca]
    exact finiteCoefficient_second_sixth_unit A.R.toSubring s a h hs ha
      (A.unitEquiv ε) (D.character s) (D.character a) (hD.2.1 s hs)
      (hD.2.1 a ha) D.additiveCharacter hD.1
  · exact FiniteTransform.finiteCoefficient_sixth_unit_invariant A.R.toSubring
      s a h hs ha (D.character s) (D.character a) (hD.2.1 s hs)
      (hD.2.1 a ha) D.additiveCharacter hD.1 (A.unitEquiv ε)

theorem coefficient_eq_comparison (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A)
    (c : ExteriorSquarefreeIdeal A.cS) (n s : A.Exterior) (h : A.R) :
    coefficient A D (D.generator s) (D.generator c.val * D.generator n ^ 3) h
      (D.generates s).1
      (mul_ne_zero (D.generates c.val).1 (pow_ne_zero _ (D.generates n).1)) =
      comparisonPoissonFiniteCoefficient F A D c n s h := by
  rfl

private theorem allowed_translate (A : SArithmeticData F)
    (hCl : Subsingleton (ClassGroup A.R)) (H : A.V → A.V → Fˣ)
    (B : Subgroup A.V) (hB : A.IsSUnitIsotropicComplement H B)
    (I : A.Exterior) (r r' : A.R) (hr : A.Generates I r) (hr' : A.Generates I r')
    (a a' : Fˣ) (ha : (a : F) = (r : F)) (ha' : (a' : F) = (r' : F))
    (hal : A.IsAllowed B a) (hal' : A.IsAllowed B a') :
    ∃ ε : A.U, r' = (((A.unitEquiv ε ^ 6 : A.Rˣ) : A.R) * r) := by
  have heq : FractionalIdeal.spanSingleton A.R⁰ (a' : F) =
      FractionalIdeal.spanSingleton A.R⁰ (a : F) := by
    rw [ha, ha']
    change FractionalIdeal.spanSingleton A.R⁰ (algebraMap A.R F r') =
      FractionalIdeal.spanSingleton A.R⁰ (algebraMap A.R F r)
    rw [← FractionalIdeal.coeIdeal_span_singleton,
      ← FractionalIdeal.coeIdeal_span_singleton, hr'.2, hr.2]
  have hmem := A.allowed_generator_unique_mod_sixth hCl H B hB
    (FractionalIdeal.spanSingleton A.R⁰ (a : F)) a' a ⟨heq.symm, hal'⟩ ⟨rfl, hal⟩
  obtain ⟨ε, hε, he⟩ := hmem
  refine ⟨⟨ε, hε⟩, ?_⟩
  have hv : (ε : F) ^ 6 * (a : F) = (a' : F) := by
    have hh := congrArg (fun x : Fˣ => (x : F)) he
    simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val,
      Units.val_div_eq_div_val] at hh
    exact (eq_div_iff a.ne_zero).mp hh
  apply Subtype.ext
  change (r' : F) = _
  rw [← ha']
  exact hv.symm.trans (by rw [ha]; rfl)

theorem coefficient_allowed_generator_replacement (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A) (hD : HasCompatibleCharacters A D)
    (hCl : Subsingleton (ClassGroup A.R)) (H : A.V → A.V → Fˣ)
    (B : Subgroup A.V) (hB : A.IsSUnitIsotropicComplement H B)
    (Ic In Is Ir : A.Exterior) (c n s r c' n' s' r' u : A.R)
    (hc : A.Generates Ic c) (hn : A.Generates In n)
    (hs : A.Generates Is s) (hr : A.Generates Ir r)
    (hc' : A.Generates Ic c') (hn' : A.Generates In n')
    (hs' : A.Generates Is s') (hr' : A.Generates Ir r')
    (ac an as_ ar ac' an' as' ar' : Fˣ)
    (hac : (ac : F) = (c : F)) (han : (an : F) = (n : F))
    (has : (as_ : F) = (s : F)) (har : (ar : F) = (r : F))
    (hac' : (ac' : F) = (c' : F)) (han' : (an' : F) = (n' : F))
    (has' : (as' : F) = (s' : F)) (har' : (ar' : F) = (r' : F))
    (hallowed : A.IsAllowed B ac ∧ A.IsAllowed B an ∧
      A.IsAllowed B as_ ∧ A.IsAllowed B ar)
    (hallowed' : A.IsAllowed B ac' ∧ A.IsAllowed B an' ∧
      A.IsAllowed B as' ∧ A.IsAllowed B ar') :
    coefficient A D s' (c' * n' ^ 3) (u * r' ^ 6) hs'.1
        (mul_ne_zero hc'.1 (pow_ne_zero _ hn'.1)) =
      coefficient A D s (c * n ^ 3) (u * r ^ 6) hs.1
        (mul_ne_zero hc.1 (pow_ne_zero _ hn.1)) := by
  obtain ⟨εc, ec⟩ := allowed_translate A hCl H B hB Ic c c' hc hc'
    ac ac' hac hac' hallowed.1 hallowed'.1
  obtain ⟨εn, en⟩ := allowed_translate A hCl H B hB In n n' hn hn'
    an an' han han' hallowed.2.1 hallowed'.2.1
  obtain ⟨εs, es⟩ := allowed_translate A hCl H B hB Is s s' hs hs'
    as_ as' has has' hallowed.2.2.1 hallowed'.2.2.1
  obtain ⟨εr, er⟩ := allowed_translate A hCl H B hB Ir r r' hr hr'
    ar ar' har har' hallowed.2.2.2 hallowed'.2.2.2
  have ea : c' * n' ^ 3 =
      (((A.unitEquiv (εc * εn ^ 3) ^ 6 : A.Rˣ) : A.R) * (c * n ^ 3)) := by
    rw [ec, en]
    simp only [map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val]
    ring
  have eh : u * r' ^ 6 =
      (((A.unitEquiv (εr ^ 6) ^ 6 : A.Rˣ) : A.R) * (u * r ^ 6)) := by
    rw [er]
    simp only [map_pow, Units.val_pow_eq_pow_val]
    ring
  have hanon : c * n ^ 3 ≠ 0 := mul_ne_zero hc.1 (pow_ne_zero _ hn.1)
  have hsnon : (((A.unitEquiv εs ^ 6 : A.Rˣ) : A.R) * s) ≠ 0 :=
    mul_ne_zero (A.unitEquiv εs ^ 6).ne_zero hs.1
  have e1 := (coefficient_sixth_sUnit_invariant A D hD s (c' * n' ^ 3)
    (u * r' ^ 6) hs.1 (mul_ne_zero hc'.1 (pow_ne_zero _ hn'.1)) εs).1
  have e2 := (coefficient_sixth_sUnit_invariant A D hD s (c * n ^ 3)
    (u * r' ^ 6) hs.1 hanon (εc * εn ^ 3)).2.1
  have e3 := (coefficient_sixth_sUnit_invariant A D hD s (c * n ^ 3)
    (u * r ^ 6) hs.1 hanon (εr ^ 6)).2.2
  have e1' : coefficient A D s' (c' * n' ^ 3) (u * r' ^ 6) hs'.1
      (mul_ne_zero hc'.1 (pow_ne_zero _ hn'.1)) =
      coefficient A D s (c' * n' ^ 3) (u * r' ^ 6) hs.1
        (mul_ne_zero hc'.1 (pow_ne_zero _ hn'.1)) := by
    simpa only [← es] using e1
  have e2' : coefficient A D s (c' * n' ^ 3) (u * r' ^ 6) hs.1
      (mul_ne_zero hc'.1 (pow_ne_zero _ hn'.1)) =
      coefficient A D s (c * n ^ 3) (u * r' ^ 6) hs.1 hanon := by
    simpa only [← ea] using e2
  have e3' : coefficient A D s (c * n ^ 3) (u * r' ^ 6) hs.1 hanon =
      coefficient A D s (c * n ^ 3) (u * r ^ 6) hs.1 hanon := by
    simpa only [← eh] using e3
  exact e1'.trans (e2'.trans e3')

end GeneratorInvariance
end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Moments.Reflected.PowerfulSquarefreeIdealDyads
section









namespace DedekindZetaZeroFree.RepresentationTheory.ActualRowTransfer
noncomputable section
open scoped NumberField Classical Pointwise nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]

def dyadIndices (X : ℝ) : Finset (ℕ × ℕ) :=
  ((Finset.range (Nat.ceil X + 1)).product (Finset.range (Nat.ceil X + 1))).filter
    (fun t => (2 : ℝ) ^ t.1 * (2 : ℝ) ^ t.2 ≤ X)

def rawDyadMass (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (u : A.Rˣ) (Z : ℝ) (p q : ℕ) : ℝ :=
  ∑' h : A.Exterior, ∑' d : A.Exterior,
    if Powerful h.val ∧ Squarefree d.val ∧ h.val ⊔ d.val = ⊤ ∧
        (2 : ℝ) ^ p ≤ A.exteriorNorm h ∧ A.exteriorNorm h < 2 * (2 : ℝ) ^ p ∧
        (2 : ℝ) ^ q ≤ A.exteriorNorm d ∧ A.exteriorNorm d < 2 * (2 : ℝ) ^ q then
      ‖ThetaReflectionData.forwardB A D
        ⟨(u : A.R) * D.generator h * D.generator d,
          mul_ne_zero (mul_ne_zero u.ne_zero (D.generates h).1) (D.generates d).1⟩ Z‖ ^ 2
    else 0

private theorem bounded_finite (A : SArithmeticData F) (X : ℝ) :
    {I : A.Exterior | A.exteriorNorm I ≤ X}.Finite := by
  refine ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F) (Nat.ceil X)).preimage
    Subtype.val_injective.injOn).subset ?_
  intro I hI
  change Ideal.absNorm I.val ≤ Nat.ceil X
  exact_mod_cast (show (Ideal.absNorm I.val : ℝ) ≤ (Nat.ceil X : ℝ) from
    hI.trans (Nat.le_ceil X))

 def rawPair (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (u : A.Rˣ) (Z : ℝ) (p q : ℕ) (hd : A.Exterior × A.Exterior) : ℝ :=
  if Powerful hd.1.val ∧ Squarefree hd.2.val ∧ hd.1.val ⊔ hd.2.val = ⊤ ∧
      (2 : ℝ) ^ p ≤ A.exteriorNorm hd.1 ∧ A.exteriorNorm hd.1 < 2 * (2 : ℝ) ^ p ∧
      (2 : ℝ) ^ q ≤ A.exteriorNorm hd.2 ∧ A.exteriorNorm hd.2 < 2 * (2 : ℝ) ^ q then
    ‖ThetaReflectionData.forwardB A D
      ⟨(u : A.R) * D.generator hd.1 * D.generator hd.2,
        mul_ne_zero (mul_ne_zero u.ne_zero (D.generates hd.1).1) (D.generates hd.2).1⟩ Z‖ ^ 2
  else 0

private theorem rawPair_nonneg (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A) (u : A.Rˣ) (Z : ℝ)
    (p q : ℕ) (hd : A.Exterior × A.Exterior) : 0 ≤ rawPair A D u Z p q hd := by
  unfold rawPair
  split_ifs <;> positivity

private theorem rawPair_summable (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A) (u : A.Rˣ) (Z : ℝ) (p q : ℕ) :
    Summable (rawPair A D u Z p q) := by
  apply summable_of_hasFiniteSupport
  refine ((bounded_finite A (2 * (2 : ℝ) ^ p)).prod
    (bounded_finite A (2 * (2 : ℝ) ^ q))).subset ?_
  intro hd hh
  change rawPair A D u Z p q hd ≠ 0 at hh
  unfold rawPair at hh
  split_ifs at hh with h
  · exact ⟨h.2.2.2.2.1.le, h.2.2.2.2.2.2.le⟩
  · exact False.elim (hh rfl)

private theorem generator_product_B (A : SArithmeticData F)
    (D : ComparisonPoissonCoefficientData F A)
    (hCl : Subsingleton (ClassGroup A.R)) (H : A.V → A.V → Fˣ)
    (L : Subgroup A.V) (hL : A.IsSUnitIsotropicComplement H L)
    (hgen : ∀ I, A.IsAllowed L (ThetaReflectionData.rowUnit A
      ⟨D.generator I, (D.generates I).1⟩))
    (hchar : ThetaReflectionData.SixthUnitCharacterCompatibility A D)
    (u : A.Rˣ) (Z : ℝ) (I h d : A.Exterior) (hI : I.val = h.val * d.val) :
    ThetaReflectionData.forwardB A D
      ⟨(u : A.R) * D.generator I, mul_ne_zero u.ne_zero (D.generates I).1⟩ Z =
    ThetaReflectionData.forwardB A D
      ⟨(u : A.R) * D.generator h * D.generator d,
        mul_ne_zero (mul_ne_zero u.ne_zero (D.generates h).1) (D.generates d).1⟩ Z := by
  let a := ThetaReflectionData.rowUnit A ⟨D.generator I, (D.generates I).1⟩
  let b := ThetaReflectionData.rowUnit A
    ⟨D.generator h * D.generator d, mul_ne_zero (D.generates h).1 (D.generates d).1⟩
  have hg : A.Generates I (D.generator h * D.generator d) := by
    refine ⟨mul_ne_zero (D.generates h).1 (D.generates d).1, ?_⟩
    rw [← Ideal.span_singleton_mul_span_singleton, (D.generates h).2,
      (D.generates d).2]
    simp only [SArithmeticData.extendIdeal, hI, Ideal.map_mul]
  have hb : A.IsAllowed L b := by
    have he : b = ThetaReflectionData.rowUnit A ⟨D.generator h, (D.generates h).1⟩ *
        ThetaReflectionData.rowUnit A ⟨D.generator d, (D.generates d).1⟩ := by
      apply Units.ext
      rfl
    rw [he, SArithmeticData.IsAllowed, map_mul]
    exact L.mul_mem (hgen h) (hgen d)
  have ha' : A.IsAllowedGenerator L (A.extendIdeal I : FractionalIdeal A.R⁰ F) a := by
    refine ⟨?_, hgen I⟩
    rw [← (D.generates I).2, FractionalIdeal.coeIdeal_span_singleton]
    rfl
  have hb' : A.IsAllowedGenerator L (A.extendIdeal I : FractionalIdeal A.R⁰ F) b := by
    refine ⟨?_, hb⟩
    rw [← hg.2, FractionalIdeal.coeIdeal_span_singleton]
    rfl
  obtain ⟨ε, hε, he⟩ := A.allowed_generator_unique_mod_sixth hCl H L hL _ a b ha' hb'
  let v : A.Rˣ := A.unitEquiv ⟨ε, hε⟩
  have hv : D.generator I = (v : A.R) ^ 6 * (D.generator h * D.generator d) := by
    apply Subtype.ext
    have hh := congrArg (fun x : Fˣ => (x : F)) he
    simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val,
      Units.val_div_eq_div_val] at hh
    have heq := (eq_div_iff b.ne_zero).mp hh
    exact heq.symm.trans (by rfl)
  have hr : (⟨(u : A.R) * D.generator I,
      mul_ne_zero u.ne_zero (D.generates I).1⟩ : ThetaReflectionData.Row A) =
      ThetaReflectionData.sixthTranslate A v
        ⟨(u : A.R) * D.generator h * D.generator d,
          mul_ne_zero (mul_ne_zero u.ne_zero (D.generates h).1) (D.generates d).1⟩ := by
    apply Subtype.ext
    simp only [ThetaReflectionData.sixthTranslate, hv]
    ring
  rw [hr, ThetaReflectionData.forwardB_sixthTranslate A D hchar]

private theorem factors_exist (A : SArithmeticData F) (I : A.Exterior) :
    ∃ hd : A.Exterior × A.Exterior, I.val = hd.1.val * hd.2.val ∧
      Powerful hd.1.val ∧ Squarefree hd.2.val ∧ hd.1.val ⊔ hd.2.val = ⊤ := by
  obtain ⟨⟨h, d⟩, hf, _⟩ := unique_coprime_powerful_squarefree_decomposition I.val I.property.1
  obtain ⟨hh, hd⟩ := exterior_of_powerful_squarefree_factorization I.property.2 hf.1
  exact ⟨(⟨h.val, h.property, hh⟩, ⟨d.val, d.property, hd⟩), hf⟩

private theorem norm_dyad (A : SArithmeticData F) (I : A.Exterior) :
    (2 : ℝ) ^ (Ideal.absNorm I.val).log2 ≤ A.exteriorNorm I ∧
      A.exteriorNorm I < 2 * (2 : ℝ) ^ (Ideal.absNorm I.val).log2 := by
  have hn : Ideal.absNorm I.val ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr I.property.1
  change (2 : ℝ) ^ (Ideal.absNorm I.val).log2 ≤ (Ideal.absNorm I.val : ℝ) ∧
    (Ideal.absNorm I.val : ℝ) < 2 * (2 : ℝ) ^ (Ideal.absNorm I.val).log2
  constructor
  · exact_mod_cast Nat.log2_self_le hn
  · have hh := Nat.lt_log2_self (n := Ideal.absNorm I.val)
    rw [pow_succ, mul_comm] at hh
    exact_mod_cast hh

private theorem dyad_mem (A : SArithmeticData F) (X : ℝ)
    (I h d : A.Exterior) (hI : I.val = h.val * d.val) (hX : A.exteriorNorm I ≤ X) :
    ((Ideal.absNorm h.val).log2, (Ideal.absNorm d.val).log2) ∈ dyadIndices X := by
  have hnorm : A.exteriorNorm I = A.exteriorNorm h * A.exteriorNorm d := by
    simp only [SArithmeticData.exteriorNorm, idealNorm, hI, map_mul, Nat.cast_mul]
  have hh := norm_dyad A h
  have hd := norm_dyad A d
  have hh1 := idealNorm_ge_one h.val h.property.1
  have hd1 := idealNorm_ge_one d.val d.property.1
  have hhX : A.exteriorNorm h ≤ X := by nlinarith
  have hdX : A.exteriorNorm d ≤ X := by nlinarith
  have hb (J : A.Exterior) (hJ : A.exteriorNorm J ≤ X) :
      (Ideal.absNorm J.val).log2 < Nat.ceil X + 1 := by
    have hn : Ideal.absNorm J.val ≤ Nat.ceil X := by
      exact_mod_cast (show (Ideal.absNorm J.val : ℝ) ≤ (Nat.ceil X : ℝ) from
        hJ.trans (Nat.le_ceil X))
    exact Nat.lt_succ_of_le ((Nat.log2_le_self _).trans hn)
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hb h hhX),
    Finset.mem_range.mpr (hb d hdX)⟩, ?_⟩
  exact (mul_le_mul hh.1 hd.1 (by positivity) (A.exteriorNorm_pos h).le).trans
    (hnorm ▸ hX)

theorem canonical_mass_le_sum_dyads
    (A : SArithmeticData F) (D : ComparisonPoissonCoefficientData F A)
    (hCl : Subsingleton (ClassGroup A.R)) (H : A.V → A.V → Fˣ)
    (L : Subgroup A.V) (hL : A.IsSUnitIsotropicComplement H L)
    (hgen : ∀ I, A.IsAllowed L (ThetaReflectionData.rowUnit A
      ⟨D.generator I, (D.generates I).1⟩))
    (hchar : ThetaReflectionData.SixthUnitCharacterCompatibility A D)
    (U : Finset A.Rˣ) (X Z : ℝ) (hX : 0 < X) :
    (∑ u ∈ U, ∑' I : A.Exterior,
      if A.exteriorNorm I ≤ X then
        ‖ThetaReflectionData.forwardB A D
          ⟨(u : A.R) * D.generator I, mul_ne_zero u.ne_zero (D.generates I).1⟩ Z‖ ^ 2
      else 0) ≤
      ∑ u ∈ U, ∑ pq ∈ dyadIndices X, rawDyadMass A D u Z pq.1 pq.2 := by
  classical
  apply Finset.sum_le_sum
  intro u hu
  let S := {I : A.Exterior | A.exteriorNorm I ≤ X}
  letI : Fintype S := (bounded_finite A X).fintype
  let T := {pq // pq ∈ dyadIndices X}
  let hd : A.Exterior → A.Exterior × A.Exterior := fun I => (factors_exist A I).choose
  have hf (I : A.Exterior) : I.val = (hd I).1.val * (hd I).2.val ∧
      Powerful (hd I).1.val ∧ Squarefree (hd I).2.val ∧
      (hd I).1.val ⊔ (hd I).2.val = ⊤ := (factors_exist A I).choose_spec
  let e : S → T × (A.Exterior × A.Exterior) := fun I =>
    (⟨((Ideal.absNorm (hd I.val).1.val).log2, (Ideal.absNorm (hd I.val).2.val).log2),
      dyad_mem A X I.val (hd I.val).1 (hd I.val).2 (hf I.val).1 I.property⟩, hd I.val)
  have he : Function.Injective e := by
    intro I J hij
    have hh : hd I.val = hd J.val := congrArg Prod.snd hij
    apply Subtype.ext
    apply Subtype.ext
    rw [(hf I.val).1, (hf J.val).1, hh]
  let g : T × (A.Exterior × A.Exterior) → ℝ := fun t =>
    rawPair A D u Z t.1.val.1 t.1.val.2 t.2
  have hg0 : 0 ≤ g := fun t => rawPair_nonneg A D u Z _ _ _
  have hgs : Summable g := by
    apply (summable_prod_of_nonneg hg0).mpr
    exact ⟨fun pq => rawPair_summable A D u Z pq.val.1 pq.val.2,
      Summable.of_finite⟩
  let f : A.Exterior → ℝ := fun I =>
    if A.exteriorNorm I ≤ X then
      ‖ThetaReflectionData.forwardB A D
        ⟨(u : A.R) * D.generator I, mul_ne_zero u.ne_zero (D.generates I).1⟩ Z‖ ^ 2
    else 0
  have hleft : (∑' I : A.Exterior, f I) = ∑' I : S, f I.val := by
    symm
    apply tsum_subtype_eq_of_support_subset
    intro I hI
    by_contra hn
    change ¬ A.exteriorNorm I ≤ X at hn
    change f I ≠ 0 at hI
    exact hI (by simp only [f, if_neg hn])
  have hpoint (I : S) : f I.val ≤ g (e I) := by
    have hh := norm_dyad A (hd I.val).1
    have hj := norm_dyad A (hd I.val).2
    change f I.val ≤ rawPair A D u Z _ _ (hd I.val)
    rw [rawPair, if_pos ⟨(hf I.val).2.1, (hf I.val).2.2.1,
      (hf I.val).2.2.2, hh.1, hh.2, hj.1, hj.2⟩]
    have hIx : A.exteriorNorm I.val ≤ X := I.property
    simp only [f, if_pos hIx]
    rw [generator_product_B A D hCl H L hL hgen hchar u Z
      I.val (hd I.val).1 (hd I.val).2 (hf I.val).1]
  have hbound := Summable.tsum_le_tsum_of_inj e he (fun t ht => hg0 t) hpoint
    (Summable.of_finite) hgs
  change (∑' I : A.Exterior, f I) ≤ _
  rw [hleft]
  apply hbound.trans_eq
  rw [hgs.tsum_prod, tsum_fintype]
  simp only [g]
  have hraw (pq : T) :
      (∑' t : A.Exterior × A.Exterior,
        rawPair A D u Z pq.val.1 pq.val.2 t) =
        rawDyadMass A D u Z pq.val.1 pq.val.2 :=
    (rawPair_summable A D u Z pq.val.1 pq.val.2).tsum_prod
  simp_rw [hraw]
  exact Finset.sum_coe_sort (dyadIndices X)
    (fun pq => rawDyadMass A D u Z pq.1 pq.2)

end
end DedekindZetaZeroFree.RepresentationTheory.ActualRowTransfer

end

-- Begin source: DedekindZetaZeroFree.Moments.Reflected.DyadicWeightBounds
section






namespace DedekindZetaZeroFree.RepresentationTheory.ActualRowTransfer
noncomputable section

private lemma dyad_card_bound (X Y : ℝ) (hY : 1 ≤ Y) (hXY : X ≤ Y) :
    ((dyadIndices X).card : ℝ) ≤ (1 + Real.log Y / Real.log 2) ^ 2 := by
  classical
  have hlog : 0 ≤ Real.log Y / Real.log 2 :=
    div_nonneg (Real.log_nonneg hY) (Real.log_nonneg (by norm_num))
  have hs : dyadIndices X ⊆
      (Finset.range (⌊Real.log Y / Real.log 2⌋₊ + 1)).product
        (Finset.range (⌊Real.log Y / Real.log 2⌋₊ + 1)) := by
    intro pq hpq
    have hp := (Finset.mem_filter.mp hpq).2
    have hP : 1 ≤ (2 : ℝ) ^ pq.1 := one_le_pow₀ (by norm_num)
    have hQ : 1 ≤ (2 : ℝ) ^ pq.2 := one_le_pow₀ (by norm_num)
    have hi (n : ℕ) (hn : (2 : ℝ) ^ n ≤ Y) :
        n < ⌊Real.log Y / Real.log 2⌋₊ + 1 := by
      rw [Nat.lt_add_one_iff, Nat.le_floor_iff hlog]
      apply (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).2
      exact Real.le_log_of_pow_le (by norm_num) hn
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_range.mpr (hi pq.1 (by nlinarith)),
      Finset.mem_range.mpr (hi pq.2 (by nlinarith))⟩
  have hc := Finset.card_le_card hs
  have hn := Nat.floor_le hlog
  calc
    ((dyadIndices X).card : ℝ) ≤ ((⌊Real.log Y / Real.log 2⌋₊ + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast (show (dyadIndices X).card ≤ (⌊Real.log Y / Real.log 2⌋₊ + 1) ^ 2 by
        simpa [Finset.card_product, pow_two] using hc)
    _ ≤ (1 + Real.log Y / Real.log 2) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      push_cast
      linarith

private lemma dyad_weight_bound (M D Z : ℝ) (hM : 1 ≤ M) (hD : 0 ≤ D)
    (hZ : 1 ≤ Z) (pq : ℕ × ℕ) (hpq : pq ∈ dyadIndices (D * Z ^ M)) :
    Real.sqrt ((2 : ℝ) ^ pq.1) *
      ((2 : ℝ) ^ pq.2 + ((2 : ℝ) ^ pq.2) ^ 2 * (2 : ℝ) ^ pq.1 / Z) ≤
      (D + D ^ 2) * Z ^ (2 * M - 1) := by
  have hz : 0 < Z := by linarith
  have hP : 1 ≤ (2 : ℝ) ^ pq.1 := one_le_pow₀ (by norm_num)
  have hQ : 1 ≤ (2 : ℝ) ^ pq.2 := one_le_pow₀ (by norm_num)
  have hp := (Finset.mem_filter.mp hpq).2
  have hs : Real.sqrt ((2 : ℝ) ^ pq.1) ≤ (2 : ℝ) ^ pq.1 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) ^ pq.1 by positivity),
      Real.sqrt_nonneg ((2 : ℝ) ^ pq.1)]
  have he : Z ^ M ≤ Z ^ (2 * M - 1) :=
    Real.rpow_le_rpow_of_exponent_le hZ (by linarith)
  have hsq : ((2 : ℝ) ^ pq.1 * (2 : ℝ) ^ pq.2) ^ 2 ≤ (D * Z ^ M) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hp 2
  have hpow : (Z ^ M) ^ 2 / Z = Z ^ (2 * M - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz.le]
    conv_lhs => rhs; rw [← Real.rpow_one Z]
    rw [← Real.rpow_sub hz]
    congr 1
    norm_num
    ring
  calc
    _ ≤ (2 : ℝ) ^ pq.1 *
        ((2 : ℝ) ^ pq.2 + ((2 : ℝ) ^ pq.2) ^ 2 * (2 : ℝ) ^ pq.1 / Z) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = (2 : ℝ) ^ pq.1 * (2 : ℝ) ^ pq.2 +
        ((2 : ℝ) ^ pq.1 * (2 : ℝ) ^ pq.2) ^ 2 / Z := by ring
    _ ≤ D * Z ^ M + (D * Z ^ M) ^ 2 / Z :=
      add_le_add hp (div_le_div_of_nonneg_right hsq hz.le)
    _ = D * Z ^ M + D ^ 2 * Z ^ (2 * M - 1) := by
      rw [mul_pow, mul_div_assoc, hpow]
    _ ≤ (D + D ^ 2) * Z ^ (2 * M - 1) := by
      nlinarith [mul_le_mul_of_nonneg_left he hD]

theorem sum_dyad_weights_bound
    (M Cstar : ℝ) (hM : 1 ≤ M) (hCstar : 0 < Cstar) :
    ∃ T : ℝ, 0 < T ∧ ∀ Z : ℝ, 1 ≤ Z →
      (∑ pq ∈ dyadIndices (Cstar * Z ^ M),
        Real.sqrt ((2 : ℝ) ^ pq.1) *
          ((2 : ℝ) ^ pq.2 + ((2 : ℝ) ^ pq.2) ^ 2 * (2 : ℝ) ^ pq.1 / Z)) ≤
      T * Z ^ (2 * M - 1) * (1 + Real.log Z) ^ 2 := by
  let D : ℝ := max Cstar 1
  let K : ℝ := 1 + Real.log D / Real.log 2 + M / Real.log 2
  have hD : 1 ≤ D := le_max_right _ _
  have hCD : Cstar ≤ D := le_max_left _ _
  have hDpos : 0 < D := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlD : 0 ≤ Real.log D / Real.log 2 := div_nonneg (Real.log_nonneg hD) hl2.le
  have hMK : 0 < M / Real.log 2 := div_pos (by linarith) hl2
  have hK : 0 < K := by dsimp [K]; linarith
  refine ⟨(Cstar + Cstar ^ 2) * K ^ 2, by positivity, ?_⟩
  intro Z hZ
  have hz : 0 < Z := by linarith
  have hr : 1 ≤ Z ^ M := Real.one_le_rpow hZ (by linarith)
  have hY : 1 ≤ D * Z ^ M := by nlinarith
  have hXY : Cstar * Z ^ M ≤ D * Z ^ M := mul_le_mul_of_nonneg_right hCD (by positivity)
  have hlZ : 0 ≤ Real.log Z := Real.log_nonneg hZ
  have hlog : 1 + Real.log (D * Z ^ M) / Real.log 2 ≤ K * (1 + Real.log Z) := by
    rw [Real.log_mul hDpos.ne' (Real.rpow_pos_of_pos hz M).ne', Real.log_rpow hz]
    dsimp [K]
    have : 0 ≤ (1 + Real.log D / Real.log 2) * Real.log Z := by positivity
    rw [add_div, show M * Real.log Z / Real.log 2 = (M / Real.log 2) * Real.log Z by ring]
    nlinarith [this]
  have hc : ((dyadIndices (Cstar * Z ^ M)).card : ℝ) ≤ K ^ 2 * (1 + Real.log Z) ^ 2 := by
    calc
      _ ≤ (1 + Real.log (D * Z ^ M) / Real.log 2) ^ 2 := dyad_card_bound _ _ hY hXY
      _ ≤ (K * (1 + Real.log Z)) ^ 2 :=
        pow_le_pow_left₀ (by
          have := div_nonneg (Real.log_nonneg hY) hl2.le
          linarith) hlog 2
      _ = _ := mul_pow _ _ _
  calc
    _ ≤ ∑ pq ∈ dyadIndices (Cstar * Z ^ M),
        (Cstar + Cstar ^ 2) * Z ^ (2 * M - 1) := by
      apply Finset.sum_le_sum
      intro pq hpq
      exact dyad_weight_bound M Cstar Z hM hCstar.le hZ pq hpq
    _ = ((dyadIndices (Cstar * Z ^ M)).card : ℝ) *
        ((Cstar + Cstar ^ 2) * Z ^ (2 * M - 1)) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (K ^ 2 * (1 + Real.log Z) ^ 2) *
        ((Cstar + Cstar ^ 2) * Z ^ (2 * M - 1)) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

end
end DedekindZetaZeroFree.RepresentationTheory.ActualRowTransfer

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.FixedMellinWeightErrorEstimates
section







namespace DedekindZetaZeroFree
noncomputable section

namespace PrincipalErrors

open MeasureTheory Complex

private lemma hinv : Integrable (fun x : ℝ => (1 + |x|) ^ (-2 : ℝ)) := by
  apply integrable_inv_one_add_sq.mono' ((by
    exact (show Continuous (fun x : ℝ => (1 + |x|) ^ (-2 : ℝ)) from
      (continuous_const.add continuous_abs).rpow_const (fun x => Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + |x|)))).aestronglyMeasurable))
  filter_upwards [] with x
  have hx : 0 ≤ |x| := abs_nonneg _
  have h : 1 + x ^ 2 ≤ (1 + |x|) ^ 2 := by nlinarith [sq_nonneg (|x|), sq_abs x]
  rw [Real.rpow_neg (by positivity), Real.rpow_two, norm_inv, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  simpa only [one_div] using (one_div_le_one_div_of_le (by positivity) h)
private lemma hdouble : Integrable (fun p : ℝ × ℝ =>
    Real.exp (-(p.1 + p.2) ^ 2) * (1 + |p.2|) ^ (-2 : ℝ)) := by
  have hg : Integrable (fun x : ℝ => Real.exp (-x ^ 2)) := by
    simpa using (integrable_exp_neg_mul_sq_iff (b := (1 : ℝ))).mpr (by norm_num)
  have hp := hg.mul_prod hinv
  rw [← Measure.volume_eq_prod] at hp
  have hs := (measurePreserving_add_prod (volume : Measure ℝ) (volume : Measure ℝ)).integrable_comp_of_integrable hp
  convert hs using 1
  ext p
  simp only [Function.comp_def]
open Complex
private lemma scale_norm (Z : ℝ) (hZ : 1 ≤ Z) (ξ w z : ℂ) :
    ‖comparisonRealPower (comparisonX Z) (1 / 2 - z) *
      comparisonRealPower Z (ξ + z - 1) *
      comparisonRealPower (comparisonY Z) (w - 1)‖ =
      Z ^ (comparisonE ξ.re w.re z.re) := by
  have hpos : 0 < Z := by linarith
  unfold comparisonRealPower comparisonX comparisonY
  rw [Real.log_rpow hpos, Real.log_rpow hpos, ← Complex.exp_add, ← Complex.exp_add]
  rw [Complex.norm_exp]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.one_re, Complex.one_im, Complex.add_im, mul_zero,
    sub_zero, Complex.ofReal_div, Complex.ofReal_ofNat]
  rw [Real.rpow_def_of_pos hpos]
  congr 1
  norm_num [comparisonE, comparisonA, comparisonB, comparisonH₀]
  ring
private lemma numerator_six (ζ : ℂ → ℂ) (A d r : ℝ) (hd : 0 ≤ d)
    (h : ∀ s : ℂ, s.re = 6 * r → ‖ζ s‖ ≤ A * (2 + |s.im|) ^ d)
    (hA : 0 ≤ A) (z : ℂ) (hz : z.re = r) :
    ‖ζ (6 * z)‖ ≤ (A * 6 ^ d) * (2 + |z.im|) ^ d := by
  have hb := h (6 * z) (by simp [hz])
  have hi : (6 * z).im = 6 * z.im := by simp
  rw [hi, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)] at hb
  calc ‖ζ (6 * z)‖ ≤ A * (2 + 6 * |z.im|) ^ d := hb
    _ ≤ A * (6 * (2 + |z.im|)) ^ d := by
      apply mul_le_mul_of_nonneg_left _ hA
      apply Real.rpow_le_rpow (by positivity) _ hd
      linarith [abs_nonneg z.im]
    _ = (A * 6 ^ d) * (2 + |z.im|) ^ d := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]; ring
private lemma kernel_bound
    (M W ζ N L : ℂ → ℂ) (H : ℂ → ℂ → ℂ → ℂ)
    (v r d A B D : ℝ) (hd : 0 ≤ d) (hA : 0 < A) (hB : 0 < B) (hD : 0 < D)
    (hv : v ∈ Set.Icc (19 / 20 : ℝ) 1)
    (hr : r ∈ Set.Icc PrincipalZShift.zLine comparisonZeta₁)
    (hM : comparisonRapidStripDecay M PrincipalZShift.zLine comparisonZeta₁)
    (hW : comparisonRapidStripDecay W (19 / 20) 1)
    (hN : ∀ w : ℂ, w.re = v → ‖N w‖ ≤ A * (2 + |w.im|) ^ d)
    (hζ : ∀ s : ℂ, s.re = 6 * r → ‖ζ s‖ ≤ A * (2 + |s.im|) ^ d)
    (hL : ∀ ξ : ℂ, ξ.re = comparisonSigma₁ → ‖(L ξ)⁻¹‖ ≤ B)
    (hH : ∀ ξ w z : ℂ, ξ.re = comparisonSigma₁ → w.re = v → z.re = r → ‖H ξ w z‖ ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ Z : ℝ, 1 ≤ Z → ∀ ξ w z : ℂ,
      ξ.re = comparisonSigma₁ → w.re = v → z.re = r →
      ‖comparisonRealPower (comparisonX Z) (1 / 2 - z) *
        comparisonRealPower Z (ξ + z - 1) * comparisonRealPower (comparisonY Z) (w - 1) *
        comparisonGaussianMellinWeight M W ξ w z * (ζ (6 * z) * N w / L ξ) * H ξ w z‖ ≤
        C * Z ^ (comparisonE comparisonSigma₁ v r) * comparisonHeightEnvelope 2 ξ.im w.im z.im := by
  obtain ⟨C, hC, hb⟩ := comparisonGaussianMellinWeight_polynomial_bound M W
    comparisonSigma₁ comparisonSigma₁ (19 / 20) 1
    PrincipalZShift.zLine comparisonZeta₁ 2 d d (le_refl _) (by norm_num)
    (by norm_num [PrincipalZShift.zLine, comparisonZeta₁, comparisonDelta])
    (by norm_num [PrincipalZShift.zLine]) (by norm_num) hd hd hM hW
  refine ⟨C * (A * 6 ^ d) * A * B * D, by positivity, ?_⟩
  intro Z hZ ξ w z hξ hw hz
  have hg := hb ξ w z (by simp [comparisonClosedStrip, hξ])
    (by simpa [comparisonClosedStrip, hw] using hv)
    (by simpa [comparisonClosedStrip, hz] using hr)
  have hn := hN w hw
  have hzeta := numerator_six ζ A d r hd hζ hA.le z hz
  have hl := hL ξ hξ
  have hh := hH ξ w z hξ hw hz
  have hs := scale_norm Z hZ ξ w z
  rw [hξ, hw, hz] at hs
  rw [norm_mul, norm_mul, norm_mul, hs, norm_div, norm_mul]
  rw [div_eq_mul_inv, ← norm_inv]
  have ht := mul_le_mul (mul_le_mul hzeta hn (norm_nonneg _) (by positivity)) hl
    (norm_nonneg _) (by positivity)
  have hu := mul_le_mul ht hh (norm_nonneg _) (by positivity)
  have hscale : 0 ≤ Z ^ (comparisonE comparisonSigma₁ v r) := Real.rpow_nonneg (by linarith) _
  calc Z ^ (comparisonE comparisonSigma₁ v r) * ‖comparisonGaussianMellinWeight M W ξ w z‖ *
        (‖ζ (6 * z)‖ * ‖N w‖ * ‖(L ξ)⁻¹‖) * ‖H ξ w z‖
      = Z ^ (comparisonE comparisonSigma₁ v r) * ‖comparisonGaussianMellinWeight M W ξ w z‖ *
        (‖ζ (6 * z)‖ * ‖N w‖ * ‖(L ξ)⁻¹‖ * ‖H ξ w z‖) := by ring
    _ ≤ Z ^ (comparisonE comparisonSigma₁ v r) * ‖comparisonGaussianMellinWeight M W ξ w z‖ *
        (((A * 6 ^ d) * (2 + |z.im|) ^ d * (A * (2 + |w.im|) ^ d) * B) * D) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = (A * 6 ^ d * A * B * D) * Z ^ (comparisonE comparisonSigma₁ v r) *
        (‖comparisonGaussianMellinWeight M W ξ w z‖ * (2 + |w.im|) ^ d * (2 + |z.im|) ^ d) := by ring
    _ ≤ (A * 6 ^ d * A * B * D) * Z ^ (comparisonE comparisonSigma₁ v r) *
        (C * comparisonHeightEnvelope 2 ξ.im w.im z.im) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    _ = _ := by ring

theorem fixed_weight_estimates_analytic
    (RS : ℂ) (M W ζ L : ℂ → ℂ) (H : ℂ → ℂ → ℂ → ℂ)
    (hM : Measurable M) (hW : Measurable W)
    (hζ : Measurable ζ) (hL : Measurable L)
    (hH : Measurable (fun p : ℂ × ℂ × ℂ => H p.1 p.2.1 p.2.2))
    (hMdecay : comparisonRapidStripDecay M PrincipalZShift.zLine comparisonZeta₁)
    (hWdecay : comparisonRapidStripDecay W (19 / 20) 1)
    (hNumerator : ∃ A d : ℝ, 0 < A ∧ 0 ≤ d ∧ ∀ s : ℂ,
      s.re ∈ ({(19 / 20 : ℝ), 6 * comparisonZeta₁,
        6 * PrincipalZShift.zLine} : Set ℝ) →
      ‖ζ s‖ ≤ A * (2 + |s.im|) ^ d)
    (hReciprocal : ∃ A : ℝ, 0 < A ∧ ∀ ξ : ℂ,
      ξ.re = comparisonSigma₁ → ‖(L ξ)⁻¹‖ ≤ A)
    (hCorrection : ∃ A : ℝ, 0 < A ∧ ∀ ξ w z : ℂ,
      ξ.re = comparisonSigma₁ →
      ((w.re = 19 / 20 ∧ z.re = comparisonZeta₁) ∨
        (w = 1 ∧ z.re = PrincipalZShift.zLine)) →
      ‖H ξ w z‖ ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ Z : ℝ, 1 ≤ Z →
      ‖PrincipalZShift.Rw Z M W ζ L H‖ ≤
        C * Z ^ (comparisonE comparisonSigma₁ (19 / 20) comparisonZeta₁) ∧
      ‖PrincipalZShift.Rz Z RS M W ζ L H‖ ≤
        C * Z ^ (comparisonE comparisonSigma₁ 1 (4 / 25)) ∧
      ‖PrincipalZShift.Rw Z M W ζ L H‖ +
          ‖PrincipalZShift.Rz Z RS M W ζ L H‖ ≤
        C * Z ^ ((7 / 15 : ℝ) - 1 / 2000) := by
  obtain ⟨A, d, hA, hd, hN⟩ := hNumerator
  obtain ⟨B, hB, hRec⟩ := hReciprocal
  obtain ⟨D, hD, hCor⟩ := hCorrection
  have hNr (r : ℝ) (hr : r = comparisonZeta₁ ∨ r = PrincipalZShift.zLine) :
      ∀ s : ℂ, s.re = 6 * r → ‖ζ s‖ ≤ A * (2 + |s.im|) ^ d := by
    intro s hs
    apply hN
    rcases hr with rfl | rfl <;> simp [hs]
  have hNw : ∀ w : ℂ, w.re = 19 / 20 → ‖ζ w‖ ≤ A * (2 + |w.im|) ^ d := by
    intro w hw
    exact hN w (by simp [hw])
  obtain ⟨Cw, hCw, hwBound⟩ := kernel_bound M W ζ ζ L H (19 / 20) comparisonZeta₁
    d A B D hd hA hB hD (by norm_num) ⟨by norm_num [PrincipalZShift.zLine,
      comparisonZeta₁, comparisonDelta], le_refl _⟩ hMdecay hWdecay hNw
      (hNr _ (Or.inl rfl)) hRec
      (fun ξ w z hξ hw hz => hCor ξ w z hξ (Or.inl ⟨hw, hz⟩))
  have hNz : ∀ w : ℂ, w.re = 1 → ‖(1 : ℂ)‖ ≤ (A + 1) * (2 + |w.im|) ^ d := by
    intro w hw
    have hp := Real.one_le_rpow (by linarith [abs_nonneg w.im] : (1 : ℝ) ≤ 2 + |w.im|) hd
    simpa using (show (1 : ℝ) ≤ (A + 1) * (2 + |w.im|) ^ d by nlinarith)
  obtain ⟨Cz, hCz, hzBound⟩ := kernel_bound M W ζ (fun _ => 1) L
    (fun ξ _ z => H ξ 1 z) 1 PrincipalZShift.zLine
    d (A + 1) B D hd (by linarith) hB hD (by norm_num) ⟨le_refl _,
      by norm_num [PrincipalZShift.zLine, comparisonZeta₁, comparisonDelta]⟩ hMdecay hWdecay hNz
      (fun s hs => (hNr _ (Or.inr rfl) s hs).trans (by
        apply mul_le_mul_of_nonneg_right (by linarith)
        positivity)) hRec
      (fun ξ w z hξ hw hz => hCor ξ 1 z hξ (Or.inr ⟨rfl, hz⟩))
  let Ew : ℝ × ℝ × ℝ → ℝ := fun p => comparisonHeightEnvelope 2 p.1 p.2.1 p.2.2
  let Ez : ℝ × ℝ → ℝ := fun p => Real.exp (-(p.1 + p.2) ^ 2) * (1 + |p.2|) ^ (-2 : ℝ)
  have hEw : Integrable Ew := by
    simpa [Ew] using comparisonHeightEnvelope_integrable 0 (by norm_num)
  have hEz : Integrable Ez := hdouble
  let cw := ‖(2 * (Real.pi : ℂ))⁻¹ ^ 3‖ * Cw * |∫ p, Ew p|
  let cz := ‖RS‖ * ‖(2 * (Real.pi : ℂ))⁻¹ ^ 2‖ * Cz * |∫ p, Ez p|
  have hcw : 0 ≤ cw := by dsimp [cw]; positivity
  have hcz : 0 ≤ cz := by dsimp [cz]; positivity
  have bw (Z : ℝ) (hZ : 1 ≤ Z) : ‖PrincipalZShift.Rw Z M W ζ L H‖ ≤
      cw * Z ^ (comparisonE comparisonSigma₁ (19 / 20) comparisonZeta₁) := by
    have hi := norm_integral_le_of_norm_le (hEw.const_mul
      (Cw * Z ^ (comparisonE comparisonSigma₁ (19 / 20) comparisonZeta₁)))
      (f := fun p : ℝ × ℝ × ℝ => PrincipalWShift.kernel Z M W ζ L H
        ((comparisonSigma₁ : ℂ) + (p.1 : ℂ) * I)
        (((19 / 20 : ℝ) : ℂ) + (p.2.1 : ℂ) * I)
        ((comparisonZeta₁ : ℂ) + (p.2.2 : ℂ) * I)) (by
          filter_upwards [] with p
          have hb := hwBound Z hZ
            ((comparisonSigma₁ : ℂ) + (p.1 : ℂ) * I)
            (((19 / 20 : ℝ) : ℂ) + (p.2.1 : ℂ) * I)
            ((comparisonZeta₁ : ℂ) + (p.2.2 : ℂ) * I)
            (by simp) (by simp) (by simp)
          convert hb using 1
          · congr 1
            unfold PrincipalWShift.kernel comparisonGaussianMellinWeight
            ring
          · simp [Ew])
    rw [integral_const_mul] at hi
    unfold PrincipalZShift.Rw PrincipalWShift.J comparisonTripleVerticalIntegral
    rw [norm_mul]
    calc
      _ ≤ ‖(2 * (Real.pi : ℂ))⁻¹ ^ 3‖ *
        (Cw * Z ^ (comparisonE comparisonSigma₁ (19 / 20) comparisonZeta₁) * ∫ p, Ew p) :=
      mul_le_mul_of_nonneg_left hi (norm_nonneg _)
      _ ≤ ‖(2 * (Real.pi : ℂ))⁻¹ ^ 3‖ *
        (Cw * Z ^ (comparisonE comparisonSigma₁ (19 / 20) comparisonZeta₁) * |∫ p, Ew p|) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        apply mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      _ = _ := by dsimp [cw]; ring
  have bz (Z : ℝ) (hZ : 1 ≤ Z) : ‖PrincipalZShift.Rz Z RS M W ζ L H‖ ≤
      cz * Z ^ (comparisonE comparisonSigma₁ 1 (4 / 25)) := by
    have hi := norm_integral_le_of_norm_le (hEz.const_mul
      (Cz * Z ^ (comparisonE comparisonSigma₁ 1 PrincipalZShift.zLine)))
      (f := fun p : ℝ × ℝ => PrincipalWShift.residueKernel Z M W ζ L H
        ((comparisonSigma₁ : ℂ) + (p.1 : ℂ) * I)
        ((PrincipalZShift.zLine : ℂ) + (p.2 : ℂ) * I)) (by
          filter_upwards [] with p
          have hb := hzBound Z hZ
            ((comparisonSigma₁ : ℂ) + (p.1 : ℂ) * I) 1
            ((PrincipalZShift.zLine : ℂ) + (p.2 : ℂ) * I)
            (by simp) (by simp) (by simp)
          convert hb using 1
          · congr 1
            unfold PrincipalWShift.residueKernel comparisonGaussianMellinWeight
            simp only [sub_self, comparisonRealPower, zero_mul, Complex.exp_zero, mul_one]
            ring
          · simp [Ez, comparisonHeightEnvelope])
    rw [integral_const_mul] at hi
    unfold PrincipalZShift.Rz PrincipalWShift.doubleVerticalIntegral
    rw [norm_mul, norm_mul]
    calc
      _ ≤ ‖RS‖ * (‖(2 * (Real.pi : ℂ))⁻¹ ^ 2‖ *
        (Cz * Z ^ (comparisonE comparisonSigma₁ 1 PrincipalZShift.zLine) * ∫ p, Ez p)) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact mul_le_mul_of_nonneg_left hi (norm_nonneg _)
      _ ≤ ‖RS‖ * (‖(2 * (Real.pi : ℂ))⁻¹ ^ 2‖ *
        (Cz * Z ^ (comparisonE comparisonSigma₁ 1 PrincipalZShift.zLine) * |∫ p, Ez p|)) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        apply mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      _ = _ := by dsimp [cz, PrincipalZShift.zLine]; ring
  refine ⟨cw + cz + 1, by positivity, ?_⟩
  intro Z hZ
  have hw := bw Z hZ
  have hz := bz Z hZ
  have pw := Real.rpow_le_rpow_of_exponent_le hZ comparisonE_shifted_z_margin
  have pz := Real.rpow_le_rpow_of_exponent_le hZ comparisonE_w_residue_margin
  refine ⟨hw.trans ?_, hz.trans ?_, ?_⟩
  · apply mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by linarith) _)
  · apply mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by linarith) _)
  · calc _ ≤ cw * Z ^ (comparisonE comparisonSigma₁ (19 / 20) comparisonZeta₁) +
        cz * Z ^ (comparisonE comparisonSigma₁ 1 (4 / 25)) := add_le_add hw hz
      _ ≤ cw * Z ^ ((7 / 15 : ℝ) - 1 / 2000) + cz * Z ^ ((7 / 15 : ℝ) - 1 / 2000) :=
        add_le_add (mul_le_mul_of_nonneg_left pw hcw) (mul_le_mul_of_nonneg_left pz hcz)
      _ ≤ _ := by nlinarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ Z) ((7 / 15 : ℝ) - 1 / 2000)]

end PrincipalErrors
end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.LFunctions.Hecke.PrincipalIncompleteEulerNonvanishing
section







namespace DedekindZetaZeroFree.MellinZeroFree

open scoped NumberField

noncomputable section

open IsDedekindDomain

theorem norm_comparisonRealPower (Z : ℝ) (s : ℂ) :
    ‖comparisonRealPower Z s‖ = Real.exp (s.re * Real.log Z) := by
  rw [comparisonRealPower, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]

theorem comparisonPrincipalIncompleteL_eulerFactors_ne_zero
    (F : Type) [Field F] [NumberField F] (A : SArithmeticData F)
    (η : RayClassCharacter F A.modulus) (s : ℂ) (hs : 0 < s.re) :
    (∏ v ∈ A.Sf,
      (1 - η v.asIdeal * comparisonRealPower (idealNorm v.asIdeal) (-s))) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro v hv
  have hZ : 1 < idealNorm v.asIdeal := by
    have := NumberField.HeightOneSpectrum.one_lt_absNorm v
    simpa [idealNorm] using this
  have hlog : 0 < Real.log (idealNorm v.asIdeal) := Real.log_pos hZ
  have hnorm : ‖comparisonRealPower (idealNorm v.asIdeal) (-s)‖ < 1 := by
    rw [norm_comparisonRealPower, Real.exp_lt_one_iff]
    simp only [Complex.neg_re]
    nlinarith
  have hη : ‖η v.asIdeal‖ ≤ 1 :=
    RayUnitary.ray_character_norm_le_one F A.modulus A.modulus_ne_zero η v.asIdeal
  have hlt : ‖η v.asIdeal * comparisonRealPower (idealNorm v.asIdeal) (-s)‖ < 1 := by
    rw [norm_mul]
    nlinarith [norm_nonneg (comparisonRealPower (idealNorm v.asIdeal) (-s)),
      norm_nonneg (η v.asIdeal)]
  intro h
  have h1 : η v.asIdeal * comparisonRealPower (idealNorm v.asIdeal) (-s) = 1 :=
    (sub_eq_zero.mp h).symm
  rw [h1, norm_one] at hlt
  exact lt_irrefl 1 hlt

theorem comparisonPrincipalIncompleteL_ne_zero_of_L_ne_zero
    (F : Type) [Field F] [NumberField F] (A : SArithmeticData F)
    (η : RayClassCharacter F A.modulus) (hη : η.IsPrincipal)
    (P : PrincipalRayHeckeData F A.modulus η) (s : ℂ) (hs : 0 < s.re)
    (hL : P.L s ≠ 0) :
    comparisonPrincipalIncompleteL F A η hη P s ≠ 0 := by
  unfold comparisonPrincipalIncompleteL
  exact mul_ne_zero hL (comparisonPrincipalIncompleteL_eulerFactors_ne_zero F A η s hs)

end

end DedekindZetaZeroFree.MellinZeroFree

end

-- Begin source: DedekindZetaZeroFree.ZeroDetection.Smoothing.AntitoneWeightedPrefixes
section






namespace DedekindZetaZeroFree

noncomputable section
open scoped BigOperators Classical

private theorem detector_sz_radius_bound (R : Finset ℝ) (a : ℝ → ℂ) (M c : ℝ) (w : ℝ → ℝ)
    (hM : 0 ≤ M) (hc : 0 ≤ c)
    (hpos : ∀ x ∈ R, 0 ≤ w x)
    (hupper : ∀ x ∈ R, w x ≤ c)
    (hanti : ∀ x ∈ R, ∀ y ∈ R, x ≤ y → w y ≤ w x)
    (hp : ∀ y ∈ R, ‖∑ x ∈ R.filter (fun x => x ≤ y), a x‖ ≤ M) :
    ‖∑ x ∈ R, a x * (w x : ℂ)‖ ≤ M * c := by
  induction R using Finset.induction_on_max generalizing w c with
  | empty => simpa using mul_nonneg hM hc
  | insert z R hz ih =>
    have hznot : z ∉ R := by intro h; exact (lt_irrefl z) (hz z h)
    have hwz : 0 ≤ w z := hpos z (Finset.mem_insert_self _ _)
    have hwzc : w z ≤ c := hupper z (Finset.mem_insert_self _ _)
    have hvpos : ∀ x ∈ R, 0 ≤ w x - w z := by
      intro x hx
      exact sub_nonneg.mpr (hanti x (Finset.mem_insert_of_mem hx) z (Finset.mem_insert_self _ _) (hz x hx).le)
    have hremain := ih (c - w z) (fun x => w x - w z) (sub_nonneg.mpr hwzc) hvpos
      (by intro x hx; exact sub_le_sub_right (hupper x (Finset.mem_insert_of_mem hx)) _)
      (by intro x hx y hy hxy; exact sub_le_sub_right (hanti x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy) _)
      (by
        intro y hy
        have hn : ¬z ≤ y := not_le.mpr (hz y hy)
        simpa [Finset.filter_insert, hn] using hp y (Finset.mem_insert_of_mem hy))
    have htotal : ‖∑ x ∈ insert z R, a x‖ ≤ M := by
      have hf : (insert z R).filter (fun x => x ≤ z) = insert z R := by
        apply Finset.filter_true_of_mem
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact le_rfl
        · exact (hz x hx).le
      simpa [hf] using hp z (Finset.mem_insert_self _ _)
    have hid : (∑ x ∈ insert z R, a x * (w x : ℂ)) =
        (∑ x ∈ R, a x * ((w x - w z : ℝ) : ℂ)) + (∑ x ∈ insert z R, a x) * (w z : ℂ) := by
      simp only [Finset.sum_insert hznot, Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul]
      ring
    rw [hid]
    calc
      _ ≤ ‖∑ x ∈ R, a x * ((w x - w z : ℝ) : ℂ)‖ + ‖(∑ x ∈ insert z R, a x) * (w z : ℂ)‖ := norm_add_le _ _
      _ ≤ M * (c - w z) + M * w z := by
        apply add_le_add hremain
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hwz]
        exact mul_le_mul_of_nonneg_right htotal hwz
      _ = M * c := by ring

theorem detector_sz_antitone_prefix {ι : Type*} (S : Finset ι)
    (r : ι → ℝ) (a : ι → ℂ) (N T M : ℝ) (w : ℝ → ℝ)
    (hN : 1 ≤ N) (hNT : N ≤ T)
    (hr : ∀ i ∈ S, N < r i ∧ r i ≤ T)
    (hw_nonneg : ∀ t ∈ Set.Icc N T, 0 ≤ w t)
    (hw_antitone : AntitoneOn w (Set.Icc N T)) (hwN : w N ≤ 1)
    (hM : 0 ≤ M)
    (hprefix : ∀ y ∈ Set.Icc N T,
      ‖∑ i ∈ S.filter (fun i => r i ≤ y), a i‖ ≤ M) :
    ‖∑ i ∈ S, a i * (w (r i) : ℂ)‖ ≤ M := by
  let R := S.image r
  let b : ℝ → ℂ := fun x => ∑ i ∈ S.filter (fun i => r i = x), a i
  have hR : ∀ x ∈ R, x ∈ Set.Icc N T := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨(hr i hi).1.le, (hr i hi).2⟩
  have hcut : ∀ y : ℝ,
      (∑ x ∈ R.filter (fun x => x ≤ y), b x) =
        ∑ i ∈ S.filter (fun i => r i ≤ y), a i := by
    intro y
    rw [Finset.sum_fiberwise_eq_sum_filter S (R.filter (fun x => x ≤ y)) r a]
    congr 1
    ext i
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hi, _, hiy⟩
      exact ⟨hi, hiy⟩
    · rintro ⟨hi, hiy⟩
      exact ⟨hi, Finset.mem_image_of_mem r hi, hiy⟩
  have hsum : (∑ x ∈ R, b x * (w x : ℂ)) =
      ∑ i ∈ S, a i * (w (r i) : ℂ) := by
    apply Finset.sum_image'
    intro i hi
    dsimp [b]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [(Finset.mem_filter.mp hj).2]
  rw [← hsum]
  simpa using detector_sz_radius_bound R b M 1 w hM zero_le_one
    (fun x hx => hw_nonneg x (hR x hx))
    (fun x hx => (hw_antitone ⟨le_rfl, hNT⟩ (hR x hx) (hR x hx).1).trans hwN)
    (fun x hx y hy hxy => hw_antitone (hR x hx) (hR y hy) hxy)
    (fun y hy => by rw [hcut]; exact hprefix y (hR y hy))

def detector_sz_normWeight (U β t : ℝ) : ℝ :=
  Real.rpow t (249 / 250 - β) * Real.exp (-t / U ^ 10)

theorem detector_sz_normWeight_properties (U β N T : ℝ)
    (hU : 2 ≤ U) (hβ : 249 / 250 ≤ β) (hN : 1 ≤ N) (hNT : N ≤ T) :
    (∀ t ∈ Set.Icc N T, 0 ≤ detector_sz_normWeight U β t) ∧
      AntitoneOn (detector_sz_normWeight U β) (Set.Icc N T) ∧
      detector_sz_normWeight U β N ≤ 1 := by
  have hpow : 0 < U ^ 10 := pow_pos (by linarith) _
  have hexp : ∀ t : ℝ, 0 ≤ t → Real.exp (-t / U ^ 10) ≤ 1 := by
    intro t ht
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hpow.le
  have hp : 249 / 250 - β ≤ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    exact mul_nonneg (Real.rpow_nonneg (by linarith [ht.1]) _) (Real.exp_pos _).le
  · intro x hx y hy hxy
    have hxpos : 0 < x := by linarith [hx.1]
    exact mul_le_mul
      (Real.rpow_le_rpow_of_nonpos hxpos hxy hp)
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hxy) hpow.le))
      (Real.exp_pos _).le (Real.rpow_nonneg hxpos.le _)
  · exact mul_le_one₀ (Real.rpow_le_one_of_one_le_of_nonpos hN hp)
      (Real.exp_pos _).le (hexp N (by linarith))

theorem detector_sz_normWeight_prefix_bound {ι : Type*} (S : Finset ι)
    (r : ι → ℝ) (a : ι → ℂ) (U β N T M : ℝ)
    (hU : 2 ≤ U) (hβ : 249 / 250 ≤ β) (hN : 1 ≤ N) (hNT : N ≤ T)
    (hr : ∀ i ∈ S, N < r i ∧ r i ≤ T) (hM : 0 ≤ M)
    (hprefix : ∀ y ∈ Set.Icc N T,
      ‖∑ i ∈ S.filter (fun i => r i ≤ y), a i‖ ≤ M) :
    ‖∑ i ∈ S, a i * (detector_sz_normWeight U β (r i) : ℂ)‖ ≤ M := by
  obtain ⟨hnonneg, hanti, hleft⟩ :=
    detector_sz_normWeight_properties U β N T hU hβ hN hNT
  exact detector_sz_antitone_prefix S r a N T M (detector_sz_normWeight U β)
    hN hNT hr hnonneg hanti hleft hM hprefix

end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.ZeroDetection.Smoothing.NormDyadicCover
section






namespace DedekindZetaZeroFree

noncomputable section

def detector_sz_dyadicLower (U : ℝ) : ℕ :=
  ⌊Real.log (U ^ 2) / Real.log 2⌋₊

def detector_sz_dyadicUpper (U : ℝ) : ℕ :=
  ⌈Real.log (U ^ 11) / Real.log 2⌉₊

def detector_sz_dyadicIndices (U : ℝ) : Finset ℕ :=
  Finset.Ico (detector_sz_dyadicLower U) (detector_sz_dyadicUpper U)

private theorem dyadic_le_log (x : ℝ) (hx : 0 < x) (n : ℕ) :
    (2 : ℝ)^n ≤ x ↔ (n : ℝ) ≤ Real.log x / Real.log 2 := by
  rw [le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  rw [← Real.log_pow]
  exact (Real.log_le_log_iff (by positivity) hx).symm
private theorem dyadic_lt_log (x : ℝ) (hx : 0 < x) (n : ℕ) :
    (2 : ℝ)^n < x ↔ (n : ℝ) < Real.log x / Real.log 2 := by
  rw [lt_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  rw [← Real.log_pow]
  exact (Real.log_lt_log_iff (by positivity) hx).symm
private theorem dyadic_floor_band (x : ℝ) (hx : 1 ≤ x) :
    (2 : ℝ)^⌊Real.log x / Real.log 2⌋₊ ≤ x ∧
    x < (2 : ℝ)^(⌊Real.log x / Real.log 2⌋₊ + 1) := by
  have hpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  constructor
  · exact (dyadic_le_log x hpos _).2 (Nat.floor_le (div_nonneg (Real.log_nonneg hx) (Real.log_pos (by norm_num)).le))
  · apply lt_of_not_ge
    intro h
    have := (dyadic_le_log x hpos _).1 h
    have hh := Nat.lt_floor_add_one (Real.log x / Real.log 2)
    push_cast at this
    linarith
private theorem dyadic_ceil_band (x : ℝ) (hx : 1 < x) :
    (2 : ℝ)^(⌈Real.log x / Real.log 2⌉₊ - 1) < x ∧
    x ≤ (2 : ℝ)^⌈Real.log x / Real.log 2⌉₊ := by
  have hpos : 0 < x := lt_trans zero_lt_one hx
  have hr : 0 < Real.log x / Real.log 2 := div_pos (Real.log_pos hx) (Real.log_pos (by norm_num))
  have hn : ⌈Real.log x / Real.log 2⌉₊ ≠ 0 := by
    have := (Nat.one_le_ceil_iff).2 hr
    omega
  have hb := (Nat.ceil_eq_iff hn).1 (rfl : ⌈Real.log x / Real.log 2⌉₊ = ⌈Real.log x / Real.log 2⌉₊)
  constructor
  · exact (dyadic_lt_log x hpos _).2 hb.1
  · apply le_of_not_gt
    intro h
    have hh := (dyadic_lt_log x hpos _).1 h
    linarith [hb.2]

theorem detector_sz_dyadic_cover (U : ℝ) (hU : 2 ≤ U) :
    detector_sz_dyadicLower U < detector_sz_dyadicUpper U ∧
    (∀ j : ℕ, j ∈ detector_sz_dyadicIndices U ↔
      detector_sz_dyadicLower U ≤ j ∧ j < detector_sz_dyadicUpper U) ∧
    ((2 : ℝ) ^ detector_sz_dyadicLower U ≤ U ^ 2 ∧
      U ^ 2 < (2 : ℝ) ^ (detector_sz_dyadicLower U + 1)) ∧
    ((2 : ℝ) ^ (detector_sz_dyadicUpper U - 1) < U ^ 11 ∧
      U ^ 11 ≤ (2 : ℝ) ^ detector_sz_dyadicUpper U) ∧
    (∀ t : ℝ, U ^ 2 < t → t ≤ U ^ 11 →
      ∃! j : ℕ, j ∈ detector_sz_dyadicIndices U ∧
        (2 : ℝ) ^ j < t ∧ t ≤ (2 : ℝ) ^ (j + 1)) ∧
    (∀ j ∈ detector_sz_dyadicIndices U,
      U ^ 2 / 2 < (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j ≤ U ^ 11) ∧
    ((detector_sz_dyadicIndices U).card : ℝ) ≤ 16 * (1 + Real.log U) := by
  have hU1 : 1 < U := by linarith
  have hUpos : 0 < U := by linarith
  have h2 : 1 ≤ U ^ 2 := one_le_pow₀ hU1.le
  have h11 : 1 < U ^ 11 := one_lt_pow₀ hU1 (by norm_num)
  have hwindow : U ^ 2 < U ^ 11 := pow_lt_pow_right₀ hU1 (by norm_num)
  have hlo := dyadic_floor_band (U ^ 2) h2
  have hhi := dyadic_ceil_band (U ^ 11) h11
  change (2 : ℝ)^detector_sz_dyadicLower U ≤ U^2 ∧ U^2 < (2 : ℝ)^(detector_sz_dyadicLower U + 1) at hlo
  change (2 : ℝ)^(detector_sz_dyadicUpper U - 1) < U^11 ∧ U^11 ≤ (2 : ℝ)^detector_sz_dyadicUpper U at hhi
  have hind : detector_sz_dyadicLower U < detector_sz_dyadicUpper U := by
    apply (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1
    exact lt_of_le_of_lt hlo.1 (lt_of_lt_of_le hwindow hhi.2)
  have hmem : ∀ j : ℕ, j ∈ detector_sz_dyadicIndices U ↔
      detector_sz_dyadicLower U ≤ j ∧ j < detector_sz_dyadicUpper U := by
    intro j
    simp [detector_sz_dyadicIndices]
  refine ⟨hind, hmem, hlo, hhi, ?_, ?_, ?_⟩
  · intro t htlo hthi
    have ht : 1 < t := lt_of_le_of_lt h2 htlo
    have hb := dyadic_ceil_band t ht
    let j := ⌈Real.log t / Real.log 2⌉₊ - 1
    have hc : 0 < ⌈Real.log t / Real.log 2⌉₊ := by
      apply Nat.pos_of_ne_zero
      intro hz
      have := (Nat.ceil_eq_zero).1 hz
      have : 0 < Real.log t / Real.log 2 := div_pos (Real.log_pos ht) (Real.log_pos (by norm_num))
      linarith
    have hj : j + 1 = ⌈Real.log t / Real.log 2⌉₊ := by dsimp [j]; omega
    have hb' : (2 : ℝ)^j < t ∧ t ≤ (2 : ℝ)^(j+1) := by simpa [j, hj] using hb
    have hjlo : detector_sz_dyadicLower U ≤ j := by
      have : detector_sz_dyadicLower U < j + 1 :=
        (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1
          (lt_of_le_of_lt hlo.1 (lt_of_lt_of_le htlo hb'.2))
      omega
    have hjhi : j < detector_sz_dyadicUpper U :=
      (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1
        (lt_of_lt_of_le hb'.1 (le_trans hthi hhi.2))
    refine ⟨j, ⟨(hmem j).2 ⟨hjlo, hjhi⟩, hb'⟩, ?_⟩
    intro k hk
    have hk1 : k < j + 1 :=
      (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (lt_of_lt_of_le hk.2.1 hb'.2)
    have hj1 : j < k + 1 :=
      (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (lt_of_lt_of_le hb'.1 hk.2.2)
    omega
  · intro j hj
    obtain ⟨hjlo, hjhi⟩ := (hmem j).1 hj
    constructor
    · have hp : (2 : ℝ)^detector_sz_dyadicLower U ≤ (2 : ℝ)^j :=
        pow_le_pow_right₀ (by norm_num) hjlo
      have hmul : U ^ 2 < (2 : ℝ)^detector_sz_dyadicLower U * 2 := by
        simpa only [pow_succ] using hlo.2
      linarith
    · have hjlast : j ≤ detector_sz_dyadicUpper U - 1 := by omega
      exact (pow_le_pow_right₀ (by norm_num) hjlast).trans hhi.1.le
  · have hlog : 0 ≤ Real.log U := Real.log_nonneg hU1.le
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hf := Nat.lt_floor_add_one (Real.log (U ^ 2) / Real.log 2)
    have hc := Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg h11.le) hlog2.le)
    change (detector_sz_dyadicUpper U : ℝ) < Real.log (U ^ 11) / Real.log 2 + 1 at hc
    change Real.log (U ^ 2) / Real.log 2 < (detector_sz_dyadicLower U : ℝ) + 1 at hf
    rw [Real.log_pow] at hf hc
    norm_num at hf hc
    have hlower : (3 / 5 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hm := mul_le_mul_of_nonneg_right hlower hlog
    have hr : 9 * Real.log U / Real.log 2 ≤ 15 * Real.log U := by
      apply (div_le_iff₀ hlog2).2
      nlinarith
    simp only [detector_sz_dyadicIndices, Nat.card_Ico, Nat.cast_sub hind.le]
    have he : 11 * Real.log U / Real.log 2 - 2 * Real.log U / Real.log 2 = 9 * Real.log U / Real.log 2 := by ring
    linarith

end
end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.CuspEnergy.WeightedGreenDensity
section






noncomputable section
open MeasureTheory Filter
open scoped Classical ENNReal

namespace DedekindZetaZeroFree.KPCompactGreenRadialIntegrability
open KPMeanZeroWeightedEnergy HyperbolicChart

private theorem arch_real (d : ℕ) (z : KPArch.Space d) : arch d (real d z) = z := by
  ext i <;> simp [arch, real]

private theorem smooth_arch (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (arch d) := by
  apply contDiff_pi.mpr
  intro i
  apply ContDiff.prodMk
  · exact Complex.equivRealProdCLM.symm.contDiff.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (i, (0 : Fin 3))).contDiff.prodMk
       (EuclideanSpace.proj (𝕜 := ℝ) (i, (1 : Fin 3))).contDiff)
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (i, (2 : Fin 3))).contDiff

private theorem smooth_real (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (real d) := by
  apply (contDiff_piLp 2).mpr
  intro j
  rcases j with ⟨i, k⟩
  fin_cases k
  · simpa [real, Function.comp_def] using Complex.reCLM.contDiff.comp (contDiff_fst.comp (contDiff_apply ℝ (fun _ => KPArch.H3) i))
  · simpa [real, Function.comp_def] using Complex.imCLM.contDiff.comp (contDiff_fst.comp (contDiff_apply ℝ (fun _ => KPArch.H3) i))
  · simpa [real, Function.comp_def] using contDiff_snd.comp (contDiff_apply ℝ (fun _ => KPArch.H3) i)

private theorem smooth_mean (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (KPCuspLogShape.meanHeight d) := by
  unfold KPCuspLogShape.meanHeight
  apply ContDiff.div_const
  apply ContDiff.sum
  intro i hi
  exact contDiff_snd.comp (contDiff_apply ℝ (fun _ => KPArch.H3) i)

private theorem derivative_smoothAt (d : ℕ) (g : Space d → ℂ) (x : Space d)
    (hg : ContDiffAt ℝ (⊤ : ℕ∞) g x) (i : Fin d) (k : Fin 3) :
    ContDiffAt ℝ (⊤ : ℕ∞) (coordinateDerivative d i k g) x := by
  exact (hg.fderiv_right (by simp)).clm_apply contDiffAt_const

private theorem differential_smoothAt (d : ℕ) (g : Space d → ℂ) (x : Space d)
    (hg : ContDiffAt ℝ (⊤ : ℕ∞) g x) (i : Fin d) (k : Fin 3) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun q => differential d g q i k) x := by
  have he : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Space d => (Real.exp (q (i,2)) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x
      ((EuclideanSpace.proj (𝕜 := ℝ) (i, (2 : Fin 3))).contDiff.contDiffAt.exp)
  fin_cases k
  · simpa [differential] using derivative_smoothAt d g x hg i 2
  · simpa [differential] using he.mul (derivative_smoothAt d g x hg i 0)
  · simpa [differential] using he.mul (derivative_smoothAt d g x hg i 1)

variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}
    {ρ : S →* rootsOfUnity 3 F} {V : Submodule ℂ ℂ} {T : ℝ}

private theorem representative_smoothAt (v : Representative ζ hζ S ρ V T)
    (x : Space (KPCuspLogShape.dimension F))
    (hx : T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
      (arch (KPCuspLogShape.dimension F) x)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (v.val ∘ arch (KPCuspLogShape.dimension F)) x := by
  have hopen : IsOpen {z : KPArch.Space (KPCuspLogShape.dimension F) |
      T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F) z} :=
    isOpen_lt continuous_const (smooth_mean _).continuous
  exact (v.smooth.contDiffAt (hopen.mem_nhds hx)).comp x (smooth_arch _).contDiffAt

private theorem chart_smooth : ContDiff ℝ (⊤ : ℕ∞)
    (fun p : KPCuspCharts.Coordinates F =>
      real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F p)) :=
  (smooth_real _).comp ((KPCuspCharts.toArch_contDiff F).of_le (by simp))

private theorem chart_height (G : KPCuspCharts.ChartOutput F hF S D)
    (p : KPCuspCharts.Coordinates F) :
    KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
      (arch (KPCuspLogShape.dimension F)
        (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F p))) = p.2 := by
  rw [arch_real, KPCuspCharts.toArch_meanHeight F G.positive_dimension]

private theorem cutoff_smoothAt (v : Representative ζ hζ S ρ V T)
    (η : ℝ → ℝ) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (x : Space (KPCuspLogShape.dimension F))
    (hx : T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
      (arch (KPCuspLogShape.dimension F) x)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (rawCutoffUpstairs v η) x := by
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x
    (hη.contDiffAt.comp x ((smooth_mean _).comp (smooth_arch _)).contDiffAt)).mul
      (representative_smoothAt v x hx)

theorem rawWeightedGreenDensity_continuousOn (G : KPCuspCharts.ChartOutput F hF S D)
    (v : Representative ζ hζ S ρ V T) (η : ℝ → ℝ)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) :
    ContinuousOn (rawWeightedGreenDensity v η) {p | T < p.2} := by
  apply continuousOn_of_forall_continuousAt
  intro p hp
  have hx : T < KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
      (arch _ (real _ (KPCuspCharts.toArch F p))) := by
    rw [arch_real, KPCuspCharts.toArch_meanHeight F G.positive_dimension]
    exact hp
  have hv := representative_smoothAt v _ hx
  have hcut := cutoff_smoothAt v (fun t => η t ^ 2) (hη.pow 2) _ hx
  apply Complex.continuous_re.continuousAt.comp
  unfold pairing
  apply tendsto_finsetSum
  intro i hi
  apply tendsto_finsetSum
  intro k hk
  have hc := ((differential_smoothAt _ _ _ hcut i k).continuousAt.comp
    (f := fun p : KPCuspCharts.Coordinates F => real _ (KPCuspCharts.toArch F p))
    chart_smooth.continuous.continuousAt)
  have hv' := ((differential_smoothAt _ _ _ hv i k).continuousAt.comp
    (f := fun p : KPCuspCharts.Coordinates F => real _ (KPCuspCharts.toArch F p))
    chart_smooth.continuous.continuousAt)
  exact hc.star.mul hv'

private theorem cutoff_eventually_zero (v : Representative ζ hζ S ρ V T)
    (η : ℝ → ℝ) (x : Space (KPCuspLogShape.dimension F))
    (hx : KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
      (arch (KPCuspLogShape.dimension F) x) ∉ tsupport η) :
    rawCutoffUpstairs v η =ᶠ[nhds x] 0 := by
  have hh := (notMem_tsupport_iff_eventuallyEq.mp hx).comp_tendsto
    (((smooth_mean _).comp (smooth_arch _)).continuous.continuousAt)
  filter_upwards [hh] with q hq
  change η (KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
    (arch (KPCuspLogShape.dimension F) q)) = 0 at hq
  simp [rawCutoffUpstairs, hq]

private theorem differential_zero_of_eventually_zero (d : ℕ)
    (f : Space d → ℂ) (x : Space d) (hf : f =ᶠ[nhds x] 0) :
    differential d f x = 0 := by
  have hh := hf.fderiv_eq (𝕜 := ℝ)
  have hz : fderiv ℝ (0 : Space d → ℂ) x = 0 := congrFun fderiv_zero x
  rw [hz] at hh
  funext i k
  fin_cases k <;> simp [differential, coordinateDerivative, hh]

theorem rawWeightedGreenDensity_support (G : KPCuspCharts.ChartOutput F hF S D)
    (v : Representative ζ hζ S ρ V T) (η : ℝ → ℝ) :
    Function.support (rawWeightedGreenDensity v η) ⊆ {p | p.2 ∈ tsupport η} := by
  intro p hp
  by_contra hh
  have hx : KPCuspLogShape.meanHeight (KPCuspLogShape.dimension F)
      (arch (KPCuspLogShape.dimension F)
        (real (KPCuspLogShape.dimension F) (KPCuspCharts.toArch F p))) ∉
        tsupport (fun t => η t ^ 2) := by
    intro hmem
    apply hh
    have hh' := tsupport_comp_subset (g := fun x : ℝ => x ^ 2) (by simp) η hmem
    rwa [chart_height G p] at hh'
  have hz := differential_zero_of_eventually_zero _ _ _ (cutoff_eventually_zero v (fun t => η t ^ 2) _ hx)
  exact hp (by simp [rawWeightedGreenDensity, hz, pairing])

namespace GreenTransport

 def lin (d : ℕ) (a : Fin d → ℂ) : Space d →L[ℝ] Space d :=
  (WithLp.linearEquiv 2 ℝ (Fin d × Fin 3 → ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j => ![
      (a j.1).re • EuclideanSpace.proj (j.1,0) - (a j.1).im • EuclideanSpace.proj (j.1,1),
      (a j.1).im • EuclideanSpace.proj (j.1,0) + (a j.1).re • EuclideanSpace.proj (j.1,1),
      EuclideanSpace.proj (j.1,2)] j.2)
private theorem lin_apply (d : ℕ) (a : Fin d → ℂ) (x : Space d) (i : Fin d) :
    arch d (lin d a x) i = (a i * (arch d x i).1, (arch d x i).2) := by
  apply Prod.ext
  · apply Complex.ext <;> simp [arch, lin, Complex.mul_re, Complex.mul_im, add_comm]
  · simp [arch, lin]
private theorem real_arch (d : ℕ) (x : Space d) : real d (arch d x) = x := by
  ext j
  rcases j with ⟨i,k⟩
  fin_cases k <;> simp [real, arch]
 theorem lin_one (d : ℕ) (x : Space d) : lin d (fun _ => 1) x = x := by
  apply (show Function.Injective (arch d) from fun x y h => by rw [← real_arch d x, ← real_arch d y, h])
  funext i
  simp [lin_apply]
 theorem lin_mul (d : ℕ) (a b : Fin d → ℂ) (x : Space d) :
    lin d a (lin d b x) = lin d (fun i => a i * b i) x := by
  apply (show Function.Injective (arch d) from fun x y h => by rw [← real_arch d x, ← real_arch d y, h])
  funext i
  simp [lin_apply, mul_assoc]
 def equiv (d : ℕ) (a : Fin d → ℂ) (ha : ∀ i, a i ≠ 0) : Space d ≃L[ℝ] Space d :=
  ({ (lin d a).toLinearMap with
      invFun := lin d (fun i => (a i)⁻¹)
      left_inv := by
        intro x
        change lin d (fun i => (a i)⁻¹) (lin d a x) = x
        rw [lin_mul]; simpa [ha] using lin_one d x
      right_inv := by
        intro x
        change lin d a (lin d (fun i => (a i)⁻¹) x) = x
        rw [lin_mul]; simpa [ha] using lin_one d x
    } : Space d ≃ₗ[ℝ] Space d).toContinuousLinearEquiv
private theorem lin_vector (d : ℕ) (a : Fin d → ℂ) (i : Fin d) (k : Fin 3) :
    lin d a (coordinateVector d i k) = ![
      (a i).re • coordinateVector d i 0 + (a i).im • coordinateVector d i 1,
      -(a i).im • coordinateVector d i 0 + (a i).re • coordinateVector d i 1,
      coordinateVector d i 2] k := by
  ext j
  rcases j with ⟨j,l⟩
  fin_cases k <;> fin_cases l <;>
    simp [lin, coordinateVector, and_comm] <;>
    split_ifs <;> simp_all
private theorem transform_deriv (d : ℕ) (a : Fin d → ℂ) (ha : ∀ i, a i ≠ 0)
    (b x : Space d) (f : Space d → ℂ) (c : ℂ)
    (he : (fun z => f (lin d a z + b)) =ᶠ[nhds x] (fun z => c * f z)) :
    (fderiv ℝ f (lin d a x + b)).comp (lin d a) = c • fderiv ℝ f x := by
  have h := he.fderiv_eq (𝕜 := ℝ)
  have hL : (fun z => f (lin d a z + b)) = (fun z => f (z + b)) ∘ equiv d a ha := rfl
  rw [hL, (equiv d a ha).comp_right_fderiv, fderiv_comp_add_right] at h
  have hR : (fun z => c * f z) = c • f := rfl
  rw [hR, fderiv_const_smul_field] at h
  exact h
private theorem cd_transform (d : ℕ) (a : Fin d → ℂ) (ha : ∀ i, a i ≠ 0)
    (b x : Space d) (f : Space d → ℂ) (c : ℂ)
    (he : (fun z => f (lin d a z + b)) =ᶠ[nhds x] (fun z => c * f z)) (i : Fin d) :
    ![(a i).re • coordinateDerivative d i 0 f (lin d a x + b) +
       (a i).im • coordinateDerivative d i 1 f (lin d a x + b),
      -(a i).im • coordinateDerivative d i 0 f (lin d a x + b) +
       (a i).re • coordinateDerivative d i 1 f (lin d a x + b),
      coordinateDerivative d i 2 f (lin d a x + b)] =
      fun k => c * coordinateDerivative d i k f x := by
  funext k
  have h := congrArg (fun L : Space d →L[ℝ] ℂ => L (coordinateVector d i k))
    (transform_deriv d a ha b x f c he)
  rw [ContinuousLinearMap.comp_apply, lin_vector] at h
  fin_cases k <;> simpa [coordinateDerivative] using h
private theorem pair_rotation (a u v u' v' : ℂ) :
    star (a.re • u + a.im • v) * (a.re • u' + a.im • v') +
      star (-a.im • u + a.re • v) * (-a.im • u' + a.re • v') =
      (‖a‖ ^ 2 : ℝ) • (star u * u' + star v * v') := by
  simp only [Complex.real_smul, star_add, star_mul, Complex.star_def,
    map_neg, Complex.conj_ofReal, Complex.ofReal_neg]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  push_cast
  ring
private theorem unit_pair (c u v : ℂ) (hc : ‖c‖ = 1) :
    star (c * u) * (c * v) = star u * v := by
  have h : star c * c = 1 := by
    change (starRingEnd ℂ) c * c = 1
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    norm_num
  rw [star_mul]
  calc
    star u * star c * (c * v) = (star c * c) * (star u * v) := by ring
    _ = _ := by rw [h, one_mul]
private theorem pairing_transform (d : ℕ) (a : Fin d → ℂ) (ha : ∀ i, a i ≠ 0)
    (b x : Space d) (hb : ∀ i, b (i,2) = Real.log ‖a i‖)
    (f g : Space d → ℂ) (c : ℂ) (hc : ‖c‖ = 1)
    (hf : (fun z => f (lin d a z + b)) =ᶠ[nhds x] (fun z => c * f z))
    (hg : (fun z => g (lin d a z + b)) =ᶠ[nhds x] (fun z => c * g z)) :
    pairing d (differential d f (lin d a x + b)) (differential d g (lin d a x + b)) =
      pairing d (differential d f x) (differential d g x) := by
  unfold pairing
  apply Finset.sum_congr rfl
  intro i hi
  have hf' := cd_transform d a ha b x f c hf i
  have hg' := cd_transform d a ha b x g c hg i
  have hf0 := congrFun hf' 0
  have hf1 := congrFun hf' 1
  have hf2 := congrFun hf' 2
  have hg0 := congrFun hg' 0
  have hg1 := congrFun hg' 1
  have hg2 := congrFun hg' 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at *
  have hp := pair_rotation (a i)
    (coordinateDerivative d i 0 f (lin d a x + b))
    (coordinateDerivative d i 1 f (lin d a x + b))
    (coordinateDerivative d i 0 g (lin d a x + b))
    (coordinateDerivative d i 1 g (lin d a x + b))
  rw [hf0, hf1, hg0, hg1, unit_pair c _ _ hc, unit_pair c _ _ hc] at hp
  have hheight : (lin d a x + b) (i,2) = x (i,2) + Real.log ‖a i‖ := by
    simp [lin, hb]
  have hexp : Real.exp ((lin d a x + b) (i,2)) = Real.exp (x (i,2)) * ‖a i‖ := by
    rw [hheight, Real.exp_add, Real.exp_log (norm_pos_iff.mpr (ha i))]
  simp only [Fin.sum_univ_three, differential, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [hf2, hg2, unit_pair c _ _ hc, hexp]
  have hp' :
      (‖a i‖ : ℂ) ^ 2 * (star (coordinateDerivative d i 0 f (lin d a x + b)) *
          coordinateDerivative d i 0 g (lin d a x + b) +
        star (coordinateDerivative d i 1 f (lin d a x + b)) *
          coordinateDerivative d i 1 g (lin d a x + b)) =
        star (coordinateDerivative d i 0 f x) * coordinateDerivative d i 0 g x +
        star (coordinateDerivative d i 1 f x) * coordinateDerivative d i 1 g x := by
    simpa [Complex.real_smul, mul_add] using hp.symm
  simp only [Complex.ofReal_mul, star_mul, Complex.star_def, Complex.conj_ofReal]
  simp only [Complex.star_def] at hp'
  linear_combination (Real.exp (x (i,2)) : ℂ) ^ 2 * hp'
variable {F : Type} [Field F] [NumberField F] {ζ : F} {hζ : IsPrimitiveRoot ζ 12}
    {hF : NumberField.InfinitePlace.nrRealPlaces F = 0}
    {S : Subgroup (KPCuspArithmetic.PGL2 F)} {D : KPCuspCharts.ParabolicData F S}
    {ρ : S →* rootsOfUnity 3 F} {V : Submodule ℂ ℂ} {T : ℝ}
 def shift (s : S) (v : F) : Space (KPCuspLogShape.dimension F) :=
  real _ (fun i => (KPCuspCharts.embedding F v i,
    Real.log ‖KPCuspCharts.embedding F ((D.ratio s : Fˣ) : F) i‖))
private theorem real_affine (s : S) (v : F) (p : KPCuspCharts.Coordinates F) :
    real _ (KPCuspCharts.toArch F
      (KPCuspCharts.affine F hF D.E D.integralUnits (D.ratio s) v p)) =
      lin _ (KPCuspCharts.embedding F ((D.ratio s : Fˣ) : F))
        (real _ (KPCuspCharts.toArch F p)) + shift (D := D) s v := by
  ext j
  rcases j with ⟨i,k⟩
  fin_cases k
  · simp [real, KPCuspCharts.toArch, KPCuspCharts.affine, lin, shift, Complex.mul_re]
  · simp [real, KPCuspCharts.toArch, KPCuspCharts.affine, lin, shift, Complex.mul_im, add_comm]
  · simp [real, KPCuspCharts.toArch, KPCuspCharts.affine, lin, shift,
      KPCuspLogShape.logarithm, KPCuspLogShape.logRatio, KPCuspCharts.embedding,
      NumberField.InfinitePlace.norm_embedding_eq, add_assoc]
private theorem action_lin (G : KPCuspCharts.ChartOutput F hF S D)
    (s : S) (A : Matrix.GeneralLinearGroup (Fin 2) F)
    (hA : Matrix.ProjGenLinGroup.mk A = s.val) (hup : A 1 0 = 0)
    (x : Space (KPCuspLogShape.dimension F)) :
    KPCuspSiegel.action F s.val (arch _ x) =
      arch _ (lin _ (KPCuspCharts.embedding F ((D.ratio s : Fˣ) : F)) x +
        shift (D := D) s (A 0 1 / A 1 1)) := by
  obtain ⟨p, hp⟩ := (KPCuspCharts.toArchHomeomorph F G.positive_dimension).surjective (arch _ x)
  change KPCuspCharts.toArch F p = arch _ x at hp
  rw [← hp, G.actual_action s A hA hup, ← real_arch _ x, ← hp, ← real_affine, arch_real]
private theorem mean_lin (G : KPCuspCharts.ChartOutput F hF S D)
    (s : S) (v : F) (x : Space (KPCuspLogShape.dimension F)) :
    KPCuspLogShape.meanHeight _
      (arch _ (lin _ (KPCuspCharts.embedding F ((D.ratio s : Fˣ) : F)) x + shift (D := D) s v)) =
      KPCuspLogShape.meanHeight _ (arch _ x) := by
  obtain ⟨p, hp⟩ := (KPCuspCharts.toArchHomeomorph F G.positive_dimension).surjective (arch _ x)
  change KPCuspCharts.toArch F p = arch _ x at hp
  rw [← real_arch _ x, ← hp, ← real_affine, arch_real,
    KPCuspCharts.toArch_meanHeight F G.positive_dimension]
  simp only [KPCuspCharts.affine]
  rw [arch_real, KPCuspCharts.toArch_meanHeight F G.positive_dimension]
  exact hF

end GreenTransport

theorem rawWeightedGreenDensity_high_orbit_invariant
    (G : KPCuspCharts.ChartOutput F hF S D)
    (v : Representative ζ hζ S ρ V T) (η : ℝ → ℝ)
    (p q : {p : KPCuspCharts.Coordinates F // T < p.2})
    (hrel : KPCuspCharts.highRelation F S T p q) :
    rawWeightedGreenDensity v η p.val = rawWeightedGreenDensity v η q.val := by
  open GreenTransport in
  change MulAction.orbitRel S (KPArch.Space _) (KPCuspCharts.toArch F p.val)
    (KPCuspCharts.toArch F q.val) at hrel
  obtain ⟨s, hs⟩ := hrel
  change KPCuspSiegel.action F s.val (KPCuspCharts.toArch F q.val) =
    KPCuspCharts.toArch F p.val at hs
  obtain ⟨A, hA, hup⟩ := D.upper s.val s.property
  let d := KPCuspLogShape.dimension F
  let a := KPCuspCharts.embedding F ((D.ratio s : Fˣ) : F)
  let b := GreenTransport.shift (D := D) s (A 0 1 / A 1 1)
  let x := real d (KPCuspCharts.toArch F q.val)
  let c : ℂ := KPCuspGenuineMonodromy.chi F ζ hζ (ρ s)
  have ha : ∀ i, a i ≠ 0 := fun i =>
    (map_ne_zero (KPCusp.complexPlace F i).embedding).mpr (Units.ne_zero _)
  have hc : ‖c‖ = 1 := by
    apply IsOfFinOrder.norm_eq_one
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨3, by decide, ?_⟩
    have hp : (ρ s) ^ 3 = 1 := by
      apply Subtype.ext
      exact (mem_rootsOfUnity 3 _).mp (ρ s).property
    simpa only [c, map_pow, map_one, Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun u => (KPCuspGenuineMonodromy.chi F ζ hζ u : ℂ)) hp
  have hb : ∀ i, b (i,2) = Real.log ‖a i‖ := by
    intro i
    simp [b, GreenTransport.shift, real, a]
  have hmean : Continuous (fun z : Space d => KPCuspLogShape.meanHeight d (arch d z)) :=
    ((smooth_mean d).comp (smooth_arch d)).continuous
  have hx : T < KPCuspLogShape.meanHeight d (arch d x) := by
    rw [arch_real, KPCuspCharts.toArch_meanHeight F G.positive_dimension]
    exact q.property
  have hh : ∀ᶠ z in nhds x, T < KPCuspLogShape.meanHeight d (arch d z) :=
    (isOpen_lt continuous_const hmean).mem_nhds hx
  have he : (fun z => v.val (arch d (GreenTransport.lin d a z + b))) =ᶠ[nhds x]
      (fun z => c * v.val (arch d z)) := by
    filter_upwards [hh] with z hz
    rw [← GreenTransport.action_lin G s A hA hup]
    exact v.equivariant s (arch d z) hz
  have hcut : (fun z => rawCutoffUpstairs v (fun t => η t ^ 2)
      (GreenTransport.lin d a z + b)) =ᶠ[nhds x]
      (fun z => c * rawCutoffUpstairs v (fun t => η t ^ 2) z) := by
    filter_upwards [he] with z hz
    change (η (KPCuspLogShape.meanHeight d (arch d (GreenTransport.lin d a z + b))) ^ 2 : ℝ) *
      v.val (arch d (GreenTransport.lin d a z + b)) =
      c * ((η (KPCuspLogShape.meanHeight d (arch d z)) ^ 2 : ℝ) * v.val (arch d z))
    rw [GreenTransport.mean_lin G s (A 0 1 / A 1 1) z, hz]
    ring
  have hp : real d (KPCuspCharts.toArch F p.val) = GreenTransport.lin d a x + b := by
    rw [← hs, G.actual_action s A hA hup]
    exact GreenTransport.real_affine s (A 0 1 / A 1 1) q.val
  unfold rawWeightedGreenDensity
  rw [hp]
  exact congrArg Complex.re
    (GreenTransport.pairing_transform d a ha b x hb
      (rawCutoffUpstairs v (fun t => η t ^ 2)) (v.val ∘ arch d) c hc hcut he)

theorem weightedGreenDensity_geometry
    (G : KPCuspCharts.ChartOutput F hF S D)
    (v : Representative ζ hζ S ρ V T) (η : ℝ → ℝ)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) :
    ContinuousOn (rawWeightedGreenDensity v η) {p | T < p.2} ∧
      Function.support (rawWeightedGreenDensity v η) ⊆ {p | p.2 ∈ tsupport η} ∧
      ∀ p q : {p : KPCuspCharts.Coordinates F // T < p.2},
        KPCuspCharts.highRelation F S T p q →
          rawWeightedGreenDensity v η p.val = rawWeightedGreenDensity v η q.val :=
  ⟨rawWeightedGreenDensity_continuousOn G v η hη,
   rawWeightedGreenDensity_support G v η,
   fun p q hrel => rawWeightedGreenDensity_high_orbit_invariant G v η p q hrel⟩

end DedekindZetaZeroFree.KPCompactGreenRadialIntegrability

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.CompactExtensionAndChamberSum
section






noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPLiteralChamber
open KPLiteralRaw

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def iwasawaTriple (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (g : G F ζ hζ) :
    KPGlobalTorusFunctionData.E F ζ hζ × KPAdeles F × K :=
  let t := Classical.choose (hK.2.1 g)
  let x := Classical.choose (Classical.choose_spec (hK.2.1 g))
  let k := Classical.choose (Classical.choose_spec
    (Classical.choose_spec (hK.2.1 g)))
  (t, x, k)

def compactExtension (K : Subgroup (G F ζ hζ))
    (hK : IwasawaCompact F ζ hζ K) (v : Functions F ζ hζ)
    (s : ℂ) (g : G F ζ hζ) : ℂ :=
  let p := iwasawaTriple F ζ hζ K hK g
  KPGlobalExceptionalParameter.realLogPower
    (((KPGlobalTorusFunctionData.delta F ζ hζ p.1 : NNReal) : ℝ)) s *
    v (p.1.val * p.2.2.val)

end DedekindZetaZeroFree.KPLiteralChamber

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.MetaplecticRealizations
section






noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree
namespace KPLiteralRaw

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def period (ψ : ContinuousAddChar (KPAdditiveQuotient F))
    (μ : Measure (KPAdditiveQuotient F)) (f : Functions F ζ hζ) : ℂ :=
  ∫ x, f (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out x)) * star (ψ.toAddChar x) ∂μ

end KPLiteralRaw

end DedekindZetaZeroFree

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.ScalarRealizationAndCompactFiniteness
section







noncomputable section
open scoped NumberField Classical
open NumberField MeasureTheory
set_option maxHeartbeats 0
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.EisensteinReferenceSections.SeedScalarTransport
open KPGlobalTorusBorelTwistCompatibility
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

local instance (P : Polarization F ζ hζ) : TopologicalSpace (Induced F ζ hζ P) :=
  inducedTopology F ζ hζ P

def scalar (P : Polarization F ζ hζ) :
    Induced F ζ hζ P →ₗ[ℂ] (G F ζ hζ → ℂ) :=
  (KPGlobalTorusFunctionData.BorelFunctions F ζ hζ P).subtype.comp
    (scalarSection F ζ hζ P)

@[simp] theorem scalar_apply (P : Polarization F ζ hζ)
    (f : Induced F ζ hζ P) (g : G F ζ hζ) :
    scalar F ζ hζ P f g = (scalarSection F ζ hζ P f).val g := rfl

theorem normalized_multiplier (s : ℂ) (t : KPGlobalTorusFunctionData.E F ζ hζ) :
    KPGlobalExceptionalParameter.realLogPower
      (((KPGlobalTorusFunctionData.delta F ζ hζ t : NNReal) : ℝ)) (1 / 2 + s) =
    KPGlobalTorusFunctionData.deltaHalf F ζ hζ t * normPower F ζ hζ s t := by
  have hr : 0 < (((KPGlobalTorusFunctionData.delta F ζ hζ t : NNReal) : ℝ)) := by
    exact_mod_cast (pos_iff_ne_zero.mpr (Units.ne_zero _))
  have hh : (Real.sqrt (((KPGlobalTorusFunctionData.delta F ζ hζ t : NNReal) : ℝ)) : ℂ) =
      KPGlobalExceptionalParameter.realLogPower
        (((KPGlobalTorusFunctionData.delta F ζ hζ t : NNReal) : ℝ)) (1 / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr, Complex.ofReal_exp]
    unfold KPGlobalExceptionalParameter.realLogPower
    congr 1
    push_cast
    ring
  unfold KPGlobalTorusFunctionData.deltaHalf
  rw [hh]
  unfold KPGlobalExceptionalParameter.realLogPower normPower
  rw [add_mul, Complex.exp_add]

variable (C : ModelData F ζ hζ) (s : ℂ)

def inducedEquiv :
    Induced F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) ≃ₗ[ℂ]
      Induced F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) where
  toLinearMap := (borelP F ζ hζ C s).toLinearMap
  invFun := borelQ F ζ hζ C s
  left_inv := borelQ_borelP F ζ hζ C s
  right_inv := borelP_borelQ F ζ hζ C s

end DedekindZetaZeroFree.EisensteinReferenceSections.SeedScalarTransport

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Approximation.UniformConjugatedFiniteLevel
section










noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPLiteralPeriod.HCCoreDensity.FiniteStageApproximation
open KPLiteralRaw
open KPGlobalTorusFiniteStagesCofinality
open KPSmoothCofinalNormalLevels

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

local instance finiteStageApproximationTopologicalGroup : IsTopologicalGroup (G F ζ hζ) :=
  (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1

private theorem finiteSubgroup_eq_finitePart :
    PGLComplex.AdelicSlices.finiteSubgroup F ζ hζ =
      KPGlobalTorusFunctionData.finitePart F ζ hζ := by
  unfold PGLComplex.AdelicSlices.finiteSubgroup KPGlobalTorusFunctionData.finitePart
  congr 1
  ext x
  simp [PGLComplex.AdelicSlices.finiteTuples, Subgroup.mem_iInf]

 theorem exists_archFiniteSplit :
    ∃ e : (KPSmoothActualFlowData.GInfinity F ×
        KPGlobalTorusFunctionData.finitePart F ζ hζ) ≃ₜ* G F ζ hζ,
      ∀ a c, e (a, c) = KPSmoothActualFlowData.archimedeanInsertion F ζ hζ a * c.val := by
  obtain ⟨e, he, _⟩ := PGLComplex.AdelicSlices.actual_product_splitting F ζ hζ
  have h : ∃ e : (PGLComplex.AdelicSlices.ArchGroup F ×
      PGLComplex.AdelicSlices.finiteSubgroup F ζ hζ) ≃ₜ*
      PGLComplex.AdelicSlices.ActualCover F ζ hζ,
      ∀ a c, e (a, c) = PGLComplex.AdelicSlices.archimedeanInsertion F ζ hζ a * c.val :=
    ⟨e, he⟩
  rw [finiteSubgroup_eq_finitePart F ζ hζ] at h
  exact h

theorem compact_uniform_conjugated_finite_level
    (C : Set (G F ζ hζ)) (hC : IsCompact C)
    (U : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ) :
    ∃ V : KPGlobalTorusFunctionData.FiniteLevel F ζ hζ,
      ∀ k ∈ C, ∀ a ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ V,
        k⁻¹ * a * k ∈ KPGlobalTorusFunctionData.globalLevel F ζ hζ U := by
  classical
  obtain ⟨e, he⟩ := exists_archFiniteSplit F ζ hζ
  have h1 : KPSmoothActualFlowData.archimedeanInsertion F ζ hζ
      (1 : KPSmoothActualFlowData.GInfinity F) = 1 :=
    (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).1

  have hD : IsCompact (Prod.snd '' (e.symm '' C)) :=
    (hC.image e.symm.continuous).image continuous_snd

  obtain ⟨W, hW, hconj⟩ :=
    compact_conjugation_nhds (Prod.snd '' (e.symm '' C)) hD (U.toOpenSubgroup)

  obtain ⟨V, hV⟩ := finitePart_compactOpen_basis F ζ hζ W hW
  refine ⟨V, ?_⟩
  intro k hk a ha
  obtain ⟨v, hv, hvval⟩ := ha
  let x : KPSmoothActualFlowData.GInfinity F := (e.symm k).1
  let c : KPGlobalTorusFunctionData.finitePart F ζ hζ := (e.symm k).2
  have hcD : c ∈ Prod.snd '' (e.symm '' C) := ⟨e.symm k, ⟨k, hk, rfl⟩, rfl⟩
  have hconjv : c⁻¹ * v * c ∈
      (U.toOpenSubgroup : Subgroup (KPGlobalTorusFunctionData.finitePart F ζ hζ)) :=
    hconj c hcD v (hV hv)
  have hk_eq : k = e (x, c) := by
    rw [← e.apply_symm_apply k]
  have ha_eq : a = e (1, v) := by
    rw [he 1 v, h1, one_mul]
    exact hvval.symm

  have hconj_eq : k⁻¹ * a * k = e (1, c⁻¹ * v * c) := by
    rw [hk_eq, ha_eq]
    simp only [← map_inv, ← map_mul]
    congr 1
    ext <;> simp [mul_assoc]
  rw [hconj_eq, he 1 (c⁻¹ * v * c), h1, one_mul]
  exact ⟨_, hconjv, rfl⟩

end DedekindZetaZeroFree.KPLiteralPeriod.HCCoreDensity.FiniteStageApproximation

end

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.Convolution.UniformApproximation
section







noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPLiteralPeriod.HCCoreDensity.FiniteStageApproximation
open KPLiteralRaw

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

local instance finite_stage_borel_measurable (K : Subgroup (G F ζ hζ)) : MeasurableSpace K := borel K
local instance finiteStageBorelSpace (K : Subgroup (G F ζ hζ)) : BorelSpace K := ⟨rfl⟩

def compactConvolution (K : Subgroup (G F ζ hζ)) (μ : Measure K)
    (h : C(K, ℂ)) (u : Functions F ζ hζ) : Functions F ζ hζ :=
  fun g => ∫ k : K, h k * u (g * k.val) ∂μ

theorem representative_convolution_uniform_approximation
    (K : Subgroup (G F ζ hζ)) (hK : IsCompact (K : Set (G F ζ hζ)))
    (u : Functions F ζ hζ) (hu : Continuous u)
    (C : Set (G F ζ hζ)) (hC : IsCompact C) (ε : ℝ) (hε : 0 < ε) :
    ∃ (μ : Measure K), μ.IsHaarMeasure ∧ IsProbabilityMeasure μ ∧
      ∃ h : C(K, ℂ), h ∈ TauCeti.representativeSubmodule ℂ K ∧
        ∀ y ∈ C, ‖compactConvolution F ζ hζ K μ h u y - u y‖ < ε := by
  letI : IsTopologicalGroup (G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let f : C(K, C(C, ℂ)) := ContinuousMap.curry
    ⟨fun p : K × C => u (p.2.val * p.1.val),
      hu.comp ((continuous_subtype_val.comp continuous_snd).mul
        (continuous_subtype_val.comp continuous_fst))⟩
  have hf (k : K) (y : C) : f k y = u (y.val * k.val) := rfl
  let V : Set K := {k | ‖f k - f 1‖ < ε / 2}
  have hV : V ∈ 𝓝 (1 : K) := by
    have ht : ContinuousAt (fun k : K => ‖f k - f 1‖) 1 :=
      (f.continuous.sub continuous_const).norm.continuousAt
    have ht' := ht.preimage_mem_nhds (Iio_mem_nhds (show ‖f 1 - f 1‖ < ε / 2 by
      simpa using half_pos hε))
    exact ht'
  obtain ⟨ψ, hψ⟩ := TauCeti.exists_isMollifier (𝕜 := ℂ) hV
  have hδ : 0 < ε / (2 * (‖f‖ + 1)) := by positivity
  obtain ⟨h, hh, hclose⟩ := Metric.mem_closure_iff.mp
    (TauCeti.dense_representativeSubmodule ℂ K ψ) _ hδ
  have hclose' : ‖h - ψ‖ < ε / (2 * (‖f‖ + 1)) := by
    simpa only [dist_eq_norm, norm_sub_rev] using hclose
  let μ := TauCeti.haarProb K
  letI : IsProbabilityMeasure μ := inferInstance
  refine ⟨μ, TauCeti.isHaarMeasure_haarProb K, inferInstance, h, hh, ?_⟩
  intro y hy
  let y' : C := ⟨y, hy⟩
  have hi (a : C(K, ℂ)) : Integrable (fun k : K => a k * u (y * k.val)) μ := by
    exact (a.continuous.mul (hu.comp (continuous_const.mul continuous_subtype_val))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hd (k : K) : ‖u (y * k.val)‖ ≤ ‖f‖ := by
    calc
      ‖u (y * k.val)‖ = ‖f k y'‖ := rfl
      _ ≤ ‖f k‖ := (f k).norm_coe_le_norm y'
      _ ≤ ‖f‖ := f.norm_coe_le_norm k
  have hnear (k : K) (hk : k ∈ V) : ‖u (y * k.val) - u y‖ ≤ ε / 2 := by
    have he : (f k - f 1) y' = u (y * k.val) - u y := by simp [hf, y']
    rw [← he]
    exact ((f k - f 1).norm_coe_le_norm y').trans (le_of_lt hk)
  have herror : ‖(∫ k : K, h k * u (y * k.val) ∂μ) -
      ∫ k : K, ψ k * u (y * k.val) ∂μ‖ < ε / 2 := by
    rw [← integral_sub (hi h) (hi ψ)]
    have hb := norm_integral_le_of_norm_le_const (μ := μ) (C := ‖h - ψ‖ * ‖f‖)
      (Filter.Eventually.of_forall (fun k : K => show
        ‖h k * u (y * k.val) - ψ k * u (y * k.val)‖ ≤ ‖h - ψ‖ * ‖f‖ from by
        rw [← sub_mul, norm_mul]
        exact mul_le_mul ((h - ψ).norm_coe_le_norm k) (hd k) (norm_nonneg _) (norm_nonneg _)))
    have hb' : ‖∫ k : K, h k * u (y * k.val) - ψ k * u (y * k.val) ∂μ‖ ≤
        ‖h - ψ‖ * ‖f‖ := by simpa using hb
    refine hb'.trans_lt ?_
    calc
      ‖h - ψ‖ * ‖f‖ ≤ ‖h - ψ‖ * (‖f‖ + 1) := by
        exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < (ε / (2 * (‖f‖ + 1))) * (‖f‖ + 1) :=
        mul_lt_mul_of_pos_right hclose' (by positivity)
      _ = ε / 2 := by field_simp
  have hmain : ‖(∫ k : K, ψ k * u (y * k.val) ∂μ) - u y‖ ≤ ε / 2 := by
    have hiψ : Integrable (fun k : K => ψ k * u y) μ :=
      (ψ.continuous.mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have he : (∫ k : K, ψ k * u (y * k.val) ∂μ) - u y =
        ∫ k : K, ψ k * (u (y * k.val) - u y) ∂μ := by
      simp_rw [mul_sub]
      rw [integral_sub (hi ψ) hiψ, integral_mul_const, hψ.integral_eq_one, one_mul]
    rw [he]
    have hiN : Integrable (fun k : K => ‖ψ k‖ * (ε / 2)) μ :=
      (ψ.continuous.norm.mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc
      ‖∫ k : K, ψ k * (u (y * k.val) - u y) ∂μ‖ ≤
          ∫ k : K, ‖ψ k‖ * (ε / 2) ∂μ := by
        apply norm_integral_le_of_norm_le hiN
        apply Filter.Eventually.of_forall
        intro k
        by_cases hk : k ∈ V
        · rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hnear k hk) (norm_nonneg _)
        · simp [hψ.eq_zero_of_notMem k hk]
      _ = ε / 2 := by rw [integral_mul_const, hψ.integral_norm_eq_one, one_mul]
  change ‖(∫ k : K, h k * u (y * k.val) ∂μ) - u y‖ < ε
  calc
    ‖(∫ k : K, h k * u (y * k.val) ∂μ) - u y‖ ≤
        ‖(∫ k : K, h k * u (y * k.val) ∂μ) -
          ∫ k : K, ψ k * u (y * k.val) ∂μ‖ +
        ‖(∫ k : K, ψ k * u (y * k.val) ∂μ) - u y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε := by linarith

end DedekindZetaZeroFree.KPLiteralPeriod.HCCoreDensity.FiniteStageApproximation

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.ComplexRootGeneration
section







noncomputable section
open scoped NumberField Classical Topology Matrix MatrixGroups
open NumberField MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPLiteralPeriod
open KPLiteralRaw

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

def eCplx (w : InfinitePlace F) : ℂ →+* w.Completion :=
  (InfinitePlace.Completion.ringEquivComplexOfIsComplex
    (KPHilbert.infinite_isComplex F ζ hζ w)).symm.toRingHom

def sl2ToLocal (w : InfinitePlace F) : SL(2, ℂ) →* KPLocalCover.LocalGL2 F (Sum.inl w) :=
  (Matrix.GeneralLinearGroup.map (eCplx F ζ hζ w)).comp Matrix.SpecialLinearGroup.toGL

def localSectionHom (w : InfinitePlace F) : KPLocalCover.LocalGL2 F (Sum.inl w) →*
    KPLocalCover.CubicGL2Raw F ζ hζ (Sum.inl w) where
  toFun := KPLocalCover.sectionMap F ζ hζ (Sum.inl w)
  map_one' := rfl
  map_mul' g h := by
    rw [KPLocalCover.sectionMap_mul,
      KPLocalChartTopology.complex_sigmaTwo_eq_one F ζ hζ w g h, map_one, one_mul]

def complexSL2 (w : InfinitePlace F) : SL(2, ℂ) →* KPGlobalTorusFunctionData.G F ζ hζ :=
  ((KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ).comp
    (KPAdelicCoverRestrictedProduct.localInjection F ζ hζ (Sum.inl w))).comp
    ((localSectionHom F ζ hζ w).comp (sl2ToLocal F ζ hζ w))

 theorem complexSL2_upper (w : InfinitePlace F) (z : ℂ) :
    complexSL2 F ζ hζ w (Matrix.SpecialLinearGroup.transvection (i := 0) (j := 1) (by decide) z) =
      KPGlobalTorusFunctionData.N F ζ hζ (KPRationalAdelicSplitting.localAdele F (Sum.inl w) (eCplx F ζ hζ w z)) := by
  have hN (x) : KPGlobalTorusFunctionData.N F ζ hζ x = KPRationalAdelicSplitting.pglN F ζ hζ x := rfl
  rw [hN, KPRationalAdelicSplitting.pglN, KPRationalAdelicSplitting.N_local]
  simp only [complexSL2, MonoidHom.comp_apply]
  congr 2
  change KPLocalCover.sectionMap F ζ hζ (Sum.inl w) _ = KPLocalCover.sectionMap F ζ hζ (Sum.inl w) _
  apply congrArg (KPLocalCover.sectionMap F ζ hζ (Sum.inl w))
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2ToLocal, Matrix.SpecialLinearGroup.transvection_coe, KubotaRankTwo.n,
      Matrix.GeneralLinearGroup.map, Matrix.SpecialLinearGroup.toGL]
 theorem complexSL2_lower (w : InfinitePlace F) (z : ℂ) :
    complexSL2 F ζ hζ w (Matrix.SpecialLinearGroup.transvection (i := 1) (j := 0) (by decide) z) =
      KPRationalAdelicSplitting.pglLowerN F ζ hζ (KPRationalAdelicSplitting.localAdele F (Sum.inl w) (eCplx F ζ hζ w z)) := by
  rw [KPRationalAdelicSplitting.pglLowerN, KPRationalAdelicSplitting.LowerN_local]
  simp only [complexSL2, MonoidHom.comp_apply]
  congr 2
  change KPLocalCover.sectionMap F ζ hζ (Sum.inl w) _ = KPLocalCover.sectionMap F ζ hζ (Sum.inl w) _
  apply congrArg (KPLocalCover.sectionMap F ζ hζ (Sum.inl w))
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2ToLocal, Matrix.SpecialLinearGroup.transvection_coe, KPStandardLocalRootLifts.lowerN,
      Matrix.GeneralLinearGroup.map, Matrix.SpecialLinearGroup.toGL]
 theorem literal_rationalLift_mk (m : Matrix.GeneralLinearGroup (Fin 2) F) :
    rationalLift F ζ hζ (Matrix.ProjGenLinGroup.mk m) =
      KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.rationalHom F ζ hζ m) := by
  let n := Quotient.out (Matrix.ProjGenLinGroup.mk m)
  have hn : Matrix.ProjGenLinGroup.mk n = Matrix.ProjGenLinGroup.mk m := Quotient.out_eq _
  obtain ⟨z, hz⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hn
  let φ := (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ).comp
    (KPAdelicCoverRestrictedProduct.rationalHom F ζ hζ)
  have hs : φ (Matrix.GeneralLinearGroup.scalar (Fin 2) z) = 1 :=
    KPRationalAdelicSplitting.rationalScalars_le_ker F ζ hζ ⟨z, rfl⟩
  change φ n = φ m
  rw [← hz, map_mul, hs, mul_one]

end DedekindZetaZeroFree.KPLiteralPeriod

end

end

-- Begin source: DedekindZetaZeroFree.Theta.Whittaker.FourierVanishingAndRootInvariance
section







noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Classical Topology
open NumberField MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPLiteralPeriod
open KPLiteralRaw

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem raw_rationalLift_mk (m : Matrix.GeneralLinearGroup (Fin 2) F) :
    rationalLift F ζ hζ (Matrix.ProjGenLinGroup.mk m) =
      KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
        (KPAdelicCoverRestrictedProduct.rationalHom F ζ hζ m) := by
  let n := Quotient.out (Matrix.ProjGenLinGroup.mk m)
  have hn : Matrix.ProjGenLinGroup.mk n = Matrix.ProjGenLinGroup.mk m := Quotient.out_eq' _
  obtain ⟨z, hz⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hn
  let φ := (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ).comp
    (KPAdelicCoverRestrictedProduct.rationalHom F ζ hζ)
  have hs : φ (Matrix.GeneralLinearGroup.scalar (Fin 2) z) = 1 :=
    KPRationalAdelicSplitting.rationalScalars_le_ker F ζ hζ ⟨z, rfl⟩
  change φ n = φ m
  rw [← hz, map_mul, hs, mul_one]

end DedekindZetaZeroFree.KPLiteralPeriod

end

section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Classical Topology
open NumberField MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPLiteralPeriod
open KPLiteralRaw

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

private def rootChar : AddChar (KPAdeles F) (G F ζ hζ) where
  toFun := KPGlobalTorusFunctionData.N F ζ hζ
  map_zero_eq_one' := (KPGlobalTorusFunctionData.Nhom F ζ hζ).map_one
  map_add_eq_mul' := KPGlobalTorusFunctionData.N_add F ζ hζ

private theorem rational_root_invariance
    (θ : Functions F ζ hζ) (hθ : Automorphic F ζ hζ θ) (t : F) (g : G F ζ hζ) :
    θ (rootChar F ζ hζ (algebraMap F (KPAdeles F) t) * g) = θ g := by
  have hr := hθ.2.1 (Matrix.ProjGenLinGroup.mk (KubotaRankTwo.n F t)) g
  rw [raw_rationalLift_mk] at hr
  change θ (KPAdelicCoverRestrictedProduct.scalarQuotient F ζ hζ
    (KPRationalAdelicSplitting.N F ζ hζ _) * g) = _
  rw [KPRationalAdelicSplitting.N_rational]
  exact hr

private theorem rational_diagonal_invariance
    (θ : Functions F ζ hζ) (hθ : Automorphic F ζ hζ θ) (t : Fˣ) (g : G F ζ hζ) :
    θ (KPGlobalTorusFunctionData.rationalDiagonalLift F ζ hζ t * g) = θ g := by
  have hr := hθ.2.1 (Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d F t 1)) g
  rw [raw_rationalLift_mk] at hr
  exact hr

theorem haar_fourier_vanishing_forces_root_invariance
    (ψ : ContinuousAddChar (KPAdditiveQuotient F))
    (hψ : KPReflectionSpec.NontrivialCharacter ψ)
    (μ : Measure (KPAdditiveQuotient F)) (hμ : μ.IsAddHaarMeasure)
    (θ : Functions F ζ hζ) (hθ : Automorphic F ζ hζ θ) :
    μ Set.univ ≠ ⊤ ∧ 0 < μ.real Set.univ ∧
    (∀ g, Integrable (fun x : KPAdditiveQuotient F =>
      θ (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out x) * g) *
        star (ψ.toAddChar x)) μ) ∧
    ((∀ g, period F ζ hζ ψ μ (rightAction F ζ hζ g θ) = 0) →
      (∀ (x : KPAdeles F) g, θ (KPGlobalTorusFunctionData.N F ζ hζ x * g) = θ g) ∧
      (∀ g, (∫ x : KPAdditiveQuotient F,
        θ (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out x) * g) ∂μ) =
          (μ.real Set.univ : ℂ) * θ g)) := by
  letI : CompactSpace (KPAdditiveQuotient F) :=
    (additiveAdeleQuotient_compactHausdorff F).1
  letI : T2Space (KPAdditiveQuotient F) :=
    (additiveAdeleQuotient_compactHausdorff F).2
  letI : μ.IsAddHaarMeasure := hμ
  letI : IsFiniteMeasure μ := ⟨hμ.lt_top_of_isCompact isCompact_univ⟩
  letI : IsTopologicalGroup (G F ζ hζ) :=
    (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
  have hmass : μ Set.univ ≠ ⊤ := (hμ.lt_top_of_isCompact isCompact_univ).ne
  have hpos : 0 < μ Set.univ :=
    pos_iff_ne_zero.mpr (hμ.open_pos Set.univ isOpen_univ Set.univ_nonempty)
  have hreal : 0 < μ.real Set.univ := by
    exact ENNReal.toReal_pos hpos.ne' hmass
  let n := rootChar F ζ hζ
  have hncont : Continuous n :=
    KPWildIndependentGenericity.NonzeroPeriod.actual_upper_root_continuous F ζ hζ
  have hθn := rational_root_invariance F ζ hζ θ hθ
  have hfiber (g : G F ζ hζ) (x : KPAdeles F) :
      KPCompactFourier.unipotentFiber F n θ g (QuotientAddGroup.mk x) = θ (n x * g) :=
    KPGlobalGenericity.unipotentFiber_eq F n θ hθn g x
  have hfcont (g : G F ζ hζ) :
      Continuous (KPCompactFourier.unipotentFiber F n θ g) := by
    apply (QuotientAddGroup.isQuotientMap_mk
      (AdeleRing.principalSubgroup (𝓞 F) F)).continuous_iff.mpr
    change Continuous (fun x : KPAdeles F =>
      KPCompactFourier.unipotentFiber F n θ g (QuotientAddGroup.mk x))
    simp_rw [hfiber]
    exact hθ.1.1.comp (hncont.mul continuous_const)
  have hint (g : G F ζ hζ) : Integrable (fun x : KPAdditiveQuotient F =>
      θ (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out x) * g) *
        star (ψ.toAddChar x)) μ := by
    exact ((hfcont g).mul ψ.continuous_toFun.star).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine ⟨hmass, hreal, hint, ?_⟩
  intro hvan
  let ψA : AddChar (KPAdeles F) Circle :=
    { toFun := fun x => ⟨star (ψ.toAddChar (QuotientAddGroup.mk x)), by
        change star (ψ.toAddChar (QuotientAddGroup.mk x)) ∈ Metric.sphere (0 : ℂ) 1
        rw [Metric.mem_sphere, dist_zero_right, norm_star]
        exact ψ.unitary (QuotientAddGroup.mk x)⟩
      map_zero_eq_one' := by
        apply Subtype.ext
        simp only [QuotientAddGroup.mk_zero, AddChar.map_zero_eq_one, star_one, Circle.coe_one]
      map_add_eq_mul' := by
        intro x y
        apply Subtype.ext
        simp only [QuotientAddGroup.mk_add, AddChar.map_add_eq_mul, star_mul', Circle.coe_mul] }
  have hψAcont : Continuous ψA :=
    (ψ.continuous_toFun.comp QuotientAddGroup.continuous_mk).star.subtype_mk _
  have hψAne : ψA ≠ 1 := by
    intro he
    obtain ⟨x, hx⟩ := hψ
    have he' := congrArg (fun χ : AddChar (KPAdeles F) Circle =>
      (χ (Quotient.out x) : ℂ)) he
    change star (ψ.toAddChar (QuotientAddGroup.mk (Quotient.out x))) = 1 at he'
    have hout : (QuotientAddGroup.mk (Quotient.out x) : KPAdditiveQuotient F) = x :=
      Quotient.out_eq' x
    rw [hout] at he'
    apply hx
    simpa only [star_star, star_one] using congrArg star he'
  have hψAF (t : F) : ψA (algebraMap F (KPAdeles F) t) = 1 := by
    apply Subtype.ext
    change star (ψ.toAddChar (QuotientAddGroup.mk (algebraMap F (KPAdeles F) t))) = 1
    rw [show (QuotientAddGroup.mk (algebraMap F (KPAdeles F) t) : KPAdditiveQuotient F) = 0 from
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨t, rfl⟩]
    simp only [AddChar.map_zero_eq_one, star_one]
  let ν : Measure (KPAdditiveQuotient F) := (μ Set.univ)⁻¹ • μ
  letI : ν.IsAddHaarMeasure :=
    Measure.IsAddHaarMeasure.smul μ (ENNReal.inv_ne_zero.mpr hmass)
      (ENNReal.inv_ne_top.mpr hpos.ne')
  letI : IsProbabilityMeasure ν := ⟨by
    change ((μ Set.univ)⁻¹ • μ) Set.univ = 1
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hpos.ne' hmass]⟩
  have hperiod (g : G F ζ hζ) :
      KPCompactFourier.fourierPeriod F ν ψA n θ g = 0 := by
    have hp := hvan g
    change (∫ x : KPAdditiveQuotient F,
      θ (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out x) * g) *
        star (ψ.toAddChar x) ∂μ) = 0 at hp
    change (∫ x : KPAdditiveQuotient F,
      θ (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out x) * g) *
        star (ψ.toAddChar (QuotientAddGroup.mk (Quotient.out x))) ∂ν) = 0
    simp_rw [Quotient.out_eq']
    rw [integral_smul_measure, hp, smul_zero]
  have hf := kp_right_translate_periods_force_constant F ν ψA hψAcont hψAne hψAF
    n hncont (KPGlobalTorusFunctionData.rationalDiagonalLift F ζ hζ)
    (KPWildIndependentGenericity.NonzeroPeriod.actual_rational_diagonal_conjugation F ζ hζ)
    θ hθ.1.1 hθn (rational_diagonal_invariance F ζ hζ θ hθ) hperiod
  have hct (g : G F ζ hζ) :
      θ g = ∫ x, KPCompactFourier.unipotentFiber F n θ g x ∂ν := by
    have hh := hf g (QuotientAddGroup.mk 0)
    rw [hfiber, n.map_zero_eq_one, one_mul] at hh
    exact hh
  have hinv (x : KPAdeles F) (g : G F ζ hζ) : θ (n x * g) = θ g := by
    rw [← hfiber, hf, ← hct]
  refine ⟨hinv, ?_⟩
  intro g
  have heq (x : KPAdditiveQuotient F) :
      θ (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out x) * g) = θ g :=
    hinv (Quotient.out x) g
  simp_rw [heq]
  simp only [integral_const]
  exact RCLike.real_smul_eq_coe_mul _ _

end DedekindZetaZeroFree.KPLiteralPeriod

end
end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.CompactRootRepresentatives
section








noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPLiteralPeriod.HCCoreDensity
open KPLiteralRaw

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem compact_root_evaluation_representatives :
    ∃ C : Set (G F ζ hζ), IsCompact C ∧
      ∀ x : KPAdditiveQuotient F, ∃ y ∈ C,
        ∀ f : Functions F ζ hζ,
          (∀ γ a, f (rationalLift F ζ hζ γ * a) = f a) →
          f (KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out x)) = f y := by
  classical

  obtain ⟨B, hB, hcover⟩ := KPAdelicQuotient.exists_compact_infinite_cover F
  let S : Set (KPAdeles F) :=
    B ×ˢ (KPAdelicTopology.integralAdeles F : Set (KPAdelicTopology.FiniteAdeles F))
  have hS : IsCompact S := hB.prod (KPAdelicTopology.integralAdeles_isCompact F)
  have hcont : Continuous (KPGlobalTorusFunctionData.N F ζ hζ) :=
    KPWildIndependentGenericity.NonzeroPeriod.actual_upper_root_continuous F ζ hζ
  refine ⟨KPGlobalTorusFunctionData.N F ζ hζ '' S, hS.image hcont, ?_⟩
  intro x

  have hx : QuotientAddGroup.mk' (NumberField.AdeleRing.principalSubgroup (𝓞 F) F)
        (Quotient.out x : KPAdeles F) ∈
      QuotientAddGroup.mk' (NumberField.AdeleRing.principalSubgroup (𝓞 F) F) '' S := by
    rw [show QuotientAddGroup.mk' (NumberField.AdeleRing.principalSubgroup (𝓞 F) F) '' S =
        KPAdelicQuotient.quotientMap F '' S from rfl, hcover]
    exact Set.mem_univ _
  obtain ⟨p, hpS, hpeq⟩ := hx
  have hpq : (p : KPAdditiveQuotient F) =
      ((Quotient.out x : KPAdeles F) : KPAdditiveQuotient F) := by
    simpa only [QuotientAddGroup.mk'_apply] using hpeq
  have hsub : p - (Quotient.out x : KPAdeles F) ∈
      NumberField.AdeleRing.principalSubgroup (𝓞 F) F :=
    QuotientAddGroup.eq_iff_sub_mem.mp hpq
  obtain ⟨t, ht⟩ := hsub

  have hout : (Quotient.out x : KPAdeles F) = p + algebraMap F (KPAdeles F) (-t) := by
    rw [map_neg, ht]; abel
  refine ⟨KPGlobalTorusFunctionData.N F ζ hζ p, ⟨p, hpS, rfl⟩, ?_⟩
  intro f hf
  have hN : KPGlobalTorusFunctionData.N F ζ hζ (Quotient.out x : KPAdeles F) =
      KPGlobalTorusFunctionData.N F ζ hζ p *
        rationalLift F ζ hζ (KPChamberBruhatTwoCells.rationalUnipotent F (-t)) := by
    rw [hout, KPGlobalTorusFunctionData.N_add, KPLiteralExceptionalResidue.rationalLift_unipotent]
  have hcomm : KPGlobalTorusFunctionData.N F ζ hζ p *
        rationalLift F ζ hζ (KPChamberBruhatTwoCells.rationalUnipotent F (-t)) =
      rationalLift F ζ hζ (KPChamberBruhatTwoCells.rationalUnipotent F (-t)) *
        KPGlobalTorusFunctionData.N F ζ hζ p := by
    rw [KPLiteralExceptionalResidue.rationalLift_unipotent, ← KPGlobalTorusFunctionData.N_add,
      ← KPGlobalTorusFunctionData.N_add, add_comm]
  rw [hN, hcomm]
  exact hf _ _

end DedekindZetaZeroFree.KPLiteralPeriod.HCCoreDensity

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Residues.HarishChandraCore.StagewiseDensity
section







noncomputable section
open scoped NumberField Classical Topology
open NumberField MeasureTheory
namespace DedekindZetaZeroFree.KPLiteralTensor.KernelAndHCRange.CoreGeneration.ExactStageGeneration
open KPLiteralRaw
open _root_.DedekindZetaZeroFree.KPLiteralTensor.KernelAndHCRange.CoreGeneration.FiniteScalarEvaluation renaming finite_evaluation_reconstruction → finite_evaluation_reconstruction
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
local instance : IsTopologicalGroup (G F ζ hζ) :=
  (KPAdelicCoverRestrictedProduct.adelic_pgl_topological_cover F ζ hζ).2.2.1
local instance (K : Subgroup (G F ζ hζ)) : MeasurableSpace K := borel K
local instance (K : Subgroup (G F ζ hζ)) : BorelSpace K := ⟨rfl⟩

 theorem compactConvolution_mem_typeStage
    (K : Subgroup (G F ζ hζ)) (hK : IsCompact (K : Set (G F ζ hζ)))
    (μ : Measure K) [IsProbabilityMeasure μ]
    (T : KPGlobalEisensteinData.CompactTypeStage
      ((rightAction F ζ hζ).comp K.subtype))
    (u : Functions F ζ hζ) (hu : Continuous u) (huT : u ∈ T.space)
    (h : C(K, ℂ)) :
    KPLiteralPeriod.HCCoreDensity.FiniteStageApproximation.compactConvolution
      F ζ hζ K μ h u ∈ T.space := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let := T.finiteDimensional
  obtain ⟨n, m, x, A, b, hb⟩ :=
    finite_evaluation_reconstruction T.space
  let d : Fin n → ℂ := fun j => ∫ k : K,
    h k * (∑ i, A j i * u (x i * k.val)) ∂μ
  have hcoef (j : Fin n) : Integrable
      (fun k : K => h k * (∑ i, A j i * u (x i * k.val))) μ := by
    have hc : Continuous (fun k : K => h k * (∑ i, A j i * u (x i * k.val))) := by
      apply h.continuous.mul
      apply continuous_finsetSum
      intro i _
      exact continuous_const.mul (hu.comp (continuous_const.mul continuous_subtype_val))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have heq : KPLiteralPeriod.HCCoreDensity.FiniteStageApproximation.compactConvolution
      F ζ hζ K μ h u = ∑ j, d j • (b j).val := by
    funext g
    simp only [KPLiteralPeriod.HCCoreDensity.FiniteStageApproximation.compactConvolution,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hpoint (k : K) : u (g * k.val) =
        ∑ j, (∑ i, A j i * u (x i * k.val)) * (b j).val g := by
      let t : T.space := ⟨rightAction F ζ hζ k.val u, T.invariant k u huT⟩
      exact hb t g
    simp_rw [hpoint, Finset.mul_sum]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro j _
      dsimp [d]
      simp_rw [← mul_assoc]
      rw [integral_mul_const]
    · intro j _
      simpa only [mul_assoc] using (hcoef j).mul_const ((b j).val g)
  rw [heq]
  exact Submodule.sum_mem _ (fun j _ => T.space.smul_mem _ (b j).property)

end DedekindZetaZeroFree.KPLiteralTensor.KernelAndHCRange.CoreGeneration.ExactStageGeneration

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.RankOne.SL2.ArchimedeanInvariance
section







noncomputable section
open scoped Classical MatrixGroups NumberField
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.ResidualArchSL2
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem exists_sl2_representative (g : Matrix.ProjGenLinGroup (Fin 2) ℂ) :
    ∃ a : SL(2, ℂ), Matrix.ProjGenLinGroup.mk (Matrix.SpecialLinearGroup.toGL a) = g := by
  induction g using Quotient.inductionOn with
  | h g =>
    let c : ℂ := Complex.exp (Complex.log (Matrix.det g.val) / 2)
    have hc : c ≠ 0 := Complex.exp_ne_zero _
    have hc2 : c ^ 2 = Matrix.det g.val := by
      dsimp [c]
      rw [pow_two, ← Complex.exp_add]
      convert Complex.exp_log (Matrix.GeneralLinearGroup.det_ne_zero g) using 1; ring
    let a : SL(2, ℂ) := ⟨c⁻¹ • g.val, by
      rw [Matrix.det_smul]
      simp only [Fintype.card_fin, ← hc2, inv_pow]
      exact inv_mul_cancel₀ (pow_ne_zero _ hc)⟩
    refine ⟨a, Matrix.ProjGenLinGroup.mk_eq_mk_iff.mpr ⟨Units.mk0 c hc, ?_⟩⟩
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    change ((c⁻¹ • g.val) * Matrix.scalar (Fin 2) c) i j = g.val i j
    simp [Matrix.mul_apply, Matrix.scalar, Matrix.diagonal, hc, mul_comm]

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

theorem arch_invariant_of_sl2_invariant
    (θ : KPGlobalTorusFunctionData.G F ζ hζ → ℂ)
    (hθ : ∀ (w : InfinitePlace F) (a : SL(2, ℂ)) g,
      θ (KPLiteralPeriod.complexSL2 F ζ hζ w a * g) = θ g)
    (k : KPSmoothActualFlowData.GInfinity F) (g : KPGlobalTorusFunctionData.G F ζ hζ) :
    θ (KPSmoothActualFlowData.archimedeanInsertion F ζ hζ k * g) = θ g := by
  let a := fun w => (exists_sl2_representative (k w)).choose
  have hk : k = fun w => Matrix.ProjGenLinGroup.mk (Matrix.SpecialLinearGroup.toGL (a w)) := by
    funext w
    exact (exists_sl2_representative (k w)).choose_spec.symm
  rw [hk, (KPSmoothActualFlowData.archimedean_insertion_properties F ζ hζ).2.2.2.2]
  change θ (((Finset.univ : Finset (InfinitePlace F)).toList.map
    (fun w => KPLiteralPeriod.complexSL2 F ζ hζ w (a w))).prod * g) = θ g
  suffices H : ∀ (l : List (InfinitePlace F)) g,
      θ ((l.map (fun w => KPLiteralPeriod.complexSL2 F ζ hζ w (a w))).prod * g) = θ g by
    exact H _ g
  intro l
  induction l with
  | nil => intro g; simp
  | cons w l ih =>
    intro g
    simp only [List.map_cons, List.prod_cons, mul_assoc]
    rw [hθ, ih]

end DedekindZetaZeroFree.FourierContinuation.ResidualArchSL2

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.Induction.ScalarCompactPicturesAndLocalQuotientTensors
section







section

noncomputable section
open scoped NumberField Classical TensorProduct
open NumberField
namespace DedekindZetaZeroFree.KPLiteralTensor
open KPLiteralRaw
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev harmonicPlus : Submodule ℂ (KPCplxPrincipalSeriesCharts.PrincipalSeries
    KPCplxPrincipalSeriesCharts.positiveParameter) :=
  ⨆ ℓ : ℕ, KPCplxIntertwinerEigenvalues.harmonicKType
    KPCplxPrincipalSeriesCharts.positiveParameter ℓ

end DedekindZetaZeroFree.KPLiteralTensor

end

end

section

noncomputable section

open scoped NumberField Classical TensorProduct

open NumberField MeasureTheory

set_option maxHeartbeats 8000000

set_option synthInstance.maxHeartbeats 200000

set_option backward.isDefEq.respectTransparency false

namespace DedekindZetaZeroFree.ScalarRationalProductTransport

open KPGlobalTorusBorelTwistCompatibility

variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

variable (C : ModelData F ζ hζ) (s : ℂ)

def scalar (P : Polarization F ζ hζ) :
    Induced F ζ hζ P →ₗ[ℂ] (G F ζ hζ → ℂ) :=
  (KPGlobalTorusFunctionData.BorelFunctions F ζ hζ P).subtype.comp
    (scalarSection F ζ hζ P)

theorem scalar_injective (P : Polarization F ζ hζ) :
    Function.Injective (scalar F ζ hζ P) := by
  intro f h he
  apply Subtype.ext
  apply Subtype.ext
  funext g
  apply Subtype.ext
  apply Subtype.ext
  funext t
  rw [scalar_transitivity, scalar_transitivity]
  exact congrArg ((KPGlobalTorusFunctionData.deltaHalf F ζ hζ t)⁻¹ * ·)
    (congrFun he (t.val * g))

end DedekindZetaZeroFree.ScalarRationalProductTransport

end

end

section

noncomputable section
open scoped NumberField Classical TensorProduct
open NumberField MeasureTheory
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
namespace DedekindZetaZeroFree.ScalarRationalProductTransport
open KPGlobalTorusBorelTwistCompatibility
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (C : ModelData F ζ hζ) (s : ℂ)

local instance (P : Polarization F ζ hζ) : TopologicalSpace (Induced F ζ hζ P) :=
  inducedTopology F ζ hζ P

private def inducedEquiv :
    Induced F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s) ≃ₗ[ℂ]
      Induced F ζ hζ (twist F ζ hζ (rationalModel F ζ hζ) s) where
  toLinearMap := (borelP F ζ hζ C s).toLinearMap
  invFun := borelQ F ζ hζ C s
  left_inv := borelQ_borelP F ζ hζ C s
  right_inv := borelP_borelQ F ζ hζ C s

private theorem scalar_intertwines (P : Polarization F ζ hζ)
    (a : G F ζ hζ) (f : Induced F ζ hζ P) :
    scalar F ζ hζ P (inducedRightAction F ζ hζ P a f) =
      KPLiteralRaw.rightAction F ζ hζ a (scalar F ζ hζ P f) := by
  funext g
  rfl

private def orbitSpan {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (ρ : Representation ℂ (G F ζ hζ) V) (K : Subgroup (G F ζ hζ)) (v : V) :
    Submodule ℂ V := Submodule.span ℂ (Set.range fun k : K => ρ k.val v)

set_option maxHeartbeats 400000

private theorem mapOrbitSpan {V W : Type*} [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W]
    (ρ : Representation ℂ (G F ζ hζ) V) (σ : Representation ℂ (G F ζ hζ) W)
    (L : V →ₗ[ℂ] W) (hL : ∀ a v, L (ρ a v) = σ a (L v))
    (K : Subgroup (G F ζ hζ)) (v : V) :
    (orbitSpan F ζ hζ ρ K v).map L = orbitSpan F ζ hζ σ K (L v) := by
  change (Submodule.span ℂ (Set.range fun k : K => ρ k.val v)).map L = _
  rw [Submodule.map_span, ← Set.range_comp]
  apply congrArg (Submodule.span ℂ)
  apply congrArg Set.range
  funext k
  exact hL k.val v

private theorem scalar_orbitSpan (P : Polarization F ζ hζ)
    (K : Subgroup (G F ζ hζ)) (f : Induced F ζ hζ P) :
    (orbitSpan F ζ hζ (inducedRightAction F ζ hζ P) K f).map (scalar F ζ hζ P) =
      orbitSpan F ζ hζ (KPLiteralRaw.rightAction F ζ hζ) K (scalar F ζ hζ P f) := by
  exact mapOrbitSpan F ζ hζ (inducedRightAction F ζ hζ P)
    (KPLiteralRaw.rightAction F ζ hζ) (scalar F ζ hζ P)
    (scalar_intertwines F ζ hζ P) K f

private def scalarOrbitEquiv (P : Polarization F ζ hζ)
    (K : Subgroup (G F ζ hζ)) (f : Induced F ζ hζ P) :
    orbitSpan F ζ hζ (inducedRightAction F ζ hζ P) K f ≃ₗ[ℂ]
      orbitSpan F ζ hζ (KPLiteralRaw.rightAction F ζ hζ) K (scalar F ζ hζ P f) :=
  (Submodule.equivMapOfInjective (scalar F ζ hζ P) (scalar_injective F ζ hζ P) _).trans
    (LinearEquiv.ofEq _ _ (scalar_orbitSpan F ζ hζ P K f))

private theorem induced_orbitSpan (K : Subgroup (G F ζ hζ))
    (f : Induced F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s)) :
    (orbitSpan F ζ hζ (inducedRightAction F ζ hζ _) K f).map
      (inducedEquiv F ζ hζ C s).toLinearMap =
      orbitSpan F ζ hζ (inducedRightAction F ζ hζ _) K (borelP F ζ hζ C s f) := by
  exact mapOrbitSpan F ζ hζ (inducedRightAction F ζ hζ _)
    (inducedRightAction F ζ hζ _) (inducedEquiv F ζ hζ C s).toLinearMap
    (borelP_intertwines F ζ hζ C s) K f

private def inducedOrbitEquiv (K : Subgroup (G F ζ hζ))
    (f : Induced F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s)) :
    orbitSpan F ζ hζ (inducedRightAction F ζ hζ _) K f ≃ₗ[ℂ]
      orbitSpan F ζ hζ (inducedRightAction F ζ hζ _) K (borelP F ζ hζ C s f) :=
  (inducedEquiv F ζ hζ C s).ofSubmodules _ _ (induced_orbitSpan F ζ hζ C s K f)

private def scalarTransportOrbitEquiv (K : Subgroup (G F ζ hζ))
    (f : Induced F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s)) :
    orbitSpan F ζ hζ (KPLiteralRaw.rightAction F ζ hζ) K (scalar F ζ hζ _ f) ≃ₗ[ℂ]
      orbitSpan F ζ hζ (KPLiteralRaw.rightAction F ζ hζ) K
        (scalar F ζ hζ _ (borelP F ζ hζ C s f)) :=
  (scalarOrbitEquiv F ζ hζ _ K f).symm.trans
    ((inducedOrbitEquiv F ζ hζ C s K f).trans
      (scalarOrbitEquiv F ζ hζ _ K (borelP F ζ hζ C s f)))

private theorem kFinite_iff_orbitSpan (K : Subgroup (G F ζ hζ)) (φ : G F ζ hζ → ℂ) :
    KPLiteralRaw.KFinite F ζ hζ K φ ↔
      Module.Finite ℂ (orbitSpan F ζ hζ (KPLiteralRaw.rightAction F ζ hζ) K φ) := by
  constructor
  · rintro ⟨S, hS, hφ, hstable⟩
    let := hS
    have hle : orbitSpan F ζ hζ (KPLiteralRaw.rightAction F ζ hζ) K φ ≤ S := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      exact hstable k φ hφ
    exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  · intro hfin
    refine ⟨orbitSpan F ζ hζ (KPLiteralRaw.rightAction F ζ hζ) K φ, hfin, ?_, ?_⟩
    · have hmem := Submodule.subset_span (Set.mem_range_self (1 : K))
        (R := ℂ) (s := Set.range fun k : K => KPLiteralRaw.rightAction F ζ hζ k.val φ)
      simpa [orbitSpan] using hmem
    · intro k v hv
      induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨j, rfl⟩ := hv
        have hmul : KPLiteralRaw.rightAction F ζ hζ k.val
            (KPLiteralRaw.rightAction F ζ hζ j.val φ) =
            KPLiteralRaw.rightAction F ζ hζ (k * j).val φ := by
          funext g
          change φ ((g * k.val) * j.val) = φ (g * (k.val * j.val))
          rw [mul_assoc]
        rw [hmul]
        exact Submodule.subset_span (Set.mem_range_self (k * j))
      | zero => simpa only [map_zero] using Submodule.zero_mem _
      | add v w _ _ hv hw => simpa only [map_add] using Submodule.add_mem _ hv hw
      | smul c v _ hv => simpa only [map_smul] using Submodule.smul_mem _ c hv

 theorem scalar_borelP_kFinite_iff (K : Subgroup (G F ζ hζ))
    (f : Induced F ζ hζ (twist F ζ hζ (productModel F ζ hζ C) s)) :
    KPLiteralRaw.KFinite F ζ hζ K (scalar F ζ hζ _ f) ↔
      KPLiteralRaw.KFinite F ζ hζ K (scalar F ζ hζ _ (borelP F ζ hζ C s f)) := by
  exact (kFinite_iff_orbitSpan F ζ hζ K _).trans
    ((Module.Finite.equiv_iff (scalarTransportOrbitEquiv F ζ hζ C s K f)).trans
      (kFinite_iff_orbitSpan F ζ hζ K _).symm)

end DedekindZetaZeroFree.ScalarRationalProductTransport

end
end

section
noncomputable section
namespace DedekindZetaZeroFree.KPLiteralTensor
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)

abbrev RationalInduced := KPGlobalTorusBorelTwistCompatibility.Induced F ζ hζ
  (KPGlobalTorusBorelTwistCompatibility.rationalModel F ζ hζ)

end DedekindZetaZeroFree.KPLiteralTensor
end
end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.CompactPicture.HarmonicCoreFiniteness
section






noncomputable section

namespace DedekindZetaZeroFree.KPLiteralScalarArchHarmonicCore
open KPCplxPrincipalSeriesCharts KPCplxIntertwinerEigenvalues

private theorem pi_add (s : ℝ) (k : compactSubgroup) (f g : PrincipalSeries s) :
    KPCplxPrincipalSeriesCharts.pi s k (f + g) = KPCplxPrincipalSeriesCharts.pi s k f + KPCplxPrincipalSeriesCharts.pi s k g := by
  induction k.val using Quotient.inductionOn with
  | h a => rfl

theorem finite_invariant_subspace (s : ℝ) (f : PrincipalSeries s)
    (hf : f ∈ ⨆ ℓ : ℕ, harmonicKType s ℓ) :
    ∃ U : Submodule ℂ (PrincipalSeries s),
      Module.Finite ℂ U ∧ f ∈ U ∧ IsKInvariant s U ∧
        U ≤ ⨆ ℓ : ℕ, harmonicKType s ℓ := by
  refine Submodule.iSup_induction (fun ℓ : ℕ => harmonicKType s ℓ)
    (motive := fun f => ∃ U : Submodule ℂ (PrincipalSeries s),
      Module.Finite ℂ U ∧ f ∈ U ∧ IsKInvariant s U ∧
        U ≤ ⨆ ℓ : ℕ, harmonicKType s ℓ) hf ?_ ?_ ?_
  · intro ℓ f hf
    exact ⟨harmonicKType s ℓ,
      KPCplxHarmonicIntertwinerSpectrum.harmonicKType_finite s ℓ, hf,
      (harmonicKType_multiplicity_one s ℓ).1, le_iSup _ ℓ⟩
  · refine ⟨⊥, inferInstance, Submodule.zero_mem _, ?_, bot_le⟩
    intro k f hf
    have hf' : f = 0 := by simpa using hf
    subst f
    change KPCplxPrincipalSeriesCharts.pi s k 0 = 0
    induction k.val using Quotient.inductionOn with
    | h a => rfl
  · intro f g hf hg
    obtain ⟨U, hU, hfU, hinvU, hleU⟩ := hf
    obtain ⟨V, hV, hgV, hinvV, hleV⟩ := hg
    let : Module.Finite ℂ U := hU
    let : Module.Finite ℂ V := hV
    refine ⟨U ⊔ V, inferInstance,
      Submodule.add_mem _ (Submodule.mem_sup_left hfU) (Submodule.mem_sup_right hgV),
      ?_, sup_le hleU hleV⟩
    intro k x hx
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
    rw [pi_add]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (hinvU k u hu))
      (Submodule.mem_sup_right (hinvV k v hv))

end DedekindZetaZeroFree.KPLiteralScalarArchHarmonicCore

end

end

-- Begin source: DedekindZetaZeroFree.RepresentationTheory.PrincipalSeries.FiniteProducts.TensorEvaluation
section






noncomputable section
open scoped NumberField Classical TensorProduct
open NumberField
namespace DedekindZetaZeroFree.FourierContinuation.SourceReconstruction
abbrev InducingData (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12) :=
  ∀ q : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
    KPLocalExceptionalConstruction.CanonicalFiniteInducingData F ζ hζ q
abbrev localPlus (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (M : InducingData F ζ hζ) : KPHilbert.Place F → Type
  | Sum.inl _ => KPLiteralTensor.harmonicPlus
  | Sum.inr q => KPLocalPrincipalSeries.sectionSpace (M q).borel (M q).polarization .plus 0
instance localPlusAdd (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (M : InducingData F ζ hζ) (v : KPHilbert.Place F) : AddCommGroup (localPlus F ζ hζ M v) := by
  cases v <;> dsimp [localPlus] <;> infer_instance
instance localPlusModule (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
    (M : InducingData F ζ hζ) (v : KPHilbert.Place F) : Module ℂ (localPlus F ζ hζ M v) := by
  cases v <;> dsimp [localPlus] <;> infer_instance
end DedekindZetaZeroFree.FourierContinuation.SourceReconstruction
noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Classical TensorProduct
open NumberField
namespace DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation
variable (F : Type) [Field F] [NumberField F] (ζ : F) (hζ : IsPrimitiveRoot ζ 12)
variable (M : FourierContinuation.SourceReconstruction.InducingData F ζ hζ)
variable (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)))
 abbrev Cover (q : S) := KPLocalExceptionalConstruction.ActualCover F ζ hζ q.val
 abbrev Fiber (q : S) : Type := ↥(KPLocalStoneVonNeumann.InducedModule (M q.val).polarization)
 abbrev Source (q : S) := FourierContinuation.SourceReconstruction.localPlus F ζ hζ M (Sum.inr q.val)
 abbrev ProductCover := ∀ q : S, Cover F ζ hζ S q
 abbrev ProductFiber := PiTensorProduct ℂ (Fiber F ζ hζ M S)
 abbrev ProductFunctions := ProductCover F ζ hζ S → ProductFiber F ζ hζ M S

 def evaluation (q : S) (g : Cover F ζ hζ S q) :
    Source F ζ hζ M S q →ₗ[ℂ] Fiber F ζ hζ M S q where
  toFun f := f.val g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

 def tensorEvaluation : PiTensorProduct ℂ (Source F ζ hζ M S) →ₗ[ℂ]
    ProductFunctions F ζ hζ M S where
  toFun x g := PiTensorProduct.map (fun q => evaluation F ζ hζ M S q (g q)) x
  map_add' x y := by funext g; exact map_add _ x y
  map_smul' c x := by funext g; exact map_smul _ c x

 def productCovariance : Submodule ℂ (ProductFunctions F ζ hζ M S) where
  carrier := { f | ∀ (b : ∀ q : S, (M q.val).borel.B) g,
    f (fun q => b q * g q) =
      PiTensorProduct.map (fun q =>
        KPLocalPrincipalSeries.inducingAction (M q.val).borel
          (M q.val).polarization .plus 0 (b q)) (f g) }
  zero_mem' := by intro b g; exact (map_zero _).symm
  add_mem' := by intro f h hf hh b g; exact (congrArg₂ (· + ·) (hf b g) (hh b g)).trans (map_add _ _ _).symm
  smul_mem' := by intro c f hf b g; exact (congrArg (c • ·) (hf b g)).trans (map_smul _ _ _).symm

 theorem tensorEvaluation_covariant
    (x : PiTensorProduct ℂ (Source F ζ hζ M S)) :
    tensorEvaluation F ζ hζ M S x ∈ productCovariance F ζ hζ M S := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    rw [map_smul]
    apply (productCovariance F ζ hζ M S).smul_mem c
    intro b g
    change PiTensorProduct.map _ (PiTensorProduct.tprod ℂ x) =
      PiTensorProduct.map _ (PiTensorProduct.map _ (PiTensorProduct.tprod ℂ x))
    simp only [PiTensorProduct.map_tprod]
    congr 1
    funext q
    exact (x q).property.1 (b q) (g q)
  | add x y hx hy =>
    rw [map_add]
    exact (productCovariance F ζ hζ M S).add_mem hx hy

private theorem tensorEvaluation_smooth_pure
    (x : ∀ q : S, Source F ζ hζ M S q) :
    SmoothVector KPLocalPrincipalSeries.vectorRightTranslation
      (tensorEvaluation F ζ hζ M S (PiTensorProduct.tprod ℂ x)) := by
  choose J hJ using fun q => (x q).property.2
  let U : OpenSubgroup (ProductCover F ζ hζ S) :=
    { toSubgroup := Subgroup.pi Set.univ (fun q => (J q).toSubgroup)
      isOpen' := isOpen_set_pi Set.finite_univ (fun q _ => (J q).isOpen) }
  refine ⟨U, ?_⟩
  intro j hj
  funext g
  change PiTensorProduct.map _ (PiTensorProduct.tprod ℂ x) =
    PiTensorProduct.map _ (PiTensorProduct.tprod ℂ x)
  simp only [PiTensorProduct.map_tprod]
  congr 1
  funext q
  exact congrFun (hJ q (j q) (hj q (Set.mem_univ q))) (g q)

 theorem tensorEvaluation_smooth
    (x : PiTensorProduct ℂ (Source F ζ hζ M S)) :
    SmoothVector KPLocalPrincipalSeries.vectorRightTranslation
      (tensorEvaluation F ζ hζ M S x) := by
  apply (mem_smoothSubmodule _ _).mp
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    rw [map_smul]
    exact (smoothSubmodule _).smul_mem c
      ((mem_smoothSubmodule _ _).mpr (tensorEvaluation_smooth_pure F ζ hζ M S x))
  | add x y hx hy =>
    rw [map_add]
    exact (smoothSubmodule _).add_mem hx hy

 theorem tensorEvaluation_slot_action
    (q : S) (a : Cover F ζ hζ S q)
    (x : PiTensorProduct ℂ (Source F ζ hζ M S)) (g : ProductCover F ζ hζ S) :
    tensorEvaluation F ζ hζ M S
      (PiTensorProduct.map (Function.update
        (fun _j => LinearMap.id : ∀ j : S, Source F ζ hζ M S j →ₗ[ℂ] Source F ζ hζ M S j)
        q (KPLocalPrincipalSeries.IPlus (M q.val).borel
          (M q.val).polarization a)) x) g =
      tensorEvaluation F ζ hζ M S x
        (g * Function.update (fun j : S => (1 : Cover F ζ hζ S j)) q a) := by
  change PiTensorProduct.map _ (PiTensorProduct.map _ x) = PiTensorProduct.map _ x
  rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
  congr 2
  funext j
  ext f
  by_cases hj : j = q
  · subst j
    simp only [Function.update_self, LinearMap.comp_apply, evaluation, Pi.mul_apply]
    rfl
  · simp only [Function.update_of_ne hj, LinearMap.comp_apply, LinearMap.id_apply,
      evaluation, Pi.mul_apply, mul_one]

end DedekindZetaZeroFree.NativeScalarFiniteTensorEvaluation

end
end

end
