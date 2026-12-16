-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.HalfPlane
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Nonvanishing.Mellin.PuncturedHalfPlane
section







namespace DedekindZetaZeroFree

theorem mellin_punctured_halfplane_isOpen (σ : ℝ) (hσ : σ < 1) :
    IsOpen {s : ℂ | σ < s.re ∧ s ≠ 1} := by
  exact (Complex.isOpen_re_gt σ).inter isOpen_ne

theorem mellin_punctured_halfplane_isPreconnected (σ : ℝ) (hσ : σ < 1) :
    IsPreconnected {s : ℂ | σ < s.re ∧ s ≠ 1} := by
  let R : Set ℂ := {s | 1 < s.re}
  let U : Set ℂ := {s | σ < s.re} ∩ {s | 0 < s.im}
  let D : Set ℂ := {s | σ < s.re} ∩ {s | s.im < 0}
  let L : Set ℂ := {s | σ < s.re} ∩ {s | s.re < 1}
  have hR : IsPreconnected R := (convex_halfSpace_re_gt 1).isPreconnected
  have hU : IsPreconnected U := ((convex_halfSpace_re_gt σ).inter
    (convex_halfSpace_im_gt 0)).isPreconnected
  have hD : IsPreconnected D := ((convex_halfSpace_re_gt σ).inter
    (convex_halfSpace_im_lt 0)).isPreconnected
  have hL : IsPreconnected L := ((convex_halfSpace_re_gt σ).inter
    (convex_halfSpace_re_lt 1)).isPreconnected
  have hRU : IsPreconnected (R ∪ U) := hR.union (2 + Complex.I)
    (by simp [R]) (by simp [U]; linarith) hU
  have hRUD : IsPreconnected ((R ∪ U) ∪ D) := hRU.union (2 - Complex.I)
    (by left; simp [R]) (by simp [D]; linarith) hD
  have hAll : IsPreconnected (((R ∪ U) ∪ D) ∪ L) :=
    hRUD.union (((σ + 1) / 2 : ℝ) + Complex.I)
      (by left; right; simp [U]; linarith)
      (by simp [L]; constructor <;> linarith) hL
  have heq : (((R ∪ U) ∪ D) ∪ L) = {s : ℂ | σ < s.re ∧ s ≠ 1} := by
    ext s
    simp only [R, U, D, L, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · rintro (((hr | hu) | hd) | hl)
      · exact ⟨lt_trans hσ hr, fun h => by simpa [h] using hr⟩
      · exact ⟨hu.1, fun h => by simpa [h] using hu.2⟩
      · exact ⟨hd.1, fun h => by simpa [h] using hd.2⟩
      · exact ⟨hl.1, fun h => by simpa [h] using hl.2⟩
    · rintro ⟨hs, hn⟩
      by_cases hr : 1 < s.re
      · exact Or.inl (Or.inl (Or.inl hr))
      by_cases hl : s.re < 1
      · exact Or.inr ⟨hs, hl⟩
      by_cases hi : 0 < s.im
      · exact Or.inl (Or.inl (Or.inr ⟨hs, hi⟩))
      by_cases hd : s.im < 0
      · exact Or.inl (Or.inr ⟨hs, hd⟩)
      exfalso
      apply hn
      apply Complex.ext <;> simp only [Complex.one_re, Complex.one_im] <;> linarith
  rwa [heq] at hAll

theorem mellin_punctured_halfplane_two_mem (σ : ℝ) (hσ : σ < 1) :
    (2 : ℂ) ∈ {s : ℂ | σ < s.re ∧ s ≠ 1} := by
  constructor
  · change σ < 2; linarith
  · norm_num

theorem mellin_punctured_halfplane_two_accPt :
    AccPt (2 : ℂ) (Filter.principal
      {s : ℂ | ∃ t : ℝ, t ≠ 0 ∧ s = (2 : ℂ) + t * Complex.I}) := by
  rw [accPt_iff_nhds]
  intro V hV
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨(2 : ℂ) + (ε / 2 : ℝ) * Complex.I, ⟨hball ?_, ?_⟩, ?_⟩
  · simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    rw [abs_of_pos (by positivity)]
    linarith
  · exact ⟨ε / 2, by positivity, rfl⟩
  · intro h
    have hi := congrArg Complex.im h
    simp at hi
    linarith

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Nonvanishing.Mellin.ReflectedTransformHolomorphy
section







open scoped Topology

namespace DedekindZetaZeroFree

theorem mellin_arbitrary_epsilon_convergent
    (g : ℝ → ℂ) (σ : ℝ)
    (hlocal : MeasureTheory.LocallyIntegrableOn g (Set.Ioi 0))
    (htop : ∀ ε : ℝ, 0 < ε →
      g =O[Filter.atTop] (fun x : ℝ => x ^ (σ + ε)))
    (hzero : ∀ b : ℝ,
      g =O[nhdsWithin 0 (Set.Ioi 0)] (fun x : ℝ => x ^ b)) :
    ∀ s : ℂ, σ < s.re → MellinConvergent g (-s) := by
  intro s hs
  have hε : 0 < (s.re - σ) / 2 := by linarith
  refine mellinConvergent_of_isBigO_rpow (a := -(σ + (s.re - σ) / 2))
    (b := -(s.re + 1)) hlocal ?_ ?_ ?_ ?_
  · simpa using htop ((s.re - σ) / 2) hε
  · simp only [Complex.neg_re]
    linarith
  · simpa using hzero (s.re + 1)
  · simp only [Complex.neg_re]
    linarith

theorem mellin_arbitrary_epsilon_holomorphic
    (g : ℝ → ℂ) (σ : ℝ)
    (hlocal : MeasureTheory.LocallyIntegrableOn g (Set.Ioi 0))
    (htop : ∀ ε : ℝ, 0 < ε →
      g =O[Filter.atTop] (fun x : ℝ => x ^ (σ + ε)))
    (hzero : ∀ b : ℝ,
      g =O[nhdsWithin 0 (Set.Ioi 0)] (fun x : ℝ => x ^ b)) :
    AnalyticOnNhd ℂ (fun s : ℂ => mellin g (-s)) {s : ℂ | σ < s.re} := by
  rw [Complex.analyticOnNhd_iff_differentiableOn
    (isOpen_lt continuous_const Complex.continuous_re)]
  intro s hs
  have hs' : σ < s.re := hs
  have hε : 0 < (s.re - σ) / 2 := by linarith
  have hdiff : DifferentiableAt ℂ (mellin g) (-s) :=
    mellin_differentiableAt_of_isBigO_rpow (a := -(σ + (s.re - σ) / 2))
      (b := -(s.re + 1)) hlocal ?_ ?_ ?_ ?_
  · exact (hdiff.comp s differentiable_neg.differentiableAt).differentiableWithinAt.mono
      (Set.subset_univ _)
  · simpa using htop ((s.re - σ) / 2) hε
  · simp only [Complex.neg_re]
    linarith
  · simpa using hzero (s.re + 1)
  · simp only [Complex.neg_re]
    linarith

end DedekindZetaZeroFree

end
