-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0678
public import DZ436.P0673
public import DZ436.P0679

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Moments.Principal.Contour.SeparatedStripBounds
section






namespace DedekindZetaZeroFree.Quantitative.PrincipalSeparatedStripBounds

open DedekindZetaZeroFree

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}

private theorem sep_dist (a b : ℝ) (hab : a ≤ b) (hsep : ∀ x ∈ Set.Icc a b, x ≠ 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Set.Icc a b, r ≤ |x - 1| := by
  have hne : (Set.Icc a b).Nonempty := ⟨a, le_refl a, hab⟩
  obtain ⟨x0, hx0, hmin⟩ := isCompact_Icc.exists_isMinOn hne
    (f := fun x : ℝ => |x - 1|) (by fun_prop)
  refine ⟨|x0 - 1|, abs_pos.mpr (sub_ne_zero.mpr (hsep x0 hx0)), fun x hx => hmin hx⟩

theorem zeta_on_real_interval (D : FixedData S η) (a b : ℝ) (ha : 0 < a)
    (hsep : ∀ x ∈ Set.Icc a b, x ≠ 1) :
    ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖D.zetaSCont s‖ ≤ C * (1 + |s.im|) ^ k := by
  by_cases hab : a ≤ b
  · obtain ⟨r, hr, hd⟩ := sep_dist a b hab hsep
    obtain ⟨C, k, hC, hk, h⟩ :=
      PrincipalZetaStripGrowth.zetaSCont_strip_polynomial_bound D a b r ha hab hr
    refine ⟨C, k, hC, hk, fun s h1 h2 => h s h1 h2 ?_⟩
    calc r ≤ |s.re - 1| := hd _ ⟨h1, h2⟩
      _ ≤ ‖s - 1‖ := by
        have := Complex.abs_re_le_norm (s - 1)
        simpa using this
  · exact ⟨1, 0, one_pos, le_rfl, fun s h1 h2 => absurd (h1.trans h2) hab⟩

theorem Lpsi_principal_on_real_interval (D : FixedData S η) (u : D.Row)
    (hu : u.u = 1) (a b : ℝ) (ha : 0 < a)
    (hsep : ∀ x ∈ Set.Icc a b, x ≠ 1) :
    ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖D.Lpsi u s‖ ≤ C * (1 + |s.im|) ^ k := by
  obtain ⟨C, k, hC, hk, h⟩ := zeta_on_real_interval D a b ha hsep
  refine ⟨C, k, hC, hk, fun s h1 h2 => ?_⟩
  have hs1 : s ≠ 1 := by
    intro h; apply hsep s.re ⟨h1, h2⟩; rw [h]; simp
  rw [PrincipalResidueFormulas.Lpsi_principal_eq D u hu s (lt_of_lt_of_le ha h1) hs1]
  exact h s h1 h2

end DedekindZetaZeroFree.Quantitative.PrincipalSeparatedStripBounds

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.Contour.ThirdBoxMajorant
section







namespace DedekindZetaZeroFree.Quantitative.PrincipalBox3Majorant

noncomputable section

open DedekindZetaZeroFree NumberField DedekindZetaZeroFree.Quantitative.PoissonKernel DedekindZetaZeroFree.Quantitative.PrincipalKernelDefinitions
  DedekindZetaZeroFree.Quantitative.EulerDomain MeasureTheory
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

private def hh (t : ℝ) : ℝ := (1 + |t|) ^ (-2 : ℝ)

private lemma hh_pos (t : ℝ) : 0 < hh t := Real.rpow_pos_of_pos (by positivity) _

private lemma hh_integrable : Integrable hh := by
  have := integrable_one_add_norm (E := ℝ) (μ := (volume : Measure ℝ)) (r := 2) (by norm_num)
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [hh, Real.norm_eq_abs]

private lemma le_hh {f C t : ℝ} (h : (1 + |t|) ^ 2 * f ≤ C) : f ≤ |C| * hh t := by
  have hp : 0 < (1 + |t|) ^ 2 := by positivity
  have h1 : hh t = ((1 + |t|) ^ 2)⁻¹ := by
    unfold hh
    rw [Real.rpow_neg (by positivity), Real.rpow_two]
  rw [h1, ← div_eq_mul_inv, le_div_iff₀ hp]
  linarith [le_abs_self C, mul_comm f ((1 + |t|) ^ 2)]

private def gaussShear (p : ℝ × ℝ) : ℝ := Real.exp (-(p.1 + p.2) ^ 2) * hh p.2

private lemma gaussShear_nonneg (p : ℝ × ℝ) : 0 ≤ gaussShear p :=
  mul_nonneg (Real.exp_pos _).le (hh_pos _).le

private lemma gaussShear_integrable : Integrable gaussShear := by
  have hg : Integrable (fun x : ℝ => Real.exp (-(x) ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
  have h1 : Integrable (fun p : ℝ × ℝ => hh p.1 * Real.exp (-(p.2) ^ 2)) :=
    hh_integrable.mul_prod hg
  have h2 := (measurePreserving_prod_add_swap (volume : Measure ℝ)
    (volume : Measure ℝ)).integrable_comp_of_integrable h1
  refine h2.congr (Filter.Eventually.of_forall fun p => ?_)
  simp only [Function.comp, gaussShear]
  rw [add_comm p.2 p.1, mul_comm]

private def tripleG (p : ℝ × ℝ × ℝ) : ℝ := gaussShear (p.1, p.2.2) * hh p.2.1

private lemma tripleG_nonneg (p : ℝ × ℝ × ℝ) : 0 ≤ tripleG p :=
  mul_nonneg (gaussShear_nonneg _) (hh_pos _).le

private lemma tripleG_integrable : Integrable tripleG := by
  have h : Integrable (fun q : (ℝ × ℝ) × ℝ => gaussShear q.1 * hh q.2) :=
    gaussShear_integrable.mul_prod hh_integrable
  have h1 : MeasurePreserving (Prod.map (id : ℝ → ℝ) (Prod.swap : ℝ × ℝ → ℝ × ℝ))
      (volume : Measure (ℝ × ℝ × ℝ)) (volume : Measure (ℝ × ℝ × ℝ)) :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod MeasureTheory.Measure.measurePreserving_swap
  have h2 := MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure ℝ) (volume : Measure ℝ))
  have h3 := (h2.comp h1).integrable_comp_of_integrable h
  exact h3.congr (Filter.Eventually.of_forall fun p => rfl)

private lemma norm_kernel_principal (u : D.Row) (hq : D.q u = 1) (x y v Z : ℝ) (hZ : 0 < Z)
    (t : ℝ × ℝ × ℝ) :
    ‖kernelWith D (rowContLocal D) u ((x : ℂ) + (t.1 : ℂ) * Complex.I)
        ((y : ℂ) + (t.2.1 : ℂ) * Complex.I) ((v : ℂ) + (t.2.2 : ℂ) * Complex.I) Z‖ =
      Z ^ (Scales.kernelExponent x y v) * Real.exp ((x + v - 1) ^ 2) * Real.exp (-(t.1 + t.2.2) ^ 2) *
        ‖D.M ((v : ℂ) + (t.2.2 : ℂ) * Complex.I)‖ *
        ‖D.W1Hat ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)‖ *
        (‖D.zetaSCont (6 * ((v : ℂ) + (t.2.2 : ℂ) * Complex.I))‖ *
          ‖D.Lpsi u ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)‖ *
          ‖Hu D u ((x : ℂ) + (t.1 : ℂ) * Complex.I) ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)
            ((v : ℂ) + (t.2.2 : ℂ) * Complex.I)‖ *
          ‖D.Llam u ((x : ℂ) + (t.1 : ℂ) * Complex.I)‖⁻¹) := by
  have hqc : ((D.q u : ℝ) : ℂ) = 1 := by rw [hq]; simp
  have hZn : ‖(Z : ℂ) ^ (((Scales.xExponent / 2 : ℝ) : ℂ) + ((x : ℂ) + (t.1 : ℂ) * Complex.I) - 1 +
      (Scales.smoothingExponent : ℂ) * ((v : ℂ) + (t.2.2 : ℂ) * Complex.I) +
      (Scales.yExponent : ℂ) * (((y : ℂ) + (t.2.1 : ℂ) * Complex.I) - 1))‖ = Z ^ (Scales.kernelExponent x y v) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hZ]
    congr 1
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im,
      Complex.mul_im, Complex.one_re, Complex.one_im]
    unfold Scales.kernelExponent
    ring
  have hEn : ‖Complex.exp ((((x : ℂ) + (t.1 : ℂ) * Complex.I) +
      ((v : ℂ) + (t.2.2 : ℂ) * Complex.I) - 1) ^ 2)‖ =
      Real.exp ((x + v - 1) ^ 2) * Real.exp (-(t.1 + t.2.2) ^ 2) := by
    rw [Complex.norm_exp, ← Real.exp_add]
    congr 1
    simp only [pow_two, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im,
      Complex.mul_im, Complex.one_re, Complex.one_im]
    ring
  unfold kernelWith rowContLocal
  rw [hqc, Complex.one_cpow]
  simp only [norm_mul, norm_div, norm_one, hZn, hEn]
  rw [div_eq_mul_inv]
  ring

private lemma pad_eq : EulerDomain.pad = 1 / 1000000 := rfl

private lemma absorb (A k x y Cx Cy : ℝ) (n : ℕ) (hA : 1 ≤ A) (hk : 0 ≤ k)
    (hn : k + 2 ≤ (n : ℝ)) (hCx : 0 ≤ Cx) (hy0 : 0 ≤ y)
    (hx : x ≤ Cx * A ^ k) (hy : A ^ n * y ≤ Cy) :
    x * y * A ^ 2 ≤ Cx * Cy := by
  have hA0 : 0 < A := by linarith
  have hkey : A ^ k * A ^ (2:ℝ) ≤ A ^ (n:ℝ) := by
    rw [← Real.rpow_add hA0]
    exact Real.rpow_le_rpow_of_exponent_le hA (by linarith)
  rw [Real.rpow_two, Real.rpow_natCast] at hkey
  have e1 : x * y * A ^ 2 ≤ Cx * A ^ k * y * A ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx hy0) (by positivity)
  have e3 : y * (A ^ k * A ^ 2) ≤ y * A ^ n := mul_le_mul_of_nonneg_left hkey hy0
  have e5 : y * A ^ n ≤ Cy := by linarith [mul_comm (A ^ n) y]
  have e4 : Cx * (y * (A ^ k * A ^ 2)) ≤ Cx * Cy :=
    mul_le_mul_of_nonneg_left (e3.trans e5) hCx
  calc x * y * A ^ 2 ≤ Cx * A ^ k * y * A ^ 2 := e1
    _ = Cx * (y * (A ^ k * A ^ 2)) := by ring
    _ ≤ Cx * Cy := e4

private lemma zeta_sep (v₀ v₁ : ℝ)
    (hv : ∀ v ∈ Set.Icc v₀ v₁, 1 / 20 - EulerDomain.pad ≤ v ∧ v ≠ 1 / 6) :
    ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧ ∀ v ∈ Set.Icc v₀ v₁, ∀ t : ℝ,
      ‖D.zetaSCont (6 * ((v : ℂ) + (t : ℂ) * Complex.I))‖ ≤ C * (1 + |t|) ^ k := by
  by_cases h : v₀ ≤ v₁
  · have hpad : (0:ℝ) < EulerDomain.pad := by rw [pad_eq]; norm_num
    have hpv : EulerDomain.pad = 1 / 1000000 := pad_eq
    have h0 := (hv v₀ ⟨le_rfl, h⟩).1
    have hsep : ∀ x ∈ Set.Icc (6 * v₀) (6 * v₁), x ≠ 1 := by
      intro x hx hx1
      apply (hv (x / 6) ⟨by linarith [hx.1], by linarith [hx.2]⟩).2
      rw [hx1]
    obtain ⟨C, k, hC, hk, hb⟩ :=
      PrincipalSeparatedStripBounds.zeta_on_real_interval D (6 * v₀) (6 * v₁) (by linarith) hsep
    refine ⟨C * 6 ^ k, k, by positivity, hk, fun v hv' t => ?_⟩
    have hre : (6 * ((v : ℂ) + (t : ℂ) * Complex.I)).re = 6 * v := by simp
    have him : (6 * ((v : ℂ) + (t : ℂ) * Complex.I)).im = 6 * t := by simp
    have := hb _ (by rw [hre]; linarith [hv'.1]) (by rw [hre]; linarith [hv'.2])
    rw [him] at this
    have hpos : (0:ℝ) ≤ 1 + |t| := by positivity
    have hle : (1 + |6 * t|) ^ k ≤ 6 ^ k * (1 + |t|) ^ k := by
      rw [← Real.mul_rpow (by norm_num) hpos]
      refine Real.rpow_le_rpow (by positivity) ?_ hk
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 6)]
      linarith [abs_nonneg t]
    calc _ ≤ C * (1 + |6 * t|) ^ k := this
      _ ≤ C * (6 ^ k * (1 + |t|) ^ k) := mul_le_mul_of_nonneg_left hle hC.le
      _ = C * 6 ^ k * (1 + |t|) ^ k := by ring
  · exact ⟨1, 0, one_pos, le_rfl, fun v hv' => absurd (hv'.1.trans hv'.2) h⟩

private lemma Lpsi_sep (u : D.Row) (hu : u.u = 1) (y₀ y₁ : ℝ)
    (hy : ∀ y ∈ Set.Icc y₀ y₁, 1 - EulerDomain.pad ≤ y ∧ y ≠ 1) :
    ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧ ∀ y ∈ Set.Icc y₀ y₁, ∀ t : ℝ,
      ‖D.Lpsi u ((y : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * (1 + |t|) ^ k := by
  by_cases h : y₀ ≤ y₁
  · have hpad : (0:ℝ) < EulerDomain.pad := by rw [pad_eq]; norm_num
    have hpv : EulerDomain.pad = 1 / 1000000 := pad_eq
    have h0 := (hy y₀ ⟨le_rfl, h⟩).1
    obtain ⟨C, k, hC, hk, hb⟩ :=
      PrincipalSeparatedStripBounds.Lpsi_principal_on_real_interval D u hu y₀ y₁ (by linarith)
        (fun x hx => (hy x hx).2)
    refine ⟨C, k, hC, hk, fun y hy' t => ?_⟩
    have hre : ((y : ℂ) + (t : ℂ) * Complex.I).re = y := by simp
    have him : ((y : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
    have := hb _ (by rw [hre]; exact hy'.1) (by rw [hre]; exact hy'.2)
    rwa [him] at this
  · exact ⟨1, 0, one_pos, le_rfl, fun y hy' => absurd (hy'.1.trans hy'.2) h⟩

theorem kernel_majorant_paddedBox3 (u : D.Row) (hu : u.u = 1)
    (x₀ x₁ y₀ y₁ v₀ v₁ : ℝ)
    (hx : ∀ x ∈ Set.Icc x₀ x₁, Scales.rightLine - Scales.contourOffset / 2 ≤ x)
    (hy : ∀ y ∈ Set.Icc y₀ y₁, 1 - EulerDomain.pad ≤ y ∧ y ≠ 1)
    (hv : ∀ v ∈ Set.Icc v₀ v₁, 1 / 20 - EulerDomain.pad ≤ v ∧ v ≠ 1 / 6) :
    ∃ g : ℝ × ℝ × ℝ → ℝ, Integrable g ∧ (∀ p, 0 ≤ g p) ∧
      ∀ x ∈ Set.Icc x₀ x₁, ∀ y ∈ Set.Icc y₀ y₁, ∀ v ∈ Set.Icc v₀ v₁, ∀ Z : ℝ, 2 ≤ Z →
        ∀ t : ℝ × ℝ × ℝ,
          ‖kernelWith D (rowContLocal D) u ((x : ℂ) + (t.1 : ℂ) * Complex.I)
              ((y : ℂ) + (t.2.1 : ℂ) * Complex.I) ((v : ℂ) + (t.2.2 : ℂ) * Complex.I) Z‖ ≤
            Z ^ (Scales.kernelExponent x y v) * g t := by
  have hq : D.q u = 1 := PrincipalResidueFormulas.q_principal D u hu
  have hpad : EulerDomain.pad = 1 / 1000000 := rfl
  have hd : Scales.contourOffset = 1 / 10000000 := rfl
  have hx1 : Scales.rightLine = 1 + Scales.contourOffset := rfl
  have hpad0 : (0:ℝ) < EulerDomain.pad := by rw [hpad]; norm_num
  obtain ⟨Cz, kz, hCz, hkz, hZ⟩ := zeta_sep D v₀ v₁ hv
  obtain ⟨Cp, kp, hCp, hkp, hP⟩ := Lpsi_sep D u hu y₀ y₁ hy
  obtain ⟨CL, hCL0, hCL⟩ := RightHeckeBounds.Llam_inv_norm_le_right D (1 + Scales.contourOffset / 2)
    (by rw [hd]; norm_num)
  obtain ⟨CH, hCH0, hCH⟩ := EulerSubpower.Hu_subpower D (1 / 100) (by norm_num) 1 one_pos
  obtain ⟨CM, hCM⟩ := D.M_vertical_decay (1 / 20 - EulerDomain.pad)
    (max v₁ (1 / 20 - EulerDomain.pad)) (by rw [hpad]; norm_num) (le_max_right _ _)
    (⌈kz⌉₊ + 2)
  obtain ⟨CW, hCW⟩ := D.W1Hat_vertical_decay (1 - EulerDomain.pad)
    (max y₁ (1 - EulerDomain.pad)) (le_max_right _ _) (⌈kp⌉₊ + 2)
  have hnz : kz + 2 ≤ ((⌈kz⌉₊ + 2 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil kz]
  have hnp : kp + 2 ≤ ((⌈kp⌉₊ + 2 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil kp]
  have hK0 : 0 ≤ Real.exp ((x₁ + v₁) ^ 2) * |Cz * CM| * |Cp * CW| * (CH * CL) :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) (abs_nonneg _))
      (mul_nonneg hCH0.le hCL0.le)
  refine ⟨fun t => (Real.exp ((x₁ + v₁) ^ 2) * |Cz * CM| * |Cp * CW| * (CH * CL)) * tripleG t,
    tripleG_integrable.const_mul _, fun t => mul_nonneg hK0 (tripleG_nonneg t), ?_⟩
  intro x hxI y hyI v hvI Z hZ2 t
  dsimp only
  have hZ0 : 0 < Z := by linarith
  have hZE : 0 ≤ Z ^ (Scales.kernelExponent x y v) := Real.rpow_nonneg hZ0.le _
  have hxl : 1 + Scales.contourOffset / 2 ≤ x := by have := hx x hxI; linarith
  have hyl : 1 - EulerDomain.pad ≤ y := (hy y hyI).1
  have hvl : 1 / 20 - EulerDomain.pad ≤ v := (hv v hvI).1
  have hxre : ((x : ℂ) + (t.1 : ℂ) * Complex.I).re = x := by simp
  have hyre : ((y : ℂ) + (t.2.1 : ℂ) * Complex.I).re = y := by simp
  have hvre : ((v : ℂ) + (t.2.2 : ℂ) * Complex.I).re = v := by simp
  have hyim : ((y : ℂ) + (t.2.1 : ℂ) * Complex.I).im = t.2.1 := by simp
  have hvim : ((v : ℂ) + (t.2.2 : ℂ) * Complex.I).im = t.2.2 := by simp
  rw [norm_kernel_principal D u hq x y v Z hZ0 t]
  have hmem : (((x : ℂ) + (t.1 : ℂ) * Complex.I, (y : ℂ) + (t.2.1 : ℂ) * Complex.I,
      (v : ℂ) + (t.2.2 : ℂ) * Complex.I) : Coordinates) ∈ OmegaStarMargin (1 / 100) := by
    simp only [OmegaStarMargin, Set.mem_setOf_eq]
    rw [hxre, hyre, hvre]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have bH : ‖Hu D u ((x : ℂ) + (t.1 : ℂ) * Complex.I) ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)
      ((v : ℂ) + (t.2.2 : ℂ) * Complex.I)‖ ≤ CH := by
    have := (hCH u _ hmem).2
    rwa [hq, Real.one_rpow, mul_one] at this
  have bL : ‖D.Llam u ((x : ℂ) + (t.1 : ℂ) * Complex.I)‖⁻¹ ≤ CL := by
    have := hCL u ((x : ℂ) + (t.1 : ℂ) * Complex.I) (by rw [hxre]; linarith)
    rwa [norm_inv] at this
  have bZ := hZ v hvI t.2.2
  have bP := hP y hyI t.2.1
  have bM := hCM ((v : ℂ) + (t.2.2 : ℂ) * Complex.I) (by rw [hvre]; linarith)
    (by rw [hvre]; exact le_max_of_le_left hvI.2)
  rw [hvim] at bM
  have bW := hCW ((y : ℂ) + (t.2.1 : ℂ) * Complex.I) (by rw [hyre]; linarith)
    (by rw [hyre]; exact le_max_of_le_left hyI.2)
  rw [hyim] at bW
  have hA3 : (1 : ℝ) ≤ 1 + |t.2.2| := by linarith [abs_nonneg t.2.2]
  have hA2 : (1 : ℝ) ≤ 1 + |t.2.1| := by linarith [abs_nonneg t.2.1]
  have hF3 : ‖D.zetaSCont (6 * ((v : ℂ) + (t.2.2 : ℂ) * Complex.I))‖ *
      ‖D.M ((v : ℂ) + (t.2.2 : ℂ) * Complex.I)‖ ≤ |Cz * CM| * hh t.2.2 := by
    apply le_hh
    have h := absorb (1 + |t.2.2|) kz _ _ Cz CM (⌈kz⌉₊ + 2) hA3 hkz hnz hCz.le
      (norm_nonneg _) bZ bM
    linarith [h, show (1 + |t.2.2|) ^ 2 * (‖D.zetaSCont (6 * ((v : ℂ) + (t.2.2 : ℂ) * Complex.I))‖
      * ‖D.M ((v : ℂ) + (t.2.2 : ℂ) * Complex.I)‖) =
      ‖D.zetaSCont (6 * ((v : ℂ) + (t.2.2 : ℂ) * Complex.I))‖ *
      ‖D.M ((v : ℂ) + (t.2.2 : ℂ) * Complex.I)‖ * (1 + |t.2.2|) ^ 2 by ring]
  have hF2 : ‖D.W1Hat ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)‖ *
      ‖D.Lpsi u ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)‖ ≤ |Cp * CW| * hh t.2.1 := by
    apply le_hh
    have h := absorb (1 + |t.2.1|) kp _ _ Cp CW (⌈kp⌉₊ + 2) hA2 hkp hnp hCp.le
      (norm_nonneg _) bP bW
    linarith [h, show (1 + |t.2.1|) ^ 2 * (‖D.W1Hat ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)‖
      * ‖D.Lpsi u ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)‖) =
      ‖D.W1Hat ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)‖ *
      ‖D.Lpsi u ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)‖ * (1 + |t.2.1|) ^ 2 by ring]
  have hHL : ‖Hu D u ((x : ℂ) + (t.1 : ℂ) * Complex.I) ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)
      ((v : ℂ) + (t.2.2 : ℂ) * Complex.I)‖ * ‖D.Llam u ((x : ℂ) + (t.1 : ℂ) * Complex.I)‖⁻¹
      ≤ CH * CL :=
    mul_le_mul bH bL (inv_nonneg.mpr (norm_nonneg _)) hCH0.le
  have hs0 : 0 ≤ x + v - 1 := by linarith
  have hs1 : x + v - 1 ≤ x₁ + v₁ := by linarith [hxI.2, hvI.2]
  have hsq : (x + v - 1) ^ 2 ≤ (x₁ + v₁) ^ 2 := by nlinarith
  have hE : Real.exp ((x + v - 1) ^ 2) ≤ Real.exp ((x₁ + v₁) ^ 2) := Real.exp_le_exp.mpr hsq
  have hG : 0 ≤ Real.exp (-(t.1 + t.2.2) ^ 2) := (Real.exp_pos _).le
  have hX1 : Z ^ (Scales.kernelExponent x y v) * Real.exp ((x + v - 1) ^ 2) * Real.exp (-(t.1 + t.2.2) ^ 2)
      ≤ Z ^ (Scales.kernelExponent x y v) * Real.exp ((x₁ + v₁) ^ 2) * Real.exp (-(t.1 + t.2.2) ^ 2) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE hZE) hG
  have hX1n : 0 ≤ Z ^ (Scales.kernelExponent x y v) * Real.exp ((x + v - 1) ^ 2) * Real.exp (-(t.1 + t.2.2) ^ 2) :=
    mul_nonneg (mul_nonneg hZE (Real.exp_pos _).le) hG
  have hX1'n : 0 ≤ Z ^ (Scales.kernelExponent x y v) * Real.exp ((x₁ + v₁) ^ 2) * Real.exp (-(t.1 + t.2.2) ^ 2) :=
    mul_nonneg (mul_nonneg hZE (Real.exp_pos _).le) hG
  have hZn := norm_nonneg (D.zetaSCont (6 * ((v : ℂ) + (t.2.2 : ℂ) * Complex.I)))
  have hMn := norm_nonneg (D.M ((v : ℂ) + (t.2.2 : ℂ) * Complex.I))
  have hWn := norm_nonneg (D.W1Hat ((y : ℂ) + (t.2.1 : ℂ) * Complex.I))
  have hPn := norm_nonneg (D.Lpsi u ((y : ℂ) + (t.2.1 : ℂ) * Complex.I))
  have hF3n : 0 ≤ ‖D.zetaSCont (6 * ((v : ℂ) + (t.2.2 : ℂ) * Complex.I))‖ *
      ‖D.M ((v : ℂ) + (t.2.2 : ℂ) * Complex.I)‖ := mul_nonneg hZn hMn
  have hF2n : 0 ≤ ‖D.W1Hat ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)‖ *
      ‖D.Lpsi u ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)‖ := mul_nonneg hWn hPn
  have hHLn : 0 ≤ ‖D.Llam u ((x : ℂ) + (t.1 : ℂ) * Complex.I)‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
  have hHn := norm_nonneg (Hu D u ((x : ℂ) + (t.1 : ℂ) * Complex.I) ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)
      ((v : ℂ) + (t.2.2 : ℂ) * Complex.I))
  have hfac : Z ^ (Scales.kernelExponent x y v) * Real.exp ((x + v - 1) ^ 2) * Real.exp (-(t.1 + t.2.2) ^ 2) *
        ‖D.M ((v : ℂ) + (t.2.2 : ℂ) * Complex.I)‖ *
        ‖D.W1Hat ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)‖ *
        (‖D.zetaSCont (6 * ((v : ℂ) + (t.2.2 : ℂ) * Complex.I))‖ *
          ‖D.Lpsi u ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)‖ *
          ‖Hu D u ((x : ℂ) + (t.1 : ℂ) * Complex.I) ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)
            ((v : ℂ) + (t.2.2 : ℂ) * Complex.I)‖ *
          ‖D.Llam u ((x : ℂ) + (t.1 : ℂ) * Complex.I)‖⁻¹) =
      (Z ^ (Scales.kernelExponent x y v) * Real.exp ((x + v - 1) ^ 2) * Real.exp (-(t.1 + t.2.2) ^ 2)) *
        (‖D.zetaSCont (6 * ((v : ℂ) + (t.2.2 : ℂ) * Complex.I))‖ *
          ‖D.M ((v : ℂ) + (t.2.2 : ℂ) * Complex.I)‖) *
        (‖D.W1Hat ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)‖ *
          ‖D.Lpsi u ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)‖) *
        (‖Hu D u ((x : ℂ) + (t.1 : ℂ) * Complex.I) ((y : ℂ) + (t.2.1 : ℂ) * Complex.I)
            ((v : ℂ) + (t.2.2 : ℂ) * Complex.I)‖ *
          ‖D.Llam u ((x : ℂ) + (t.1 : ℂ) * Complex.I)‖⁻¹) := by ring
  rw [hfac]
  have hc : 0 ≤ Z ^ (Scales.kernelExponent x y v) * Real.exp ((x₁ + v₁) ^ 2) * Real.exp (-(t.1 + t.2.2) ^ 2) :=
    hX1'n
  calc _ ≤ (Z ^ (Scales.kernelExponent x y v) * Real.exp ((x₁ + v₁) ^ 2) * Real.exp (-(t.1 + t.2.2) ^ 2)) *
        (|Cz * CM| * hh t.2.2) * (|Cp * CW| * hh t.2.1) * (CH * CL) := by
        refine mul_le_mul (mul_le_mul (mul_le_mul hX1 hF3 hF3n hX1'n) hF2 hF2n
          (mul_nonneg hc (mul_nonneg (abs_nonneg _) (hh_pos _).le))) hHL
          (mul_nonneg hHn hHLn) (mul_nonneg (mul_nonneg hc (mul_nonneg (abs_nonneg _) (hh_pos _).le))
            (mul_nonneg (abs_nonneg _) (hh_pos _).le))
    _ = Z ^ (Scales.kernelExponent x y v) * ((Real.exp ((x₁ + v₁) ^ 2) * |Cz * CM| * |Cp * CW| * (CH * CL)) *
          tripleG (t)) := by
        simp only [tripleG, gaussShear]
        ring

end

end DedekindZetaZeroFree.Quantitative.PrincipalBox3Majorant

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.EulerProducts.Poisson.FrequencyBadPrimeBounds
section






namespace DedekindZetaZeroFree.Quantitative.RawEulerBad31

noncomputable section

open DedekindZetaZeroFree NumberField DedekindZetaZeroFree.Quantitative.EulerDomain

variable {F : Type} [Field F] [NumberField F]

section Generic

variable {A : SArithmeticData F} {σ : F →+* ℂ}
variable {η : RayClassCharacter F A.modulus} {hS : A.ContainsTraceBadPlaces}

private lemma Q_pos' (p : LocalFiniteSums.ExteriorPrime A) :
    0 < LocalFiniteSums.Q p := A.exteriorNorm_pos (LocalFiniteSums.primeIdeal p)

private abbrev tm (C : A.GeneralArithmeticContext σ η hS) (pr : LocalFiniteSums.ExteriorPrime A)
    (j : Fin 6) (θ : {θ : ℂ // ‖θ‖ = 1}) (p : Coordinates) (i : Fin 2 × ℕ × ℕ × ℕ) : ℂ :=
  LocalFiniteSums.seriesTerm C pr j θ i.1 i.2.1 i.2.2.1 i.2.2.2 p.1 p.2.1 p.2.2

theorem badFactor_eq (C : A.GeneralArithmeticContext σ η hS) (pr : LocalFiniteSums.ExteriorPrime A)
    (j : Fin 6) (θ : {θ : ℂ // ‖θ‖ = 1}) (ξ w z : ℂ) :
    CorrectionFactors.badFactor C pr j θ ξ w z =
      (1 - CorrectionFactors.V pr z) * LocalFiniteSums.f C pr j θ ξ w z := rfl

private lemma norm_le_of_norm_one_sub_mul (V t : ℂ) (ρ w : ℝ) (hV : ‖V‖ ≤ ρ) (hρ : ρ < 1)
    (h : ‖(1 - V) * t‖ ≤ 2 * w) : ‖t‖ ≤ 2 / (1 - ρ) * w := by
  have hpos : 0 < 1 - ρ := by linarith
  have h1 : 1 - ρ ≤ ‖1 - V‖ := by
    have := norm_sub_norm_le (1 : ℂ) V
    simp only [norm_one] at this
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  rw [norm_mul] at h
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (norm_nonneg t)]

open Filter Set Metric in
private theorem normal_holomorphic {ι : Type*} (g : ι → Coordinates → ℂ)
    (hg : ∀ i, Differentiable ℂ (g i)) (U : Set Coordinates) (hU : IsOpen U)
    (hM : ∀ K : Set Coordinates, K ⊆ U → IsCompact K →
      ∃ M : ι → ℝ, Summable M ∧ ∀ i x, x ∈ K → ‖g i x‖ ≤ M i) :
    DifferentiableOn ℂ (fun x => ∑' i, g i x) U := by
  intro x hx
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  obtain ⟨M, hMs, hMb⟩ := hM (closedBall x r) hsub (isCompact_closedBall x r)
  have hhalf : 0 < r / 2 := by positivity
  have hinside {y : Coordinates} (hy : y ∈ Metric.ball x (r / 2)) : y ∈ closedBall x r := by
    exact ball_subset_closedBall (ball_subset_ball (by linarith) hy)
  have hderiv : ∀ i y, y ∈ Metric.ball x (r / 2) → ‖fderiv ℂ (g i) y‖ ≤ (4 / r) * M i := by
    intro i y hy
    have hball : Metric.ball y (r / 2) ⊆ closedBall x r := by
      intro z hz
      apply mem_closedBall.mpr
      have := dist_triangle z y x
      have hz' := mem_ball.mp hz
      have hy' := mem_ball.mp hy
      linarith
    have hnorm := Complex.norm_fderiv_le_div_of_mapsTo_ball
      ((hg i).differentiableOn : DifferentiableOn ℂ (g i) (Metric.ball y (r / 2)))
      (R₂ := 2 * M i) (by
        intro z hz
        apply mem_closedBall.mpr
        calc
          dist (g i z) (g i y) ≤ ‖g i z‖ + ‖g i y‖ := by
            simpa only [dist_eq_norm_sub] using norm_sub_le (g i z) (g i y)
          _ ≤ 2 * M i := by linarith [hMb i z (hball hz), hMb i y (hinside hy)]) hhalf
    convert hnorm using 1 <;> field_simp <;> ring
  have hs := hasFDerivAt_tsum_of_isPreconnected (hMs.mul_left (4 / r)) isOpen_ball
    (convex_ball x (r / 2)).isPreconnected
    (fun i y _ => (hg i y).hasFDerivAt) hderiv
    (mem_ball_self hhalf)
    (Summable.of_norm_bounded hMs (fun i => hMb i x (mem_closedBall_self hr.le)))
    (mem_ball_self hhalf)
  exact hs.differentiableAt.differentiableWithinAt

private theorem margin_data (δ : ℝ) (hδ : 0 < δ) :
    ∃ ρ δ₀ : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < δ₀ ∧
      ∀ (C : A.GeneralArithmeticContext σ η hS) (pr : LocalFiniteSums.ExteriorPrime A)
        (j : Fin 6), j.val ≠ 0 → ∀ (θ : {θ : ℂ // ‖θ‖ = 1}), ∀ p ∈ OmegaStarMargin δ,
        ∀ i : Fin 2 × ℕ × ℕ × ℕ,
          ‖CorrectionFactors.V pr p.2.2‖ ≤ ρ ∧
          ‖(1 - CorrectionFactors.V pr p.2.2) * tm C pr j θ p i‖ ≤
            2 * BadPrimeShellSeries.weight ρ i ∧
          (0 < i.1.val + 3 * i.2.1 →
            ‖tm C pr j θ p i‖ ≤ LocalFiniteSums.Q pr ^ (-δ₀) * BadPrimeShellSeries.weight ρ i) := by
  obtain ⟨ρ, δ₀, hρ0, hρ1, hδ₀, -, h⟩ :=
    BadPrimeShellSeries.seriesTerm_majorant_margin (A := A) (σ := σ)
      (η := η) (hS := hS) δ hδ
  exact ⟨ρ, δ₀, hρ0, hρ1, hδ₀, fun C pr j hj θ p hp i => h C pr j hj θ p hp i⟩

private theorem sub_one_le_aux (C : A.GeneralArithmeticContext σ η hS)
    (pr : LocalFiniteSums.ExteriorPrime A) (j : Fin 6) (hj : j.val ≠ 0)
    (θ : {θ : ℂ // ‖θ‖ = 1}) (p : Coordinates) (ρ q : ℝ) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hq : 0 ≤ q)
    (hV : ‖CorrectionFactors.V pr p.2.2‖ ≤ ρ)
    (h2 : ∀ i : Fin 2 × ℕ × ℕ × ℕ,
      ‖(1 - CorrectionFactors.V pr p.2.2) * tm C pr j θ p i‖ ≤ 2 * BadPrimeShellSeries.weight ρ i)
    (h3 : ∀ i : Fin 2 × ℕ × ℕ × ℕ, 0 < i.1.val + 3 * i.2.1 →
      ‖tm C pr j θ p i‖ ≤ q * BadPrimeShellSeries.weight ρ i) :
    ‖CorrectionFactors.badFactor C pr j θ p.1 p.2.1 p.2.2 - 1‖ ≤
      2 * (∑' i, BadPrimeShellSeries.weight ρ i) * q := by
  have hws := BadPrimeShellSeries.weight_summable hρ0 hρ1
  have hts : Summable (tm C pr j θ p) :=
    Summable.of_norm_bounded (hws.mul_left (2 / (1 - ρ)))
      (fun i => norm_le_of_norm_one_sub_mul _ _ ρ _ hV hρ1 (h2 i))
  have hb : Summable (BadPrimeShellSeries.baseline pr p.2.2) :=
    Summable.of_norm_bounded hws (BadPrimeShellSeries.baseline_norm_le pr p.2.2 ρ hρ0 hV)
  have hV1 : ‖CorrectionFactors.V pr p.2.2‖ < 1 := lt_of_le_of_lt hV hρ1
  have hcancel := BadPrimeShellSeries.one_sub_V_mul_tsum_baseline pr p.2.2 hV1
  have hr : ∀ i : Fin 2 × ℕ × ℕ × ℕ,
      ‖tm C pr j θ p i - BadPrimeShellSeries.baseline pr p.2.2 i‖ ≤
        q * BadPrimeShellSeries.weight ρ i := by
    intro i
    by_cases hpos : 0 < i.1.val + 3 * i.2.1
    · have hb0 : BadPrimeShellSeries.baseline pr p.2.2 i = 0 := by
        unfold BadPrimeShellSeries.baseline
        rw [if_neg]
        rintro ⟨he, hl, -⟩
        simp [he, hl] at hpos
      rw [hb0, sub_zero]
      exact h3 i hpos
    · obtain ⟨e, l, k, m⟩ := i
      have hpos' : ¬ 0 < e.val + 3 * l := hpos
      have he : e = 0 := Fin.ext (by simp; omega)
      have hl : l = 0 := by omega
      subst he hl
      have hterm : tm C pr j θ p (0, 0, k, m) =
          if k = 0 then CorrectionFactors.V pr p.2.2 ^ m else 0 :=
        BadPrimeShellSeries.seriesTerm_leading C pr j hj θ k m p.1 p.2.1 p.2.2
      have hbase : BadPrimeShellSeries.baseline pr p.2.2 (0, 0, k, m) =
          if k = 0 then CorrectionFactors.V pr p.2.2 ^ m else 0 := by
        simp [BadPrimeShellSeries.baseline]
      rw [hterm, hbase, sub_self, norm_zero]
      exact mul_nonneg hq (BadPrimeShellSeries.weight_nonneg hρ0 _)
  have hrs := tsum_of_norm_bounded (hws.hasSum.mul_left q) hr
  have hid : CorrectionFactors.badFactor C pr j θ p.1 p.2.1 p.2.2 - 1 =
      (1 - CorrectionFactors.V pr p.2.2) *
        ∑' i, (tm C pr j θ p i - BadPrimeShellSeries.baseline pr p.2.2 i) := by
    rw [hts.tsum_sub hb, mul_sub, hcancel] <;> rfl
  have hV2 : ‖1 - CorrectionFactors.V pr p.2.2‖ ≤ 2 := by
    calc ‖1 - CorrectionFactors.V pr p.2.2‖
        ≤ ‖(1 : ℂ)‖ + ‖CorrectionFactors.V pr p.2.2‖ := norm_sub_le _ _
      _ ≤ 2 := by
        simp only [norm_one]
        linarith
  rw [hid, norm_mul]
  calc ‖1 - CorrectionFactors.V pr p.2.2‖ *
        ‖∑' i, (tm C pr j θ p i - BadPrimeShellSeries.baseline pr p.2.2 i)‖
      ≤ 2 * (q * ∑' i, BadPrimeShellSeries.weight ρ i) :=
        mul_le_mul hV2 hrs (norm_nonneg _) (by norm_num)
    _ = 2 * (∑' i, BadPrimeShellSeries.weight ρ i) * q := by ring

theorem badFactor_differentiableOn (C : A.GeneralArithmeticContext σ η hS)
    (pr : LocalFiniteSums.ExteriorPrime A) (j : Fin 6) (hj : j.val ≠ 0)
    (θ : {θ : ℂ // ‖θ‖ = 1}) :
    DifferentiableOn ℂ
      (fun p : Coordinates => CorrectionFactors.badFactor C pr j θ p.1 p.2.1 p.2.2)
      OmegaStar := by
  have hg : ∀ i : Fin 2 × ℕ × ℕ × ℕ, Differentiable ℂ
      (fun x : Coordinates => (1 - CorrectionFactors.V pr x.2.2) * tm C pr j θ x i) := by
    intro i
    unfold CorrectionFactors.V tm LocalFiniteSums.seriesTerm LocalFiniteSums.qPower
    fun_prop
  have h := normal_holomorphic _ hg OmegaStar EulerGeometry.OmegaStar_isOpen (by
    intro K hKO hK
    obtain ⟨δ, hδ, hKδ⟩ := EulerBadPrime.exists_margin_of_compact K hK hKO
    obtain ⟨ρ, δ₀, hρ0, hρ1, hδ₀, hmaj⟩ := margin_data (A := A) (σ := σ) (η := η) (hS := hS) δ hδ
    refine ⟨fun i => 2 * BadPrimeShellSeries.weight ρ i,
      (BadPrimeShellSeries.weight_summable hρ0.le hρ1).mul_left 2, ?_⟩
    intro i x hx
    exact (hmaj C pr j hj θ x (hKδ hx) i).2.1)
  refine h.congr ?_
  intro x _
  simp only [CorrectionFactors.badFactor, LocalFiniteSums.f, tsum_mul_left]

theorem series_hasSumLocallyUniformlyOn (C : A.GeneralArithmeticContext σ η hS)
    (pr : LocalFiniteSums.ExteriorPrime A) (j : Fin 6) (hj : j.val ≠ 0)
    (θ : {θ : ℂ // ‖θ‖ = 1}) :
    HasSumLocallyUniformlyOn
      (fun (i : Fin 2 × ℕ × ℕ × ℕ) (p : Coordinates) =>
        LocalFiniteSums.seriesTerm C pr j θ i.1 i.2.1 i.2.2.1 i.2.2.2 p.1 p.2.1 p.2.2)
      (fun p : Coordinates => LocalFiniteSums.f C pr j θ p.1 p.2.1 p.2.2)
      OmegaStar := by
  rw [hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn,
    tendstoLocallyUniformlyOn_iff_forall_isCompact EulerGeometry.OmegaStar_isOpen]
  intro K hKO hK
  obtain ⟨δ, hδ, hKδ⟩ := EulerBadPrime.exists_margin_of_compact K hK hKO
  obtain ⟨ρ, δ₀, hρ0, hρ1, hδ₀, hmaj⟩ := margin_data (A := A) (σ := σ) (η := η) (hS := hS) δ hδ
  have hu : Summable (fun i : Fin 2 × ℕ × ℕ × ℕ =>
      2 / (1 - ρ) * BadPrimeShellSeries.weight ρ i) :=
    (BadPrimeShellSeries.weight_summable hρ0.le hρ1).mul_left _
  have h := HasSumUniformlyOn.of_norm_le_summable
    (f := fun (i : Fin 2 × ℕ × ℕ × ℕ) (p : Coordinates) => tm C pr j θ p i) hu (by
      intro i x hx
      obtain ⟨hV, h2, -⟩ := hmaj C pr j hj θ x (hKδ hx) i
      exact norm_le_of_norm_one_sub_mul _ _ ρ _ hV hρ1 h2)
  rw [hasSumUniformlyOn_iff_tendstoUniformlyOn] at h
  exact h

theorem badFactor_sub_one_le (δ' : ℝ) (hδ' : 0 < δ') :
    ∃ Cc δ : ℝ, 0 < Cc ∧ 0 < δ ∧
      ∀ (C : A.GeneralArithmeticContext σ η hS) (pr : LocalFiniteSums.ExteriorPrime A)
        (j : Fin 6), j.val ≠ 0 → ∀ (θ : {θ : ℂ // ‖θ‖ = 1}), ∀ p ∈ OmegaStarMargin δ',
          ‖CorrectionFactors.badFactor C pr j θ p.1 p.2.1 p.2.2 - 1‖ ≤
            Cc * LocalFiniteSums.Q pr ^ (-δ) := by
  obtain ⟨ρ, δ₀, hρ0, hρ1, hδ₀, hmaj⟩ :=
    margin_data (A := A) (σ := σ) (η := η) (hS := hS) δ' hδ'
  have hS0 : 0 ≤ ∑' i, BadPrimeShellSeries.weight ρ i :=
    tsum_nonneg (BadPrimeShellSeries.weight_nonneg hρ0.le)
  refine ⟨2 * (∑' i, BadPrimeShellSeries.weight ρ i) + 1, δ₀, by linarith, hδ₀, ?_⟩
  intro C pr j hj θ p hp
  have hQ : 0 ≤ LocalFiniteSums.Q pr ^ (-δ₀) :=
    Real.rpow_nonneg (Q_pos' pr).le _
  have h := sub_one_le_aux C pr j hj θ p ρ _ hρ0.le hρ1 hQ
    (hmaj C pr j hj θ p hp (0, 0, 0, 0)).1
    (fun i => (hmaj C pr j hj θ p hp i).2.1) (fun i hi => (hmaj C pr j hj θ p hp i).2.2 hi)
  refine h.trans ?_
  nlinarith [mul_nonneg hS0 hQ]

theorem badFactor_sub_one_le_paddedBoxes :
    ∃ Cc : ℝ, 0 < Cc ∧
      ∀ (C : A.GeneralArithmeticContext σ η hS) (pr : LocalFiniteSums.ExteriorPrime A)
        (j : Fin 6), j.val ≠ 0 → ∀ (θ : {θ : ℂ // ‖θ‖ = 1}), ∀ p ∈ paddedBoxes,
          ‖CorrectionFactors.badFactor C pr j θ p.1 p.2.1 p.2.2 - 1‖ ≤
            Cc * LocalFiniteSums.Q pr ^ (-(1 / 20000 : ℝ)) := by
  have hmaj := BadPrimeShellSeries.seriesTerm_majorant_paddedBoxes (A := A)
    (σ := σ) (η := η) (hS := hS)
  have hρ0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 8 : ℝ)) := (Real.rpow_pos_of_pos (by norm_num) _).le
  have hρ1 : (2 : ℝ) ^ (-(1 / 8 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hS0 : 0 ≤ ∑' i, BadPrimeShellSeries.weight ((2 : ℝ) ^ (-(1 / 8 : ℝ))) i :=
    tsum_nonneg (BadPrimeShellSeries.weight_nonneg hρ0)
  refine ⟨2 * (∑' i, BadPrimeShellSeries.weight ((2 : ℝ) ^ (-(1 / 8 : ℝ))) i) + 1,
    by linarith, ?_⟩
  intro C pr j hj θ p hp
  have hQ : 0 ≤ LocalFiniteSums.Q pr ^ (-(1 / 20000 : ℝ)) :=
    Real.rpow_nonneg (Q_pos' pr).le _
  have h := sub_one_le_aux C pr j hj θ p _ _ hρ0 hρ1 hQ
    (hmaj C pr j hj θ p hp (0, 0, 0, 0)).1
    (fun i => (hmaj C pr j hj θ p hp i).2.1)
    (fun i hi => (hmaj C pr j hj θ p hp i).2.2 hi)
  refine h.trans ?_
  nlinarith [mul_nonneg hS0 hQ]

end Generic

section Raw

variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

open AllRowEuler.InitialSeparation

theorem theta_norm (U : RawFrequency D.recipe.A)
    (pr : LocalFiniteSums.ExteriorPrime D.recipe.A) :
    ‖(U.theta D.context pr).val‖ = 1 := (U.theta D.context pr).property

theorem localCorrection_bad_eq (U : RawFrequency D.recipe.A)
    (pr : LocalFiniteSums.ExteriorPrime D.recipe.A) (hj : (U.j pr).val ≠ 0) (ξ w z : ℂ) :
    AllRowEuler.InitialSeparation.localCorrection D.context U pr ξ w z =
      CorrectionFactors.badFactor D.context pr (U.j pr) (U.theta D.context pr) ξ w z := by
  unfold AllRowEuler.InitialSeparation.localCorrection
  rw [if_neg hj]

theorem localCorrection_bad_eq_mul (U : RawFrequency D.recipe.A)
    (pr : LocalFiniteSums.ExteriorPrime D.recipe.A) (hj : (U.j pr).val ≠ 0) (ξ w z : ℂ) :
    AllRowEuler.InitialSeparation.localCorrection D.context U pr ξ w z =
      (1 - CorrectionFactors.V pr z) *
        LocalFiniteSums.f D.context pr (U.j pr) (U.theta D.context pr) ξ w z := by
  rw [localCorrection_bad_eq D U pr hj]
  rfl

theorem localSeries_hasSumLocallyUniformlyOn (U : RawFrequency D.recipe.A)
    (pr : LocalFiniteSums.ExteriorPrime D.recipe.A) (hj : (U.j pr).val ≠ 0) :
    HasSumLocallyUniformlyOn
      (fun (i : Fin 2 × ℕ × ℕ × ℕ) (p : Coordinates) =>
        LocalFiniteSums.seriesTerm D.context pr (U.j pr) (U.theta D.context pr)
          i.1 i.2.1 i.2.2.1 i.2.2.2 p.1 p.2.1 p.2.2)
      (fun p : Coordinates =>
        LocalFiniteSums.f D.context pr (U.j pr) (U.theta D.context pr) p.1 p.2.1 p.2.2)
      OmegaStar :=
  series_hasSumLocallyUniformlyOn D.context pr (U.j pr) hj (U.theta D.context pr)

theorem localCorrection_bad_differentiableOn (U : RawFrequency D.recipe.A)
    (pr : LocalFiniteSums.ExteriorPrime D.recipe.A) (hj : (U.j pr).val ≠ 0) :
    DifferentiableOn ℂ
      (fun p : Coordinates =>
        AllRowEuler.InitialSeparation.localCorrection D.context U pr p.1 p.2.1 p.2.2)
      OmegaStar := by
  refine (badFactor_differentiableOn D.context pr (U.j pr) hj (U.theta D.context pr)).congr ?_
  intro p _
  exact localCorrection_bad_eq D U pr hj _ _ _

theorem localCorrection_bad_sub_one_le (δ' : ℝ) (hδ' : 0 < δ') :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ (U : RawFrequency D.recipe.A) (pr : LocalFiniteSums.ExteriorPrime D.recipe.A),
        (U.j pr).val ≠ 0 → ∀ p ∈ OmegaStarMargin δ',
          ‖AllRowEuler.InitialSeparation.localCorrection D.context U pr p.1 p.2.1 p.2.2 - 1‖ ≤
            C * LocalFiniteSums.Q pr ^ (-δ) := by
  obtain ⟨C, δ, hC, hδ, h⟩ := badFactor_sub_one_le (A := D.recipe.A) (σ := D.recipe.σ)
    (η := D.recipe.target) (hS := D.recipe.traceBad) δ' hδ'
  refine ⟨C, δ, hC, hδ, ?_⟩
  intro U pr hj p hp
  rw [localCorrection_bad_eq D U pr hj]
  exact h D.context pr (U.j pr) hj (U.theta D.context pr) p hp

theorem localCorrection_bad_sub_one_le_paddedBoxes :
    ∃ C : ℝ, 0 < C ∧
      ∀ (U : RawFrequency D.recipe.A) (pr : LocalFiniteSums.ExteriorPrime D.recipe.A),
        (U.j pr).val ≠ 0 → ∀ p ∈ paddedBoxes,
          ‖AllRowEuler.InitialSeparation.localCorrection D.context U pr p.1 p.2.1 p.2.2 - 1‖ ≤
            C * LocalFiniteSums.Q pr ^ (-(1 / 20000 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := badFactor_sub_one_le_paddedBoxes (A := D.recipe.A) (σ := D.recipe.σ)
    (η := D.recipe.target) (hS := D.recipe.traceBad)
  refine ⟨C, hC, ?_⟩
  intro U pr hj p hp
  rw [localCorrection_bad_eq D U pr hj]
  exact h D.context pr (U.j pr) hj (U.theta D.context pr) p hp

end Raw

end

end DedekindZetaZeroFree.Quantitative.RawEulerBad31

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.EulerProducts.Poisson.FrequencyNormalConvergence
section








namespace DedekindZetaZeroFree.Quantitative.RawEulerProduct31

noncomputable section

open DedekindZetaZeroFree NumberField DedekindZetaZeroFree.Quantitative.EulerDomain
open DedekindZetaZeroFree.AllRowEuler.InitialSeparation
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

theorem localCorrection_differentiableOn (U : RawFrequency D.recipe.A)
    (pr : LocalFiniteSums.ExteriorPrime D.recipe.A) :
    DifferentiableOn ℂ
      (fun p : Coordinates => localCorrection D.context U pr p.1 p.2.1 p.2.2) OmegaStar := by
  by_cases hj : (U.j pr).val = 0
  · exact RawEulerGood31.localCorrection_good_differentiableOn D U pr hj
  · exact RawEulerBad31.localCorrection_bad_differentiableOn D U pr hj

theorem raw_good_cofinite (U : RawFrequency D.recipe.A) :
    ∀ᶠ p : LocalFiniteSums.ExteriorPrime D.recipe.A in Filter.cofinite, (U.j p).val = 0 := by
  apply Filter.eventually_cofinite.mpr
  have hinj : Function.Injective
      (fun p : LocalFiniteSums.ExteriorPrime D.recipe.A => p.val.asIdeal) :=
    IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.comp Subtype.val_injective
  simpa [RawEulerGood31.j_val_eq, idealPrimeExponent, Multiset.count_eq_zero] using
    (UniqueFactorizationMonoid.normalizedFactors U.ideal.val).finite_toSet.preimage
      hinj.injOn

private theorem hasProdUniformlyOn_star (U : RawFrequency D.recipe.A) (K : Set Coordinates)
    (hK : IsCompact K) (hKO : K ⊆ OmegaStar) :
    HasProdUniformlyOn
      (fun (pr : LocalFiniteSums.ExteriorPrime D.recipe.A) (p : Coordinates) =>
        localCorrection D.context U pr p.1 p.2.1 p.2.2)
      (fun p : Coordinates =>
        ∏' pr : LocalFiniteSums.ExteriorPrime D.recipe.A,
          localCorrection D.context U pr p.1 p.2.1 p.2.2) K := by
  obtain ⟨δ', hδ', hKm⟩ := DedekindZetaZeroFree.Quantitative.EulerProductAux.exists_margin K hK hKO
  obtain ⟨M, δ, hM, hδ, hbound⟩ := RawEulerGood31.localCorrection_good_sub_one_le D δ' hδ'
  have hb : ∀ᶠ pr : LocalFiniteSums.ExteriorPrime D.recipe.A in Filter.cofinite,
      ∀ x ∈ K, ‖localCorrection D.context U pr x.1 x.2.1 x.2.2 - 1‖ ≤
        M * (LocalFiniteSums.Q pr) ^ (-(1 + δ)) := by
    filter_upwards [raw_good_cofinite D U] with pr hpr
    intro x hx
    have h := hbound U pr hpr x (hKm hx)
    have e : (-1 - δ) = -(1 + δ) := by ring
    rwa [e] at h
  have hcts : ∀ pr : LocalFiniteSums.ExteriorPrime D.recipe.A,
      ContinuousOn (fun x : Coordinates =>
        localCorrection D.context U pr x.1 x.2.1 x.2.2 - 1) K := by
    intro pr
    exact ((localCorrection_differentiableOn D U pr).continuousOn.mono hKO).sub
      continuousOn_const
  simpa only [add_sub_cancel] using
    (DedekindZetaZeroFree.Quantitative.EulerProductAux.summable_majorant (A := D.recipe.A) M (1 + δ)
      (by linarith)).hasProdUniformlyOn_one_add hK hb hcts

theorem correctionProduct_normal_convergence (U : RawFrequency D.recipe.A) :
    OmegaStar ⊆
      {p : Coordinates | Multipliable (fun pr : LocalFiniteSums.ExteriorPrime D.recipe.A =>
        localCorrection D.context U pr p.1 p.2.1 p.2.2)} ∧
    HasProdLocallyUniformlyOn
      (fun (pr : LocalFiniteSums.ExteriorPrime D.recipe.A) (p : Coordinates) =>
        localCorrection D.context U pr p.1 p.2.1 p.2.2)
      (fun p : Coordinates =>
        ∏' pr : LocalFiniteSums.ExteriorPrime D.recipe.A,
          localCorrection D.context U pr p.1 p.2.1 p.2.2) OmegaStar ∧
    DifferentiableOn ℂ
      (fun p : Coordinates =>
        ∏' pr : LocalFiniteSums.ExteriorPrime D.recipe.A,
          localCorrection D.context U pr p.1 p.2.1 p.2.2) OmegaStar := by
  have hloc : HasProdLocallyUniformlyOn
      (fun (pr : LocalFiniteSums.ExteriorPrime D.recipe.A) (p : Coordinates) =>
        localCorrection D.context U pr p.1 p.2.1 p.2.2)
      (fun p : Coordinates =>
        ∏' pr : LocalFiniteSums.ExteriorPrime D.recipe.A,
          localCorrection D.context U pr p.1 p.2.1 p.2.2) OmegaStar :=
    hasProdLocallyUniformlyOn_of_forall_compact OmegaStar_isOpen
      (fun K hKO hK => hasProdUniformlyOn_star D U K hK hKO)
  refine ⟨fun p hp => ?_, hloc, ?_⟩
  · exact ((hasProdUniformlyOn_star D U {p} isCompact_singleton
      (Set.singleton_subset_iff.mpr hp)).hasProd (Set.mem_singleton p)).multipliable
  · have htlu : TendstoLocallyUniformlyOn
        (fun (s : Finset (LocalFiniteSums.ExteriorPrime D.recipe.A)) (p : Coordinates) =>
          ∏ pr ∈ s, localCorrection D.context U pr p.1 p.2.1 p.2.2)
        (fun p : Coordinates =>
          ∏' pr : LocalFiniteSums.ExteriorPrime D.recipe.A,
            localCorrection D.context U pr p.1 p.2.1 p.2.2)
        Filter.atTop OmegaStar := hloc
    exact DedekindZetaZeroFree.Quantitative.EulerProductAux.differentiableOn_of_tendstoLocallyUniformlyOn
      OmegaStar_isOpen htlu fun s =>
        DedekindZetaZeroFree.Quantitative.EulerProductAux.diffOn_finsetProd s fun pr _ =>
          localCorrection_differentiableOn D U pr

theorem correctionProduct_differentiableOn (U : RawFrequency D.recipe.A) :
    DifferentiableOn ℂ
      (fun p : Coordinates => correctionProduct D.context U p.1 p.2.1 p.2.2) OmegaStar :=
  (correctionProduct_normal_convergence D U).2.2

private theorem subpower_core (δ' : ℝ) (ε : ℝ) (hε : 0 < ε)
    (hgood : ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ (U : RawFrequency D.recipe.A) (pr : LocalFiniteSums.ExteriorPrime D.recipe.A),
        (U.j pr).val = 0 → ∀ p ∈ OmegaStarMargin δ',
          ‖localCorrection D.context U pr p.1 p.2.1 p.2.2 - 1‖ ≤
            C * LocalFiniteSums.Q pr ^ (-1 - δ))
    (hbad' : ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ (U : RawFrequency D.recipe.A) (pr : LocalFiniteSums.ExteriorPrime D.recipe.A),
        (U.j pr).val ≠ 0 → ∀ p ∈ OmegaStarMargin δ',
          ‖localCorrection D.context U pr p.1 p.2.1 p.2.2 - 1‖ ≤
            C * LocalFiniteSums.Q pr ^ (-δ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : RawFrequency D.recipe.A, ∀ p ∈ OmegaStarMargin δ',
      Multipliable (fun pr : LocalFiniteSums.ExteriorPrime D.recipe.A =>
        localCorrection D.context U pr p.1 p.2.1 p.2.2) →
      ‖∏' pr : LocalFiniteSums.ExteriorPrime D.recipe.A,
        localCorrection D.context U pr p.1 p.2.1 p.2.2‖ ≤
          C * D.recipe.A.exteriorNorm U.ideal ^ ε := by
  obtain ⟨Mg, δg, hMg, hδg, hg⟩ := hgood
  obtain ⟨Bb, δb, hBb, hδb, hb⟩ := hbad'
  obtain ⟨K, hK, hsmall⟩ :=
    fixed_small_prime_subpower F D.recipe.A.cS Bb δb ε hBb.le hδb hε
  have hQ : ∀ p : LocalFiniteSums.ExteriorPrime D.recipe.A, 0 < LocalFiniteSums.Q p :=
    fun p => D.recipe.A.exteriorNorm_pos (LocalFiniteSums.primeIdeal p)
  let g : LocalFiniteSums.ExteriorPrime D.recipe.A → ℝ := fun p =>
    Mg * LocalFiniteSums.Q p ^ (-(1 + δg))
  have hg0 : ∀ p, 0 ≤ g p := fun p =>
    mul_nonneg hMg.le (Real.rpow_nonneg (hQ p).le _)
  have hgs : Summable g :=
    DedekindZetaZeroFree.Quantitative.EulerProductAux.summable_majorant (A := D.recipe.A) Mg (1 + δg)
      (by linarith)
  have hn (a : ℂ) : ‖a‖ ≤ ‖a - 1‖ + 1 := by
    calc ‖a‖ = ‖(a - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖a - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ = ‖a - 1‖ + 1 := by rw [norm_one]
  have hloc : ∀ (U : RawFrequency D.recipe.A) (p : Coordinates), p ∈ OmegaStarMargin δ' →
      ∀ pr : LocalFiniteSums.ExteriorPrime D.recipe.A,
      ‖localCorrection D.context U pr p.1 p.2.1 p.2.2‖ ≤
        Real.exp (g pr) * (if (U.j pr).val ≠ 0 then
          1 + Bb * LocalFiniteSums.Q pr ^ (-δb) else 1) := by
    intro U p hp pr
    by_cases hj : (U.j pr).val = 0
    · have hj' : ¬ ((U.j pr).val ≠ 0) := not_not.mpr hj
      rw [if_neg hj', mul_one]
      have h1 := hg U pr hj p hp
      rw [show (-1 - δg) = -(1 + δg) by ring] at h1
      have h2 : ‖localCorrection D.context U pr p.1 p.2.1 p.2.2 - 1‖ ≤ g pr := h1
      have h3 := hn (localCorrection D.context U pr p.1 p.2.1 p.2.2)
      linarith [Real.add_one_le_exp (g pr)]
    · rw [if_pos hj]
      have h1 := hb U pr hj p hp
      have h3 := hn (localCorrection D.context U pr p.1 p.2.1 p.2.2)
      have h4 : 1 ≤ Real.exp (g pr) := Real.one_le_exp_iff.mpr (hg0 pr)
      have h5 : 0 ≤ 1 + Bb * LocalFiniteSums.Q pr ^ (-δb) :=
        add_nonneg zero_le_one (mul_nonneg hBb.le (Real.rpow_nonneg (hQ pr).le _))
      calc ‖localCorrection D.context U pr p.1 p.2.1 p.2.2‖
          ≤ 1 + Bb * LocalFiniteSums.Q pr ^ (-δb) := by linarith
        _ ≤ Real.exp (g pr) * (1 + Bb * LocalFiniteSums.Q pr ^ (-δb)) :=
          le_mul_of_one_le_left h5 h4
  have hfinite : ∀ (U : RawFrequency D.recipe.A) (p : Coordinates), p ∈ OmegaStarMargin δ' →
      ∀ s : Finset (LocalFiniteSums.ExteriorPrime D.recipe.A),
      ‖∏ pr ∈ s, localCorrection D.context U pr p.1 p.2.1 p.2.2‖ ≤
        (Real.exp (∑' pr, g pr) * K) * D.recipe.A.exteriorNorm U.ideal ^ ε := by
    intro U p hp s
    let b : Ideal (𝓞 F) → ℝ := fun I => 1 + Bb * idealNorm I ^ (-δb)
    have hb1 : ∀ I, 1 ≤ b I := by
      intro I
      have hp0 : 0 ≤ idealNorm I := by unfold idealNorm; positivity
      dsimp [b]
      nlinarith [Real.rpow_nonneg hp0 (-δb)]
    have hinj : Function.Injective
        (fun pr : LocalFiniteSums.ExteriorPrime D.recipe.A => pr.val.asIdeal) := by
      intro p q hpq
      exact Subtype.ext (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective hpq)
    have ht : (s.filter (fun pr => (U.j pr).val ≠ 0)).image (fun pr => pr.val.asIdeal) ⊆
        idealPrimeSupport U.ideal.val := by
      intro I hI
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hI
      have hj := (Finset.mem_filter.mp hq).2
      rw [RawEulerGood31.j_val_eq] at hj
      simp only [idealPrimeExponent] at hj
      simpa only [idealPrimeSupport, Multiset.mem_toFinset] using
        Multiset.count_ne_zero.mp hj
    have hbad : (∏ pr ∈ s, if (U.j pr).val ≠ 0 then
        1 + Bb * LocalFiniteSums.Q pr ^ (-δb) else 1) ≤
        K * D.recipe.A.exteriorNorm U.ideal ^ ε := by
      calc (∏ pr ∈ s, if (U.j pr).val ≠ 0 then
            1 + Bb * LocalFiniteSums.Q pr ^ (-δb) else 1)
          = ∏ pr ∈ s.filter (fun pr => (U.j pr).val ≠ 0),
              (1 + Bb * LocalFiniteSums.Q pr ^ (-δb)) := (Finset.prod_filter _ _).symm
        _ = ∏ pr ∈ s.filter (fun pr => (U.j pr).val ≠ 0), b pr.val.asIdeal :=
          Finset.prod_congr rfl (fun pr _ => rfl)
        _ = ∏ I ∈ (s.filter (fun pr => (U.j pr).val ≠ 0)).image
              (fun pr => pr.val.asIdeal), b I :=
          (Finset.prod_image (fun p _ q _ h => hinj h)).symm
        _ ≤ ∏ I ∈ idealPrimeSupport U.ideal.val, b I := by
          apply Finset.prod_le_prod_of_subset_of_one_le₀ ht
          · intro I _; exact zero_le_one.trans (hb1 I)
          · intro I _ _; exact hb1 I
        _ ≤ K * D.recipe.A.exteriorNorm U.ideal ^ ε := hsmall U.ideal
    calc ‖∏ pr ∈ s, localCorrection D.context U pr p.1 p.2.1 p.2.2‖
        ≤ ∏ pr ∈ s, ‖localCorrection D.context U pr p.1 p.2.1 p.2.2‖ :=
          Finset.norm_prod_le _ _
      _ ≤ ∏ pr ∈ s, Real.exp (g pr) * (if (U.j pr).val ≠ 0 then
          1 + Bb * LocalFiniteSums.Q pr ^ (-δb) else 1) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun pr _ => hloc U p hp pr)
      _ = Real.exp (∑ pr ∈ s, g pr) * (∏ pr ∈ s, if (U.j pr).val ≠ 0 then
          1 + Bb * LocalFiniteSums.Q pr ^ (-δb) else 1) := by
        rw [Finset.prod_mul_distrib, ← Real.exp_sum]
      _ ≤ Real.exp (∑' pr, g pr) * (K * D.recipe.A.exteriorNorm U.ideal ^ ε) := by
        apply mul_le_mul
        · exact Real.exp_le_exp.mpr (hgs.sum_le_tsum s (fun pr _ => hg0 pr))
        · exact hbad
        · refine Finset.prod_nonneg (fun pr _ => ?_)
          split_ifs
          · exact add_nonneg zero_le_one
              (mul_nonneg hBb.le (Real.rpow_nonneg (hQ pr).le _))
          · exact zero_le_one
        · exact (Real.exp_pos _).le
      _ = _ := by ring
  refine ⟨Real.exp (∑' pr, g pr) * K, mul_pos (Real.exp_pos _) hK, ?_⟩
  intro U p hp hm
  apply le_of_tendsto' hm.hasProd.norm
  intro s
  simpa only [norm_prod] using hfinite U p hp s

theorem correctionProduct_subpower (δ : ℝ) (hδ : 0 < δ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : RawFrequency D.recipe.A), ∀ p ∈ OmegaStarMargin δ,
      Multipliable (fun pr : LocalFiniteSums.ExteriorPrime D.recipe.A =>
        localCorrection D.context U pr p.1 p.2.1 p.2.2) ∧
      ‖∏' pr : LocalFiniteSums.ExteriorPrime D.recipe.A,
        localCorrection D.context U pr p.1 p.2.1 p.2.2‖ ≤
          C * D.recipe.A.exteriorNorm U.ideal ^ ε := by
  obtain ⟨C, hC, h⟩ := subpower_core D δ ε hε
    (RawEulerGood31.localCorrection_good_sub_one_le D δ hδ)
    (RawEulerBad31.localCorrection_bad_sub_one_le D δ hδ)
  refine ⟨C, hC, fun U p hp => ?_⟩
  have hm := (correctionProduct_normal_convergence D U).1
    (OmegaStarMargin_subset δ hδ hp)
  exact ⟨hm, h U p hp hm⟩

theorem correctionProduct_subpower_of_subset (T : Set Coordinates) (δ : ℝ) (hδ : 0 < δ)
    (hT : T ⊆ OmegaStarMargin δ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : RawFrequency D.recipe.A), ∀ p ∈ T,
      Multipliable (fun pr : LocalFiniteSums.ExteriorPrime D.recipe.A =>
        localCorrection D.context U pr p.1 p.2.1 p.2.2) ∧
      ‖∏' pr : LocalFiniteSums.ExteriorPrime D.recipe.A,
        localCorrection D.context U pr p.1 p.2.1 p.2.2‖ ≤
          C * D.recipe.A.exteriorNorm U.ideal ^ ε := by
  obtain ⟨C, hC, h⟩ := correctionProduct_subpower D δ hδ ε hε
  exact ⟨C, hC, fun U p hp => h U p (hT hp)⟩

theorem correctionProduct_subpower_paddedBoxes (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : RawFrequency D.recipe.A), ∀ p ∈ paddedBoxes,
      Multipliable (fun pr : LocalFiniteSums.ExteriorPrime D.recipe.A =>
        localCorrection D.context U pr p.1 p.2.1 p.2.2) ∧
      ‖∏' pr : LocalFiniteSums.ExteriorPrime D.recipe.A,
        localCorrection D.context U pr p.1 p.2.1 p.2.2‖ ≤
          C * D.recipe.A.exteriorNorm U.ideal ^ ε := by
  obtain ⟨δ, hδ, hsub⟩ := paddedBoxes_subset_OmegaStarMargin
  exact correctionProduct_subpower_of_subset D paddedBoxes δ hδ hsub ε hε

theorem correctionProduct_subpower_boxes (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : RawFrequency D.recipe.A), ∀ p ∈ boxes,
      Multipliable (fun pr : LocalFiniteSums.ExteriorPrime D.recipe.A =>
        localCorrection D.context U pr p.1 p.2.1 p.2.2) ∧
      ‖∏' pr : LocalFiniteSums.ExteriorPrime D.recipe.A,
        localCorrection D.context U pr p.1 p.2.1 p.2.2‖ ≤
          C * D.recipe.A.exteriorNorm U.ideal ^ ε := by
  obtain ⟨C, hC, h⟩ := correctionProduct_subpower_paddedBoxes D ε hε
  exact ⟨C, hC, fun U p hp => h U p (boxes_subset_paddedBoxes hp)⟩

end

end DedekindZetaZeroFree.Quantitative.RawEulerProduct31

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.KernelRegularity
section








namespace DedekindZetaZeroFree.Quantitative.RawKernelRegularity31

noncomputable section

open DedekindZetaZeroFree NumberField
open DedekindZetaZeroFree.PrincipalMellinComparison
open DedekindZetaZeroFree.Quantitative.RawFixed DedekindZetaZeroFree.Quantitative.RawFixed.FixedData
open DedekindZetaZeroFree.Quantitative.EulerDomain
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : DedekindZetaZeroFree.Quantitative.FixedData S η)

theorem plus_differentiableAt (u : Frequency D.recipe) (hu : u ≠ principalFrequency D.recipe)
    (s : ℂ) (hs : 0 < s.re) : DifferentiableAt ℂ ((pkg D).plus u) s :=
  ((pkg D).plus_diff u ((pkg D).nonprincipal u hu).1).differentiableAt
    ((RowHeckeBridge.isOpen_re_gt 0).mem_nhds hs)

theorem minus_differentiableAt (u : Frequency D.recipe) (hu : u ≠ principalFrequency D.recipe)
    (s : ℂ) (hs : 0 < s.re) : DifferentiableAt ℂ ((pkg D).minus u) s :=
  ((pkg D).minus_diff u ((pkg D).nonprincipal u hu).2).differentiableAt
    ((RowHeckeBridge.isOpen_re_gt 0).mem_nhds hs)

theorem minus_ne_zero_of_not_isLZero (u : Frequency D.recipe)
    (hu : u ≠ principalFrequency D.recipe) (ξ : ℂ) (hξ : 0 < ξ.re)
    (hz : ¬ DetectorDef.IsLZero (primMinus D u) ξ) : (pkg D).minus u ξ ≠ 0 := by
  rw [RawHeckeIdentification31.minus_eq_hecke_mul_mask D u hu ξ hξ]
  refine mul_ne_zero ?_ (RowHeckeBridge.mask_ne_zero _ _ ((pkg D).deletion_finite u) ξ hξ)
  intro h0
  apply hz
  refine ⟨hξ, (RowHeckeBridge.hecke D.recipe.A (primMinus D u)
    ((pkg D).nonprincipal u hu).2).L, RowHeckeBridge.hecke_analyticOn _ _ _,
    fun z hz1 => RowHeckeBridge.hecke_eq_idealLSeries _ _ _ z hz1, h0⟩

theorem rawKernel_differentiableAt (u : Frequency D.recipe) (hu : u ≠ principalFrequency D.recipe)
    (Z : ℝ) (hZ : 0 < Z) (p : ℂ × ℂ × ℂ) (hp : p ∈ OmegaStar) (hz : 1 / 6 < p.2.2.re)
    (hξ : (pkg D).minus u p.1 ≠ 0) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ × ℂ => rawKernel D u p.1 p.2.1 p.2.2 Z) p := by
  obtain ⟨ξ, w, z⟩ := p
  have hξ0 : 0 < ξ.re := hp.1
  have hw0 : 0 < w.re := hp.2.1
  have hz0 : 0 < z.re := hp.2.2.1
  have hcomp : ∀ (g : ℂ → ℂ) (f : ℂ × ℂ × ℂ → ℂ), DifferentiableAt ℂ f (ξ, w, z) →
      DifferentiableAt ℂ g (f (ξ, w, z)) →
      DifferentiableAt ℂ (fun p => g (f p)) (ξ, w, z) :=
    fun g f hf hg => hg.comp (ξ, w, z) hf
  have hZ0 : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ.ne'
  have hq : 0 < frequencyNorm D.recipe u := by
    rw [← rawFrequency_norm D u]
    exact_mod_cast D.recipe.A.exteriorNorm_pos _
  have hq0 : (frequencyNorm D.recipe u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have a1 : DifferentiableAt ℂ (fun p : ℂ × ℂ × ℂ =>
      (Z : ℂ) ^ (((Scales.xExponent / 2 : ℝ) : ℂ) + p.1 - 1 + (Scales.smoothingExponent : ℂ) * p.2.2 +
        (Scales.yExponent : ℂ) * (p.2.1 - 1))) (ξ, w, z) :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl hZ0)
  have a2 : DifferentiableAt ℂ (fun p : ℂ × ℂ × ℂ => Complex.exp ((p.1 + p.2.2 - 1) ^ 2))
      (ξ, w, z) := DifferentiableAt.cexp (by fun_prop)
  have hMd : DifferentiableAt ℂ D.M z :=
    D.M_differentiableOn.differentiableAt ((RowHeckeBridge.isOpen_re_gt 0).mem_nhds hz0)
  have a3 : DifferentiableAt ℂ (fun p : ℂ × ℂ × ℂ => D.M p.2.2) (ξ, w, z) :=
    hcomp D.M (fun p => p.2.2) (by fun_prop) hMd
  have a4 : DifferentiableAt ℂ (fun p : ℂ × ℂ × ℂ => D.W1Hat p.2.1) (ξ, w, z) :=
    hcomp D.W1Hat (fun p => p.2.1) (by fun_prop)
      ((RowAnalyticContinuation.W1Hat_differentiable D) w)
  have a5 : DifferentiableAt ℂ
      (fun p : ℂ × ℂ × ℂ => (frequencyNorm D.recipe u : ℂ) ^ (-p.2.2)) (ξ, w, z) :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl hq0)
  have hz1 : 6 * z ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    have h6 : (6 * z).re = 6 * z.re := by simp
    rw [h6] at this
    simp at this
    linarith
  have hzeta : DifferentiableAt ℂ D.recipe.L (6 * z) := by
    have hmemz : 6 * z ∈ ({s : ℂ | 0 < s.re} \ {1}) :=
      ⟨by show 0 < (6 * z).re; simp; linarith, hz1⟩
    exact (RightHeckeBounds.zetaSCont_analyticOnNhd D (6 * z) hmemz).differentiableAt
  have e1 : DifferentiableAt ℂ (fun p : ℂ × ℂ × ℂ => D.recipe.L (6 * p.2.2)) (ξ, w, z) :=
    hcomp D.recipe.L (fun p => 6 * p.2.2) (by fun_prop) hzeta
  have e2 : DifferentiableAt ℂ (fun p : ℂ × ℂ × ℂ => (pkg D).plus u p.2.1) (ξ, w, z) :=
    hcomp ((pkg D).plus u) (fun p => p.2.1) (by fun_prop) (plus_differentiableAt D u hu w hw0)
  have e3 : DifferentiableAt ℂ (fun p : ℂ × ℂ × ℂ => (pkg D).minus u p.1) (ξ, w, z) :=
    hcomp ((pkg D).minus u) (fun p => p.1) (by fun_prop) (minus_differentiableAt D u hu ξ hξ0)
  have e4 : DifferentiableAt ℂ (fun p : ℂ × ℂ × ℂ =>
      AllRowEuler.InitialSeparation.correctionProduct D.context (rawFrequency D u)
        p.1 p.2.1 p.2.2) (ξ, w, z) :=
    (RawEulerProduct31.correctionProduct_differentiableOn D (rawFrequency D u)).differentiableAt
      (OmegaStar_isOpen.mem_nhds hp)
  have hrf : DifferentiableAt ℂ (fun p : ℂ × ℂ × ℂ => rawFactor D u p.1 p.2.1 p.2.2) (ξ, w, z) :=
    by
      unfold rawFactor
      simp only [div_eq_mul_inv]
      exact ((e1.mul e2).mul e4).mul (e3.inv hξ)
  unfold rawKernel
  exact (((((a1.mul a2).mul a3).mul a4).mul a5).mul hrf)

theorem rawKernel_continuousAt_heights (u : Frequency D.recipe)
    (hu : u ≠ principalFrequency D.recipe) (Z : ℝ) (hZ : 0 < Z) (x y v : ℝ)
    (hp : ((x : ℂ), (y : ℂ), (v : ℂ)) ∈ OmegaStar) (hv : 1 / 6 < v) (t : ℝ × ℝ × ℝ)
    (hξ : (pkg D).minus u ((x : ℂ) + (t.1 : ℂ) * Complex.I) ≠ 0) :
    ContinuousAt (fun t : ℝ × ℝ × ℝ => rawKernel D u ((x : ℂ) + (t.1 : ℂ) * Complex.I)
      ((y : ℂ) + (t.2.1 : ℂ) * Complex.I) ((v : ℂ) + (t.2.2 : ℂ) * Complex.I) Z) t := by
  have hmem : (((x : ℂ) + (t.1 : ℂ) * Complex.I), ((y : ℂ) + (t.2.1 : ℂ) * Complex.I),
      ((v : ℂ) + (t.2.2 : ℂ) * Complex.I)) ∈ OmegaStar := by
    simpa [OmegaStar] using hp
  have hd := rawKernel_differentiableAt D u hu Z hZ _ hmem (by simpa using hv) hξ
  have hcont : Continuous (fun t : ℝ × ℝ × ℝ => (((x : ℂ) + (t.1 : ℂ) * Complex.I,
      (y : ℂ) + (t.2.1 : ℂ) * Complex.I, (v : ℂ) + (t.2.2 : ℂ) * Complex.I) : ℂ × ℂ × ℂ)) := by
    fun_prop
  exact ContinuousAt.comp
    (f := fun t : ℝ × ℝ × ℝ => (((x : ℂ) + (t.1 : ℂ) * Complex.I,
      (y : ℂ) + (t.2.1 : ℂ) * Complex.I, (v : ℂ) + (t.2.2 : ℂ) * Complex.I) : ℂ × ℂ × ℂ))
    (x := t) hd.continuousAt hcont.continuousAt

theorem minus_ne_zero_of_not_exceptional (ρ U : ℝ) (u : Frequency D.recipe)
    (hu : u ≠ principalFrequency D.recipe) (hU1 : U ≤ frequencyNorm D.recipe u)
    (hU2 : frequencyNorm D.recipe u < 2 * U) (hexc : u ∉ FixedData.rawExceptionalSet D ρ U)
    (ξ : ℂ) (hx : DetectorDef.σ₀ ≤ ξ.re) (hx0 : 0 < ξ.re) (him : |ξ.im| ≤ 4 * U ^ ρ) :
    ¬ (primMinus D u).character.IsPrincipal ∧ (pkg D).minus u ξ ≠ 0 := by
  refine ⟨((pkg D).nonprincipal u hu).2, minus_ne_zero_of_not_isLZero D u hu ξ hx0 ?_⟩
  intro hz
  exact hexc ⟨hu, hU1, hU2, ξ, hz, hx, him⟩

end

end DedekindZetaZeroFree.Quantitative.RawKernelRegularity31

end

-- Begin source: DedekindZetaZeroFree.Moments.Principal.EulerProducts.Poisson.FrequencyLocalBounds
section






namespace DedekindZetaZeroFree.Quantitative.RawEulerLocal31

noncomputable section

open DedekindZetaZeroFree NumberField DedekindZetaZeroFree.Quantitative.EulerDomain
open DedekindZetaZeroFree.AllRowEuler.InitialSeparation

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : FixedData S η)

theorem localCorrection_good_sub_one_le (δ' : ℝ) (hδ' : 0 < δ') :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ (U : RawFrequency D.recipe.A) (pr : LocalFiniteSums.ExteriorPrime D.recipe.A),
        (U.j pr).val = 0 → ∀ p ∈ OmegaStarMargin δ',
          ‖localCorrection D.context U pr p.1 p.2.1 p.2.2 - 1‖ ≤
            C * LocalFiniteSums.Q pr ^ (-1 - δ) :=
  RawEulerGood31.localCorrection_good_sub_one_le D δ' hδ'

theorem localCorrection_bad_sub_one_le (δ' : ℝ) (hδ' : 0 < δ') :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ (U : RawFrequency D.recipe.A) (pr : LocalFiniteSums.ExteriorPrime D.recipe.A),
        (U.j pr).val ≠ 0 → ∀ p ∈ OmegaStarMargin δ',
          ‖localCorrection D.context U pr p.1 p.2.1 p.2.2 - 1‖ ≤
            C * LocalFiniteSums.Q pr ^ (-δ) :=
  RawEulerBad31.localCorrection_bad_sub_one_le D δ' hδ'

theorem localCorrection_bad_sub_one_le_paddedBoxes :
    ∃ C : ℝ, 0 < C ∧
      ∀ (U : RawFrequency D.recipe.A) (pr : LocalFiniteSums.ExteriorPrime D.recipe.A),
        (U.j pr).val ≠ 0 → ∀ p ∈ paddedBoxes,
          ‖localCorrection D.context U pr p.1 p.2.1 p.2.2 - 1‖ ≤
            C * LocalFiniteSums.Q pr ^ (-(1 / 20000 : ℝ)) :=
  RawEulerBad31.localCorrection_bad_sub_one_le_paddedBoxes D

theorem localCorrection_eq_of_ne_zero (U : RawFrequency D.recipe.A)
    (pr : LocalFiniteSums.ExteriorPrime D.recipe.A) (hj : (U.j pr).val ≠ 0) (ξ w z : ℂ) :
    localCorrection D.context U pr ξ w z =
      (1 - CorrectionFactors.V pr z) *
        LocalFiniteSums.f D.context pr (U.j pr) (U.theta D.context pr) ξ w z := by
  rw [localCorrection, if_neg hj, CorrectionFactors.badFactor]

theorem localSeries_hasSumLocallyUniformlyOn (U : RawFrequency D.recipe.A)
    (pr : LocalFiniteSums.ExteriorPrime D.recipe.A) (hj : (U.j pr).val ≠ 0) :
    HasSumLocallyUniformlyOn
      (fun (i : Fin 2 × ℕ × ℕ × ℕ) (p : Coordinates) =>
        LocalFiniteSums.seriesTerm D.context pr (U.j pr) (U.theta D.context pr)
          i.1 i.2.1 i.2.2.1 i.2.2.2 p.1 p.2.1 p.2.2)
      (fun p : Coordinates =>
        LocalFiniteSums.f D.context pr (U.j pr) (U.theta D.context pr) p.1 p.2.1 p.2.2)
      OmegaStar :=
  RawEulerBad31.localSeries_hasSumLocallyUniformlyOn D U pr hj

theorem localCorrection_differentiableOn (U : RawFrequency D.recipe.A)
    (pr : LocalFiniteSums.ExteriorPrime D.recipe.A) (hj : (U.j pr).val ≠ 0) :
    DifferentiableOn ℂ
      (fun p : Coordinates => localCorrection D.context U pr p.1 p.2.1 p.2.2) OmegaStar :=
  RawEulerProduct31.localCorrection_differentiableOn D U pr

def rawQ (U : RawFrequency D.recipe.A) : ℝ := D.recipe.A.exteriorNorm U.ideal

theorem correctionProduct_subpower (δ : ℝ) (hδ : 0 < δ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : RawFrequency D.recipe.A), ∀ p ∈ OmegaStarMargin δ,
      Multipliable (fun pr : LocalFiniteSums.ExteriorPrime D.recipe.A =>
        localCorrection D.context U pr p.1 p.2.1 p.2.2) ∧
      ‖correctionProduct D.context U p.1 p.2.1 p.2.2‖ ≤ C * rawQ D U ^ ε := by
  obtain ⟨C, hC, h⟩ := RawEulerProduct31.correctionProduct_subpower D δ hδ ε hε
  exact ⟨C, hC, fun U p hp => h U p hp⟩

theorem correctionProduct_subpower_of_subset (T : Set Coordinates) (δ : ℝ) (hδ : 0 < δ)
    (hT : T ⊆ OmegaStarMargin δ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : RawFrequency D.recipe.A), ∀ p ∈ T,
      Multipliable (fun pr : LocalFiniteSums.ExteriorPrime D.recipe.A =>
        localCorrection D.context U pr p.1 p.2.1 p.2.2) ∧
      ‖correctionProduct D.context U p.1 p.2.1 p.2.2‖ ≤ C * rawQ D U ^ ε := by
  obtain ⟨C, hC, h⟩ := correctionProduct_subpower D δ hδ ε hε
  exact ⟨C, hC, fun U p hp => h U p (hT hp)⟩

theorem correctionProduct_subpower_paddedBoxes (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : RawFrequency D.recipe.A), ∀ p ∈ paddedBoxes,
      Multipliable (fun pr : LocalFiniteSums.ExteriorPrime D.recipe.A =>
        localCorrection D.context U pr p.1 p.2.1 p.2.2) ∧
      ‖correctionProduct D.context U p.1 p.2.1 p.2.2‖ ≤ C * rawQ D U ^ ε := by
  obtain ⟨δ, hδ, hsub⟩ := paddedBoxes_subset_OmegaStarMargin
  exact correctionProduct_subpower_of_subset D paddedBoxes δ hδ hsub ε hε

theorem correctionProduct_subpower_boxes (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : RawFrequency D.recipe.A), ∀ p ∈ boxes,
      Multipliable (fun pr : LocalFiniteSums.ExteriorPrime D.recipe.A =>
        localCorrection D.context U pr p.1 p.2.1 p.2.2) ∧
      ‖correctionProduct D.context U p.1 p.2.1 p.2.2‖ ≤ C * rawQ D U ^ ε := by
  obtain ⟨C, hC, h⟩ := correctionProduct_subpower_paddedBoxes D ε hε
  exact ⟨C, hC, fun U p hp => h U p (boxes_subset_paddedBoxes hp)⟩

end

end DedekindZetaZeroFree.Quantitative.RawEulerLocal31

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.AllFrequencies.LowZControls
section










namespace DedekindZetaZeroFree.Quantitative.RawLowZControls31

noncomputable section

open DedekindZetaZeroFree NumberField MeasureTheory Set Filter Complex
open DedekindZetaZeroFree.PrincipalMellinComparison
open DedekindZetaZeroFree.Quantitative.RawFixed DedekindZetaZeroFree.Quantitative.RawFixed.FixedData
open scoped Classical Topology

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : DedekindZetaZeroFree.Quantitative.FixedData S η)

theorem z₀_eq' : Scales.zLine = 2 / 5 := rfl

theorem y₀_eq' : Scales.wLine = 3 / 25 := rfl

theorem pad_eq' : EulerDomain.pad = 1 / 1000000 := rfl

theorem mem_margin_z (ξ w z : ℂ) (hξ : ξ.re = 4) (hw : Scales.wLine ≤ w.re ∧ w.re ≤ 4)
    (hz : 2 / 5 ≤ z.re ∧ z.re ≤ 2) :
    (ξ, w, z) ∈ EulerDomain.OmegaStarMargin (1 / 20) := by
  obtain ⟨hw1, hw2⟩ := hw
  obtain ⟨hz1, hz2⟩ := hz
  rw [y₀_eq'] at hw1
  simp only [EulerDomain.OmegaStarMargin, Set.mem_setOf_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem mem_omega_strip (ξ w z : ℂ) (hξ : ξ.re = 4) (hw : Scales.wLine ≤ w.re ∧ w.re ≤ 4)
    (hz : Scales.zLine - EulerDomain.pad / 2 < z.re ∧ z.re < 3) :
    (ξ, w, z) ∈ EulerDomain.OmegaStar := by
  obtain ⟨hw1, hw2⟩ := hw
  obtain ⟨hz1, hz2⟩ := hz
  rw [y₀_eq'] at hw1
  rw [z₀_eq', pad_eq'] at hz1
  simp only [EulerDomain.OmegaStar, Set.mem_setOf_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem rawKernel_differentiableOn_z (u : Frequency D.recipe)
    (hu : u ≠ principalFrequency D.recipe) (Z : ℝ) (hZ : 0 < Z) (ξ w : ℂ) (hξ : ξ.re = 4)
    (hw : Scales.wLine ≤ w.re ∧ w.re ≤ 4) :
    DifferentiableOn ℂ (fun z : ℂ => rawKernel D u ξ w z Z)
      {z : ℂ | Scales.zLine - EulerDomain.pad / 2 < z.re ∧ z.re < 3} := by
  intro z hz
  by_cases hm : (pkg D).minus u ξ = 0
  · have : (fun z : ℂ => rawKernel D u ξ w z Z) = fun _ => 0 := by
      funext z
      simp [rawKernel, rawFactor, hm]
    rw [this]
    exact differentiableWithinAt_const 0
  · have hmem := mem_omega_strip ξ w z hξ hw hz
    have hz6 : 1 / 6 < (ξ, w, z).2.2.re := by
      have h1 : Scales.zLine - EulerDomain.pad / 2 < z.re := hz.1
      rw [z₀_eq', pad_eq'] at h1
      show 1 / 6 < z.re
      linarith
    have h := RawKernelRegularity31.rawKernel_differentiableAt D u hu Z hZ (ξ, w, z) hmem hz6 hm
    have hc : DifferentiableAt ℂ (fun z : ℂ => ((ξ, w, z) : ℂ × ℂ × ℂ)) z := by fun_prop
    exact (h.comp z hc).differentiableWithinAt

theorem norm_cpow_Z_le (Z : ℝ) (hZ : 0 < Z) (c : ℂ) (A : ℝ) (hA : |c.re| ≤ A) :
    ‖(Z : ℂ) ^ c‖ ≤ Real.exp (|Real.log Z| * A) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hZ, Real.rpow_def_of_pos hZ]
  apply Real.exp_le_exp.mpr
  have h1 := le_abs_self (Real.log Z * c.re)
  rw [abs_mul] at h1
  have h2 : |Real.log Z| * |c.re| ≤ |Real.log Z| * A :=
    mul_le_mul_of_nonneg_left hA (abs_nonneg _)
  linarith

theorem norm_exp_sq_le (ξ z : ℂ) (hξ : ξ.re = 4) (hz : 2 / 5 ≤ z.re ∧ z.re ≤ 2) :
    ‖Complex.exp ((ξ + z - 1) ^ 2)‖ ≤ Real.exp 25 := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have e : ((ξ + z - 1) ^ 2).re = (ξ.re + z.re - 1) * (ξ.re + z.re - 1) -
      (ξ.im + z.im) * (ξ.im + z.im) := by
    simp only [pow_two, Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.add_im,
      Complex.sub_im, Complex.one_re, Complex.one_im] <;> ring
  rw [e, hξ]
  nlinarith [mul_self_nonneg (ξ.im + z.im), mul_nonneg (sub_nonneg.2 hz.2)
    (by linarith [hz.1] : (0 : ℝ) ≤ 8 + z.re)]

theorem kernel_norm_le_M (u : Frequency D.recipe) (hu : u ≠ principalFrequency D.recipe)
    (Z : ℝ) (hZ : 0 < Z) (ξ w : ℂ) (hξ : ξ.re = 4) (hw : Scales.wLine ≤ w.re ∧ w.re ≤ 4) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, 2 / 5 ≤ z.re → z.re ≤ 2 →
      ‖rawKernel D u ξ w z Z‖ ≤ K * ‖D.M z‖ := by
  obtain ⟨CL, hCL0, hCL⟩ := RawRightHecke31.recipe_L_right D (2 / 5) (by norm_num)
  obtain ⟨CP, hCP0, hCP⟩ := RawEulerLocal31.correctionProduct_subpower D (1 / 20) (by norm_num)
    (1 / 2) (by norm_num)
  obtain ⟨X, hX0, hX⟩ : ∃ X : ℝ, 0 ≤ X ∧ ∀ z : ℂ, 2 / 5 ≤ z.re → z.re ≤ 2 →
      ‖AllRowEuler.InitialSeparation.correctionProduct D.context (rawFrequency D u) ξ w z‖ ≤ X :=
    ⟨|CP * RawEulerLocal31.rawQ D (rawFrequency D u) ^ (1 / 2 : ℝ)|, abs_nonneg _,
      fun z hz1 hz2 => le_trans (hCP _ _ (mem_margin_z ξ w z hξ hw ⟨hz1, hz2⟩)).2 (le_abs_self _)⟩

  obtain ⟨E1, hE10, hE1⟩ : ∃ E1 : ℝ, 0 ≤ E1 ∧ ∀ z : ℂ, 2 / 5 ≤ z.re → z.re ≤ 2 →
      ‖(Z : ℂ) ^ (((Scales.xExponent / 2 : ℝ) : ℂ) + ξ - 1 + (Scales.smoothingExponent : ℂ) * z +
        (Scales.yExponent : ℂ) * (w - 1))‖ ≤ E1 := by
    refine ⟨Real.exp (|Real.log Z| * (|Scales.xExponent / 2 + ξ.re - 1 + Scales.yExponent * (w.re - 1)| +
      |Scales.smoothingExponent| * 2)), Real.exp_nonneg _, fun z hz1 hz2 => ?_⟩
    apply norm_cpow_Z_le Z hZ
    have hre : (((Scales.xExponent / 2 : ℝ) : ℂ) + ξ - 1 + (Scales.smoothingExponent : ℂ) * z +
        (Scales.yExponent : ℂ) * (w - 1)).re =
        (Scales.xExponent / 2 + ξ.re - 1 + Scales.yExponent * (w.re - 1)) + Scales.smoothingExponent * z.re := by
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_re, Complex.one_im]
      ring
    rw [hre]
    have hhz : |Scales.smoothingExponent * z.re| ≤ |Scales.smoothingExponent| * 2 := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (by rw [abs_le]; constructor <;> linarith) (abs_nonneg _)
    have hk := abs_le.mp hhz
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (Scales.xExponent / 2 + ξ.re - 1 + Scales.yExponent * (w.re - 1))]
    · linarith [le_abs_self (Scales.xExponent / 2 + ξ.re - 1 + Scales.yExponent * (w.re - 1))]
  have hqb : ∀ z : ℂ, 0 ≤ z.re → ‖((frequencyNorm D.recipe u : ℝ) : ℂ) ^ (-z)‖ ≤ 1 := by
    intro z hz
    rw [Complex.norm_cpow_eq_rpow_re_of_pos
      (lt_of_lt_of_le one_pos (RawFrequencyCount.one_le_frequencyNorm D.recipe u))]
    apply Real.rpow_le_one_of_one_le_of_nonpos
      (RawFrequencyCount.one_le_frequencyNorm D.recipe u)
    rw [Complex.neg_re]
    linarith
  have hE2 : 0 ≤ Real.exp 25 := Real.exp_nonneg _
  refine ⟨E1 * Real.exp 25 * ‖D.W1Hat w‖ * (CL * ‖(pkg D).plus u w‖ * X / ‖(pkg D).minus u ξ‖),
    ?_, ?_⟩
  · apply mul_nonneg (mul_nonneg (mul_nonneg hE10 hE2) (norm_nonneg _))
    exact div_nonneg (mul_nonneg (mul_nonneg hCL0.le (norm_nonneg _)) hX0) (norm_nonneg _)
  · intro z hz1 hz2
    have hmain : ‖rawKernel D u ξ w z Z‖ ≤ E1 * Real.exp 25 * ‖D.M z‖ * ‖D.W1Hat w‖ * 1 *
        (CL * ‖(pkg D).plus u w‖ * X / ‖(pkg D).minus u ξ‖) := by
      have hL := (hCL z (by linarith)).2.1
      have hA := hE1 z hz1 hz2
      have hB := norm_exp_sq_le ξ z hξ ⟨hz1, hz2⟩
      have hQ := hqb z (by linarith)
      have hXz := hX z hz1 hz2
      unfold rawKernel rawFactor
      simp only [norm_mul, norm_div]
      gcongr
    calc _ ≤ _ := hmain
      _ = _ := by ring

theorem M_decay_all (B : ℝ) (hB : 0 < B) :
    ∃ CM : ℝ, ∀ x : ℝ, 2 / 5 ≤ x → x ≤ 2 → ∀ y : ℝ,
      ‖D.M ((x : ℂ) + (y : ℂ) * I)‖ ≤ CM * (1 + |y|) ^ (-B) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, B ≤ n := ⟨⌈B⌉₊, Nat.le_ceil B⟩
  obtain ⟨CM, hCM⟩ := D.M_vertical_decay (2 / 5) 2 (by norm_num) (by norm_num) n
  refine ⟨|CM|, fun x hx1 hx2 y => ?_⟩
  have hre : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
  have him : ((x : ℂ) + (y : ℂ) * I).im = y := by simp
  have hM := hCM ((x : ℂ) + (y : ℂ) * I) (by rw [hre]; exact hx1) (by rw [hre]; exact hx2)
  rw [him] at hM
  set t : ℝ := 1 + |y| with ht
  have ht1 : 1 ≤ t := by rw [ht]; linarith [abs_nonneg y]
  have ht0 : 0 < t := by linarith
  have htn : 0 < t ^ n := pow_pos ht0 n
  have h1 : ‖D.M ((x : ℂ) + (y : ℂ) * I)‖ ≤ |CM| * (t ^ n)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ htn]
    nlinarith [le_abs_self CM]
  have h2 : (t ^ n)⁻¹ ≤ t ^ (-B) := by
    rw [Real.rpow_neg ht0.le]
    apply inv_anti₀ (Real.rpow_pos_of_pos ht0 B)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht1 hn
  calc _ ≤ |CM| * (t ^ n)⁻¹ := h1
    _ ≤ |CM| * t ^ (-B) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)

theorem kernel_decay_all (u : Frequency D.recipe) (hu : u ≠ principalFrequency D.recipe)
    (Z : ℝ) (hZ : 0 < Z) (ξ w : ℂ) (hξ : ξ.re = 4) (hw : Scales.wLine ≤ w.re ∧ w.re ≤ 4)
    (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, ∀ x : ℝ, 2 / 5 ≤ x → x ≤ 2 → ∀ y : ℝ,
      ‖rawKernel D u ξ w ((x : ℂ) + (y : ℂ) * I) Z‖ ≤ C * (1 + |y|) ^ (-B) := by
  obtain ⟨K, hK0, hK⟩ := kernel_norm_le_M D u hu Z hZ ξ w hξ hw
  obtain ⟨CM, hCM⟩ := M_decay_all D B hB
  refine ⟨K * CM, fun x hx1 hx2 y => ?_⟩
  have hre : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
  have h1 := hK ((x : ℂ) + (y : ℂ) * I) (by rw [hre]; exact hx1) (by rw [hre]; exact hx2)
  calc _ ≤ K * ‖D.M ((x : ℂ) + (y : ℂ) * I)‖ := h1
    _ ≤ K * (CM * (1 + |y|) ^ (-B)) := mul_le_mul_of_nonneg_left (hCM x hx1 hx2 y) hK0
    _ = _ := by ring

theorem rawKernel_decayOn_z (u : Frequency D.recipe) (hu : u ≠ principalFrequency D.recipe)
    (Z : ℝ) (hZ : 0 < Z) (ξ w : ℂ) (hξ : ξ.re = 4) (hw : Scales.wLine ≤ w.re ∧ w.re ≤ 4) :
    LowRowXiControls.DecayOn (fun z : ℂ => rawKernel D u ξ w z Z) Scales.zLine 2 := by
  intro B hB
  obtain ⟨C, hC⟩ := kernel_decay_all D u hu Z hZ ξ w hξ hw B hB
  refine ⟨C, 0, fun x hx y _ => ?_⟩
  have hx1 : 2 / 5 ≤ x := by
    have := hx.1
    rw [z₀_eq'] at this
    exact this
  exact hC x hx1 hx.2 y

theorem rawKernel_integrable_zline (u : Frequency D.recipe)
    (hu : u ≠ principalFrequency D.recipe) (Z : ℝ) (hZ : 0 < Z) (ξ w : ℂ) (hξ : ξ.re = 4)
    (hw : Scales.wLine ≤ w.re ∧ w.re ≤ 4) (v : ℝ) (hv : v ∈ Icc Scales.zLine 2) :
    Integrable (fun t : ℝ => rawKernel D u ξ w ((v : ℂ) + (t : ℂ) * I) Z) := by
  have hdiff := rawKernel_differentiableOn_z D u hu Z hZ ξ w hξ hw
  have hcont : Continuous (fun t : ℝ => ((v : ℂ) + (t : ℂ) * I)) := by fun_prop
  have hv1 : 2 / 5 ≤ v := by
    have := hv.1
    rw [z₀_eq'] at this
    exact this
  have hv2 : v ≤ 2 := hv.2
  have hmaps : ∀ t : ℝ, ((v : ℂ) + (t : ℂ) * I) ∈
      {z : ℂ | Scales.zLine - EulerDomain.pad / 2 < z.re ∧ z.re < 3} := by
    intro t
    have hre : ((v : ℂ) + (t : ℂ) * I).re = v := by simp
    show Scales.zLine - EulerDomain.pad / 2 < ((v : ℂ) + (t : ℂ) * I).re ∧
      ((v : ℂ) + (t : ℂ) * I).re < 3
    rw [hre, z₀_eq', pad_eq']
    constructor <;> linarith
  have hcontf : Continuous (fun t : ℝ => rawKernel D u ξ w ((v : ℂ) + (t : ℂ) * I) Z) :=
    hdiff.continuousOn.comp_continuous hcont hmaps
  have hint : Integrable (fun t : ℝ => (1 + |t|) ^ (-(2 : ℝ))) := by
    have := integrable_one_add_norm (μ := MeasureTheory.volume) (E := ℝ) (r := 2)
      (by norm_num)
    simpa [Real.norm_eq_abs] using this
  obtain ⟨C, hC⟩ := kernel_decay_all D u hu Z hZ ξ w hξ hw 2 (by norm_num)
  refine Integrable.mono' (hint.const_mul C) hcontf.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun t => ?_)
  exact hC v hv1 hv2 t

theorem Iz_z_shift (u : Frequency D.recipe) (hu : u ≠ principalFrequency D.recipe)
    (Z : ℝ) (hZ : 0 < Z) (ξ w : ℂ) (hξ : ξ.re = 4) (hw : Scales.wLine ≤ w.re ∧ w.re ≤ 4) :
    Iz D u ξ w 2 Z = Iz D u ξ w Scales.zLine Z := by
  unfold Iz
  refine LowRowXiControls.verticalIntegral_eq_of_decayOn (by norm_num [Scales.zLine]) ?_
    (rawKernel_decayOn_z D u hu Z hZ ξ w hξ hw)
  refine (rawKernel_differentiableOn_z D u hu Z hZ ξ w hξ hw).mono ?_
  intro z hz
  refine ⟨?_, ?_⟩
  · have := hz.1
    unfold EulerDomain.pad
    linarith
  · have := hz.2
    linarith

end

end DedekindZetaZeroFree.Quantitative.RawLowZControls31

end

-- Begin source: DedekindZetaZeroFree.Moments.Probes.Poisson.AllFrequencies.LowXiControls
section









namespace DedekindZetaZeroFree.Quantitative.RawLowXiControls31

noncomputable section

open DedekindZetaZeroFree NumberField MeasureTheory Set Filter Complex
open DedekindZetaZeroFree.PrincipalMellinComparison
open DedekindZetaZeroFree.Quantitative.RawFixed DedekindZetaZeroFree.Quantitative.RawFixed.FixedData
open scoped Classical Topology

variable {F : Type} [Field F] [NumberField F]
variable {S : SArithmeticData F} {η : RayClassCharacter F S.modulus}
variable (D : DedekindZetaZeroFree.Quantitative.FixedData S η)

private theorem z₀_pos' : 0 < Scales.zLine := by unfold Scales.zLine; norm_num

private theorem xg_pad_le (ξ : ℂ) (hξ : 1 + Scales.contourOffset / 2 ≤ ξ.re) :
    Scales.goodLine - EulerDomain.pad ≤ ξ.re := by
  have e1 : Scales.goodLine = 8801 / 10000 := rfl
  have e2 : EulerDomain.pad = 1 / 1000000 := rfl
  have e3 : Scales.contourOffset = 1 / 10000000 := rfl
  linarith

private theorem x1_ge (ξ : ℂ) (h : Scales.rightLine ≤ ξ.re) : 1 + Scales.contourOffset / 2 ≤ ξ.re := by
  have e1 : Scales.rightLine = 1 + Scales.contourOffset := rfl
  have e3 : Scales.contourOffset = 1 / 10000000 := rfl
  linarith

private theorem minus_ne (u : Frequency D.recipe) (ξ : ℂ) (hξ : 1 + Scales.contourOffset / 2 ≤ ξ.re) :
    (pkg D).minus u ξ ≠ 0 := by
  obtain ⟨C, hC, h⟩ := RawRightHecke31.minus_right D (1 + Scales.contourOffset / 2)
    (by unfold Scales.contourOffset; norm_num)
  exact (h u ξ hξ).1

private theorem rawKernel_norm_eq_gen (u : Frequency D.recipe)
    (hq : 0 < frequencyNorm D.recipe u) (ξ w z : ℂ) (Z : ℝ) (hZ : 0 < Z) :
    ‖rawKernel D u ξ w z Z‖ =
      Z ^ (Scales.xExponent / 2 + ξ.re - 1 + Scales.smoothingExponent * z.re + Scales.yExponent * (w.re - 1)) *
        frequencyNorm D.recipe u ^ (-z.re) *
        ‖Complex.exp ((ξ + z - 1) ^ 2) * D.M z * D.W1Hat w‖ * ‖rawFactor D u ξ w z‖ := by
  have hfac : ‖rawKernel D u ξ w z Z‖ =
      ‖(Z : ℂ) ^ (((Scales.xExponent / 2 : ℝ) : ℂ) + ξ - 1 + (Scales.smoothingExponent : ℂ) * z +
          (Scales.yExponent : ℂ) * (w - 1))‖ *
        ‖Complex.exp ((ξ + z - 1) ^ 2) * D.M z * D.W1Hat w‖ *
        ‖(frequencyNorm D.recipe u : ℂ) ^ (-z)‖ * ‖rawFactor D u ξ w z‖ := by
    unfold rawKernel
    simp only [norm_mul]
    first | done | ring
  have e1 : ((((Scales.xExponent / 2 : ℝ) : ℂ) + ξ - 1 + (Scales.smoothingExponent : ℂ) * z +
      (Scales.yExponent : ℂ) * (w - 1))).re =
      Scales.xExponent / 2 + ξ.re - 1 + Scales.smoothingExponent * z.re + Scales.yExponent * (w.re - 1) := by
    first
      | (simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.one_re, Complex.sub_im, Complex.one_im]; done)
      | (simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.one_re, Complex.sub_im, Complex.one_im]; ring)
      | (simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.one_re, Complex.sub_im, Complex.one_im, zero_mul,
          mul_zero, sub_zero, add_zero, zero_add]; done)
      | (simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.one_re, Complex.sub_im, Complex.one_im, zero_mul,
          mul_zero, sub_zero, add_zero, zero_add]; ring)
      | (simp; done)
      | (simp; ring)
  rw [hfac, Complex.norm_cpow_eq_rpow_re_of_pos hZ, Complex.norm_cpow_eq_rpow_re_of_pos hq, e1,
    Complex.neg_re]
  ring

private theorem rawKernel_norm_eq (u : Frequency D.recipe) (hq : 0 < frequencyNorm D.recipe u)
    (ξ : ℂ) (v y : ℝ) (p : ℝ × ℝ) (Z : ℝ) (hZ : 0 < Z) :
    ‖rawKernel D u ξ ((y : ℂ) + (p.2 : ℂ) * Complex.I) ((v : ℂ) + (p.1 : ℂ) * Complex.I) Z‖ =
      Z ^ (Scales.xExponent / 2 + ξ.re - 1 + Scales.smoothingExponent * v + Scales.yExponent * (y - 1)) *
        frequencyNorm D.recipe u ^ (-v) * WeightConvolution.weightModulus D ξ v y p *
        ‖rawFactor D u ξ ((y : ℂ) + (p.2 : ℂ) * Complex.I) ((v : ℂ) + (p.1 : ℂ) * Complex.I)‖ := by
  have hwre : ((y : ℂ) + (p.2 : ℂ) * Complex.I).re = y := by simp
  have hzre : ((v : ℂ) + (p.1 : ℂ) * Complex.I).re = v := by simp
  rw [rawKernel_norm_eq_gen D u hq ξ _ _ Z hZ, hwre, hzre]
  first | done | rfl

theorem rawKernel_weight_bound (u : Frequency D.recipe) (hu : u ≠ principalFrequency D.recipe)
    (Z : ℝ) (hZ : 0 < Z) :
    ∃ (C k : ℝ), 0 ≤ C ∧ 0 ≤ k ∧ ∀ ξ : ℂ, 1 + Scales.contourOffset / 2 ≤ ξ.re → ξ.re ≤ 5 →
      ∀ s t : ℝ,
        ‖rawKernel D u ξ ((Scales.wLine : ℂ) + (t : ℂ) * I) ((Scales.zLine : ℂ) + (s : ℂ) * I) Z‖ ≤
          C * WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine (s, t) *
            (2 + |s| + |t| + |ξ.im|) ^ k := by
  have hq : 0 < frequencyNorm D.recipe u := by
    rw [← rawFrequency_norm D u]
    exact_mod_cast D.recipe.A.exteriorNorm_pos _
  have hy0 : Scales.wLine = 3 / 25 := rfl
  have hpad0 : EulerDomain.pad = 1 / 1000000 := rfl
  have hδ : Scales.contourOffset = 1 / 10000000 := rfl
  have hxg : Scales.goodLine = 8801 / 10000 := rfl
  have hz0 : Scales.zLine = 2 / 5 := rfl
  obtain ⟨A, C2, hA, hC2, h2⟩ := RawSharpConvexity31.plus_strip_growth D u hu
  obtain ⟨C1, hC1, h1⟩ := RawRightHecke31.recipe_L_right D Scales.zLine (by rw [hz0]; norm_num)
  obtain ⟨C3, hC3, h3⟩ := RawEulerProduct31.correctionProduct_subpower_boxes D 1 one_pos
  obtain ⟨C4, hC4, h4⟩ := RawRightHecke31.minus_right D (1 + Scales.contourOffset / 2)
    (by rw [hδ]; norm_num)
  have hb : ∀ ξ w z : ℂ, Scales.goodLine ≤ ξ.re → Scales.wLine ≤ w.re → Scales.zLine ≤ z.re →
      ((ξ, w, z) : ℂ × ℂ × ℂ) ∈ EulerDomain.boxes := by
    intro ξ w z a b c
    refine Or.inl (Or.inl ?_)
    exact ⟨a, b, c⟩
  obtain ⟨R3, hR3pos, hR3⟩ : ∃ R3 : ℝ, 0 ≤ R3 ∧ ∀ ξ w z : ℂ, Scales.goodLine ≤ ξ.re →
      Scales.wLine ≤ w.re → Scales.zLine ≤ z.re →
      ‖AllRowEuler.InitialSeparation.correctionProduct D.context (rawFrequency D u) ξ w z‖ ≤ R3 :=
    ⟨max _ 0, le_max_right _ _, fun ξ w z a b c =>
      le_trans (h3 (rawFrequency D u) (ξ, w, z) (hb ξ w z a b c)).2 (le_max_left _ _)⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = |Scales.xExponent / 2| + 5 + |Scales.smoothingExponent * Scales.zLine| +
      |Scales.yExponent * (Scales.wLine - 1)| + 1 := ⟨_, rfl⟩
  obtain ⟨Zm, hZm⟩ : ∃ Zm : ℝ, Zm = Real.exp (|Real.log Z| * M) := ⟨_, rfl⟩
  obtain ⟨Cc, hCc⟩ : ∃ Cc : ℝ,
      Cc = Zm * frequencyNorm D.recipe u ^ (-Scales.zLine) * (C1 * C2 * R3 * C4) := ⟨_, rfl⟩
  have hZm0 : 0 ≤ Zm := by rw [hZm]; exact (Real.exp_pos _).le
  have hqz : 0 ≤ frequencyNorm D.recipe u ^ (-Scales.zLine) := Real.rpow_nonneg hq.le _
  have hK0 : 0 ≤ C1 * C2 * R3 * C4 := by positivity
  have hCc0 : 0 ≤ Cc := by
    rw [hCc]
    exact mul_nonneg (mul_nonneg hZm0 hqz) hK0
  have hrow : ∀ ξ w z : ℂ, 1 + Scales.contourOffset / 2 ≤ ξ.re → w.re = Scales.wLine → z.re = Scales.zLine →
      ‖rawFactor D u ξ w z‖ ≤ (C1 * C2 * R3 * C4) * (2 + |w.im|) ^ A := by
    intro ξ w z hξ hw hz
    have a1 := (h1 z hz.ge).2.1
    have a2 := h2 w (by rw [hw, hy0, hpad0]; norm_num) (by rw [hw, hy0, hpad0]; norm_num)
    have a3 := hR3 ξ w z (by linarith) hw.ge hz.ge
    have a4 := (h4 u ξ hξ).2.2
    have hp : 0 ≤ (2 + |w.im|) ^ A := by positivity
    unfold rawFactor
    simp only [div_eq_mul_inv, norm_mul]
    calc _ ≤ C1 * (C2 * (2 + |w.im|) ^ A) * R3 * C4 := by gcongr
      _ = _ := by ring
  have hbd : ∀ ξ : ℂ, 1 + Scales.contourOffset / 2 ≤ ξ.re → ξ.re ≤ 5 → ∀ p : ℝ × ℝ,
      ‖rawKernel D u ξ ((Scales.wLine : ℂ) + (p.2 : ℂ) * Complex.I)
        ((Scales.zLine : ℂ) + (p.1 : ℂ) * Complex.I) Z‖ ≤
        Cc * WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p *
          (2 + |p.1| + |p.2| + |ξ.im|) ^ (max A 0) := by
    intro ξ hξ hξ5 p
    have hwre : ((Scales.wLine : ℂ) + (p.2 : ℂ) * Complex.I).re = Scales.wLine := by simp
    have hzre : ((Scales.zLine : ℂ) + (p.1 : ℂ) * Complex.I).re = Scales.zLine := by simp
    have hwim : ((Scales.wLine : ℂ) + (p.2 : ℂ) * Complex.I).im = p.2 := by simp
    have hnw : 0 ≤ WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p := norm_nonneg _
    have hrow' := hrow ξ _ _ hξ hwre hzre
    rw [hwim] at hrow'
    rw [rawKernel_norm_eq D u hq ξ Scales.zLine Scales.wLine p Z hZ]
    have hZe : Z ^ (Scales.xExponent / 2 + ξ.re - 1 + Scales.smoothingExponent * Scales.zLine + Scales.yExponent * (Scales.wLine - 1))
        ≤ Zm := by
      rw [Real.rpow_def_of_pos hZ, hZm]
      apply Real.exp_le_exp.mpr
      have habs := le_abs_self (Real.log Z)
      have hnn := abs_nonneg (Real.log Z)
      have b1 := le_abs_self (Scales.xExponent / 2)
      have b2 := neg_abs_le (Scales.xExponent / 2)
      have b3 := le_abs_self (Scales.smoothingExponent * Scales.zLine)
      have b4 := neg_abs_le (Scales.smoothingExponent * Scales.zLine)
      have b5 := le_abs_self (Scales.yExponent * (Scales.wLine - 1))
      have b6 := neg_abs_le (Scales.yExponent * (Scales.wLine - 1))
      have hx0 : 0 ≤ ξ.re := by linarith
      have hxm : -1 ≤ ξ.re - 1 := by linarith
      have hE : |Scales.xExponent / 2 + ξ.re - 1 + Scales.smoothingExponent * Scales.zLine + Scales.yExponent * (Scales.wLine - 1)|
          ≤ M := by
        rw [abs_le]; constructor <;> (rw [hM]; linarith)
      calc Real.log Z * _ ≤ |Real.log Z * (Scales.xExponent / 2 + ξ.re - 1 + Scales.smoothingExponent * Scales.zLine +
              Scales.yExponent * (Scales.wLine - 1))| := le_abs_self _
        _ = |Real.log Z| * |_| := abs_mul _ _
        _ ≤ |Real.log Z| * M := mul_le_mul_of_nonneg_left hE hnn
    have hpow1 : (2 + |p.2|) ^ A ≤ (2 + |p.1| + |p.2| + |ξ.im|) ^ (max A 0) := by
      calc (2 + |p.2|) ^ A ≤ (2 + |p.2|) ^ (max A 0) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg p.2]) (le_max_left _ _)
        _ ≤ _ := Real.rpow_le_rpow (by linarith [abs_nonneg p.2]) (by
              linarith [abs_nonneg p.1, abs_nonneg ξ.im]) (le_max_right _ _)
    have hpos : 0 ≤ (2 + |p.2|) ^ A := by positivity
    calc _ ≤ Zm * frequencyNorm D.recipe u ^ (-Scales.zLine) *
          WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p *
            ((C1 * C2 * R3 * C4) * (2 + |p.2|) ^ A) := by
          gcongr
      _ ≤ Zm * frequencyNorm D.recipe u ^ (-Scales.zLine) *
          WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p *
            ((C1 * C2 * R3 * C4) * (2 + |p.1| + |p.2| + |ξ.im|) ^ (max A 0)) := by
          gcongr
      _ = _ := by rw [hCc]; ring
  exact ⟨Cc, max A 0, hCc0, le_max_right _ _, fun ξ h1 h5 s t => hbd ξ h1 h5 (s, t)⟩

private theorem rawKernel_diffAt_xi (u : Frequency D.recipe) (hu : u ≠ principalFrequency D.recipe)
    (Z : ℝ) (hZ : 0 < Z) (ξ : ℂ) (hξ : 1 + Scales.contourOffset / 2 ≤ ξ.re) (w z : ℂ)
    (hw : w.re = Scales.wLine) (hz : z.re = Scales.zLine) :
    DifferentiableAt ℂ (fun x : ℂ => rawKernel D u x w z Z) ξ := by
  have h := RawKernelRegularity31.rawKernel_differentiableAt D u hu Z hZ (ξ, w, z)
    (RowAnalyticContinuation.mem_OmegaStar_of_re ξ w z (xg_pad_le ξ hξ) hw hz)
    (by
      show (1 / 6 : ℝ) < z.re
      rw [hz]; unfold Scales.zLine; norm_num)
    (minus_ne D u ξ hξ)
  have hc : DifferentiableAt ℂ (fun x : ℂ => ((x, w, z) : ℂ × ℂ × ℂ)) ξ := by fun_prop
  exact h.comp ξ hc

private theorem rawKernel_continuous_heights (u : Frequency D.recipe)
    (hu : u ≠ principalFrequency D.recipe) (Z : ℝ) (hZ : 0 < Z) (ξ : ℂ)
    (hξ : 1 + Scales.contourOffset / 2 ≤ ξ.re) :
    Continuous (fun p : ℝ × ℝ => rawKernel D u ξ ((Scales.wLine : ℂ) + (p.2 : ℂ) * Complex.I)
      ((Scales.zLine : ℂ) + (p.1 : ℂ) * Complex.I) Z) := by
  have hdiff : ∀ s t : ℝ, DifferentiableAt ℂ
      (fun p : ℂ × ℂ × ℂ => rawKernel D u p.1 p.2.1 p.2.2 Z)
      (ξ, (Scales.wLine : ℂ) + (s : ℂ) * Complex.I, (Scales.zLine : ℂ) + (t : ℂ) * Complex.I) := by
    intro s t
    have hw : ((Scales.wLine : ℂ) + (s : ℂ) * Complex.I).re = Scales.wLine := by simp
    have hz : ((Scales.zLine : ℂ) + (t : ℂ) * Complex.I).re = Scales.zLine := by simp
    exact RawKernelRegularity31.rawKernel_differentiableAt D u hu Z hZ _
      (RowAnalyticContinuation.mem_OmegaStar_of_re ξ _ _ (xg_pad_le ξ hξ) hw hz)
      (by
        show (1 / 6 : ℝ) < ((Scales.zLine : ℂ) + (t : ℂ) * Complex.I).re
        rw [hz]; unfold Scales.zLine; norm_num)
      (minus_ne D u ξ hξ)
  have hcont : Continuous (fun q : ℝ × ℝ => ((ξ, (Scales.wLine : ℂ) + (q.2 : ℂ) * Complex.I,
      (Scales.zLine : ℂ) + (q.1 : ℂ) * Complex.I) : ℂ × ℂ × ℂ)) := by fun_prop
  refine continuous_iff_continuousAt.2 fun q => ?_
  exact ContinuousAt.comp
    (f := fun q : ℝ × ℝ => ((ξ, (Scales.wLine : ℂ) + (q.2 : ℂ) * Complex.I,
      (Scales.zLine : ℂ) + (q.1 : ℂ) * Complex.I) : ℂ × ℂ × ℂ)) (x := q)
    (hdiff q.2 q.1).continuousAt hcont.continuousAt

theorem rawKernel_differentiableOn_xi (u : Frequency D.recipe)
    (hu : u ≠ principalFrequency D.recipe) (Z : ℝ) (hZ : 0 < Z) (w z : ℂ)
    (hw : w.re = Scales.wLine) (hz : z.re = Scales.zLine) :
    DifferentiableOn ℂ (fun ξ : ℂ => rawKernel D u ξ w z Z)
      {ξ : ℂ | 1 + Scales.contourOffset / 2 < ξ.re ∧ ξ.re < 5} := by
  intro ξ hξ
  have h : 1 + Scales.contourOffset / 2 < ξ.re := hξ.1
  exact (rawKernel_diffAt_xi D u hu Z hZ ξ h.le w z hw hz).differentiableWithinAt

private def stripV : Set ℂ := {ξ : ℂ | 1 + Scales.contourOffset / 2 < ξ.re ∧ ξ.re < 5}

private theorem mem_stripV {ξ : ℂ} : ξ ∈ stripV ↔ 1 + Scales.contourOffset / 2 < ξ.re ∧ ξ.re < 5 := Iff.rfl

private theorem stripV_open : IsOpen stripV := by
  unfold stripV
  exact IsOpen.and (isOpen_lt continuous_const Complex.continuous_re)
    (isOpen_lt Complex.continuous_re continuous_const)

theorem Iwz_differentiableOn_xi (u : Frequency D.recipe) (hu : u ≠ principalFrequency D.recipe)
    (Z : ℝ) (hZ : 0 < Z) :
    DifferentiableOn ℂ (fun ξ : ℂ => Iwz D u ξ Scales.wLine Scales.zLine Z)
      (comparisonClosedStrip Scales.rightLine 4) := by
  have hdiff : ∀ ξ ∈ stripV, ∀ s t : ℝ, DifferentiableAt ℂ
      (fun x : ℂ => rawKernel D u x ((Scales.wLine : ℂ) + (s : ℂ) * Complex.I)
        ((Scales.zLine : ℂ) + (t : ℂ) * Complex.I) Z) ξ := by
    intro ξ hξ s t
    have hw : ((Scales.wLine : ℂ) + (s : ℂ) * Complex.I).re = Scales.wLine := by simp
    have hz : ((Scales.zLine : ℂ) + (t : ℂ) * Complex.I).re = Scales.zLine := by simp
    exact rawKernel_diffAt_xi D u hu Z hZ ξ (mem_stripV.1 hξ).1.le _ _ hw hz
  have hcont : ∀ ξ ∈ stripV, Continuous (fun p : ℝ × ℝ => rawKernel D u ξ
      ((Scales.wLine : ℂ) + (p.2 : ℂ) * Complex.I) ((Scales.zLine : ℂ) + (p.1 : ℂ) * Complex.I) Z) :=
    fun ξ hξ => rawKernel_continuous_heights D u hu Z hZ ξ (mem_stripV.1 hξ).1.le
  have hmaj : ∀ ξ₀ ∈ stripV, ∃ r : ℝ, 0 < r ∧ Metric.ball ξ₀ r ⊆ stripV ∧ ∃ C k : ℝ,
      0 ≤ C ∧ 0 ≤ k ∧ ∀ ξ ∈ Metric.ball ξ₀ r, ∀ p : ℝ × ℝ,
        ‖rawKernel D u ξ ((Scales.wLine : ℂ) + (p.2 : ℂ) * Complex.I)
            ((Scales.zLine : ℂ) + (p.1 : ℂ) * Complex.I) Z‖ ≤
          C * WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p *
            (2 + |p.1| + |p.2| + |ξ.im|) ^ k := by
    obtain ⟨Cc, k, hCc, hk, hbd⟩ := rawKernel_weight_bound D u hu Z hZ
    intro ξ₀ hξ₀
    have hξ₀' := mem_stripV.1 hξ₀
    have hr : 0 < min (ξ₀.re - (1 + Scales.contourOffset / 2)) (5 - ξ₀.re) :=
      lt_min (by linarith [hξ₀'.1]) (by linarith [hξ₀'.2])
    have hball : Metric.ball ξ₀ (min (ξ₀.re - (1 + Scales.contourOffset / 2)) (5 - ξ₀.re)) ⊆ stripV := by
      intro ξ hξ
      have hd : dist ξ ξ₀ < min (ξ₀.re - (1 + Scales.contourOffset / 2)) (5 - ξ₀.re) := hξ
      have hre : |ξ.re - ξ₀.re| ≤ dist ξ ξ₀ := by
        rw [dist_eq_norm]
        have := Complex.abs_re_le_norm (ξ - ξ₀)
        rwa [Complex.sub_re] at this
      have h1 := (abs_le.1 hre)
      have h2 := min_le_left (ξ₀.re - (1 + Scales.contourOffset / 2)) (5 - ξ₀.re)
      have h3 := min_le_right (ξ₀.re - (1 + Scales.contourOffset / 2)) (5 - ξ₀.re)
      exact mem_stripV.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
    refine ⟨min (ξ₀.re - (1 + Scales.contourOffset / 2)) (5 - ξ₀.re), hr, hball, Cc, k, hCc, hk,
      fun ξ hξ p => ?_⟩
    have := mem_stripV.1 (hball hξ)
    exact hbd ξ this.1.le this.2.le p.1 p.2
  have hI : DifferentiableOn ℂ (fun ξ : ℂ => comparisonVerticalIntegral Scales.wLine (fun w =>
      comparisonVerticalIntegral Scales.zLine (fun z => rawKernel D u ξ w z Z))) stripV :=
    RowKernelHolomorphy.differentiableOn_nested_integral D stripV stripV_open
      (fun ξ w z => rawKernel D u ξ w z Z) Scales.wLine Scales.zLine z₀_pos' hdiff hcont hmaj
  have hsub : comparisonClosedStrip Scales.rightLine 4 ⊆ stripV := by
    intro ξ hξ
    have h1 : Scales.rightLine ≤ ξ.re := hξ.1
    have h2 : ξ.re ≤ 4 := hξ.2
    have h3 := x1_ge ξ h1
    have e1 : Scales.rightLine = 1 + Scales.contourOffset := rfl
    have e3 : Scales.contourOffset = 1 / 10000000 := rfl
    exact mem_stripV.2 ⟨by linarith, by linarith⟩
  exact hI.mono hsub

theorem Iwz_decayOn_xi (u : Frequency D.recipe) (hu : u ≠ principalFrequency D.recipe)
    (Z : ℝ) (hZ : 0 < Z) :
    LowRowXiControls.DecayOn (fun ξ : ℂ => Iwz D u ξ Scales.wLine Scales.zLine Z) Scales.rightLine 4 := by
  obtain ⟨Cc, k, hCc0, hk, hbd⟩ := rawKernel_weight_bound D u hu Z hZ
  intro B hB
  obtain ⟨Cw, hCw0, hCw⟩ := KernelWeightIntegration.nested_integral_bound D Scales.zLine Scales.zLine
    Scales.wLine Scales.wLine Scales.rightLine 4 z₀_pos' le_rfl le_rfl
    (by rw [Scales.rightLine_eq]; norm_num) B k hB hk
  have key : ∀ ξ : ℂ, Scales.rightLine ≤ ξ.re → ξ.re ≤ 4 →
      ‖Iwz D u ξ Scales.wLine Scales.zLine Z‖ ≤
        ((2 * Real.pi)⁻¹) ^ 2 * (Cc * Cw * (1 + |ξ.im|) ^ (-B)) := by
    intro ξ h1 h4
    have h1' := x1_ge ξ h1
    have hcont := rawKernel_continuous_heights D u hu Z hZ ξ h1'
    have hbd' : ∀ p : ℝ × ℝ, ‖rawKernel D u ξ ((Scales.wLine : ℂ) + (p.2 : ℂ) * Complex.I)
        ((Scales.zLine : ℂ) + (p.1 : ℂ) * Complex.I) Z‖ ≤
        Cc * WeightConvolution.weightModulus D ξ Scales.zLine Scales.wLine p *
          (2 + |p.1| + |p.2| + |ξ.im|) ^ k :=
      fun p => hbd ξ h1' (by linarith) p.1 p.2
    have hle := (hCw ξ h1 h4 Scales.zLine Scales.wLine le_rfl le_rfl le_rfl le_rfl Cc hCc0
      (fun w z => rawKernel D u ξ w z Z) hcont.aestronglyMeasurable hbd').2.2.2
    exact hle
  refine ⟨((2 * Real.pi)⁻¹) ^ 2 * (Cc * Cw), 0, ?_⟩
  intro x hx y _
  have hre : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp
  have him : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
  have h := key ((x : ℂ) + (y : ℂ) * Complex.I) (by rw [hre]; exact hx.1) (by rw [hre]; exact hx.2)
  rw [him] at h
  show ‖Iwz D u ((x : ℂ) + (y : ℂ) * Complex.I) Scales.wLine Scales.zLine Z‖ ≤ _
  refine h.trans (le_of_eq ?_)
  ring

theorem triple_xi_shift (u : Frequency D.recipe) (hu : u ≠ principalFrequency D.recipe)
    (Z : ℝ) (hZ : 0 < Z) :
    triple D u 4 Scales.wLine Scales.zLine Z = triple D u Scales.rightLine Scales.wLine Scales.zLine Z := by
  unfold triple
  exact LowRowXiControls.verticalIntegral_eq_of_decayOn (by norm_num [Scales.rightLine, Scales.contourOffset])
    (Iwz_differentiableOn_xi D u hu Z hZ) (Iwz_decayOn_xi D u hu Z hZ)

end

end DedekindZetaZeroFree.Quantitative.RawLowXiControls31

end
