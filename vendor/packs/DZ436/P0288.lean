-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0287
public import DZ436.P0266
public import DZ436.P0280
public import DZ436.P0279
public import DZ436.P0258
public import DZ436.P0254
public import DZ436.P0282
public import DZ436.P0249
public import DZ436.P0262
public import DZ436.P0272
public import DZ436.P0246

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.CenterKernelSmallBlockBounds
section







section
namespace DedekindZetaZeroFree.KPRankOneReverseLaurentShellExpansion.SmallTail.AbsoluteBlock

open scoped NumberField Valued ValuativeRel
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

def smallBlock (N n : ℕ) : Set (LocalField F q)ˣ :=
  {v | -((N + 3 * n + 3 : ℕ) : ℤ) ≤ valuationIndex F q v ∧
    valuationIndex F q v < -((N + 3 * n : ℕ) : ℤ)}

def constantKernel (B : Binding F ζ hζ q A P) (V : CenterModule T)
    (r : ℂˣ) (lam : ℂ) (h : H₀) (v : (LocalField F q)ˣ) : ℂ :=
  (B.eta (kappa F ζ hζ q v 0) : ℂ) *
    (reverseRoot F ζ hζ q T A P B r v V).val h *
    normPower (LocalField F q) v lam

theorem eta_norm (B : Binding F ζ hζ q A P) (e : rootsOfUnity 3 F) :
    ‖(B.eta e : ℂ)‖ = 1 := by
  have hp : (B.eta e : ℂ) ^ 3 = 1 := by
    have he : e ^ 3 = 1 := Subtype.ext ((mem_rootsOfUnity 3 _).mp e.property)
    have hh := congrArg (fun u : ℂˣ => (u : ℂ)) (congrArg B.eta he)
    simpa using hh
  have hh := congrArg norm hp
  simp only [norm_pow, norm_one] at hh
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide)).mp hh

theorem centerTorus_plus_central_scalar (c : T.C) (V : CenterModule T) :
    centerTorus F ζ hζ q T A .plus (c : H₀) V = (T.ω c : ℂ) • V := by
  apply Subtype.ext
  funext x
  change V.val (x * (c : H₀)) = (T.ω c : ℂ) * V.val x
  rw [Subgroup.mem_center_iff.mp (T.central c.property) x]
  exact V.property c x

theorem centerTorus_minus_cube_scalar (y : (LocalField F q)ˣ) (V : CenterModule T) :
    centerTorus F ζ hζ q T A .minus (A.cubeLift y : H₀) V =
      normPower (LocalField F q) (y ^ 3) (-(1 / 6)) • V := by
  change centerTorus F ζ hζ q T A .plus (A.weyl (A.cubeLift y : H₀)) V = _
  rw [← A.weylCenter_coe, A.weyl_cube, centerTorus_plus_central_scalar, A.exceptional_cube]
  congr 1
  unfold normPower
  have hi (u : (LocalField F q)ˣ) :
      localAbs (LocalField F q) u⁻¹ = (localAbs (LocalField F q) u)⁻¹ := by
    have hh := localAbs_mul (LocalField F q) u u⁻¹
    rw [mul_inv_cancel, localAbs_one] at hh
    exact eq_inv_of_mul_eq_one_right hh.symm
  rw [inv_pow, hi, Real.log_inv]
  simp

private theorem projection_kernel (B : Binding F ζ hζ q A P)
    (g : Cover F ζ hζ q) (hg : A.projection g = 1) :
    ∃ e, KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q) e = g := by
  letI := KPPGLLocalCover.scalarSubgroup_normal F (Sum.inr q)
  induction g using QuotientGroup.induction_on with | _ g =>
    change A.projection (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) g) = 1 at hg
    rw [B.projection_eq] at hg
    obtain ⟨u, hu⟩ := (show ∃ u, Matrix.GeneralLinearGroup.scalar (Fin 2) u = g.g from by
      simpa only [Matrix.GeneralLinearGroup.center_eq_range_scalar, MonoidHom.mem_range] using
        Matrix.ProjGenLinGroup.mk_eq_one.mp hg)
    have hp : KPPGLLocalCover.projection F ζ hζ (Sum.inr q)
        (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) g) = 1 := by
      rw [KPPGLLocalCover.projection_coverQuotient]
      apply (QuotientGroup.eq_one_iff _).mpr
      exact ⟨u, hu⟩
    change (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q) g) ∈
      (KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q)).range
    rw [KPPGLLocalCover.range_centralInjection_eq_ker_projection]
    exact hp

private theorem coordinate_kernel (B : Binding F ζ hζ q A P)
    (a : H₀) (ha : A.coordinate a = 1) : ∃ e, B.centralTorus e = a := by
  obtain ⟨e, he⟩ := projection_kernel F ζ hζ q T A P B (A.torus a)
    (by
      rw [A.torus_projection, ha]
      have hd : KubotaRankTwo.d (LocalField F q) 1 1 = 1 := by
        apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [KubotaRankTwo.coe_d]
      rw [hd, map_one])
  refine ⟨e, A.torus_injective (Subtype.ext ?_)⟩
  exact (B.central_eq e).trans he

private theorem root_decomposition (B : Binding F ζ hζ q A P)
    (v r y : (LocalField F q)ˣ) (hv : v = r * y ^ 3) :
    ∃ e, B.rootTorus v = B.centralTorus e * B.rootTorus r * (A.cubeLift (y ^ 2) : H₀) := by
  let a := B.rootTorus v * (B.rootTorus r * (A.cubeLift (y ^ 2) : H₀))⁻¹
  have ha : A.coordinate a = 1 := by
    simp only [a, map_mul, map_inv, B.coordinate_eq, A.cube_coordinate]
    rw [hv]
    simp only [mul_pow, ← pow_mul]
    ring_nf
    simp
  obtain ⟨e, he⟩ := coordinate_kernel F ζ hζ q T A P B a ha
  refine ⟨e, ?_⟩
  rw [he, mul_assoc]
  simp [a, mul_assoc]

private theorem localAbs_pow (v : (LocalField F q)ˣ) (n : ℕ) :
    localAbs (LocalField F q) (v ^ n) = localAbs (LocalField F q) v ^ n := by
  induction n with
  | zero => simp [localAbs_one]
  | succ n ih => rw [pow_succ, localAbs_mul, ih, pow_succ]

private theorem norm_normPower (v : (LocalField F q)ˣ) (w : ℂ) :
    ‖normPower (LocalField F q) v w‖ = (localAbs (LocalField F q) v).rpow w.re := by
  rw [normPower, Complex.norm_exp, Real.rpow_eq_pow, Real.rpow_def_of_pos (localAbs_pos _ _)]
  simp [Complex.mul_re, mul_comm]

private theorem center_root_norm (B : Binding F ζ hζ q A P)
    (v u y : (LocalField F q)ˣ) (hv : v = u * y ^ 3)
    (V : CenterModule T) (h : H₀) :
    ∃ e : rootsOfUnity 3 F,
      ‖(centerTorus F ζ hζ q T A .minus (B.rootTorus v) V).val h‖ =
        (localAbs (LocalField F q) v).rpow (-(1 / 3)) *
        ((localAbs (LocalField F q) u).rpow (1 / 3) *
          ‖(centerTorus F ζ hζ q T A .minus (B.centralTorus e * B.rootTorus u) V).val h‖) := by
  obtain ⟨e, he⟩ := root_decomposition F ζ hζ q T A P B v u y hv
  refine ⟨e, ?_⟩
  rw [he, map_mul, Module.End.mul_apply, centerTorus_minus_cube_scalar, map_smul]
  change ‖normPower (LocalField F q) ((y ^ 2) ^ 3) (-(1 / 6)) *
    (centerTorus F ζ hζ q T A .minus (B.centralTorus e * B.rootTorus u) V).val h‖ = _
  rw [norm_mul, norm_normPower]
  have hp := localAbs_pos (LocalField F q) y
  have hu := localAbs_pos (LocalField F q) u
  have hx : localAbs (LocalField F q) v = localAbs (LocalField F q) u * localAbs (LocalField F q) y ^ 3 := by
    rw [hv, localAbs_mul, localAbs_pow]
  rw [localAbs_pow, localAbs_pow, hx]
  norm_num
  simp only [Real.rpow_eq_pow, Real.rpow_def_of_pos (mul_pos hu (pow_pos hp _)),
    Real.rpow_def_of_pos (pow_pos (pow_pos hp 2) 3), Real.rpow_def_of_pos hu,
    Real.log_mul (ne_of_gt hu) (ne_of_gt (pow_pos hp 3)), Real.log_pow]
  rw [← mul_assoc (Real.exp _) (Real.exp _) _, ← Real.exp_add]
  congr 1
  congr 1 <;> ring

set_option maxHeartbeats 800000 in
private theorem center_root_bound (B : Binding F ζ hζ q A P)
    (V : CenterModule T) (h : H₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : (LocalField F q)ˣ,
      ‖(centerTorus F ζ hζ q T A .minus (B.rootTorus v) V).val h‖ ≤
        C * (localAbs (LocalField F q) v).rpow (-(1 / 3)) := by
  classical
  let K := LocalField F q
  let X := Kˣ ⧸ CubicCharacters.cubes Kˣ
  letI : Finite X := ClassFieldTheory.powerClassGroup_finite K 3 (by norm_num)
  letI : Fintype X := Fintype.ofFinite X
  letI : Fintype (rootsOfUnity 3 F) := Fintype.ofFinite _
  let proj : Kˣ →* X := QuotientGroup.mk' _
  let u : X → Kˣ := Function.surjInv (QuotientGroup.mk'_surjective (CubicCharacters.cubes Kˣ))
  have hu (d : X) : proj (u d) = d := Function.surjInv_eq _ d
  let b : X × rootsOfUnity 3 F → ℝ := fun de =>
    (localAbs K (u de.1)).rpow (1 / 3) *
      ‖(centerTorus F ζ hζ q T A .minus (B.centralTorus de.2 * B.rootTorus (u de.1)) V).val h‖
  let C : ℝ := ∑ de, b de
  have hb (de : X × rootsOfUnity 3 F) : 0 ≤ b de :=
    mul_nonneg (Real.rpow_nonneg (le_of_lt (localAbs_pos K (u de.1))) _) (norm_nonneg _)
  refine ⟨C, Finset.sum_nonneg (fun de _ => hb de), ?_⟩
  intro v
  have heq : (v : X) = (u (proj v) : X) := (hu (proj v)).symm
  obtain ⟨y, hy⟩ := (QuotientGroup.eq_iff_div_mem.mp heq : v / u (proj v) ∈ CubicCharacters.cubes Kˣ)
  have hv : v = u (proj v) * y ^ 3 := by
    change y ^ 3 = v / u (proj v) at hy
    rw [hy, mul_comm, div_mul_cancel]
  obtain ⟨e, he⟩ := center_root_norm F ζ hζ q T A P B v (u (proj v)) y hv V h
  rw [he]
  have hle : b (proj v, e) ≤ C :=
    Finset.single_le_sum (fun de _ => hb de) (Finset.mem_univ (proj v, e))
  calc
    _ ≤ (localAbs K v).rpow (-(1 / 3)) * C :=
      mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (le_of_lt (localAbs_pos K v)) _)
    _ = C * (localAbs K v).rpow (-(1 / 3)) := mul_comm _ _

private theorem kernel_power_bound (B : Binding F ζ hζ q A P)
    (V : CenterModule T) (r : ℂˣ) (lam : ℂ) (h : H₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : (LocalField F q)ˣ,
      ‖constantKernel F ζ hζ q T A P B V r lam h v‖ ≤
        C * (localAbs (LocalField F q) v).rpow
          (lam.re - 2 * (additiveParameter F q r).re - 1 / 3) := by
  obtain ⟨C, hC, hb⟩ := center_root_bound F ζ hζ q T A P B V h
  refine ⟨C, hC, ?_⟩
  intro v
  change ‖(B.eta (kappa F ζ hζ q v 0) : ℂ) *
    (normPower (LocalField F q) (v ^ 2) (-additiveParameter F q r) *
      (centerTorus F ζ hζ q T A .minus (B.rootTorus v) V).val h) *
    normPower (LocalField F q) v lam‖ ≤ _
  rw [norm_mul, norm_mul, eta_norm, one_mul, norm_mul, norm_normPower,
    norm_normPower, localAbs_pow, Complex.neg_re]
  calc
    _ ≤ ((localAbs (LocalField F q) v ^ 2).rpow (-(additiveParameter F q r).re) *
      (C * (localAbs (LocalField F q) v).rpow (-(1 / 3)))) *
        (localAbs (LocalField F q) v).rpow lam.re := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hb v)
          (Real.rpow_nonneg (sq_nonneg _) _))
        (Real.rpow_nonneg (le_of_lt (localAbs_pos _ v)) _)
    _ = _ := by
      have hp := localAbs_pos (LocalField F q) v
      simp only [Real.rpow_eq_pow, Real.rpow_def_of_pos hp,
        Real.rpow_def_of_pos (pow_pos hp 2), Real.log_pow]
      rw [mul_left_comm _ C, mul_assoc C, ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring

private theorem ratio_exp (r : ℂˣ) (lam : ℂ) :
    ‖(t F q (r : ℂ))⁻¹ * Q F q lam ^ 3‖ =
      Real.exp (-3 * (Real.log (residueCardinality (LocalField F q) : ℝ) *
        (lam.re - 2 * (additiveParameter F q r).re - 1 / 3))) := by
  let a : ℝ := residueCardinality (LocalField F q)
  have ha : 1 < a := by
    dsimp [a]
    exact_mod_cast (Finite.one_lt_card : 1 < residueCardinality (LocalField F q))
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have hlog : Real.log a ≠ 0 := ne_of_gt (Real.log_pos ha)
  have hr : 0 < ‖(r : ℂ)‖ := norm_pos_iff.mpr r.ne_zero
  have hz : (additiveParameter F q r).re = -Real.log ‖(r : ℂ)‖ / Real.log a := by
    simp only [additiveParameter, Complex.div_ofReal_re, Complex.neg_re, Complex.log_re]
    rfl
  have hn : ‖(residueCardinality (LocalField F q) : ℂ)‖ = a := by
    rw [← Complex.ofReal_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
  have hQ : ‖Q F q lam‖ = Real.exp (-lam.re * Real.log a) := by
    simp only [Q, Complex.norm_exp, Complex.mul_re, Complex.neg_re,
      Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, mul_zero, sub_zero]
    rfl
  rw [norm_mul, norm_inv, norm_pow, t, norm_mul, norm_inv, norm_pow, hn, hQ]
  rw [← Real.exp_nat_mul, ← Real.exp_log ha0, ← Real.exp_log hr,
    ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_neg, ← Real.exp_add, hz]
  simp only [Real.log_exp]
  congr 1
  dsimp [a] at hlog ⊢
  field_simp
  <;> ring

theorem constantKernel_geometric_bound (B : Binding F ζ hζ q A P)
    (V : CenterModule T) (N : ℕ) (r : ℂˣ) (lam : ℂ) (h : H₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ v ∈ smallBlock F q N n,
      ‖constantKernel F ζ hζ q T A P B V r lam h v‖ ≤
        C * ‖(t F q (r : ℂ))⁻¹ * Q F q lam ^ 3‖ ^ n := by
  obtain ⟨C, hC, hb⟩ := kernel_power_bound F ζ hζ q T A P B V r lam h
  let a : ℝ := residueCardinality (LocalField F q)
  have ha : 0 < a := by
    dsimp [a]
    exact_mod_cast (lt_trans Nat.zero_lt_one
      (Finite.one_lt_card : 1 < residueCardinality (LocalField F q)))
  let k : ℝ := lam.re - 2 * (additiveParameter F q r).re - 1 / 3
  let b : ℝ := Real.log a * k
  refine ⟨C * Real.exp (((N : ℝ) + 3) * |b|),
    mul_nonneg hC (Real.exp_pos _).le, ?_⟩
  intro n v hv
  have hv' : -((N + 3 * n + 3 : ℕ) : ℤ) ≤ valuationIndex F q v ∧
      valuationIndex F q v < -((N + 3 * n : ℕ) : ℤ) := hv
  have hlo : -((N : ℝ) + 3) ≤ (valuationIndex F q v : ℝ) + 3 * n := by
    have hh := (Int.cast_le (R := ℝ)).mpr hv'.1
    push_cast at hh
    linarith
  have hhi : (valuationIndex F q v : ℝ) + 3 * n ≤ (N : ℝ) + 3 := by
    have hh := (Int.cast_lt (R := ℝ)).mpr hv'.2
    push_cast at hh
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  have hbd : ((valuationIndex F q v : ℝ) + 3 * n) * b ≤ ((N : ℝ) + 3) * |b| := by
    calc
      _ ≤ |((valuationIndex F q v : ℝ) + 3 * n) * b| := le_abs_self _
      _ = |(valuationIndex F q v : ℝ) + 3 * n| * |b| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (abs_le.mpr ⟨hlo, hhi⟩) (abs_nonneg _)
  have heq : (localAbs (LocalField F q) v).rpow k =
      Real.exp ((((valuationIndex F q v : ℝ) + 3 * n) * b)) *
        ‖(t F q (r : ℂ))⁻¹ * Q F q lam ^ 3‖ ^ n := by
    rw [ratio_exp F q r lam, ← Real.exp_nat_mul, ← Real.exp_add]
    change (a ^ (valuationIndex F q v : ℝ)).rpow k = _
    simp only [Real.rpow_eq_pow, Real.rpow_def_of_pos (Real.rpow_pos_of_pos ha _),
      Real.log_rpow ha]
    congr 1
    dsimp [b, k, a]
    ring
  calc
    _ ≤ C * (localAbs (LocalField F q) v).rpow k := hb v
    _ = C * (Real.exp (((valuationIndex F q v : ℝ) + 3 * n) * b) *
      ‖(t F q (r : ℂ))⁻¹ * Q F q lam ^ 3‖ ^ n) := by rw [heq]
    _ ≤ C * (Real.exp (((N : ℝ) + 3) * |b|) *
      ‖(t F q (r : ℂ))⁻¹ * Q F q lam ^ 3‖ ^ n) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hbd) (pow_nonneg (norm_nonneg _) _)) hC
    _ = _ := (mul_assoc _ _ _).symm

end
end DedekindZetaZeroFree.KPRankOneReverseLaurentShellExpansion.SmallTail.AbsoluteBlock

end

section
namespace DedekindZetaZeroFree.KPRankOneReverseLaurentShellExpansion.SmallTail.AbsoluteBlock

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

private lemma normPower_lc (s : ℂ) :
    IsLocallyConstant (fun v : (LocalField F q)ˣ => normPower (LocalField F q) v s) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro v
  have hc := (valuation (LocalField F q)).locally_const
    (x := (v : LocalField F q)) (by simp)
  have hn := Units.continuous_val.continuousAt.preimage_mem_nhds hc
  filter_upwards [hn] with w hw
  change valuation (LocalField F q) (w : LocalField F q) =
    valuation (LocalField F q) (v : LocalField F q) at hw
  simp only [normPower, localAbs, hw]

theorem constantKernel_stronglyMeasurable (B : Binding F ζ hζ q A P)
    (V : CenterModule T) (r : ℂˣ) (lam : ℂ) (h : H₀) :
    StronglyMeasurable (constantKernel F ζ hζ q T A P B V r lam h) := by
  letI : BorelSpace (LocalField F q)ˣ := ⟨by
    change MeasurableSpace.comap Units.val ‹MeasurableSpace (LocalField F q)› =
      borel (LocalField F q)ˣ
    rw [(Units.isEmbedding_val₀ (G₀ := LocalField F q)).eq_induced, borel_comap]
    congr 1
    exact BorelSpace.measurable_eq⟩
  have hr := root_cont F ζ hζ q T A P B
  have hv := (center_lc T V).comp_continuous
    (continuous_const.mul (A.weyl.continuous.comp hr) :
      Continuous (fun v : (LocalField F q)ˣ => h * A.weyl (B.rootTorus v)))
  have hk := (kappa_lc F ζ hζ q).comp (fun e => (B.eta e : ℂ))
  have hz := (normPower_lc F q (-additiveParameter F q r)).comp_continuous
    (continuous_id.pow 2)
  have hl := normPower_lc F q lam
  have hc := ((hk.continuous.mul (hz.continuous.mul hv.continuous)).mul hl.continuous)
  change StronglyMeasurable (fun v : (LocalField F q)ˣ =>
    (B.eta (kappa F ζ hζ q v 0) : ℂ) *
      (normPower (LocalField F q) (v ^ 2) (-additiveParameter F q r) *
        V.val (h * A.weyl (B.rootTorus v))) * normPower (LocalField F q) v lam)
  exact hc.stronglyMeasurable

end
end DedekindZetaZeroFree.KPRankOneReverseLaurentShellExpansion.SmallTail.AbsoluteBlock

end

section
namespace DedekindZetaZeroFree.KPRankOneReverseLaurentShellExpansion.SmallTail.AbsoluteBlock

open scoped NumberField Valued ValuativeRel
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPRankOneOpenCellKernel KPRankOneReverseRegulatorShellsRaw

set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (q : HeightOneSpectrum (𝓞 F))
variable [ValuativeRel (LocalField F q)] [IsNonarchimedeanLocalField (LocalField F q)]
variable [MeasurableSpace (LocalField F q)] [BorelSpace (LocalField F q)]

private theorem smallBlock_units_borel (K : Type*) [Field K] [TopologicalSpace K]
    [IsTopologicalDivisionRing K] [MeasurableSpace K] [BorelSpace K] : BorelSpace Kˣ := by
  constructor
  change MeasurableSpace.comap Units.val ‹MeasurableSpace K› = borel Kˣ
  rw [BorelSpace.measurable_eq (α := K),
    (Units.isEmbedding_val₀ (G₀ := K)).isInducing.eq_induced, borel_comap]

theorem smallBlock_measurableSet (N n : ℕ) :
    MeasurableSet (smallBlock F q N n) := by
  letI : BorelSpace (LocalField F q)ˣ := smallBlock_units_borel (LocalField F q)
  have hc : IsLocallyConstant (valuationIndex F q) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro v
    have hv : valuation (LocalField F q) (v : LocalField F q) ≠ 0 :=
      (valuation (LocalField F q)).ne_zero_iff.mpr v.ne_zero
    have he := (valuation (LocalField F q)).locally_const hv
    filter_upwards [Units.continuous_val.continuousAt.preimage_mem_nhds he] with w hw
    exact congrArg (fun a => WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt
      (LocalField F q) a)) hw
  have hset : smallBlock F q N n = {v : (LocalField F q)ˣ |
      -((N + 3 * n + 3 : ℕ) : ℤ) ≤ valuationIndex F q v ∧
      valuationIndex F q v < -((N + 3 * n : ℕ) : ℤ)} := rfl
  rw [hset]
  exact (isClosed_le continuous_const hc.continuous).measurableSet.inter
    (isOpen_lt hc.continuous continuous_const).measurableSet

end DedekindZetaZeroFree.KPRankOneReverseLaurentShellExpansion.SmallTail.AbsoluteBlock

end

section
namespace DedekindZetaZeroFree.KPRankOneReverseLaurentShellExpansion.SmallTail.AbsoluteBlock

open scoped NumberField Valued ValuativeRel
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPRankOneOpenCellKernel KPRankOneReverseRegulatorShellsRaw

set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (q : HeightOneSpectrum (𝓞 F))
variable [ValuativeRel (LocalField F q)] [IsNonarchimedeanLocalField (LocalField F q)]
variable [MeasurableSpace (LocalField F q)] [BorelSpace (LocalField F q)]

theorem smallBlock_uniform_mass (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure] :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ N n : ℕ,
      multiplicativeMeasure F q μ (smallBlock F q N n) ≤ ENNReal.ofReal M := by
  classical
  let qK : ℝ := (CubicUnitCharacters.residueCard (LocalField F q) : ℝ)
  let A : LocalField F q → ℝ := KPCubicHaar.abs (LocalField F q)
  let ν : Measure (LocalField F q) := μ.withDensity (fun x => ENNReal.ofReal ((A x)⁻¹))
  let O : Set (LocalField F q) := ((valuation (LocalField F q)).integer : Set (LocalField F q))
  have hAv : ∀ v : (LocalField F q)ˣ, A (v : LocalField F q) = qK ^ (valuationIndex F q v) := by
    intro v
    simp only [A, qK, KPCubicHaar.abs, valuationIndex, if_neg v.ne_zero]
    rfl
  have hshell : ∀ k : ℤ, ν {x : LocalField F q | A x = qK ^ k} ≤ μ O := by
    intro k
    have := KPRamifiedBetaConductorSeries.multiplicative_shell_mass_le (LocalField F q) μ k
    simpa only [A, ν, qK, O, KPCubicHaar.abs, KPCubicUnitIndices.residueCard,
      CubicUnitCharacters.residueCard] using this
  have hmeasA : Measurable A := KPRamifiedBetaConductorSeries.normalizedAbs_measurable (LocalField F q)
  have hcomap : multiplicativeMeasure F q μ =
      Measure.comap (Units.val : (LocalField F q)ˣ → LocalField F q) ν := rfl
  have hO : μ O ≠ ⊤ :=
    (IsNonarchimedeanLocalField.isCompact_closedBall (LocalField F q) 1).measure_lt_top.ne
  refine ⟨3 * (μ O).toReal, by positivity, ?_⟩
  intro N n
  let S : ℤ → Set (LocalField F q) := fun k => {x | A x = qK ^ k}
  let k1 : ℤ := -((N + 3 * n + 3 : ℕ) : ℤ)
  let k2 : ℤ := -((N + 3 * n + 2 : ℕ) : ℤ)
  let k3 : ℤ := -((N + 3 * n + 1 : ℕ) : ℤ)
  let T : Set (LocalField F q) := S k1 ∪ S k2 ∪ S k3
  have hmeasS : ∀ k : ℤ, MeasurableSet (S k) := fun k => hmeasA (measurableSet_singleton _)
  have hmeasT : MeasurableSet T := ((hmeasS k1).union (hmeasS k2)).union (hmeasS k3)
  have hmem : ∀ v : (LocalField F q)ˣ, v ∈ smallBlock F q N n → (v : LocalField F q) ∈ T := by
    intro v hv
    rw [smallBlock] at hv
    obtain ⟨h1, h2⟩ := hv
    have hS : ∀ k : ℤ, valuationIndex F q v = k → (v : LocalField F q) ∈ S k := by
      intro k hk
      simp only [S, A]
      rw [← hk]
      exact hAv v
    have hcases : valuationIndex F q v = k1 ∨ valuationIndex F q v = k2 ∨
        valuationIndex F q v = k3 := by
      simp only [k1, k2, k3] at *
      omega
    rcases hcases with h | h | h
    · exact Or.inl (Or.inl (hS k1 h))
    · exact Or.inl (Or.inr (hS k2 h))
    · exact Or.inr (hS k3 h)
  have hsub : smallBlock F q N n ⊆ Units.val ⁻¹' T := fun v hv => hmem v hv
  have hpre : MeasurableSet (Units.val ⁻¹' T) :=
    MeasurableSpace.measurableSet_comap.mpr ⟨T, hmeasT, rfl⟩
  have h2 : multiplicativeMeasure F q μ (Units.val ⁻¹' T) ≤ ν T := by
    rw [hcomap]
    refine le_trans (Measure.comap_apply_le (f := (Units.val : (LocalField F q)ˣ → LocalField F q))
      (μ := ν) hpre.nullMeasurableSet) ?_
    exact measure_mono (Set.image_preimage_subset _ _)
  have hT : ν T ≤ 3 * μ O := by
    have h12 : ν (S k1 ∪ S k2) ≤ μ O + μ O :=
      (measure_union_le (S k1) (S k2)).trans (add_le_add (hshell k1) (hshell k2))
    have h123 : ν T ≤ (μ O + μ O) + μ O := by
      simp only [T]
      exact (measure_union_le (S k1 ∪ S k2) (S k3)).trans (add_le_add h12 (hshell k3))
    refine h123.trans (le_of_eq ?_)
    ring
  have hfin : (3 : ENNReal) * μ O = ENNReal.ofReal (3 * (μ O).toReal) := by
    have h3 : (3 : ENNReal) = ENNReal.ofReal 3 := by norm_num
    rw [h3]
    conv_lhs => rw [← ENNReal.ofReal_toReal hO]
    rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)]
  calc multiplicativeMeasure F q μ (smallBlock F q N n)
      ≤ multiplicativeMeasure F q μ (Units.val ⁻¹' T) := measure_mono hsub
    _ ≤ ν T := h2
    _ ≤ 3 * μ O := hT
    _ = ENNReal.ofReal (3 * (μ O).toReal) := hfin

end DedekindZetaZeroFree.KPRankOneReverseLaurentShellExpansion.SmallTail.AbsoluteBlock

end

section
namespace DedekindZetaZeroFree.KPRankOneReverseLaurentShellExpansion.SmallTail

open scoped NumberField Valued ValuativeRel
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

theorem reverseIntegrand_on_small_block (I : IwasawaData A) (μ : Measure (LocalField F q))
    (J : CenterStandardFamily F ζ hζ q T A I μ) (B : Binding F ζ hζ q A P)
    (rep : D → H₀) (hrep : ∀ d, T.π (rep d) = d) (d : D)
    (φ : LocalField F q → ℂ) (hφ : IsLocallyConstant φ) (hcφ : HasCompactSupport φ)
    (N : ℕ) (hprofile : ∀ (r : ℂˣ), IsRegular F q r →
      ∀ v ∈ smallRegion F q N,
        (forwardSection F ζ hζ q T A P I μ J B rep hrep d φ hφ hcφ r).val
          (openCoordinate F ζ hζ q (v : LocalField F q)) =
        (forwardSection F ζ hζ q T A P I μ J B rep hrep d φ hφ hcφ r).val
          (openCoordinate F ζ hζ q 0))
    (r : ℂˣ) (hr : IsRegular F q r) (lam : ℂ) (h : H₀) (n : ℕ)
    (v : (LocalField F q)ˣ)
    (hv : v ∈ {v : (LocalField F q)ˣ | -((N + 3 * n + 3 : ℕ) : ℤ) ≤
      valuationIndex F q v ∧ valuationIndex F q v < -((N + 3 * n : ℕ) : ℤ)}) :
    reverseIntegrand F ζ hζ q T A P I μ J B rep hrep d φ hφ hcφ r lam h v =
      (B.eta (kappa F ζ hζ q v 0) : ℂ) *
        (reverseRoot F ζ hζ q T A P B r v
          ((forwardSection F ζ hζ q T A P I μ J B rep hrep d φ hφ hcφ r).val
            (openCoordinate F ζ hζ q 0))).val h * normPower (LocalField F q) v lam := by
  have hs : v ∈ smallRegion F q N := by
    change valuationIndex F q v < -(N : ℤ)
    have hu := hv.2
    push_cast at hu
    omega
  unfold reverseIntegrand
  rw [hprofile r hr v hs]

theorem absolute_block_majorant (I : IwasawaData A) (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (J : CenterStandardFamily F ζ hζ q T A I μ) (B : Binding F ζ hζ q A P)
    (rep : D → H₀) (hrep : ∀ d, T.π (rep d) = d) (d : D)
    (φ : LocalField F q → ℂ) (hφ : IsLocallyConstant φ) (hcφ : HasCompactSupport φ)
    (N : ℕ) (hprofile : ∀ (r : ℂˣ), IsRegular F q r →
      ∀ v ∈ smallRegion F q N,
        (forwardSection F ζ hζ q T A P I μ J B rep hrep d φ hφ hcφ r).val
          (openCoordinate F ζ hζ q (v : LocalField F q)) =
        (forwardSection F ζ hζ q T A P I μ J B rep hrep d φ hφ hcφ r).val
          (openCoordinate F ζ hζ q 0))
    (r : ℂˣ) (hr : IsRegular F q r) (lam : ℂ)
    (hlam : ConvergenceRegion F q r lam) (h : H₀) :
    ∃ M : ℝ,
      (∀ n : ℕ, IntegrableOn
        (reverseIntegrand F ζ hζ q T A P I μ J B rep hrep d φ hφ hcφ r lam h)
        {v : (LocalField F q)ˣ | -((N + 3 * n + 3 : ℕ) : ℤ) ≤
          valuationIndex F q v ∧ valuationIndex F q v < -((N + 3 * n : ℕ) : ℤ)}
        (multiplicativeMeasure F q μ)) ∧
      (∀ n : ℕ, (∫ v in {v : (LocalField F q)ˣ | -((N + 3 * n + 3 : ℕ) : ℤ) ≤
          valuationIndex F q v ∧ valuationIndex F q v < -((N + 3 * n : ℕ) : ℤ)},
        ‖reverseIntegrand F ζ hζ q T A P I μ J B rep hrep d φ hφ hcφ r lam h v‖ ∂multiplicativeMeasure F q μ) ≤
        M * ‖(t F q (r : ℂ))⁻¹ * Q F q lam ^ 3‖ ^ n) := by
  let V : CenterModule T :=
    (forwardSection F ζ hζ q T A P I μ J B rep hrep d φ hφ hcφ r).val
      (openCoordinate F ζ hζ q 0)
  let f := reverseIntegrand F ζ hζ q T A P I μ J B rep hrep d φ hφ hcφ r lam h
  let k := AbsoluteBlock.constantKernel F ζ hζ q T A P B V r lam h
  let ν := multiplicativeMeasure F q μ
  let ρ := ‖(t F q (r : ℂ))⁻¹ * Q F q lam ^ 3‖
  change ∃ M : ℝ,
    (∀ n : ℕ, IntegrableOn f (AbsoluteBlock.smallBlock F q N n) ν) ∧
    (∀ n : ℕ, (∫ v in AbsoluteBlock.smallBlock F q N n, ‖f v‖ ∂ν) ≤ M * ρ ^ n)
  obtain ⟨C, hC, hbound⟩ :=
    AbsoluteBlock.constantKernel_geometric_bound F ζ hζ q T A P B V N r lam h
  obtain ⟨M, hM, hmass⟩ := AbsoluteBlock.smallBlock_uniform_mass F q μ
  have heq (n : ℕ) : Set.EqOn k f (AbsoluteBlock.smallBlock F q N n) := by
    intro v hv
    exact (reverseIntegrand_on_small_block F ζ hζ q T A P I μ J B rep hrep d
      φ hφ hcφ N hprofile r hr lam h n v hv).symm
  have hfinite (n : ℕ) : ν (AbsoluteBlock.smallBlock F q N n) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hmass N n)
  have hmassReal (n : ℕ) : (ν (AbsoluteBlock.smallBlock F q N n)).toReal ≤ M := by
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmass N n)).trans_eq
      (ENNReal.toReal_ofReal hM)
  have hboundf (n : ℕ) (v : (LocalField F q)ˣ)
      (hv : v ∈ AbsoluteBlock.smallBlock F q N n) : ‖f v‖ ≤ C * ρ ^ n := by
    rw [← heq n hv]
    exact hbound n v hv
  have hint (n : ℕ) : IntegrableOn f (AbsoluteBlock.smallBlock F q N n) ν := by
    have hk : IntegrableOn k (AbsoluteBlock.smallBlock F q N n) ν :=
      IntegrableOn.of_bound (lt_top_iff_ne_top.mpr (hfinite n))
        (AbsoluteBlock.constantKernel_stronglyMeasurable F ζ hζ q T A P B V r lam h).aestronglyMeasurable
        (C * ρ ^ n)
        (ae_restrict_of_forall_mem (AbsoluteBlock.smallBlock_measurableSet F q N n)
          (hbound n))
    exact hk.congr_fun (heq n) (AbsoluteBlock.smallBlock_measurableSet F q N n)
  refine ⟨M * C, hint, fun n => ?_⟩
  calc
    (∫ v in AbsoluteBlock.smallBlock F q N n, ‖f v‖ ∂ν) ≤
        ∫ _v in AbsoluteBlock.smallBlock F q N n, C * ρ ^ n ∂ν :=
      setIntegral_mono_on (hint n).norm (integrableOn_const (hfinite n))
        (AbsoluteBlock.smallBlock_measurableSet F q N n) (hboundf n)
    _ = (ν (AbsoluteBlock.smallBlock F q N n)).toReal * (C * ρ ^ n) := by
      simp [integral_const, Measure.real_def, smul_eq_mul]
    _ ≤ M * (C * ρ ^ n) := mul_le_mul_of_nonneg_right (hmassReal n)
      (mul_nonneg hC (pow_nonneg (norm_nonneg _) n))
    _ = (M * C) * ρ ^ n := (mul_assoc M C (ρ ^ n)).symm

end
end DedekindZetaZeroFree.KPRankOneReverseLaurentShellExpansion.SmallTail

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.ReverseSmallTailSignedCubeBlocks
section







section
namespace DedekindZetaZeroFree.KPRankOneReverseLaurentShellExpansion.SmallTail

open scoped NumberField Valued ValuativeRel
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

private theorem compact_level_right_invariant
    (I : IwasawaData A) (L : CompactOpenLevel (Cover F ζ hζ q))
    (hL : (L.toOpenSubgroup : Subgroup (Cover F ζ hζ q)) ≤ I.compact.toOpenSubgroup)
    (ε : Sign) (z : ℂ) (ψ : centerCompactLevel F ζ hζ q T A I ε L)
    (g j : Cover F ζ hζ q) (hj : j ∈ L.toOpenSubgroup) :
    (centerCompactTrivialization F ζ hζ q T A I ε z ψ.val).val (g * j) =
      (centerCompactTrivialization F ζ hζ q T A I ε z ψ.val).val g := by
  let f := centerCompactTrivialization F ζ hζ q T A I ε z ψ.val
  let k := I.compactPart g
  let k' : I.compact.toOpenSubgroup := ⟨(k : Cover F ζ hζ q) * j,
    I.compact.toOpenSubgroup.mul_mem k.property (hL hj)⟩
  have hk : f.val (k : Cover F ζ hζ q) = ψ.val.val k := by
    change centerInducingAction F ζ hζ q T A ε z (I.borelPart (k : Cover F ζ hζ q))
      (ψ.val.val (I.compactPart (k : Cover F ζ hζ q))) = _
    rw [I.borelPart_compact, I.compactPart_compact, map_one]
    rfl
  have hk' : f.val (k' : Cover F ζ hζ q) = ψ.val.val k' := by
    change centerInducingAction F ζ hζ q T A ε z (I.borelPart (k' : Cover F ζ hζ q))
      (ψ.val.val (I.compactPart (k' : Cover F ζ hζ q))) = _
    rw [I.borelPart_compact, I.compactPart_compact, map_one]
    rfl
  have he : ψ.val.val k' = ψ.val.val k := ψ.property ⟨j, hj⟩ k k' rfl
  change f.val (g * j) = f.val g
  conv_lhs => rw [I.decomposition g, mul_assoc]
  change f.val ((I.borelPart g : Cover F ζ hζ q) * (k' : Cover F ζ hζ q)) = _
  rw [f.property.1, hk', he, ← hk, ← f.property.1, ← I.decomposition g]

private theorem small_region_subset_nhds (U : Set (LocalField F q))
    (hU : U ∈ nhds (0 : LocalField F q)) :
    ∃ N : ℕ, ∀ v ∈ smallRegion F q N, (v : LocalField F q) ∈ U := by
  obtain ⟨γ, hγ, hγU⟩ := (IsValuativeTopology.hasBasis_nhds_zero' (LocalField F q)).mem_iff.mp hU
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
  let m : ℤ := WithZero.log (e γ)
  refine ⟨m.natAbs, ?_⟩
  intro v hv
  apply hγU
  change valuation (LocalField F q) (v : LocalField F q) < γ
  apply e.toOrderIso.lt_iff_lt.mp
  have hv0 : e (valuation (LocalField F q) (v : LocalField F q)) ≠ 0 :=
    (map_ne_zero e).2 (by simpa using v.ne_zero)
  have hγ0 : e γ ≠ 0 := (map_ne_zero e).2 hγ
  apply (WithZero.log_lt_log hv0 hγ0).mp
  change valuationIndex F q v < m
  have hm : -(m.natAbs : ℤ) ≤ m := by omega
  exact lt_of_lt_of_le hv hm

theorem uniform_forward_germ (I : IwasawaData A) (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (J : CenterStandardFamily F ζ hζ q T A I μ) (B : Binding F ζ hζ q A P)
    (rep : D → H₀) (hrep : ∀ d, T.π (rep d) = d) (d : D)
    (φ : LocalField F q → ℂ) (hφ : IsLocallyConstant φ) (hcφ : HasCompactSupport φ) :
    ∃ N₀ : ℕ, ∀ (r : ℂˣ), IsRegular F q r →
      ∀ v ∈ smallRegion F q N₀,
        (forwardSection F ζ hζ q T A P I μ J B rep hrep d φ hφ hcφ r).val
          (openCoordinate F ζ hζ q (v : LocalField F q)) =
        (forwardSection F ζ hζ q T A P I μ J B rep hrep d φ hφ hcφ r).val
          (openCoordinate F ζ hζ q 0) := by
  classical
  obtain ⟨L, hL, ψ, hψ⟩ := FiniteAnnulusSteps.compact_profile_uniform_laurent
    F ζ hζ q T A P I B rep hrep d φ hφ hcφ
  obtain ⟨χ, hχ⟩ := FiniteAnnulusSteps.forward_uniform_laurent_numerator
    F ζ hζ q T A P I μ J B rep hrep d φ hφ hcφ L hL ψ hψ
  have hn : Continuous (nLift F ζ hζ q) := by
    have he : nLift F ζ hζ q = fun s =>
        (A.upperRoot (Multiplicative.ofAdd s) : Cover F ζ hζ q) := by
      funext s
      exact (B.upper_eq s).symm
    rw [he]
    exact continuous_subtype_val.comp (A.upperRoot_continuous.comp continuous_ofAdd)
  have hn0 : nLift F ζ hζ q 0 = 1 := by
    rw [← B.upper_eq]
    change (A.upperRoot 1 : Cover F ζ hζ q) = 1
    simp
  have hU : {x : LocalField F q | nLift F ζ hζ q x ∈ L.toOpenSubgroup} ∈
      nhds (0 : LocalField F q) := by
    exact hn.continuousAt.preimage_mem_nhds
      (L.toOpenSubgroup.isOpen.mem_nhds (by rw [hn0]; exact L.toOpenSubgroup.one_mem))
  obtain ⟨N, hN⟩ := small_region_subset_nhds F q _ hU
  refine ⟨N, ?_⟩
  intro r hr v hv
  rw [hχ r hr]
  have he : openCoordinate F ζ hζ q (v : LocalField F q) =
      openCoordinate F ζ hζ q 0 * nLift F ζ hζ q (v : LocalField F q) := by
    simp [openCoordinate, hn0]
  rw [he]
  exact compact_level_right_invariant F ζ hζ q T A I L hL .minus
    (-additiveParameter F q r)
    ((1 - t F q (r : ℂ))⁻¹ • χ.sum (fun n f => (r : ℂ) ^ n • f))
    _ _ (hN v hv)

end
end DedekindZetaZeroFree.KPRankOneReverseLaurentShellExpansion.SmallTail

end

section
namespace DedekindZetaZeroFree.KPRankOneReverseLaurentShellExpansion.SmallTail

open scoped NumberField Valued ValuativeRel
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

private theorem units_borel (K : Type*) [Field K] [TopologicalSpace K]
    [IsTopologicalDivisionRing K] [MeasurableSpace K] [BorelSpace K] : BorelSpace Kˣ := by
  constructor
  change MeasurableSpace.comap Units.val ‹MeasurableSpace K› = borel Kˣ
  rw [BorelSpace.measurable_eq (α := K),
    (Units.isEmbedding_val₀ (G₀ := K)).isInducing.eq_induced, borel_comap]

private theorem block_measurable (N n : ℕ) :
    MeasurableSet {v : (LocalField F q)ˣ | -((N + 3 * n + 3 : ℕ) : ℤ) ≤
      valuationIndex F q v ∧ valuationIndex F q v < -((N + 3 * n : ℕ) : ℤ)} := by
  letI : BorelSpace (LocalField F q)ˣ := units_borel (LocalField F q)
  have hc : IsLocallyConstant (valuationIndex F q) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro v
    have hv : valuation (LocalField F q) (v : LocalField F q) ≠ 0 :=
      (valuation (LocalField F q)).ne_zero_iff.mpr v.ne_zero
    have he := (valuation (LocalField F q)).locally_const hv
    filter_upwards [Units.continuous_val.continuousAt.preimage_mem_nhds he] with w hw
    exact congrArg (fun a => WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt
      (LocalField F q) a)) hw
  exact (isClosed_le continuous_const hc.continuous).measurableSet.inter
    (isOpen_lt hc.continuous continuous_const).measurableSet

private lemma norm_mul (x y : (LocalField F q)ˣ) (z : ℂ) :
    normPower (LocalField F q) (x * y) z =
      normPower (LocalField F q) x z * normPower (LocalField F q) y z := by
  rw [normPower, localAbs_mul, Real.log_mul (ne_of_gt (localAbs_pos _ x))
    (ne_of_gt (localAbs_pos _ y)), Complex.ofReal_add, mul_add, Complex.exp_add]
  rfl
private lemma norm_pow (x : (LocalField F q)ˣ) (n : ℕ) (z : ℂ) :
    normPower (LocalField F q) (x ^ n) z = normPower (LocalField F q) x (n * z) := by
  have ha : localAbs (LocalField F q) (x ^ n) = localAbs (LocalField F q) x ^ n := by
    induction n with
    | zero => simp [localAbs_one]
    | succ n ih => rw [pow_succ, localAbs_mul, ih, pow_succ]
  simp only [normPower, ha, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast]
  congr 1
  ring
private lemma norm_inv (x : (LocalField F q)ˣ) (z : ℂ) :
    normPower (LocalField F q) x⁻¹ z = (normPower (LocalField F q) x z)⁻¹ := by
  have ha : localAbs (LocalField F q) x⁻¹ = (localAbs (LocalField F q) x)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← localAbs_mul, inv_mul_cancel, localAbs_one]
  simp [normPower, ha, Real.log_inv, Complex.exp_neg, mul_neg]
private lemma norm_add (x : (LocalField F q)ˣ) (z w : ℂ) :
    normPower (LocalField F q) x (z + w) = normPower (LocalField F q) x z * normPower (LocalField F q) x w := by
  simp [normPower, add_mul, Complex.exp_add]

theorem rootTorus_cube_translate (B : Binding F ζ hζ q A P)
    (v y : (LocalField F q)ˣ) :
    B.rootTorus (v * y ^ 3) = B.rootTorus v * (A.cubeLift (y ^ 2) : H₀) := by
  apply A.torus_injective
  apply Subtype.ext
  simp only [map_mul, Subgroup.coe_mul]
  rw [B.torus_eq, B.torus_eq, SignedBlockAlgebra.cube_sheet F ζ hζ q T A P B]
  rw [hLift, hLift, KPPGLLocalCover.A_mul]
  have hb : KPHilbert.B3 F ζ hζ (Sum.inr q) (v ^ 2) ((y ^ 2) ^ 3) = 1 := by
    rw [(KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.2.1,
      SignedBlockAlgebra.BcubeL, inv_one]
  simp only [hb, one_pow, map_one, one_mul]
  congr 1
  rw [mul_pow]
  congr 1
  simp only [← pow_mul]

private theorem center_cube_scalar (y : (LocalField F q)ˣ) (V : CenterModule T) :
    centerTorus F ζ hζ q T A .minus (A.cubeLift y : H₀) V =
      normPower (LocalField F q) y⁻¹ (1 / 2) • V := by
  apply Subtype.ext
  funext h
  change V.val (h * A.weyl (A.cubeLift y : H₀)) = _
  rw [← A.weylCenter_coe, A.weyl_cube]
  rw [Subgroup.mem_center_iff.mp (T.central (A.cubeLift y⁻¹).property) h,
    V.property (A.cubeLift y⁻¹) h]
  change (T.ω (A.cubeLift y⁻¹) : ℂ) * V.val h = _
  rw [A.exceptional_cube, norm_pow]
  norm_num

set_option maxHeartbeats 800000 in

theorem constant_kernel_cube_translate (B : Binding F ζ hζ q A P)
    (V : CenterModule T) (r : ℂˣ) (lam : ℂ) (h : H₀)
    (v y : (LocalField F q)ˣ) :
    (B.eta (kappa F ζ hζ q (v * y ^ 3) 0) : ℂ) *
      (reverseRoot F ζ hζ q T A P B r (v * y ^ 3) V).val h *
      normPower (LocalField F q) (v * y ^ 3) lam =
    ((B.eta (kappa F ζ hζ q v 0) : ℂ) *
      (reverseRoot F ζ hζ q T A P B r v V).val h *
      normPower (LocalField F q) v lam) *
      normPower (LocalField F q) y (-1 - 6 * additiveParameter F q r + 3 * lam) := by
  rw [SignedBlockAlgebra.kappa_eq_one, SignedBlockAlgebra.kappa_eq_one]
  simp only [map_one, Units.val_one, one_mul]
  unfold reverseRoot
  simp only [LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [rootTorus_cube_translate, map_mul]
  change normPower (LocalField F q) ((v * y ^ 3) ^ 2) (-additiveParameter F q r) *
    (centerTorus F ζ hζ q T A .minus (B.rootTorus v)
      (centerTorus F ζ hζ q T A .minus (A.cubeLift (y ^ 2) : H₀) V)).val h *
    normPower (LocalField F q) (v * y ^ 3) lam = _
  rw [center_cube_scalar, map_smul]
  simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  simp only [mul_pow, norm_mul, norm_pow, inv_pow, norm_inv]
  have hn (x : (LocalField F q)ˣ) (z : ℂ) :
      (normPower (LocalField F q) x z)⁻¹ = normPower (LocalField F q) x (-z) := by
    simp [normPower, neg_mul, Complex.exp_neg]
  rw [hn]
  norm_num only [Nat.cast_ofNat, mul_one] at *
  rw [show -1 - 6 * additiveParameter F q r + 3 * lam =
    (3 * (2 * -additiveParameter F q r) + -1) + 3 * lam by ring,
    norm_add, norm_add]
  ring

private theorem index_mul (u v : (LocalField F q)ˣ) :
    valuationIndex F q (u * v) = valuationIndex F q u + valuationIndex F q v := by
  simp only [valuationIndex, Units.val_mul, map_mul]
  rw [WithZero.log_mul]
  all_goals simp

private theorem index_pow (u : (LocalField F q)ˣ) (n : ℕ) :
    valuationIndex F q (u ^ n) = (n : ℤ) * valuationIndex F q u := by
  induction n with
  | zero => simp [valuationIndex]
  | succ n ih => rw [pow_succ, index_mul, ih]; push_cast; ring

theorem cube_step_scalar (r : ℂˣ) (lam : ℂ) (y : (LocalField F q)ˣ) (n : ℕ)
    (hy : valuationIndex F q y = -(n : ℤ)) :
    normPower (LocalField F q) y (-1 - 6 * additiveParameter F q r + 3 * lam) =
      ((t F q (r : ℂ))⁻¹ * Q F q lam ^ 3) ^ n := by
  have hq : 0 < (residueCardinality (LocalField F q) : ℝ) := by
    unfold residueCardinality
    exact_mod_cast Nat.card_pos
  have hlog : (Real.log (residueCardinality (LocalField F q) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.log_pos (by exact_mod_cast (Finite.one_lt_card :
      1 < residueCardinality (LocalField F q)))).ne'
  have hl : (Real.log (localAbs (LocalField F q) y) : ℂ) =
      -(n : ℂ) * (Real.log (residueCardinality (LocalField F q) : ℝ) : ℂ) := by
    rw [localAbs, Real.log_rpow hq]
    simp only [Complex.ofReal_mul, Complex.ofReal_intCast]
    change (valuationIndex F q y : ℂ) * _ = _
    simp [hy]
  have he : Complex.exp ((1 + 6 * additiveParameter F q r - 3 * lam) *
      (Real.log (residueCardinality (LocalField F q) : ℝ) : ℂ)) =
      (t F q (r : ℂ))⁻¹ * Q F q lam ^ 3 := by
    unfold additiveParameter
    rw [show (1 + 6 * (-Complex.log (r : ℂ) /
      (Real.log (residueCardinality (LocalField F q) : ℝ) : ℂ)) - 3 * lam) *
      (Real.log (residueCardinality (LocalField F q) : ℝ) : ℂ) =
      (Real.log (residueCardinality (LocalField F q) : ℝ) : ℂ) -
        6 * Complex.log (r : ℂ) -
        3 * (lam * (Real.log (residueCardinality (LocalField F q) : ℝ) : ℂ)) by
          field_simp; ring]
    rw [Complex.exp_sub, Complex.exp_sub]
    rw [show (6 : ℂ) = ((6 : ℕ) : ℂ) by norm_num, Complex.exp_nat_mul,
      Complex.exp_log r.ne_zero]
    rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.exp_nat_mul]
    have hqe : Complex.exp (Real.log (residueCardinality (LocalField F q) : ℝ) : ℂ) =
        (residueCardinality (LocalField F q) : ℂ) := by
      rw [← Complex.ofReal_exp, Real.exp_log hq]
      norm_cast
    rw [hqe]
    unfold t Q
    rw [neg_mul, Complex.exp_neg]
    field_simp
  rw [normPower, hl]
  rw [show (-1 - 6 * additiveParameter F q r + 3 * lam) *
      (-(n : ℂ) * (Real.log (residueCardinality (LocalField F q) : ℝ) : ℂ)) =
      (n : ℂ) * ((1 + 6 * additiveParameter F q r - 3 * lam) *
      (Real.log (residueCardinality (LocalField F q) : ℝ) : ℂ)) by ring,
    Complex.exp_nat_mul, he]

private theorem multiplicative_haar (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure] :
    (multiplicativeMeasure F q μ).IsHaarMeasure := by
  let K := LocalField F q
  letI := IsTopologicalAddGroup.rightUniformSpace K
  haveI := isUniformAddGroup_of_addCommGroup (G := K)
  have hc : IsCompact (KPCubicUnitIndices.Integers K : Set K) :=
    IsNonarchimedeanLocalField.isCompact_closedBall K 1
  have ho : IsOpen (KPCubicUnitIndices.Integers K : Set K) := (valuation K).isOpen_integer
  have hp : 0 < μ (KPCubicUnitIndices.Integers K : Set K) :=
    ho.measure_pos (μ := μ) ⟨0, by simp⟩
  exact (kp_rankone_cubic_haar_power_measure K μ _
    (ENNReal.toReal_pos hp.ne' hc.measure_lt_top.ne)
    (ENNReal.ofReal_toReal hc.measure_lt_top.ne).symm).1

theorem small_block_cube_translate (N n : ℕ) (y v : (LocalField F q)ˣ)
    (hy : valuationIndex F q y = -(n : ℤ)) :
    y ^ 3 * v ∈ {v : (LocalField F q)ˣ | -((N + 3 * n + 3 : ℕ) : ℤ) ≤
      valuationIndex F q v ∧ valuationIndex F q v < -((N + 3 * n : ℕ) : ℤ)} ↔
    v ∈ {v : (LocalField F q)ˣ | -((N + 3 : ℕ) : ℤ) ≤
      valuationIndex F q v ∧ valuationIndex F q v < -(N : ℤ)} := by
  simp only [Set.mem_setOf_eq, index_mul, index_pow, hy]
  push_cast
  omega

theorem constant_kernel_signed_blocks (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (B : Binding F ζ hζ q A P) (V : CenterModule T)
    (N : ℕ) (r : ℂˣ) (lam : ℂ) (h : H₀) (n : ℕ)
    (y : (LocalField F q)ˣ) (hy : valuationIndex F q y = -(n : ℤ)) :
    (∫ v in {v : (LocalField F q)ˣ | -((N + 3 * n + 3 : ℕ) : ℤ) ≤
      valuationIndex F q v ∧ valuationIndex F q v < -((N + 3 * n : ℕ) : ℤ)},
      (B.eta (kappa F ζ hζ q v 0) : ℂ) *
        (reverseRoot F ζ hζ q T A P B r v V).val h *
        normPower (LocalField F q) v lam ∂multiplicativeMeasure F q μ) =
    (∫ v in {v : (LocalField F q)ˣ | -((N + 3 : ℕ) : ℤ) ≤
      valuationIndex F q v ∧ valuationIndex F q v < -(N : ℤ)},
      (B.eta (kappa F ζ hζ q v 0) : ℂ) *
        (reverseRoot F ζ hζ q T A P B r v V).val h *
        normPower (LocalField F q) v lam ∂multiplicativeMeasure F q μ) *
      ((t F q (r : ℂ))⁻¹ * Q F q lam ^ 3) ^ n := by
  letI : BorelSpace (LocalField F q)ˣ := units_borel (LocalField F q)
  letI := multiplicative_haar F q μ
  let ν := multiplicativeMeasure F q μ
  let f : (LocalField F q)ˣ → ℂ := fun v =>
    (B.eta (kappa F ζ hζ q v 0) : ℂ) *
      (reverseRoot F ζ hζ q T A P B r v V).val h * normPower (LocalField F q) v lam
  have he : (fun v : (LocalField F q)ˣ => y ^ 3 * v) ⁻¹'
      {v : (LocalField F q)ˣ | -((N + 3 * n + 3 : ℕ) : ℤ) ≤
      valuationIndex F q v ∧ valuationIndex F q v < -((N + 3 * n : ℕ) : ℤ)} =
      {v : (LocalField F q)ˣ | -((N + 3 : ℕ) : ℤ) ≤
      valuationIndex F q v ∧ valuationIndex F q v < -(N : ℤ)} := by
    ext v
    exact small_block_cube_translate F q N n y v hy
  have hi := (measurePreserving_mul_left ν (y ^ 3)).setIntegral_preimage_emb
    (MeasurableEquiv.mulLeft (y ^ 3)).measurableEmbedding f
    {v : (LocalField F q)ˣ | -((N + 3 * n + 3 : ℕ) : ℤ) ≤
      valuationIndex F q v ∧ valuationIndex F q v < -((N + 3 * n : ℕ) : ℤ)}
  rw [he] at hi
  change (∫ v in _, f v ∂ν) = (∫ v in _, f v ∂ν) * _
  rw [← hi]
  have hf : ∀ v, f (y ^ 3 * v) = f v * ((t F q (r : ℂ))⁻¹ * Q F q lam ^ 3) ^ n := by
    intro v
    dsimp [f]
    rw [mul_comm (y ^ 3), constant_kernel_cube_translate,
      cube_step_scalar F q r lam y n hy]
  simp_rw [hf]
  exact integral_mul_const _ _

private theorem exists_negative_index (n : ℕ) :
    ∃ y : (LocalField F q)ˣ, valuationIndex F q y = -(n : ℤ) := by
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
  obtain ⟨x, hx⟩ := ValuativeRel.valuation_surjective (e.symm (WithZero.exp (-(n : ℤ))))
  have hx0 : x ≠ 0 := by
    intro h
    have he := congrArg e hx
    simp [h, e] at he
    exact WithZero.exp_ne_zero he.symm
  refine ⟨Units.mk0 x hx0, ?_⟩
  simp only [valuationIndex, Units.val_mk0, hx]
  change WithZero.log (e (e.symm (WithZero.exp (-(n : ℤ))))) = _
  simp

theorem initial_signed_block_numerator (I : IwasawaData A) (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (J : CenterStandardFamily F ζ hζ q T A I μ) (B : Binding F ζ hζ q A P)
    (rep : D → H₀) (hrep : ∀ d, T.π (rep d) = d) (d : D)
    (φ : LocalField F q → ℂ) (hφ : IsLocallyConstant φ) (hcφ : HasCompactSupport φ)
    (N : ℕ) :
    ∃ p : H₀ → ShellNumerator, ∀ r : ℂˣ, IsRegular F q r → ∀ lam : ℂ, ∀ h : H₀,
      (∫ v in {v : (LocalField F q)ˣ | -((N + 3 : ℕ) : ℤ) ≤
        valuationIndex F q v ∧ valuationIndex F q v < -(N : ℤ)},
        reverseIntegrand F ζ hζ q T A P I μ J B rep hrep d φ hφ hcφ r lam h v
          ∂multiplicativeMeasure F q μ) =
        evaluateNumerator (p h) r (Q F q lam) / (1 - t F q r) := by
  classical
  obtain ⟨L, hL, ψ, hψ⟩ := FiniteAnnulusSteps.compact_profile_uniform_laurent
    F ζ hζ q T A P I B rep hrep d φ hφ hcφ
  obtain ⟨χ, hχ⟩ := FiniteAnnulusSteps.forward_uniform_laurent_numerator
    F ζ hζ q T A P I μ J B rep hrep d φ hφ hcφ L hL ψ hψ
  obtain ⟨S, c, hc, hexp⟩ := FiniteAnnulusSteps.reverse_compact_laurent_annulus
    F ζ hζ q T A P I μ B L hL χ (N + 3)
  let E : Set (LocalField F q)ˣ := {v | -((N + 3 : ℕ) : ℤ) ≤
    valuationIndex F q v ∧ valuationIndex F q v < -(N : ℤ)}
  have hE : MeasurableSet E := by simpa [E] using block_measurable F q N 0
  have hsub : E ⊆ annulusRegion F q (N + 3) := by
    intro v hv
    change -((N + 3 : ℕ) : ℤ) ≤ valuationIndex F q v ∧
      valuationIndex F q v ≤ ((N + 3 : ℕ) : ℤ)
    dsimp [E] at hv
    push_cast at *
    exact ⟨hv.1, by omega⟩
  refine ⟨fun h => integratedShellNumerator ((multiplicativeMeasure F q μ).restrict E) S (c h), ?_⟩
  intro r hr lam h
  obtain ⟨_, he⟩ := setIntegral_finite_shell_expansion (multiplicativeMeasure F q μ)
    E hE S (c h) (fun ij hij => (hc h ij hij).mono_set hsub) r (Q F q lam)
      (1 - t F q r)
      (reverseIntegrand F ζ hζ q T A P I μ J B rep hrep d φ hφ hcφ r lam h) (by
        intro v hv
        unfold reverseIntegrand
        rw [hχ r hr]
        exact hexp r hr lam h v (hsub hv))
  exact he

theorem signed_block_formula (I : IwasawaData A) (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (J : CenterStandardFamily F ζ hζ q T A I μ) (B : Binding F ζ hζ q A P)
    (rep : D → H₀) (hrep : ∀ d, T.π (rep d) = d) (d : D)
    (φ : LocalField F q → ℂ) (hφ : IsLocallyConstant φ) (hcφ : HasCompactSupport φ)
    (N : ℕ) (hprofile : ∀ (r : ℂˣ), IsRegular F q r →
      ∀ v ∈ smallRegion F q N,
        (forwardSection F ζ hζ q T A P I μ J B rep hrep d φ hφ hcφ r).val
          (openCoordinate F ζ hζ q (v : LocalField F q)) =
        (forwardSection F ζ hζ q T A P I μ J B rep hrep d φ hφ hcφ r).val
          (openCoordinate F ζ hζ q 0)) :
    ∃ p : H₀ → ShellNumerator, ∀ (r : ℂˣ), IsRegular F q r →
      ∀ lam : ℂ, ConvergenceRegion F q r lam → ∀ h : H₀, ∀ n : ℕ,
        (∫ v in {v : (LocalField F q)ˣ | -((N + 3 * n + 3 : ℕ) : ℤ) ≤
          valuationIndex F q v ∧ valuationIndex F q v < -((N + 3 * n : ℕ) : ℤ)},
          reverseIntegrand F ζ hζ q T A P I μ J B rep hrep d φ hφ hcφ r lam h v ∂multiplicativeMeasure F q μ) =
        (evaluateNumerator (p h) r (Q F q lam) / (1 - t F q r)) *
          ((t F q (r : ℂ))⁻¹ * Q F q lam ^ 3) ^ n := by
  classical
  obtain ⟨p, hp⟩ := initial_signed_block_numerator F ζ hζ q T A P I μ J B
    rep hrep d φ hφ hcφ N
  refine ⟨p, ?_⟩
  intro r hr lam hlam h n
  obtain ⟨y, hy⟩ := exists_negative_index F q n
  let V := (forwardSection F ζ hζ q T A P I μ J B rep hrep d φ hφ hcφ r).val
    (openCoordinate F ζ hζ q 0)
  let f : (LocalField F q)ˣ → ℂ := fun v =>
    (B.eta (kappa F ζ hζ q v 0) : ℂ) *
      (reverseRoot F ζ hζ q T A P B r v V).val h * normPower (LocalField F q) v lam
  have he (m : ℕ) :
      (∫ v in {v : (LocalField F q)ˣ | -((N + 3 * m + 3 : ℕ) : ℤ) ≤
        valuationIndex F q v ∧ valuationIndex F q v < -((N + 3 * m : ℕ) : ℤ)},
        reverseIntegrand F ζ hζ q T A P I μ J B rep hrep d φ hφ hcφ r lam h v
          ∂multiplicativeMeasure F q μ) =
      ∫ v in {v : (LocalField F q)ˣ | -((N + 3 * m + 3 : ℕ) : ℤ) ≤
        valuationIndex F q v ∧ valuationIndex F q v < -((N + 3 * m : ℕ) : ℤ)},
        f v ∂multiplicativeMeasure F q μ := by
    apply setIntegral_congr_fun (block_measurable F q N m)
    intro v hv
    have hs : v ∈ smallRegion F q N := by
      change valuationIndex F q v < -(N : ℤ)
      have hu := hv.2
      push_cast at hu
      omega
    unfold reverseIntegrand
    rw [hprofile r hr v hs]
  have h0 : (∫ v in {v : (LocalField F q)ˣ | -((N + 3 : ℕ) : ℤ) ≤
      valuationIndex F q v ∧ valuationIndex F q v < -(N : ℤ)},
      f v ∂multiplicativeMeasure F q μ) =
      evaluateNumerator (p h) r (Q F q lam) / (1 - t F q r) := by
    simpa using (he 0).symm.trans (hp r hr lam h)
  rw [he n]
  have hb := constant_kernel_signed_blocks F ζ hζ q T A P μ B V N r lam h n y hy
  change (∫ v in _, f v ∂multiplicativeMeasure F q μ) = _ at hb
  rw [hb, h0]

end
end DedekindZetaZeroFree.KPRankOneReverseLaurentShellExpansion.SmallTail

end

section
namespace DedekindZetaZeroFree.KPRankOneReverseLaurentShellExpansion

open scoped NumberField Valued ValuativeRel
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

theorem smallTail_valuationIndex_locallyConstant : IsLocallyConstant (valuationIndex F q) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hn : valuation (LocalField F q) (x : LocalField F q) ≠ 0 :=
    (valuation (LocalField F q)).ne_zero_iff.mpr x.ne_zero
  have he : {y : LocalField F q | valuation (LocalField F q) y =
      valuation (LocalField F q) (x : LocalField F q)} ∈ nhds (x : LocalField F q) := by
    open scoped WithZeroTopology in
    have := (IsValuativeTopology.continuous_valuation (R := LocalField F q)).continuousAt
      (x := (x : LocalField F q))
    rw [ContinuousAt, WithZeroTopology.tendsto_of_ne_zero hn] at this
    exact this
  have hp := Units.continuous_val.continuousAt.preimage_mem_nhds he
  filter_upwards [hp] with y hy
  change valuation (LocalField F q) (y : LocalField F q) =
    valuation (LocalField F q) (x : LocalField F q) at hy
  simp only [valuationIndex, hy]

private theorem smallTail_units_borel (K : Type*) [Field K] [TopologicalSpace K]
    [IsTopologicalDivisionRing K] [MeasurableSpace K] [BorelSpace K] : BorelSpace Kˣ := by
  constructor
  change MeasurableSpace.comap Units.val ‹MeasurableSpace K› = borel Kˣ
  rw [BorelSpace.measurable_eq (α := K),
    (Units.isEmbedding_val₀ (G₀ := K)).isInducing.eq_induced, borel_comap]

theorem smallTail_smallRegion_measurable (N : ℕ) : MeasurableSet (smallRegion F q N) := by
  letI : BorelSpace (LocalField F q)ˣ := smallTail_units_borel (LocalField F q)
  exact (isOpen_lt (smallTail_valuationIndex_locallyConstant F q).continuous
    continuous_const).measurableSet

theorem smallTail_ratio_norm_lt_one (r : ℂˣ) (lam : ℂ)
    (hlam : ConvergenceRegion F q r lam) :
    ‖(t F q (r : ℂ))⁻¹ * Q F q lam ^ 3‖ < 1 := by
  have hqpos : 0 < (residueCardinality (LocalField F q) : ℝ) := by
    exact_mod_cast (Nat.card_pos (α := IsLocalRing.ResidueField
      (Valuation.integer (valuation (LocalField F q)))))
  have htpos : 0 < ‖t F q (r : ℂ)‖ := by
    apply norm_pos_iff.mpr
    unfold t
    exact mul_ne_zero (inv_ne_zero (by exact_mod_cast hqpos.ne'))
      (pow_ne_zero _ (Units.ne_zero r))
  have hnormQ : ‖Q F q lam‖ = Real.exp (-lam.re *
      Real.log (residueCardinality (LocalField F q) : ℝ)) := by
    simp only [Q, Complex.norm_exp, Complex.mul_re, Complex.neg_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.neg_im, mul_zero, sub_zero]
  rw [norm_mul, norm_inv, norm_pow, hnormQ, ← Real.exp_nat_mul,
    inv_mul_lt_iff₀ htpos, mul_one]
  convert hlam.2 using 1
  rw [Real.rpow_eq_pow, Real.rpow_def_of_pos hqpos]
  congr 1
  norm_num
  ring

theorem smallTail_factor_ne_zero (r : ℂˣ) (lam : ℂ)
    (hlam : ConvergenceRegion F q r lam) : smallFactor F q r (Q F q lam) ≠ 0 := by
  intro he
  have hz := (sub_eq_zero.mp he).symm
  have hn := smallTail_ratio_norm_lt_one F q r lam hlam
  rw [hz, norm_one] at hn
  exact lt_irrefl _ hn

theorem smallTail_region_blocks (N : ℕ) :
    smallRegion F q N = ⋃ n : ℕ, {v | -((N + 3 * n + 3 : ℕ) : ℤ) ≤
      valuationIndex F q v ∧ valuationIndex F q v < -((N + 3 * n : ℕ) : ℤ)} := by
  ext v
  simp only [smallRegion, Set.mem_setOf_eq, Set.mem_iUnion]
  constructor
  · intro hv
    let k : ℕ := (-valuationIndex F q v - (N : ℤ) - 1).toNat
    have hk : (k : ℤ) = -valuationIndex F q v - (N : ℤ) - 1 := by
      dsimp [k]
      exact Int.toNat_of_nonneg (by omega)
    refine ⟨k / 3, ?_⟩
    have hmod := Nat.mod_lt k (by decide : 0 < 3)
    have hdiv := Nat.mod_add_div k 3
    push_cast
    omega
  · rintro ⟨n, hn⟩
    push_cast at hn
    omega

theorem smallTail_block_measurable (N n : ℕ) :
    MeasurableSet {v : (LocalField F q)ˣ | -((N + 3 * n + 3 : ℕ) : ℤ) ≤
      valuationIndex F q v ∧ valuationIndex F q v < -((N + 3 * n : ℕ) : ℤ)} := by
  letI : BorelSpace (LocalField F q)ˣ := smallTail_units_borel (LocalField F q)
  exact (isClosed_le continuous_const
    (smallTail_valuationIndex_locallyConstant F q).continuous).measurableSet.inter
    (isOpen_lt (smallTail_valuationIndex_locallyConstant F q).continuous
      continuous_const).measurableSet

theorem smallTail_blocks_disjoint (N : ℕ) :
    Pairwise (fun n m : ℕ => Disjoint
      {v : (LocalField F q)ˣ | -((N + 3 * n + 3 : ℕ) : ℤ) ≤
        valuationIndex F q v ∧ valuationIndex F q v < -((N + 3 * n : ℕ) : ℤ)}
      {v : (LocalField F q)ˣ | -((N + 3 * m + 3 : ℕ) : ℤ) ≤
        valuationIndex F q v ∧ valuationIndex F q v < -((N + 3 * m : ℕ) : ℤ)}) := by
  intro n m hnm
  rw [Set.disjoint_left]
  intro v hv hw
  simp only [Set.mem_setOf_eq] at hv hw
  push_cast at hv hw
  omega

theorem smallTail_integral_of_block_data (N : ℕ) (μ : Measure (LocalField F q)ˣ)
    (f : (LocalField F q)ˣ → ℂ) (r : ℂˣ) (lam : ℂ)
    (hlam : ConvergenceRegion F q r lam) (c : ℂ) (M : ℝ)
    (hint : ∀ n : ℕ, IntegrableOn f
      {v | -((N + 3 * n + 3 : ℕ) : ℤ) ≤ valuationIndex F q v ∧
        valuationIndex F q v < -((N + 3 * n : ℕ) : ℤ)} μ)
    (hmajor : ∀ n : ℕ, (∫ v in
      {v | -((N + 3 * n + 3 : ℕ) : ℤ) ≤ valuationIndex F q v ∧
        valuationIndex F q v < -((N + 3 * n : ℕ) : ℤ)}, ‖f v‖ ∂μ) ≤
      M * ‖(t F q (r : ℂ))⁻¹ * Q F q lam ^ 3‖ ^ n)
    (hshell : ∀ n : ℕ, (∫ v in
      {v | -((N + 3 * n + 3 : ℕ) : ℤ) ≤ valuationIndex F q v ∧
        valuationIndex F q v < -((N + 3 * n : ℕ) : ℤ)}, f v ∂μ) =
      c * ((t F q (r : ℂ))⁻¹ * Q F q lam ^ 3) ^ n) :
    IntegrableOn f (smallRegion F q N) μ ∧
      (∫ v in smallRegion F q N, f v ∂μ) = c / smallFactor F q r (Q F q lam) := by
  have hn := smallTail_ratio_norm_lt_one F q r lam hlam
  have hg : Summable (fun n : ℕ =>
      M * ‖(t F q (r : ℂ))⁻¹ * Q F q lam ^ 3‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg _) hn).mul_left M
  have hsum : Summable (fun n : ℕ => ∫ v in
      {v | -((N + 3 * n + 3 : ℕ) : ℤ) ≤ valuationIndex F q v ∧
        valuationIndex F q v < -((N + 3 * n : ℕ) : ℤ)}, ‖f v‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      hmajor hg
  have hi := integrableOn_iUnion_of_summable_integral_norm hint hsum
  rw [← smallTail_region_blocks F q N] at hi
  refine ⟨hi, ?_⟩
  rw [smallTail_region_blocks F q N, integral_iUnion
    (smallTail_block_measurable F q N) (smallTail_blocks_disjoint F q N)
    (by rwa [← smallTail_region_blocks F q N]), tsum_congr hshell,
    tsum_mul_left, tsum_geometric_of_norm_lt_one hn]
  rfl

theorem small_tail_shells    (I : IwasawaData A) (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (J : CenterStandardFamily F ζ hζ q T A I μ) (B : Binding F ζ hζ q A P)
    (rep : D → H₀) (hrep : ∀ d, T.π (rep d) = d) (d : D)
    (φ : LocalField F q → ℂ) (hφ : IsLocallyConstant φ) (hcφ : HasCompactSupport φ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      MeasurableSet (smallRegion F q N) ∧
      ∃ p : H₀ → ShellNumerator, ∀ (r : ℂˣ), IsRegular F q r →
        ∀ lam : ℂ, ConvergenceRegion F q r lam → ∀ h : H₀,
          IntegrableOn
            (reverseIntegrand F ζ hζ q T A P I μ J B rep hrep d φ hφ hcφ r lam h)
            (smallRegion F q N) (multiplicativeMeasure F q μ) ∧
          (∫ v in smallRegion F q N,
            reverseIntegrand F ζ hζ q T A P I μ J B rep hrep d φ hφ hcφ r lam h v
              ∂multiplicativeMeasure F q μ) =
            evaluateNumerator (p h) r (Q F q lam) / ((1 - t F q r) * smallFactor F q r (Q F q lam)) := by
  obtain ⟨N₀, hgerm⟩ := SmallTail.uniform_forward_germ
    F ζ hζ q T A P I μ J B rep hrep d φ hφ hcφ
  refine ⟨N₀, ?_⟩
  intro N hN
  have hprofile : ∀ (r : ℂˣ), IsRegular F q r →
      ∀ v ∈ smallRegion F q N,
        (forwardSection F ζ hζ q T A P I μ J B rep hrep d φ hφ hcφ r).val
          (openCoordinate F ζ hζ q (v : LocalField F q)) =
        (forwardSection F ζ hζ q T A P I μ J B rep hrep d φ hφ hcφ r).val
          (openCoordinate F ζ hζ q 0) := by
    intro r hr v hv
    apply hgerm r hr v
    change valuationIndex F q v < -(N : ℤ) at hv
    change valuationIndex F q v < -(N₀ : ℤ)
    exact lt_of_lt_of_le hv (neg_le_neg (by exact_mod_cast hN))
  obtain ⟨p, hp⟩ := SmallTail.signed_block_formula
    F ζ hζ q T A P I μ J B rep hrep d φ hφ hcφ N hprofile
  refine ⟨smallTail_smallRegion_measurable F q N, p, ?_⟩
  intro r hr lam hlam h
  obtain ⟨M, hint, hmajor⟩ := SmallTail.absolute_block_majorant
    F ζ hζ q T A P I μ J B rep hrep d φ hφ hcφ N hprofile r hr lam hlam h
  have htail := smallTail_integral_of_block_data F q N (multiplicativeMeasure F q μ)
    (reverseIntegrand F ζ hζ q T A P I μ J B rep hrep d φ hφ hcφ r lam h)
    r lam hlam (evaluateNumerator (p h) r (Q F q lam) / (1 - t F q r)) M
    hint hmajor (hp r hr lam hlam h)
  refine ⟨htail.1, ?_⟩
  rw [htail.2, div_div]

end
end DedekindZetaZeroFree.KPRankOneReverseLaurentShellExpansion

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.ReverseRegulatorShellRestriction
section








namespace DedekindZetaZeroFree.KPRankOneReverseRegulatorShells

open scoped NumberField Valued ValuativeRel
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalStoneVonNeumann KPLocalPrincipalSeries KPRankOneShellContinuation
open KPRankOneOpenCellKernel KPRankOneCenterInducedDiagonalComparison
open KPRankOneReverseLaurentShellExpansion
open KPRankOneReverseRegulatorShellsRaw (smallRegion annulusRegion infinityRegion valuationIndex)

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
variable [ValuativeRel (LocalField F q)] [IsNonarchimedeanLocalField (LocalField F q)]

def additiveParameter (r : ℂˣ) : ℂ :=
  -Complex.log (r : ℂ) / (Real.log (residueCardinality (LocalField F q) : ℝ) : ℂ)

theorem root_parameter_additiveParameter (r : ℂˣ) :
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

def t (r : ℂ) : ℂ := (residueCardinality (LocalField F q) : ℂ)⁻¹ * r ^ 6

def IsRegular (r : ℂˣ) : Prop := 1 - t F q (r : ℂ) ≠ 0

def Q (lam : ℂ) : ℂ :=
  Complex.exp (-lam * (Real.log (residueCardinality (LocalField F q) : ℝ) : ℂ))

def ConvergenceRegion (r : ℂˣ) (lam : ℂ) : Prop :=
  lam.re < 1 ∧
    (residueCardinality (LocalField F q) : ℝ).rpow (-3 * lam.re) < ‖t F q (r : ℂ)‖

variable {H₀ D : Type} [Group H₀] [TopologicalSpace H₀] [IsTopologicalGroup H₀]
  [CommGroup D] [Finite D] [DecidableEq D]
variable (T : LocalHeisenbergData H₀ D)
variable (A : LocalBorelData (K := LocalField F q) (G := Cover F ζ hζ q) T)
variable (P : Polarization T)
variable [MeasurableSpace (LocalField F q)] [BorelSpace (LocalField F q)]

def actualSection (B : Binding F ζ hζ q A P)
    (rep : D → H₀) (hrep : ∀ d, T.π (rep d) = d) (d : D)
    (φ : LocalField F q → ℂ) (hφ : IsLocallyConstant φ) (hcφ : HasCompactSupport φ)
    (r : ℂˣ) : centerSectionSpace F ζ hζ q T A .plus (additiveParameter F q r) :=
  Classical.choose (center_pure_coordinate_section F ζ hζ q T A P B rep hrep d
    (additiveParameter F q r) φ hφ hcφ)

theorem actualSection_spec (B : Binding F ζ hζ q A P)
    (rep : D → H₀) (hrep : ∀ d, T.π (rep d) = d) (d : D)
    (φ : LocalField F q → ℂ) (hφ : IsLocallyConstant φ) (hcφ : HasCompactSupport φ)
    (r : ℂˣ) :
    (∀ x, centerCoordinates T rep hrep
      ((actualSection F ζ hζ q T A P B rep hrep d φ hφ hcφ r).val
        (openCoordinate F ζ hζ q x)) = φ x • Pi.single d 1) ∧
    (∀ g : Cover F ζ hζ q,
      (¬ ∃ (b : A.B) (x : LocalField F q),
        g = (b : Cover F ζ hζ q) * openCoordinate F ζ hζ q x) →
      (actualSection F ζ hζ q T A P B rep hrep d φ hφ hcφ r).val g = 0) := by
  unfold actualSection
  exact (Classical.choose_spec (center_pure_coordinate_section F ζ hζ q T A P B rep hrep d
    (additiveParameter F q r) φ hφ hcφ)).1

def forwardSection (I : IwasawaData A) (μ : Measure (LocalField F q))
    (J : CenterStandardFamily F ζ hζ q T A I μ) (B : Binding F ζ hζ q A P)
    (rep : D → H₀) (hrep : ∀ d, T.π (rep d) = d) (d : D)
    (φ : LocalField F q → ℂ) (hφ : IsLocallyConstant φ) (hcφ : HasCompactSupport φ)
    (r : ℂˣ) : centerSectionSpace F ζ hζ q T A .minus (-additiveParameter F q r) :=
  J.op .plus (additiveParameter F q r)
    (actualSection F ζ hζ q T A P B rep hrep d φ hφ hcφ r)

def reverseRoot (B : Binding F ζ hζ q A P) (r : ℂˣ)
    (v : (LocalField F q)ˣ) : CenterModule T →ₗ[ℂ] CenterModule T :=
  normPower (LocalField F q) (v ^ 2) (-additiveParameter F q r) •
    centerTorus F ζ hζ q T A .minus (B.rootTorus v)

theorem center_section_affine_locallyConstant (B : Binding F ζ hζ q A P)
    (ε : Sign) (z : ℂ) (f : centerSectionSpace F ζ hζ q T A ε z) :
    IsLocallyConstant (fun x : LocalField F q => f.val (openCoordinate F ζ hζ q x)) := by
  have hl : IsLocallyConstant f.val := by
    obtain ⟨U, hU⟩ := f.property.2
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    have hc : Continuous (fun y : Cover F ζ hζ q => g⁻¹ * y) :=
      continuous_const.mul continuous_id
    have hmem : ∀ᶠ y : Cover F ζ hζ q in nhds g, g⁻¹ * y ∈ U :=
      hc.continuousAt.preimage_mem_nhds (by simpa using U.isOpen.mem_nhds U.one_mem)
    filter_upwards [hmem] with y hy
    have he := congrFun (hU (g⁻¹ * y) hy) g
    simpa [vectorRightTranslation] using he
  apply hl.comp_continuous
  have hn : Continuous (nLift F ζ hζ q) := by
    have he : nLift F ζ hζ q = fun s =>
        (A.upperRoot (Multiplicative.ofAdd s) : Cover F ζ hζ q) := by
      funext s
      exact (B.upper_eq s).symm
    rw [he]
    exact continuous_subtype_val.comp (A.upperRoot_continuous.comp continuous_ofAdd)
  exact continuous_const.mul hn

def reverseIntegrand (I : IwasawaData A) (μ : Measure (LocalField F q))
    (J : CenterStandardFamily F ζ hζ q T A I μ) (B : Binding F ζ hζ q A P)
    (rep : D → H₀) (hrep : ∀ d, T.π (rep d) = d) (d : D)
    (φ : LocalField F q → ℂ) (hφ : IsLocallyConstant φ) (hcφ : HasCompactSupport φ)
    (r : ℂˣ) (lam : ℂ) (h : H₀) (v : (LocalField F q)ˣ) : ℂ :=
  (B.eta (kappa F ζ hζ q v 0) : ℂ) *
    (reverseRoot F ζ hζ q T A P B r v
      ((forwardSection F ζ hζ q T A P I μ J B rep hrep d φ hφ hcφ r).val
        (openCoordinate F ζ hζ q (v : LocalField F q)))).val h *
    normPower (LocalField F q) v lam

def H (I : IwasawaData A) (μ : Measure (LocalField F q))
    (J : CenterStandardFamily F ζ hζ q T A I μ) (B : Binding F ζ hζ q A P)
    (rep : D → H₀) (hrep : ∀ d, T.π (rep d) = d) (d : D)
    (φ : LocalField F q → ℂ) (hφ : IsLocallyConstant φ) (hcφ : HasCompactSupport φ)
    (r : ℂˣ) (lam : ℂ) (h : H₀) : ℂ :=
  ∫ v : (LocalField F q)ˣ,
    reverseIntegrand F ζ hζ q T A P I μ J B rep hrep d φ hφ hcφ r lam h v
      ∂multiplicativeMeasure F q μ

theorem actualSection_eq_zero_of_profile_eq_zero (B : Binding F ζ hζ q A P)
    (rep : D → H₀) (hrep : ∀ d, T.π (rep d) = d) (d : D)
    (φ : LocalField F q → ℂ) (hφ : IsLocallyConstant φ) (hcφ : HasCompactSupport φ)
    (hzero : φ = 0) (r : ℂˣ) :
    actualSection F ζ hζ q T A P B rep hrep d φ hφ hcφ r = 0 := by
  apply Eq.symm
  exact (Classical.choose_spec (center_pure_coordinate_section F ζ hζ q T A P B rep hrep d
    (additiveParameter F q r) φ hφ hcφ)).2 0 (by simp [hzero])

theorem reverseIntegrand_eq_zero_of_profile_eq_zero (I : IwasawaData A) (μ : Measure (LocalField F q))
    (J : CenterStandardFamily F ζ hζ q T A I μ) (B : Binding F ζ hζ q A P)
    (rep : D → H₀) (hrep : ∀ d, T.π (rep d) = d) (d : D)
    (φ : LocalField F q → ℂ) (hφ : IsLocallyConstant φ) (hcφ : HasCompactSupport φ)
    (hzero : φ = 0) (r : ℂˣ) (lam : ℂ) (h : H₀) :
    reverseIntegrand F ζ hζ q T A P I μ J B rep hrep d φ hφ hcφ r lam h = 0 := by
  funext v
  have hf : forwardSection F ζ hζ q T A P I μ J B rep hrep d φ hφ hcφ r = 0 := by
    unfold forwardSection
    rw [actualSection_eq_zero_of_profile_eq_zero F ζ hζ q T A P B rep hrep d φ hφ hcφ hzero r]
    change (J.op .plus (additiveParameter F q r)) 0 = 0
    exact (J.op .plus (additiveParameter F q r)).map_zero
  simp only [reverseIntegrand, hf]
  change (B.eta (kappa F ζ hζ q v 0) : ℂ) *
    ((reverseRoot F ζ hζ q T A P B r v) 0).val h * normPower (LocalField F q) v lam = 0
  rw [map_zero]
  simp

abbrev ShellNumerator := (ℤ × ℤ) →₀ ℂ

def evaluateNumerator (p : ShellNumerator) (r Q : ℂ) : ℂ :=
  p.sum (fun ij c => c * r ^ ij.1 * Q ^ ij.2)

def shellDenominator (r Q : ℂ) : ℂ :=
  (1 - t F q r) * (1 - (t F q r)⁻¹ * Q ^ 3) *
    (1 - (residueCardinality (LocalField F q) : ℂ) ^ (-3 : ℤ) * Q ^ (-3 : ℤ))

theorem shellDenominator_ne_zero (r : ℂˣ) (hr : IsRegular F q r) (lam : ℂ)
    (hlam : ConvergenceRegion F q r lam) :
    shellDenominator F q r (Q F q lam) ≠ 0 := by
  have hqpos : 0 < (residueCardinality (LocalField F q) : ℝ) := by
    exact_mod_cast (Nat.card_pos (α := IsLocalRing.ResidueField
      (Valuation.integer (valuation (LocalField F q)))))
  have hlog : 0 < Real.log (residueCardinality (LocalField F q) : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (Finite.one_lt_card (α := IsLocalRing.ResidueField
      (Valuation.integer (valuation (LocalField F q)))))
  have htpos : 0 < ‖t F q (r : ℂ)‖ := by
    apply norm_pos_iff.mpr
    unfold t
    exact mul_ne_zero (inv_ne_zero (by exact_mod_cast hqpos.ne'))
      (pow_ne_zero _ (Units.ne_zero r))
  have hnormQ : ‖Q F q lam‖ = Real.exp (-lam.re *
      Real.log (residueCardinality (LocalField F q) : ℝ)) := by
    simp only [Q, Complex.norm_exp, Complex.mul_re, Complex.neg_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.neg_im, mul_zero, sub_zero]
  have hsmall : ‖(t F q (r : ℂ))⁻¹ * Q F q lam ^ 3‖ < 1 := by
    rw [norm_mul, norm_inv, norm_pow, hnormQ, ← Real.exp_nat_mul,
      inv_mul_lt_iff₀ htpos, mul_one]
    convert hlam.2 using 1
    rw [Real.rpow_eq_pow, Real.rpow_def_of_pos hqpos]
    congr 1
    norm_num
    ring
  have hlarge : ‖(residueCardinality (LocalField F q) : ℂ) ^ (-3 : ℤ) *
      Q F q lam ^ (-3 : ℤ)‖ < 1 := by
    rw [norm_mul, norm_zpow, Complex.norm_natCast, norm_zpow, hnormQ]
    rw [zpow_neg, zpow_ofNat, zpow_neg, zpow_ofNat, ← Real.exp_nat_mul,
      ← Real.exp_neg]
    rw [show (residueCardinality (LocalField F q) : ℝ) ^ 3 =
      Real.exp (3 * Real.log (residueCardinality (LocalField F q) : ℝ)) by
        simpa [Real.exp_log hqpos] using
          (Real.exp_nat_mul (Real.log (residueCardinality (LocalField F q) : ℝ)) 3).symm, ← Real.exp_neg, ← Real.exp_add]
    apply Real.exp_lt_one_iff.mpr
    norm_num
    have hlt : lam.re < 1 := hlam.1
    nlinarith [mul_pos (sub_pos.mpr hlt) hlog]
  have hn {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 := by
    intro he
    have : z = 1 := (sub_eq_zero.mp he).symm
    simpa [this] using hz
  exact mul_ne_zero (mul_ne_zero hr (hn hsmall)) (hn hlarge)

abbrev Rr := RatFunc ℂ
abbrev RrQ := RatFunc Rr

def rationalNumerator (p : ShellNumerator) : RrQ :=
  p.sum (fun ij c => RatFunc.C (RatFunc.C c) *
    (RatFunc.C (RatFunc.X : Rr)) ^ ij.1 * (RatFunc.X : RrQ) ^ ij.2)

def rationalDenominator : RrQ :=
  let t' : RrQ := RatFunc.C
    (RatFunc.C (residueCardinality (LocalField F q) : ℂ)⁻¹ * (RatFunc.X : Rr) ^ 6)
  (1 - t') * (1 - t'⁻¹ * (RatFunc.X : RrQ) ^ 3) *
    (1 - RatFunc.C (RatFunc.C
      ((residueCardinality (LocalField F q) : ℂ) ^ (-3 : ℤ))) *
      (RatFunc.X : RrQ) ^ (-3 : ℤ))

def rationalH (p : ShellNumerator) : RrQ :=
  rationalNumerator p / rationalDenominator F q

def evaluateRational (R : RrQ) (r Q : ℂ) : ℂ :=
  RatFunc.eval (RingHom.id ℂ) r
    (RatFunc.eval (RingHom.id Rr) (RatFunc.C Q) R)

 def Good {K L : Type} [Field K] [Field L] (f : K →+* L) (a : L) (x : RatFunc K) (b : L) : Prop :=
  Polynomial.eval₂ f a x.denom ≠ 0 ∧ RatFunc.eval f a x = b
variable {K L : Type} [Field K] [Field L] {f : K →+* L} {a : L}
private lemma good_C (c : K) : Good f a (RatFunc.C c) (f c) := by
  simp [Good]
private lemma good_X : Good f a (RatFunc.X : RatFunc K) a := by
  simp [Good]
private lemma good_mul {x y : RatFunc K} {b c : L} (hx : Good f a x b) (hy : Good f a y c) :
    Good f a (x*y) (b*c) := by
  refine ⟨?_, by rw [RatFunc.eval_mul f a hx.1 hy.1, hx.2, hy.2]⟩
  intro h
  have h' := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero f a (RatFunc.denom_mul_dvd x y) h
  rw [Polynomial.eval₂_mul] at h'
  exact (mul_ne_zero hx.1 hy.1) h'
private lemma good_add {x y : RatFunc K} {b c : L} (hx : Good f a x b) (hy : Good f a y c) :
    Good f a (x+y) (b+c) := by
  refine ⟨?_, by rw [RatFunc.eval_add f a hx.1 hy.1, hx.2, hy.2]⟩
  intro h
  have h' := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero f a (RatFunc.denom_add_dvd x y) h
  rw [Polynomial.eval₂_mul] at h'
  exact (mul_ne_zero hx.1 hy.1) h'
private lemma good_neg {x : RatFunc K} {b : L} (hx : Good f a x b) : Good f a (-x) (-b) := by
  simpa using good_mul (good_C (f := f) (a := a) (-1)) hx
private lemma good_sub {x y : RatFunc K} {b c : L} (hx : Good f a x b) (hy : Good f a y c) :
    Good f a (x-y) (b-c) := by
  simpa [sub_eq_add_neg] using good_add hx (good_neg hy)
private lemma good_one : Good f a (1 : RatFunc K) 1 := by
  simpa using good_C (f := f) (a := a) 1
private lemma good_zero : Good f a (0 : RatFunc K) 0 := by
  simpa using good_C (f := f) (a := a) 0
private lemma good_inv {x : RatFunc K} {b : L} (hx : Good f a x b) (hb : b ≠ 0) :
    Good f a x⁻¹ b⁻¹ := by
  have hnum : Polynomial.eval₂ f a x.num ≠ 0 := by
    intro h
    have : b = 0 := by rw [← hx.2, RatFunc.eval, h, zero_div]
    exact hb this
  have hxn : x ≠ 0 := by
    intro h; subst x; simpa using hnum
  have hi : Polynomial.eval₂ f a x⁻¹.denom ≠ 0 := by
    intro h
    exact hnum (Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero f a (RatFunc.denom_inv_dvd x) h)
  refine ⟨hi, ?_⟩
  have hm := good_mul hx (show Good f a x⁻¹ (RatFunc.eval f a x⁻¹) from ⟨hi, rfl⟩)
  have he : b * RatFunc.eval f a x⁻¹ = 1 := by
    rw [← hm.2, mul_inv_cancel₀ hxn, RatFunc.eval_one]
  apply (mul_left_cancel₀ hb)
  rw [he, mul_inv_cancel₀ hb]
private lemma good_div {x y : RatFunc K} {b c : L} (hx : Good f a x b) (hy : Good f a y c) (hc : c ≠ 0) :
    Good f a (x/y) (b/c) := by
  simpa [div_eq_mul_inv] using good_mul hx (good_inv hy hc)
private lemma good_pow {x : RatFunc K} {b : L} (hx : Good f a x b) (n : ℕ) :
    Good f a (x^n) (b^n) := by
  induction n with
  | zero => simpa using (good_one (f := f) (a := a))
  | succ n hn => simpa [pow_succ] using good_mul hn hx
private lemma good_zpow {x : RatFunc K} {b : L} (hx : Good f a x b) (hb : b ≠ 0) (n : ℤ) :
    Good f a (x^n) (b^n) := by
  cases n with
  | ofNat n => simpa using good_pow hx n
  | negSucc n => simpa [zpow_negSucc] using good_inv (good_pow hx (n+1)) (pow_ne_zero _ hb)
private lemma good_sum {ι : Type*} (s : Finset ι) (x : ι → RatFunc K) (b : ι → L)
    (h : ∀ i ∈ s, Good f a (x i) (b i)) : Good f a (∑ i ∈ s, x i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (good_zero (f := f) (a := a))
  | @insert i s hi hs =>
    simp only [Finset.sum_insert hi]
    exact good_add (h i (Finset.mem_insert_self _ _)) (hs fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma good_geometric {K L : Type} [Field K] [Field L]
    {f : K →+* L} {a : L} {s x c : RatFunc K} {sb xb cb : L}
    (hs : Good f a s sb) (hx : Good f a x xb) (hc : Good f a c cb)
    (hsb : sb ≠ 0) (hxb : xb ≠ 0) :
    Good f a ((1-s) * (1-s⁻¹*x^3) * (1-c*x^(-3 : ℤ)))
      ((1-sb) * (1-sb⁻¹*xb^3) * (1-cb*xb^(-3 : ℤ))) :=
  good_mul (good_mul (good_sub good_one hs)
    (good_sub good_one (good_mul (good_inv hs hsb) (good_pow hx 3))))
    (good_sub good_one (good_mul hc (good_zpow hx hxb (-3))))

private lemma good_numerator_outer (p : ShellNumerator) (Q : ℂ) (hQ : Q ≠ 0) :
    Good (RingHom.id Rr) (RatFunc.C Q) (rationalNumerator p)
      (p.sum (fun ij c => RatFunc.C c * (RatFunc.X : Rr)^ij.1 * (RatFunc.C Q)^ij.2)) := by
  classical
  unfold rationalNumerator Finsupp.sum
  apply good_sum
  intro ij hij
  exact good_mul (good_mul (good_C _) (good_zpow (good_C _) RatFunc.X_ne_zero _))
    (good_zpow good_X (by simpa using hQ) _)

private lemma good_numerator_inner (p : ShellNumerator) (r Q : ℂ) (hr : r ≠ 0) :
    Good (RingHom.id ℂ) r
      (p.sum (fun ij c => RatFunc.C c * (RatFunc.X : Rr)^ij.1 * (RatFunc.C Q)^ij.2))
      (evaluateNumerator p r Q) := by
  classical
  unfold evaluateNumerator Finsupp.sum
  apply good_sum
  intro ij hij
  have hg : Good (RingHom.id ℂ) r ((RatFunc.C Q)^ij.2) (Q^ij.2) := by
    rw [← map_zpow₀]
    exact good_C _
  exact good_mul (good_mul (good_C _) (good_zpow good_X hr _)) hg

private lemma good_t_inner (r : ℂ) :
    Good (RingHom.id ℂ) r
      (RatFunc.C (residueCardinality (LocalField F q) : ℂ)⁻¹ * (RatFunc.X : Rr)^6)
      (t F q r) := by
  unfold t
  exact good_mul (good_C _) (good_pow good_X 6)

private lemma t_ne_zero (r : ℂ) (hr : r ≠ 0) : t F q r ≠ 0 := by
  unfold t
  apply mul_ne_zero _ (pow_ne_zero _ hr)
  apply inv_ne_zero
  exact_mod_cast (Nat.card_pos (α := IsLocalRing.ResidueField
    (Valuation.integer (valuation (LocalField F q))))).ne'

private lemma good_denominator_inner (r Q : ℂ) (hr : r ≠ 0) (hQ : Q ≠ 0) :
    Good (RingHom.id ℂ) r
      ((1 - RatFunc.C (residueCardinality (LocalField F q) : ℂ)⁻¹ * (RatFunc.X : Rr)^6) *
        (1 - (RatFunc.C (residueCardinality (LocalField F q) : ℂ)⁻¹ * (RatFunc.X : Rr)^6)⁻¹ * (RatFunc.C Q)^3) *
        (1 - RatFunc.C ((residueCardinality (LocalField F q) : ℂ)^(-3 : ℤ)) * (RatFunc.C Q)^(-3 : ℤ)))
      (shellDenominator F q r Q) := by
  exact good_geometric (good_t_inner F q r) (good_C Q) (good_C _)
    (t_ne_zero F q r hr) hQ

private lemma good_denominator_outer (Q : ℂ) (hQ : Q ≠ 0) :
    Good (RingHom.id Rr) (RatFunc.C Q) (rationalDenominator F q)
      ((1 - RatFunc.C (residueCardinality (LocalField F q) : ℂ)⁻¹ * (RatFunc.X : Rr)^6) *
        (1 - (RatFunc.C (residueCardinality (LocalField F q) : ℂ)⁻¹ * (RatFunc.X : Rr)^6)⁻¹ * (RatFunc.C Q)^3) *
        (1 - RatFunc.C ((residueCardinality (LocalField F q) : ℂ)^(-3 : ℤ)) * (RatFunc.C Q)^(-3 : ℤ))) := by
  have hs : RatFunc.C (residueCardinality (LocalField F q) : ℂ)⁻¹ * (RatFunc.X : Rr)^6 ≠ 0 := by
    apply mul_ne_zero _ (pow_ne_zero _ RatFunc.X_ne_zero)
    simp only [ne_eq, map_eq_zero, inv_eq_zero]
    exact_mod_cast (Nat.card_pos (α := IsLocalRing.ResidueField
      (Valuation.integer (valuation (LocalField F q))))).ne'
  unfold rationalDenominator
  exact good_geometric
    (good_C (RatFunc.C (residueCardinality (LocalField F q) : ℂ)⁻¹ * (RatFunc.X : Rr)^6))
    good_X (good_C (RatFunc.C ((residueCardinality (LocalField F q) : ℂ)^(-3 : ℤ))))
    hs (by simpa using hQ)

theorem evaluateRational_rationalH (p : ShellNumerator) (r Q : ℂ)
    (hr : r ≠ 0) (hQ : Q ≠ 0) (hden : shellDenominator F q r Q ≠ 0) :
    evaluateRational (rationalH F q p) r Q =
      evaluateNumerator p r Q / shellDenominator F q r Q := by
  have hi := good_denominator_inner F q r Q hr hQ
  have hd :
      (1 - RatFunc.C (residueCardinality (LocalField F q) : ℂ)⁻¹ * (RatFunc.X : Rr)^6) *
        (1 - (RatFunc.C (residueCardinality (LocalField F q) : ℂ)⁻¹ * (RatFunc.X : Rr)^6)⁻¹ * (RatFunc.C Q)^3) *
        (1 - RatFunc.C ((residueCardinality (LocalField F q) : ℂ)^(-3 : ℤ)) * (RatFunc.C Q)^(-3 : ℤ)) ≠ 0 := by
    intro hz
    have : shellDenominator F q r Q = 0 := by rw [← hi.2, hz, RatFunc.eval_zero]
    exact hden this
  have ho := good_div (good_numerator_outer p Q hQ) (good_denominator_outer F q Q hQ) hd
  unfold evaluateRational rationalH
  rw [ho.2]
  exact (good_div (good_numerator_inner p r Q hr) hi hden).2

def restrictionAtOne (p : ShellNumerator) : Rr :=
  RatFunc.eval (RingHom.id Rr) 1 (rationalH F q p)

private lemma denominator_one_ne_zero :
    (1 - RatFunc.C (residueCardinality (LocalField F q) : ℂ)⁻¹ * (RatFunc.X : Rr)^6) *
      (1 - (RatFunc.C (residueCardinality (LocalField F q) : ℂ)⁻¹ * (RatFunc.X : Rr)^6)⁻¹) *
      (1 - RatFunc.C ((residueCardinality (LocalField F q) : ℂ)^(-3 : ℤ))) ≠ 0 := by
  have hq : (1 : ℝ) < residueCardinality (LocalField F q) := by
    exact_mod_cast (Finite.one_lt_card (α := IsLocalRing.ResidueField
      (Valuation.integer (valuation (LocalField F q)))))
  have hqn : (residueCardinality (LocalField F q) : ℂ) ≠ 0 := by
    exact_mod_cast (lt_trans zero_lt_one hq).ne'
  have hq1 : (residueCardinality (LocalField F q) : ℂ) ≠ 1 := by
    exact_mod_cast hq.ne'
  have hq3 : (residueCardinality (LocalField F q) : ℂ)^3 ≠ 1 := by
    exact_mod_cast (one_lt_pow₀ hq (by decide : (3 : ℕ) ≠ 0)).ne'
  have hn : shellDenominator F q 1 1 ≠ 0 := by
    simp only [shellDenominator, t, one_pow, one_zpow, mul_one, inv_inv, zpow_neg,
      zpow_ofNat]
    apply mul_ne_zero
    · apply mul_ne_zero
      · apply sub_ne_zero.mpr
        intro he
        exact hq1 (inv_eq_one.mp he.symm)
      · exact sub_ne_zero.mpr (Ne.symm hq1)
    · apply sub_ne_zero.mpr
      simp only [inv_one, mul_one]
      intro he
      exact hq3 (inv_eq_one.mp he.symm)
  have hg := good_denominator_inner F q 1 1 one_ne_zero one_ne_zero
  simp only [one_pow, one_zpow, map_one, mul_one] at hg
  intro hz
  exact hn (by rw [← hg.2, hz, RatFunc.eval_zero])

private lemma good_H_one (p : ShellNumerator) :
    Good (RingHom.id Rr) (1 : Rr) (rationalH F q p)
      ((p.sum (fun ij c => RatFunc.C c * (RatFunc.X : Rr)^ij.1)) /
        ((1 - RatFunc.C (residueCardinality (LocalField F q) : ℂ)⁻¹ * (RatFunc.X : Rr)^6) *
          (1 - (RatFunc.C (residueCardinality (LocalField F q) : ℂ)⁻¹ * (RatFunc.X : Rr)^6)⁻¹) *
          (1 - RatFunc.C ((residueCardinality (LocalField F q) : ℂ)^(-3 : ℤ))))) := by
  have hn := good_numerator_outer p 1 one_ne_zero
  have hd := good_denominator_outer F q 1 one_ne_zero
  simp only [map_one, one_zpow, one_pow, mul_one] at hn hd
  exact good_div hn hd (denominator_one_ne_zero F q)

theorem restrictionAtOne_eq (p : ShellNumerator) :
    restrictionAtOne F q p =
      (p.sum (fun ij c => RatFunc.C c * (RatFunc.X : Rr) ^ ij.1)) /
        ((1 - RatFunc.C (residueCardinality (LocalField F q) : ℂ)⁻¹ *
            (RatFunc.X : Rr) ^ 6) *
          (1 - (RatFunc.C (residueCardinality (LocalField F q) : ℂ)⁻¹ *
            (RatFunc.X : Rr) ^ 6)⁻¹) *
          (1 - RatFunc.C ((residueCardinality (LocalField F q) : ℂ) ^ (-3 : ℤ)))) := by
  exact (good_H_one F q p).2

end
end DedekindZetaZeroFree.KPRankOneReverseRegulatorShells

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.Cubic.CenterTranslatedPureSectionSpanning
section







open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory ValuativeRel

namespace DedekindZetaZeroFree.KPActualResidueSources

open KPLocalStoneVonNeumann KPLocalPrincipalSeries KPRankOneOpenCellKernel
open KPRankOneCenterInducedDiagonalComparison KPRankOneReverseRegulatorShells
open KPActualScalarBinding

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
variable (S : ActualKPBinding F ζ hζ q) (P : Polarization S.heisenberg)
variable [DecidableEq S.D]

omit [DecidableEq S.D] in

theorem center_compact_level_global_fixed
    (J : CompactOpenLevel (Cover F ζ hζ q))
    (hJ : J.toOpenSubgroup ≤ S.iwasawa.compact.toOpenSubgroup) (z : ℂ)
    (a : centerSectionSpace F ζ hζ q S.heisenberg S.borel .plus z)
    (ha : (centerCompactTrivialization F ζ hζ q S.heisenberg S.borel
      S.iwasawa .plus z).symm a ∈
      centerCompactLevel F ζ hζ q S.heisenberg S.borel S.iwasawa .plus J) :
    ∀ (j : J.toOpenSubgroup) (x : Cover F ζ hζ q), a.val (x * j.val) = a.val x := by
  intro j x
  let k := S.iwasawa.compactPart x
  let kj : S.iwasawa.compact.toOpenSubgroup := ⟨k.val * j.val,
    S.iwasawa.compact.toOpenSubgroup.mul_mem k.property (hJ j.property)⟩
  have hk := ha j k kj rfl
  change a.val kj.val = a.val k.val at hk
  rw [S.iwasawa.decomposition x]
  rw [mul_assoc, a.property.1, a.property.1]
  exact congrArg (centerInducingAction F ζ hζ q S.heisenberg S.borel .plus z
    (S.iwasawa.borelPart x)) hk

def center_conjugate_common_level
    {N : ℕ} (J : CompactOpenLevel (Cover F ζ hζ q))
    (J₀ : Fin N → CompactOpenLevel (Cover F ζ hζ q))
    (g : Fin N → Cover F ζ hζ q) : CompactOpenLevel (Cover F ζ hζ q) :=
  let U := J.toOpenSubgroup ⊓ Finset.univ.inf (fun i : Fin N => (J₀ i).toOpenSubgroup.comap
    (MulAut.conj (g i)⁻¹).toMonoidHom
    (by change Continuous (fun x : Cover F ζ hζ q => (g i)⁻¹ * x * ((g i)⁻¹)⁻¹); fun_prop))
  ⟨U, J.isCompact.of_isClosed_subset U.isClosed (fun _ hx => hx.1)⟩

theorem center_conjugate_common_level_le
    {N : ℕ} (J : CompactOpenLevel (Cover F ζ hζ q))
    (J₀ : Fin N → CompactOpenLevel (Cover F ζ hζ q))
    (g : Fin N → Cover F ζ hζ q) :
    (center_conjugate_common_level F ζ hζ q J J₀ g).toOpenSubgroup ≤ J.toOpenSubgroup :=
  inf_le_left

theorem center_conjugate_common_level_le_conjugate
    {N : ℕ} (J : CompactOpenLevel (Cover F ζ hζ q))
    (J₀ : Fin N → CompactOpenLevel (Cover F ζ hζ q))
    (g : Fin N → Cover F ζ hζ q) (i : Fin N) :
    (center_conjugate_common_level F ζ hζ q J J₀ g).toOpenSubgroup ≤
      (J₀ i).toOpenSubgroup.comap (MulAut.conj (g i)⁻¹).toMonoidHom
      (by change Continuous (fun x : Cover F ζ hζ q => (g i)⁻¹ * x * ((g i)⁻¹)⁻¹); fun_prop) :=
  inf_le_right.trans (Finset.inf_le (Finset.mem_univ i))

omit [DecidableEq S.D] in

theorem center_translated_common_level_fixed
    {N : ℕ} (J : CompactOpenLevel (Cover F ζ hζ q))
    (J₀ : Fin N → CompactOpenLevel (Cover F ζ hζ q))
    (hJ₀ : ∀ i, (J₀ i).toOpenSubgroup ≤ S.iwasawa.compact.toOpenSubgroup)
    (g : Fin N → Cover F ζ hζ q) (z : ℂ)
    (a : Fin N → centerSectionSpace F ζ hζ q S.heisenberg S.borel .plus z)
    (ha : ∀ i, (centerCompactTrivialization F ζ hζ q S.heisenberg S.borel
      S.iwasawa .plus z).symm (a i) ∈
      centerCompactLevel F ζ hζ q S.heisenberg S.borel S.iwasawa .plus (J₀ i)) :
    ∀ i, (centerCompactTrivialization F ζ hζ q S.heisenberg S.borel
      S.iwasawa .plus z).symm
      (centerPrincipalSeries F ζ hζ q S.heisenberg S.borel .plus z (g i) (a i)) ∈
      centerCompactLevel F ζ hζ q S.heisenberg S.borel S.iwasawa .plus
        (center_conjugate_common_level F ζ hζ q J J₀ g) := by
  intro i j k k' hk
  let jg : (J₀ i).toOpenSubgroup := ⟨(g i)⁻¹ * j.val * (g i), by
    have hj := center_conjugate_common_level_le_conjugate F ζ hζ q J J₀ g i j.property
    change (g i)⁻¹ * j.val * ((g i)⁻¹)⁻¹ ∈ (J₀ i).toOpenSubgroup at hj
    simpa only [inv_inv] using hj⟩
  have h := center_compact_level_global_fixed F ζ hζ q S (J₀ i) (hJ₀ i) z
    (a i) (ha i) jg (k.val * g i)
  change (a i).val (k'.val * g i) = (a i).val (k.val * g i)
  rw [hk]
  simpa [jg, mul_assoc] using h

theorem actual_pure_sections_individual_and_translated_levels
    {N : ℕ} (J : CompactOpenLevel (Cover F ζ hζ q))
    (g : Fin N → Cover F ζ hζ q)
    (rep : S.D → KPExceptionalRaw.actualTorus F ζ hζ q)
    (hrep : ∀ d, S.heisenberg.π (rep d) = d) (d : Fin N → S.D)
    (φ : Fin N → LocalField F q → ℂ)
    (hφ : ∀ i, IsLocallyConstant (φ i)) (hcφ : ∀ i, HasCompactSupport (φ i)) (r : ℂˣ) :
    ∃ (J₀ : Fin N → CompactOpenLevel (Cover F ζ hζ q))
      (L : CompactOpenLevel (Cover F ζ hζ q)),
      L.toOpenSubgroup ≤ J.toOpenSubgroup ∧
      (∀ i, (J₀ i).toOpenSubgroup ≤ S.iwasawa.compact.toOpenSubgroup) ∧
      (∀ i, L.toOpenSubgroup ≤ (J₀ i).toOpenSubgroup.comap
        (MulAut.conj (g i)⁻¹).toMonoidHom
        (by change Continuous (fun x : Cover F ζ hζ q => (g i)⁻¹ * x * ((g i)⁻¹)⁻¹); fun_prop)) ∧
      (let a := fun i => actualSection F ζ hζ q S.heisenberg S.borel P (S.openCell P)
          rep hrep (d i) (φ i) (hφ i) (hcφ i) r
       (∀ i, (centerCompactTrivialization F ζ hζ q S.heisenberg S.borel S.iwasawa
          .plus (additiveParameter F q r)).symm (a i) ∈
          centerCompactLevel F ζ hζ q S.heisenberg S.borel S.iwasawa .plus (J₀ i)) ∧
       (∀ i, (centerCompactTrivialization F ζ hζ q S.heisenberg S.borel S.iwasawa
          .plus (additiveParameter F q r)).symm
          (centerPrincipalSeries F ζ hζ q S.heisenberg S.borel .plus
            (additiveParameter F q r) (g i) (a i)) ∈
          centerCompactLevel F ζ hζ q S.heisenberg S.borel S.iwasawa .plus L)) := by
  classical
  let a := fun i => actualSection F ζ hζ q S.heisenberg S.borel P (S.openCell P)
    rep hrep (d i) (φ i) (hφ i) (hcφ i) r
  have hlevels := fun i => centerSection_has_compact_level F ζ hζ q S.heisenberg S.borel
    S.iwasawa .plus (additiveParameter F q r) (a i)
  choose J₀ hJ₀ v hv using hlevels
  have ha : ∀ i, (centerCompactTrivialization F ζ hζ q S.heisenberg S.borel S.iwasawa
      .plus (additiveParameter F q r)).symm (a i) ∈
      centerCompactLevel F ζ hζ q S.heisenberg S.borel S.iwasawa .plus (J₀ i) := by
    intro i
    rw [← hv i, LinearEquiv.symm_apply_apply]
    exact (v i).property
  exact ⟨J₀, center_conjugate_common_level F ζ hζ q J J₀ g,
    center_conjugate_common_level_le F ζ hζ q J J₀ g, hJ₀,
    center_conjugate_common_level_le_conjugate F ζ hζ q J J₀ g,
    ha, center_translated_common_level_fixed F ζ hζ q S J J₀ hJ₀ g
      (additiveParameter F q r) a ha⟩

theorem actual_cell_finite_center_coordinate_expansion
    (rep : S.D → KPExceptionalRaw.actualTorus F ζ hζ q)
    (hrep : ∀ d, S.heisenberg.π (rep d) = d) (r : ℂˣ)
    (a : centerSectionSpace F ζ hζ q S.heisenberg S.borel .plus (additiveParameter F q r))
    (hc : HasCompactSupport (fun x : LocalField F q =>
      a.val (openCoordinate F ζ hζ q x)))
    (hzero : ∀ g : Cover F ζ hζ q,
      (¬ ∃ (b : S.borel.B) (x : LocalField F q),
        g = (b : Cover F ζ hζ q) * openCoordinate F ζ hζ q x) → a.val g = 0) :
    ∃ (φ : S.D → LocalField F q → ℂ)
      (hφ : ∀ d, IsLocallyConstant (φ d)) (hcφ : ∀ d, HasCompactSupport (φ d)),
      a = ∑ d ∈ (Set.toFinite (Set.univ : Set S.D)).toFinset,
        actualSection F ζ hζ q S.heisenberg S.borel P (S.openCell P)
          rep hrep d (φ d) (hφ d) (hcφ d) r := by
  classical
  let := Fintype.ofFinite S.D
  let p : LocalField F q → CenterModule S.heisenberg :=
    fun x => a.val (openCoordinate F ζ hζ q x)
  let φ : S.D → LocalField F q → ℂ := fun d x =>
    centerCoordinates S.heisenberg rep hrep (p x) d
  have hl := center_section_affine_locallyConstant F ζ hζ q S.heisenberg S.borel P
    (S.openCell P) .plus (additiveParameter F q r) a
  have hφ : ∀ d, IsLocallyConstant (φ d) := fun d =>
    hl.comp (fun v => centerCoordinates S.heisenberg rep hrep v d)
  have hcφ : ∀ d, HasCompactSupport (φ d) := fun d =>
    hc.comp_left (g := fun v => centerCoordinates S.heisenberg rep hrep v d) (by simp)
  refine ⟨φ, hφ, hcφ, ?_⟩
  have hsum : (Set.toFinite (Set.univ : Set S.D)).toFinset = Finset.univ := by ext; simp
  rw [hsum]
  refine centerSection_open_cell_ext F ζ hζ q S.heisenberg S.borel .plus
    (additiveParameter F q r) a _ ?_ hzero ?_
  · intro x
    apply (centerCoordinates S.heisenberg rep hrep).injective
    simp only [Submodule.coe_sum, Finset.sum_apply, map_sum]
    trans ∑ d : S.D, φ d x • Pi.single d 1
    · ext d
      simp [φ, Pi.single_apply, p]
    · apply Finset.sum_congr rfl
      intro d hd
      exact (actualSection_spec F ζ hζ q S.heisenberg S.borel P (S.openCell P)
        rep hrep d (φ d) (hφ d) (hcφ d) r).1 x |>.symm
  · intro g hg
    simp only [Submodule.coe_sum, Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro d hd
    exact (actualSection_spec F ζ hζ q S.heisenberg S.borel P (S.openCell P)
      rep hrep d (φ d) (hφ d) (hcφ d) r).2 g hg

open scoped Topology

omit [DecidableEq S.D] in
private theorem center_scalar_lc (z : ℂ)
    (a : centerSectionSpace F ζ hζ q S.heisenberg S.borel .plus z) :
    IsLocallyConstant a.val := by
  obtain ⟨U,hU⟩ := a.property.2
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hc : Continuous (fun y : Cover F ζ hζ q => x⁻¹*y) := continuous_const.mul continuous_id
  have hm : ∀ᶠ y : Cover F ζ hζ q in nhds x, x⁻¹*y ∈ U :=
    hc.continuousAt.preimage_mem_nhds (by simpa using U.isOpen.mem_nhds U.one_mem)
  filter_upwards [hm] with y hy
  have he := congrFun (hU (x⁻¹*y) hy) x
  simpa [vectorRightTranslation, mul_assoc] using he

omit [DecidableEq S.D] in
private theorem cell_cut_section (z : ℂ)
    (a : centerSectionSpace F ζ hζ q S.heisenberg S.borel .plus z)
    (g : Cover F ζ hζ q) (E : Set (Cover F ζ hζ q)) (hE : IsClopen E)
    (hB : ∀ (b : S.borel.B) x, b.val*x ∈ E ↔ x ∈ E)
    (hcell : ∀ x ∈ E, ∃ (b : S.borel.B) (s : LocalField F q),
      x = b.val * openCoordinate F ζ hζ q s * g⁻¹)
    (hc : IsCompact {s : LocalField F q | openCoordinate F ζ hζ q s * g⁻¹ ∈ E}) :
    ∃ v : centerSectionSpace F ζ hζ q S.heisenberg S.borel .plus z,
      (∀ x, v.val x = E.indicator a.val (x*g⁻¹)) ∧
      HasCompactSupport (fun s : LocalField F q => v.val (openCoordinate F ζ hζ q s)) ∧
      (∀ x : Cover F ζ hζ q,
        (¬ ∃ (b : S.borel.B) (s : LocalField F q), x = b.val*openCoordinate F ζ hζ q s) →
        v.val x = 0) := by
  classical
  let v : Cover F ζ hζ q → CenterModule S.heisenberg :=
    fun x => if x*g⁻¹ ∈ E then a.val (x*g⁻¹) else 0
  have hv : ∀ (b : S.borel.B) x,
      v (b.val*x) = centerInducingAction F ζ hζ q S.heisenberg S.borel .plus z b (v x) := by
    intro b x
    dsimp [v]
    rw [mul_assoc]
    by_cases hx : x*g⁻¹ ∈ E <;> simp [hB b (x*g⁻¹), hx, a.property.1]
  have hl : IsLocallyConstant v := by
    have he : IsClopen ((fun x : Cover F ζ hζ q => x*g⁻¹) ⁻¹' E) :=
      hE.preimage (continuous_id.mul continuous_const)
    have ha := (center_scalar_lc F ζ hζ q S z a).comp_continuous
      (continuous_id.mul continuous_const : Continuous (fun x : Cover F ζ hζ q => x*g⁻¹))
    have hl := (LocallyConstant.indicator
      (⟨fun x : Cover F ζ hζ q => a.val (x*g⁻¹),ha⟩ :
        LocallyConstant (Cover F ζ hζ q) (CenterModule S.heisenberg)) he).isLocallyConstant
    convert hl using 1
    funext x
    simp [LocallyConstant.indicator, Set.indicator_apply, v]
  have hz : ∀ x : Cover F ζ hζ q,
      (¬ ∃ (b : S.borel.B) (s : LocalField F q), x = b.val*openCoordinate F ζ hζ q s) → v x = 0 := by
    intro x hx
    dsimp [v]
    split_ifs with hm
    · obtain ⟨b,s,he⟩ := hcell (x*g⁻¹) hm
      exact (hx ⟨b,s,by simpa [mul_assoc] using congrArg (fun x => x*g) he⟩).elim
    · rfl
  have hp : HasCompactSupport (fun s : LocalField F q => v (openCoordinate F ζ hζ q s)) := by
    apply HasCompactSupport.intro hc
    intro s hs
    dsimp [v]
    simp only [Set.mem_ofPred_eq] at hs
    simp [hs]
  have hcont : Continuous (openCoordinate F ζ hζ q) := by
    have hn := (KPPGLLocalCover.finite_lifts_continuous F ζ hζ q _
      (KPAdelicCoverRestrictedProduct.depth_admissible F ζ hζ q)).1
    exact continuous_const.mul hn
  have hrep : ∀ x : Cover F ζ hζ q, v x ≠ 0 →
      ∃ (b : S.borel.B) (c : Cover F ζ hζ q),
        c ∈ openCoordinate F ζ hζ q '' tsupport
          (fun s : LocalField F q => v (openCoordinate F ζ hζ q s)) ∧ x = b.val*c := by
    intro x hx
    by_cases h : ∃ (b : S.borel.B) (s : LocalField F q), x = b.val*openCoordinate F ζ hζ q s
    · obtain ⟨b,s,rfl⟩ := h
      refine ⟨b,openCoordinate F ζ hζ q s,⟨s,?_,rfl⟩,rfl⟩
      apply subset_closure
      rw [Function.mem_support]
      intro h0
      exact hx (by rw [hv,h0,map_zero])
    · exact (hx (hz x h)).elim
  have hs := KPRankOneBruhatKernelTransport.OpenCellSmoothnessSteps.covariant_smooth_of_compact_representatives
    S.borel.B (centerInducingAction F ζ hζ q S.heisenberg S.borel .plus z) v hv hl
    _ (hp.isCompact.image hcont) hrep
  exact ⟨⟨v,hv,hs⟩,fun _ => by simp [v, Set.indicator_apply],hp,hz⟩

theorem actual_center_compact_translated_pure_spanning
    (J : CompactOpenLevel (Cover F ζ hζ q))
    (hJ : J.toOpenSubgroup ≤ S.iwasawa.compact.toOpenSubgroup)
    (rep : S.D → KPExceptionalRaw.actualTorus F ζ hζ q)
    (hrep : ∀ d, S.heisenberg.π (rep d) = d) (r : ℂˣ)
    (f : centerCompactLevel F ζ hζ q S.heisenberg S.borel S.iwasawa .plus J) :
    ∃ (N : ℕ) (g : Fin N → Cover F ζ hζ q) (d : Fin N → S.D)
      (φ : Fin N → LocalField F q → ℂ)
      (hφ : ∀ i, IsLocallyConstant (φ i)) (hcφ : ∀ i, HasCompactSupport (φ i))
      (J₀ : Fin N → CompactOpenLevel (Cover F ζ hζ q))
      (L : CompactOpenLevel (Cover F ζ hζ q)),
      L.toOpenSubgroup ≤ J.toOpenSubgroup ∧
      (∀ i, (J₀ i).toOpenSubgroup ≤ S.iwasawa.compact.toOpenSubgroup) ∧
      (∀ i, L.toOpenSubgroup ≤ (J₀ i).toOpenSubgroup.comap
        (MulAut.conj (g i)⁻¹).toMonoidHom
        (by change Continuous (fun x : Cover F ζ hζ q => (g i)⁻¹ * x * ((g i)⁻¹)⁻¹); fun_prop)) ∧
      (let a := fun i => actualSection F ζ hζ q S.heisenberg S.borel P (S.openCell P)
          rep hrep (d i) (φ i) (hφ i) (hcφ i) r
       let a₀ := fun i => (centerCompactTrivialization F ζ hζ q S.heisenberg S.borel
          S.iwasawa .plus (additiveParameter F q r)).symm (a i)
       let a₁ := fun i => (centerCompactTrivialization F ζ hζ q S.heisenberg S.borel
          S.iwasawa .plus (additiveParameter F q r)).symm
          (centerPrincipalSeries F ζ hζ q S.heisenberg S.borel .plus (additiveParameter F q r)
            (g i) (a i))
       (∀ i, a₀ i ∈ centerCompactLevel F ζ hζ q S.heisenberg S.borel S.iwasawa .plus (J₀ i)) ∧
       (∀ i, a₁ i ∈ centerCompactLevel F ζ hζ q S.heisenberg S.borel S.iwasawa .plus L) ∧
       f.val = ∑ i : Fin N, a₁ i) := by
  classical
  have _hJ := hJ
  let := Fintype.ofFinite S.D
  let z := additiveParameter F q r
  let T := centerCompactTrivialization F ζ hζ q S.heisenberg S.borel S.iwasawa .plus z
  let a := T f.val
  obtain ⟨m,g,E,hE,hB,hdis,hcover,hcell,hc⟩ := actual_translated_cell_clopen_partition F ζ hζ q S
  have hcuts := fun i : Fin m => cell_cut_section F ζ hζ q S z a
    (g i) (E i) (hE i) (hB i) (hcell i) (hc i)
  choose v hv hvc hvzero using hcuts
  have hex := fun i : Fin m => actual_cell_finite_center_coordinate_expansion F ζ hζ q S P
    rep hrep r (v i) (hvc i) (hvzero i)
  choose φ hφ hcφ hφv using hex
  have hsum : (Set.toFinite (Set.univ : Set S.D)).toFinset = Finset.univ := by ext; simp
  simp only [hsum] at hφv
  let N := Fintype.card (Fin m × S.D)
  let e : Fin N ≃ Fin m × S.D := (Fintype.equivFin _).symm
  let gg := fun j : Fin N => g (e j).1
  let dd := fun j : Fin N => (e j).2
  let pp := fun j : Fin N => φ (e j).1 (e j).2
  let hp := fun j : Fin N => hφ (e j).1 (e j).2
  let hcp := fun j : Fin N => hcφ (e j).1 (e j).2
  obtain ⟨J₀,L,hL,hJ₀,hconj,ha₀,ha₁⟩ :=
    actual_pure_sections_individual_and_translated_levels F ζ hζ q S P J gg rep hrep dd pp hp hcp r
  refine ⟨N,gg,dd,pp,hp,hcp,J₀,L,hL,hJ₀,hconj,ha₀,ha₁,?_⟩
  apply T.injective
  rw [map_sum]
  simp only [T, z, LinearEquiv.apply_symm_apply]
  change a = ∑ j : Fin N, centerPrincipalSeries F ζ hζ q S.heisenberg S.borel .plus z
    (gg j) (actualSection F ζ hζ q S.heisenberg S.borel P (S.openCell P)
      rep hrep (dd j) (pp j) (hp j) (hcp j) r)
  have he := e.sum_comp (fun jd : Fin m × S.D =>
    centerPrincipalSeries F ζ hζ q S.heisenberg S.borel .plus z (g jd.1)
      (actualSection F ζ hζ q S.heisenberg S.borel P (S.openCell P)
        rep hrep jd.2 (φ jd.1 jd.2) (hφ jd.1 jd.2) (hcφ jd.1 jd.2) r))
  rw [show (∑ j : Fin N, _) = ∑ jd : Fin m × S.D,
      centerPrincipalSeries F ζ hζ q S.heisenberg S.borel .plus z (g jd.1)
      (actualSection F ζ hζ q S.heisenberg S.borel P (S.openCell P)
        rep hrep jd.2 (φ jd.1 jd.2) (hφ jd.1 jd.2) (hcφ jd.1 jd.2) r) from he]
  rw [Fintype.sum_prod_type]
  have hr : ∀ i : Fin m, (∑ d : S.D, centerPrincipalSeries F ζ hζ q S.heisenberg S.borel .plus z
      (g i) (actualSection F ζ hζ q S.heisenberg S.borel P (S.openCell P)
        rep hrep d (φ i d) (hφ i d) (hcφ i d) r)) =
      centerPrincipalSeries F ζ hζ q S.heisenberg S.borel .plus z (g i) (v i) := by
    intro i
    rw [← map_sum, ← hφv i]
  simp_rw [hr]
  apply Subtype.ext
  funext x
  simp only [Submodule.coe_sum, Finset.sum_apply]
  change a.val x = ∑ i : Fin m, (v i).val (x*g i)
  simp_rw [hv]
  simp only [mul_inv_cancel_right]
  obtain ⟨i,hi⟩ : ∃ i : Fin m, x ∈ E i := by
    have hx : x ∈ ⋃ i, E i := by rw [hcover]; trivial
    exact Set.mem_iUnion.mp hx
  rw [Finset.sum_eq_single i]
  · simp [hi]
  · intro j hj hji
    have hjx : x ∉ E j := fun h => Set.disjoint_left.mp (hdis hji) h hi
    simp [hjx]
  · simp

end

end DedekindZetaZeroFree.KPActualResidueSources

end

-- Begin source: DedekindZetaZeroFree.Arithmetic.LocalFields.CubicCharacterProjection
section







section

namespace DedekindZetaZeroFree.KPRankOneCubicCharacterProducts

open CubicCharacters
 lemma mu_cube (z : Mu3) : z ^ 3 = 1 := by
  apply Subtype.ext
  exact (mem_rootsOfUnity 3 _).mp z.property

 noncomputable def quotientChars (A : Type*) [CommGroup A]
    [TopologicalSpace A] [IsTopologicalGroup A] :
    ((A ⧸ cubes A) →ₜ* Mu3) ≃* (A →ₜ* Mu3) := by
  let mk : A →ₜ* (A ⧸ cubes A) :=
    ⟨QuotientGroup.mk' (cubes A), QuotientGroup.continuous_mk⟩
  have kills (f : A →ₜ* Mu3) : cubes A ≤ f.toMonoidHom.ker := by
    rintro x ⟨y, rfl⟩
    change f (y ^ 3) = 1
    rw [map_pow, mu_cube]
  let lift (f : A →ₜ* Mu3) : (A ⧸ cubes A) →ₜ* Mu3 :=
    ⟨QuotientGroup.lift (cubes A) f.toMonoidHom (kills f),
      (QuotientGroup.isQuotientMap_mk (cubes A)).continuous_iff.mpr f.continuous⟩
  exact
    { toFun := fun f => f.comp mk
      invFun := lift
      left_inv := fun f => by
        ext q
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (cubes A) q
        rfl
      right_inv := fun f => by ext x; rfl
      map_mul' := fun f g => by ext x; rfl }

end DedekindZetaZeroFree.KPRankOneCubicCharacterProducts

end

section

namespace DedekindZetaZeroFree.KPRankOneCubicProjection

open scoped ValuativeRel
open MeasureTheory ValuativeRel

noncomputable section

variable (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]

abbrev D := KPLocalTorus.CubeClasses Kˣ

abbrev X := D K →ₜ* CubicCharacters.Mu3

abbrev DU := (𝒪[K])ˣ ⧸ CubicCharacters.cubes (𝒪[K])ˣ

def N : ℕ := 9 * KPLocalTorus.inverseThreeModule K

def unitInclusion : (𝒪[K])ˣ →* Kˣ :=
  Units.map (𝒪[K]).subtype.toMonoidHom

def eta (z : ℂˣ) (y : Kˣ) : ℂˣ :=
  z ^ KPCubicExpansion.valuationExponent K y

private lemma cubes_closed : IsClosed (CubicCharacters.cubes Kˣ : Set Kˣ) := by
  letI := IsTopologicalAddGroup.rightUniformSpace K
  letI := isUniformAddGroup_of_addCommGroup (G := K)
  letI : (Valued.v (R := K)).RankOne :=
    { hom' := IsRankLeOne.nonempty.some.emb (R := K).comp MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  open scoped Valued in
  have : ProperSpace K := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K
  have hc : IsClosed (Set.range fun x : K => x ^ 3) := (isClosedMap_pow (R := K) 3).isClosed_range
  have he : (CubicCharacters.cubes Kˣ : Set Kˣ) =
      Units.val ⁻¹' (Set.range fun x : K => x ^ 3) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(x : K), (Units.val_pow_eq_pow_val x 3).symm⟩
    · rintro ⟨x, hx⟩
      have hn : x ≠ 0 := by
        intro h
        exact Units.ne_zero y (by simpa [h] using hx.symm)
      refine ⟨Units.mk0 x hn, ?_⟩
      apply Units.ext
      exact hx
  rw [he]
  exact hc.preimage Units.continuous_val

private lemma class_pow (q : D K) : q ^ 3 = 1 := by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (CubicCharacters.cubes Kˣ) q
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨y, rfl⟩

theorem local_character_count (ζ : K) (hζ : IsPrimitiveRoot ζ 3) :
    DiscreteTopology (D K) ∧ Finite (D K) ∧
    Nat.card (D K) = N K ∧ Finite (X K) ∧ Nat.card (X K) = N K := by
  letI : Finite (D K) := KPLocalTorus.finite_cubeClasses K ζ hζ
  letI : (CubicCharacters.cubes Kˣ).FiniteIndex := ⟨Nat.ne_of_gt (Nat.card_pos (α := D K))⟩
  letI : DiscreteTopology (D K) := QuotientGroup.discreteTopology
    ((CubicCharacters.cubes Kˣ).isOpen_of_isClosed_of_finiteIndex (cubes_closed K))
  let e : X K ≃ (D K →* ℂˣ) :=
    { toFun := fun χ => (rootsOfUnity 3 ℂ).subtype.comp χ.toMonoidHom
      invFun := fun f => ⟨f.codRestrict (rootsOfUnity 3 ℂ) (fun q => by
        rw [mem_rootsOfUnity, ← map_pow, class_pow, map_one]), continuous_of_discreteTopology⟩
      left_inv := fun χ => by ext q; rfl
      right_inv := fun f => by ext q; rfl }
  letI : HasEnoughRootsOfUnity ℂ (Monoid.exponent (D K)) :=
    HasEnoughRootsOfUnity.of_dvd ℂ (Monoid.exponent_dvd_of_forall_pow_eq_one (class_pow K))
  letI : Finite (X K) := Finite.of_injective e e.injective
  have hd := KPLocalTorus.card_cubeClasses K ζ hζ
  refine ⟨inferInstance, inferInstance, hd, inferInstance, ?_⟩
  exact (Nat.card_congr e).trans
    ((CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (D K) ℂ).trans hd)

variable [MeasurableSpace K] [BorelSpace K]

theorem unit_mass (dx : Measure K) [dx.IsAddHaarMeasure]
    (m : ℝ) (hm : 0 < m) (hvol : dx (𝒪[K] : Set K) = ENNReal.ofReal m) :
    KPCubicHaar.multiplicativeHaar K dx
        {x : Kˣ | (x : K) ∈ 𝒪[K] ∧ ((x⁻¹ : Kˣ) : K) ∈ 𝒪[K]} =
      ENNReal.ofReal (m * (1 - (KPCubicUnitIndices.residueCard K : ℝ)⁻¹)) := by
  exact (kp_rankone_cubic_haar_power_measure K dx m hm hvol).2

local instance : BorelSpace Kˣ := ⟨by
  change MeasurableSpace.comap Units.val ‹MeasurableSpace K› = borel Kˣ
  calc
    MeasurableSpace.comap Units.val ‹MeasurableSpace K› =
        MeasurableSpace.comap Units.val (borel K) :=
      congrArg (MeasurableSpace.comap Units.val)
        (BorelSpace.measurable_eq (α := K))
    _ = borel Kˣ := by
      rw [(Units.isEmbedding_val₀ (G₀ := K)).isInducing.eq_induced, borel_comap]⟩

theorem eta_uniformizer_coordinates (z : ℂˣ) (π : Kˣ)
    (hπ : valuation K (π : K) = ValuativeRel.uniformizer K)
    (j : ℤ) (u : (𝒪[K])ˣ) :
    eta K z (π ^ j * unitInclusion K u) = z ^ j := by
  rw [eta, KPCubicExpansion.valuationExponent_mul,
    KPCubicExpansion.valuationExponent_zpow,
    KPCubicExpansion.valuationExponent_uniformizer π hπ]
  change z ^ (j * 1 + KPCubicExpansion.valuationExponent K
    (Units.map (𝒪[K]).subtype.toMonoidHom u)) = z ^ j
  rw [KPCubicExpansion.valuationExponent_unit]
  simp

end
end DedekindZetaZeroFree.KPRankOneCubicProjection

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.IteratedCenterKernelsAndCubeCosets
section








namespace DedekindZetaZeroFree.KPRankOneLiftedDiagonal

open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory
open KPLocalStoneVonNeumann KPLocalPrincipalSeries KPRankOneShellContinuation
open KPRankOneOpenCellKernel KPRankOneCenterInducedDiagonalComparison

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
variable [ValuativeRel (LocalField F q)] [IsNonarchimedeanLocalField (LocalField F q)]
variable {H D : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CommGroup D] [Finite D] [DecidableEq D]
variable (T : LocalHeisenbergData H D)
variable (A : LocalBorelData (K := LocalField F q) (G := Cover F ζ hζ q) T)
variable (P : Polarization T)
variable [MeasurableSpace (LocalField F q)] [BorelSpace (LocalField F q)]

private theorem central_inducing_plus (B : Binding F ζ hζ q A P)
    (hcentral : ∀ e : rootsOfUnity 3 F, B.centralTorus e ∈ T.C)
    (hcharacter : ∀ e : rootsOfUnity 3 F, T.ω ⟨B.centralTorus e, hcentral e⟩ = B.eta e)
    (z : ℂ) (e : rootsOfUnity 3 F) (V : CenterModule T) :
    centerInducingAction F ζ hζ q T A .plus z (A.torus (B.centralTorus e)) V =
      (B.eta e : ℂ) • V := by
  apply Subtype.ext
  funext h
  change inducingScalar A z (A.torus (B.centralTorus e)) * V.val (h * A.retract (A.torus (B.centralTorus e))) =
    (B.eta e : ℂ) * V.val h
  rw [A.retract_torus]
  have he : h * B.centralTorus e = B.centralTorus e * h :=
    Subgroup.mem_center_iff.mp (T.central (hcentral e)) h
  rw [he, V.property ⟨B.centralTorus e, hcentral e⟩ h]
  simp [inducingScalar, deltaHalf, A.retract_torus, B.central_coordinate, normPower,
    localAbs_one, hcharacter]
private theorem modulus_root (v : (LocalField F q)ˣ) :
    normPower (LocalField F q) (v ^ 2) (1 / 2) =
      (KPCubicHaar.abs (LocalField F q) (v : LocalField F q) : ℂ) := by
  have hp := localAbs_pos (LocalField F q) v
  have he : localAbs (LocalField F q) v = KPCubicHaar.abs (LocalField F q) (v : LocalField F q) := by
    simp only [localAbs, KPCubicHaar.abs, if_neg v.ne_zero, Real.rpow_intCast]
    rfl
  have hpow : localAbs (LocalField F q) (v ^ 2) = localAbs (LocalField F q) v ^ 2 := by
    simp [pow_two, localAbs_mul]
  rw [normPower, hpow, Real.log_pow]
  have hx : (1 / 2 : ℂ) * ((2 : ℝ) * Real.log (localAbs (LocalField F q) v) : ℝ) =
      (Real.log (localAbs (LocalField F q) v) : ℂ) := by push_cast; ring
  norm_num only [Nat.cast_ofNat] at ⊢
  rw [hx, ← Complex.ofReal_exp, Real.exp_log hp, he]
private theorem root_inducing_plus (B : Binding F ζ hζ q A P)
    (z : ℂ) (v : (LocalField F q)ˣ) (V : CenterModule T) :
    centerInducingAction F ζ hζ q T A .plus z (A.torus (B.rootTorus v)) V =
      (KPCubicHaar.abs (LocalField F q) (v : LocalField F q) : ℂ) •
        (normPower (LocalField F q) (v ^ 2) z •
          centerTorus F ζ hζ q T A .plus (B.rootTorus v) V) := by
  change (inducingScalar A z (A.torus (B.rootTorus v))) •
    centerTorus F ζ hζ q T A .plus (A.retract (A.torus (B.rootTorus v))) V = _
  simp only [inducingScalar, deltaHalf, A.retract_torus, B.coordinate_eq, smul_smul]
  rw [modulus_root F q v]
private theorem upper_inducing_plus (z : ℂ) (x : LocalField F q) (V : CenterModule T) :
    centerInducingAction F ζ hζ q T A .plus z
      (A.upperRoot (Multiplicative.ofAdd x)) V = V := by
  simp [centerInducingAction, inducingScalar, deltaHalf, A.retract_upperRoot,
    normPower, localAbs_one]

theorem center_induced_bruhat_plus (B : Binding F ζ hζ q A P)
    (hcentral : ∀ e : rootsOfUnity 3 F, B.centralTorus e ∈ T.C)
    (hcharacter : ∀ e : rootsOfUnity 3 F, T.ω ⟨B.centralTorus e, hcentral e⟩ = B.eta e)
    (z : ℂ) (f : centerSectionSpace F ζ hζ q T A .plus z)
    (s : LocalField F q) (v : (LocalField F q)ˣ) :
    f.val (kernelW (LocalField F q) A .plus * nLift F ζ hζ q
      (-((v⁻¹ : (LocalField F q)ˣ) : LocalField F q)) * openCoordinate F ζ hζ q s) =
      (B.eta (kappa F ζ hζ q v s) : ℂ) •
        ((KPCubicHaar.abs (LocalField F q) (v : LocalField F q) : ℂ) •
          (normPower (LocalField F q) (v ^ 2) z •
            centerTorus F ζ hζ q T A .plus (B.rootTorus v)
              (f.val (openCoordinate F ζ hζ q (s + (v : LocalField F q)))))) := by
  simp only [kernelW, B.weyl_eq]
  have hb := lifted_bruhat_identity F ζ hζ q v s
  change f.val ((signedWeyl F ζ hζ q)⁻¹ * nLift F ζ hζ q _ *
    ((signedWeyl F ζ hζ q)⁻¹ * nLift F ζ hζ q s)) = _
  rw [← mul_assoc, hb]
  rw [← B.central_eq, ← B.torus_eq, ← B.upper_eq]
  simp only [mul_assoc]
  rw [f.property.1, f.property.1, f.property.1]
  rw [upper_inducing_plus, root_inducing_plus F ζ hζ q T A P B,
    central_inducing_plus F ζ hζ q T A P B hcentral hcharacter]
  rfl

theorem center_forward_kernel (I : IwasawaData A)
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (J : CenterStandardFamily F ζ hζ q T A I μ)
    (B : Binding F ζ hζ q A P)
    (hcentral : ∀ e : rootsOfUnity 3 F, B.centralTorus e ∈ T.C)
    (hcharacter : ∀ e : rootsOfUnity 3 F, T.ω ⟨B.centralTorus e, hcentral e⟩ = B.eta e)
    (z : ℂ) (hz : convergenceHalfPlane .plus z)
    (f : centerSectionSpace F ζ hζ q T A .plus z)
    (s : LocalField F q) (h : H) :
    Integrable (fun v : (LocalField F q)ˣ =>
      (B.eta (kappa F ζ hζ q v s) : ℂ) * normPower (LocalField F q) (v ^ 2) z *
        (centerTorus F ζ hζ q T A .plus (B.rootTorus v)
          (f.val (openCoordinate F ζ hζ q (s + (v : LocalField F q))))).val h)
      (multiplicativeMeasure F q μ) ∧
    ((J.op .plus z f).val (openCoordinate F ζ hζ q s)).val h =
      ∫ v : (LocalField F q)ˣ,
        (B.eta (kappa F ζ hζ q v s) : ℂ) * normPower (LocalField F q) (v ^ 2) z *
          (centerTorus F ζ hζ q T A .plus (B.rootTorus v)
            (f.val (openCoordinate F ζ hζ q (s + (v : LocalField F q))))).val h
        ∂multiplicativeMeasure F q μ := by
  have hj := J.integral_eq .plus z hz f (openCoordinate F ζ hζ q s) h
  have hs := KPRankOneBruhatKernelTransport.inverse_substitution (LocalField F q) μ
    (fun x => (f.val (kernelW (LocalField F q) A .plus * nLift F ζ hζ q x *
      openCoordinate F ζ hζ q s)).val h)
    (fun v => (B.eta (kappa F ζ hζ q v s) : ℂ) * normPower (LocalField F q) (v ^ 2) z *
      (centerTorus F ζ hζ q T A .plus (B.rootTorus v)
        (f.val (openCoordinate F ζ hζ q (s + (v : LocalField F q))))).val h)
    hj.1 (by
      intro v
      rw [center_induced_bruhat_plus F ζ hζ q T A P B hcentral hcharacter]
      change (B.eta (kappa F ζ hζ q v s) : ℂ) *
        ((KPCubicHaar.abs (LocalField F q) (v : LocalField F q) : ℂ) *
          (normPower (LocalField F q) (v ^ 2) z * _)) = _
      ring)
  exact ⟨hs.1, hj.2.trans hs.2⟩

theorem joint_cone_forward_convergence (r t₀ : ℂˣ)
    (ht₀ : (t₀ : ℂ) = KPRankOneReverseRegulatorShells.t F q (r : ℂ))
    (lam : ℂ) (hlam : KPJointRegulator.cone (LocalField F q) t₀ lam) :
    convergenceHalfPlane .plus (KPRankOneReverseRegulatorShells.additiveParameter F q r) := by
  apply (convergence_iff_geometric (LocalField F q) .plus _).mpr
  have ht : KPRankOneRootParameter.t (LocalField F q)
      (KPRankOneReverseRegulatorShells.additiveParameter F q r) = (t₀ : ℂ) := by
    rw [KPRankOneRootParameter.t,
      KPRankOneReverseRegulatorShells.root_parameter_additiveParameter]
    exact ht₀.symm
  simpa only [if_true, ht] using hlam.2.2.2

set_option maxHeartbeats 800000 in

theorem center_iterated_kernel (I : IwasawaData A)
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (J : CenterStandardFamily F ζ hζ q T A I μ)
    (B : Binding F ζ hζ q A P)
    (hcentral : ∀ e : rootsOfUnity 3 F, B.centralTorus e ∈ T.C)
    (hcharacter : ∀ e : rootsOfUnity 3 F, T.ω ⟨B.centralTorus e, hcentral e⟩ = B.eta e)
    (rep : D → H) (hrep : ∀ d, T.π (rep d) = d) (d : D)
    (φ : LocalField F q → ℂ) (hφ : IsLocallyConstant φ) (hcφ : HasCompactSupport φ)
    (r : ℂˣ) (lam : ℂ)
    (hz : convergenceHalfPlane .plus (KPRankOneReverseRegulatorShells.additiveParameter F q r))
    (h : H) :
    KPRankOneReverseRegulatorShells.H F ζ hζ q T A P I μ J B
      rep hrep d φ hφ hcφ r lam h =
      ∫ b : (LocalField F q)ˣ, (∫ a : (LocalField F q)ˣ,
        (B.eta (kappa F ζ hζ q b 0) : ℂ) *
        (B.eta (kappa F ζ hζ q a (b : LocalField F q)) : ℂ) *
        normPower (LocalField F q) (b ^ 2) (-KPRankOneReverseRegulatorShells.additiveParameter F q r) *
        normPower (LocalField F q) (a ^ 2) (KPRankOneReverseRegulatorShells.additiveParameter F q r) *
        ((centerTorus F ζ hζ q T A .minus (B.rootTorus b))
          ((centerTorus F ζ hζ q T A .plus (B.rootTorus a))
            ((centerCoordinates T rep hrep).symm
              (φ ((b : LocalField F q) + (a : LocalField F q)) • Pi.single d (1 : ℂ))))).val h *
        normPower (LocalField F q) b lam ∂multiplicativeMeasure F q μ)
        ∂multiplicativeMeasure F q μ := by
  unfold KPRankOneReverseRegulatorShells.H KPRankOneReverseRegulatorShells.reverseIntegrand
  apply integral_congr_ae
  filter_upwards [] with b
  have hf := (center_forward_kernel F ζ hζ q T A P I μ J B hcentral hcharacter
    _ hz (KPRankOneReverseRegulatorShells.actualSection F ζ hζ q T A P B
      rep hrep d φ hφ hcφ r) (b : LocalField F q) (h * A.weyl (B.rootTorus b))).2
  have hv (x : LocalField F q) :
      (KPRankOneReverseRegulatorShells.actualSection F ζ hζ q T A P B
        rep hrep d φ hφ hcφ r).val (openCoordinate F ζ hζ q x) =
        (centerCoordinates T rep hrep).symm (φ x • Pi.single d (1 : ℂ)) := by
    exact (centerCoordinates T rep hrep).injective
      ((KPRankOneReverseRegulatorShells.actualSection_spec F ζ hζ q T A P B
        rep hrep d φ hφ hcφ r).1 x |>.trans
        ((centerCoordinates T rep hrep).apply_symm_apply _).symm)
  change (B.eta (kappa F ζ hζ q b 0) : ℂ) *
    (normPower (LocalField F q) (b ^ 2) (-KPRankOneReverseRegulatorShells.additiveParameter F q r) *
      (((J.op .plus (KPRankOneReverseRegulatorShells.additiveParameter F q r)
        (KPRankOneReverseRegulatorShells.actualSection F ζ hζ q T A P B
          rep hrep d φ hφ hcφ r)).val (openCoordinate F ζ hζ q (b : LocalField F q))).val
          (h * A.weyl (B.rootTorus b)))) * normPower (LocalField F q) b lam = _
  rw [hf]
  simp_rw [hv]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [] with a
  have he (V : CenterModule T) :
      (centerTorus F ζ hζ q T A .minus (B.rootTorus b) V).val h =
        V.val (h * A.weyl (B.rootTorus b)) := rfl
  rw [he]
  ring

end
end DedekindZetaZeroFree.KPRankOneLiftedDiagonal

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.Cubic.CubeRatioHaarPushforward
section







namespace DedekindZetaZeroFree.KPActualFullKernelArithmetic

open scoped NumberField Valued
open NumberField IsDedekindDomain MeasureTheory

noncomputable section
set_option autoImplicit false

variable (F : Type) [Field F] [NumberField F]
variable (q : HeightOneSpectrum (𝓞 F))

local notation "K" => q.adicCompletion F

local instance cubeRatioValuativeRel : ValuativeRel K :=
  ClassFieldTheory.finitePlaceCompletionValuativeRel F q
local instance cubeRatioLocalField : IsNonarchimedeanLocalField K :=
  ClassFieldTheory.finitePlaceCompletionIsNonarchimedeanLocalField F q
local instance cubeRatioMeasurable : MeasurableSpace K := borel K
local instance cubeRatioBorel : BorelSpace K := ⟨rfl⟩

private theorem cube_ratio_generic
    (L : Type*) [Field L] [CharZero L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [MeasurableSpace L] [BorelSpace L]
    (dx : Measure L) [dx.IsAddHaarMeasure]
    (κ : KPCubicUnitIndices.Integers L) (hκ : IsPrimitiveRoot κ 3)
    [Fintype (KPLocalTorus.CubeClasses Lˣ)]
    (cRep : KPLocalTorus.CubeClasses Lˣ → Lˣ)
    (hcRep : ∀ k, QuotientGroup.mk' (CubicCharacters.cubes Lˣ) (cRep k) = k) :
    let μ := KPCubicHaar.multiplicativeHaar L dx
    μ.prod μ = ENNReal.ofReal (KPCubicHaar.abs L 3 / 3) •
      ∑ k : KPLocalTorus.CubeClasses Lˣ,
        Measure.map (fun xy : Lˣ × Lˣ =>
          (xy.1 * xy.2 ^ 3, cRep k * xy.1)) (μ.prod μ) := by
  classical
  let _ := IsTopologicalAddGroup.rightUniformSpace L
  let _ := isUniformAddGroup_of_addCommGroup (G := L)
  let _ : BorelSpace Lˣ := ⟨by
    change MeasurableSpace.comap Units.val (inferInstance : MeasurableSpace L) = borel Lˣ
    rw [@BorelSpace.measurable_eq L _ _ _,
      Units.isEmbedding_val₀.isInducing.eq_induced, borel_comap]⟩
  let _ := KPJointRegulator.MellinBetaIntegrability.localField_secondCountable L
  let _ : SecondCountableTopology Lˣ := Units.isEmbedding_val₀.secondCountableTopology
  let μ := KPCubicHaar.multiplicativeHaar L dx
  let _ : SigmaFinite μ := KPJointRegulator.MellinBetaIntegrability.multiplicativeHaar_sigmaFinite L dx
  have hcompact : IsCompact (KPCubicUnitIndices.Integers L : Set L) :=
    IsNonarchimedeanLocalField.isCompact_closedBall L 1
  have hopen : IsOpen (KPCubicUnitIndices.Integers L : Set L) := by
    change IsOpen ((ValuativeRel.valuation L).integer : Set L)
    exact Valued.isOpen_integer L
  have hpos : 0 < dx (KPCubicUnitIndices.Integers L : Set L) :=
    hopen.measure_pos (μ := dx) ⟨0, by simp⟩
  let _ : μ.IsHaarMeasure := (kp_rankone_cubic_haar_power_measure L dx _
    (ENNReal.toReal_pos hpos.ne' hcompact.measure_lt_top.ne)
    (ENNReal.ofReal_toReal hcompact.measure_lt_top.ne).symm).1
  let C := CubicCharacters.cubes Lˣ
  let Q : Lˣ →* KPLocalTorus.CubeClasses Lˣ := QuotientGroup.mk' C
  let R : KPLocalTorus.CubeClasses Lˣ → Set (Lˣ × Lˣ) :=
    fun k => {z | Q (z.2 / z.1) = k}
  let D : Lˣ → Lˣ × Lˣ → Lˣ × Lˣ := fun c z => (z.1*z.2,c*z.1)
  have hD (c : Lˣ) : MeasurePreserving (D c) (μ.prod μ) (μ.prod μ) := by
    have hs := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).comp
      (measurePreserving_prod_mul μ μ)
    have ht := (MeasurePreserving.id μ).prod (measurePreserving_mul_left μ c)
    convert ht.comp hs using 1
    funext z; simp [D, Function.comp_def]
  have hcube : Measure.map (fun z : Lˣ × Lˣ => (z.1,z.2^3)) (μ.prod μ) =
      ENNReal.ofReal ((C.index : ℝ)/3) • (μ.prod μ).restrict (Set.univ ×ˢ (C : Set Lˣ)) := by
    change Measure.map (Prod.map id (fun z : Lˣ => z^3)) (μ.prod μ) = _
    rw [← Measure.map_prod_map μ μ measurable_id (continuous_pow 3).measurable]
    have hc := KPCubicHaarTransport.cube_pushforward L κ hκ dx
    change Measure.map (fun y : Lˣ => y^3) μ =
      ENNReal.ofReal ((C.index : ℝ)/3) • μ.restrict (C : Set Lˣ) at hc
    rw [Measure.map_id, hc,
      Measure.prod_smul_right]
    congr 1
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hdis : DiscreteTopology (KPLocalTorus.CubeClasses Lˣ) :=
    (KPRankOneCubicProjection.local_character_count L (κ : L)
      (hκ.map_of_injective (f := (KPCubicUnitIndices.Integers L).subtype) Subtype.val_injective)).1
  let _ := hdis
  have hR (k) : MeasurableSet (R k) := by
    exact (isOpen_discrete {k}).preimage
      (QuotientGroup.continuous_mk.comp (by fun_prop)) |>.measurableSet
  have hpre (k) : D (cRep k) ⁻¹' R k = Set.univ ×ˢ (C : Set Lˣ) := by
    ext z
    simp only [D, R, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and]
    have he : cRep k * z.1 / (z.1*z.2) = cRep k / z.2 := by
      apply Units.ext
      simp only [Units.val_mul, Units.val_div_eq_div_val]
      field_simp
    rw [he, map_div, hcRep]
    change k / Q z.2 = k ↔ z.2 ∈ C
    simp only [div_eq_mul_inv, mul_eq_left]
    rw [inv_eq_one]
    exact QuotientGroup.eq_one_iff _
  have hmap (k) : Measure.map (fun xy : Lˣ × Lˣ => (xy.1*xy.2^3,cRep k*xy.1))
      (μ.prod μ) = ENNReal.ofReal ((C.index : ℝ)/3) • (μ.prod μ).restrict (R k) := by
    change Measure.map (D (cRep k) ∘ (fun z : Lˣ×Lˣ => (z.1,z.2^3))) _ = _
    have hC : Measurable (fun z : Lˣ×Lˣ => (z.1,z.2^3)) := by fun_prop
    rw [← Measure.map_map (hD _).measurable hC,
      hcube, Measure.map_smul _ (hD _).measurable.aemeasurable, ← hpre,
      ← Measure.restrict_map (hD _).measurable (hR _), (hD _).map_eq]
  have hpartition : (μ.prod μ) = ∑ k, (μ.prod μ).restrict (R k) := by
    have hd : Pairwise (Function.onFun Disjoint R) := by
      intro i j hij
      apply Set.disjoint_left.mpr
      intro z hi hj
      exact hij (hi.symm.trans hj)
    have hu : (⋃ k, R k) = Set.univ := by
      ext z; simp only [Set.mem_iUnion, R, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨Q (z.2/z.1), rfl⟩
    have hp := Measure.restrict_iUnion (μ := μ.prod μ) hd hR
    rw [hu, Measure.restrict_univ] at hp
    simpa only [Measure.sum_fintype] using hp
  have hind : (C.index : ℝ) = 9 / KPCubicHaar.abs L (3:L) :=
    (kp_rankone_cubic_haar_power L κ hκ).2.2.2.2.2
  have hδ : 0 < KPCubicHaar.abs L (3:L) := KPCubicHaar.abs_pos L (by norm_num)
  change μ.prod μ = ENNReal.ofReal (KPCubicHaar.abs L 3 / 3) •
    ∑ k, Measure.map (fun xy : Lˣ×Lˣ => (xy.1*xy.2^3,cRep k*xy.1)) (μ.prod μ)
  simp_rw [hmap]
  rw [← Finset.smul_sum, smul_smul]
  have hcancel : ENNReal.ofReal (KPCubicHaar.abs L (3:L)/3) *
      ENNReal.ofReal ((C.index : ℝ)/3) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), hind]
    have he : KPCubicHaar.abs L (3:L)/3 * (9 / KPCubicHaar.abs L (3:L)/3) = 1 := by
      field_simp; ring
    rw [he]; simp
  rw [hcancel, one_smul]
  exact hpartition

theorem actual_cube_ratio_pushforward
    (dx : Measure K) [dx.IsAddHaarMeasure]
    (κ : KPCubicUnitIndices.Integers K) (hκ : IsPrimitiveRoot κ 3)
    [Fintype (KPLocalTorus.CubeClasses Kˣ)]
    (cRep : KPLocalTorus.CubeClasses Kˣ → Kˣ)
    (hcRep : ∀ k, QuotientGroup.mk' (CubicCharacters.cubes Kˣ) (cRep k) = k) :
    let μ := KPCubicHaar.multiplicativeHaar K dx
    μ.prod μ = ENNReal.ofReal (KPCubicHaar.abs K 3 / 3) •
      ∑ k : KPLocalTorus.CubeClasses Kˣ,
        Measure.map (fun xy : Kˣ × Kˣ =>
          (xy.1 * xy.2 ^ 3, cRep k * xy.1)) (μ.prod μ) := by
  exact cube_ratio_generic K dx κ hκ cRep hcRep

end

end DedekindZetaZeroFree.KPActualFullKernelArithmetic

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.UnramifiedBetaIntegralRegions
section






namespace DedekindZetaZeroFree.KPRankOneUnramifiedBetaShells.RegionDecomposition

open MeasureTheory ValuativeRel
noncomputable section

variable (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
  [TopologicalSpace K] [IsNonarchimedeanLocalField K]

def rawIntegrand (b u : ℂˣ) (y : Kˣ) : ℂ := by
  classical
  exact if h : 1 - (y : K) = 0 then 0 else
    (KPRankOneCubicProjection.eta K b y : ℂ) *
      (u ^ KPCubicExpansion.valuationExponent K (Units.mk0 (1 - (y : K)) h) : ℂ) /
      (KPCubicHaar.abs K (1 - (y : K)) : ℂ)

def rawA : ℂ := (KPCubicUnitIndices.residueCard K : ℂ)⁻¹

def small : Set Kˣ := {y | KPCubicHaar.abs K (y : K) < 1}

def nearOne : Set Kˣ := {y | KPCubicHaar.abs K (1 - (y : K)) < 1}

def large : Set Kˣ := {y | 1 < KPCubicHaar.abs K (y : K)}

def residue : Set Kˣ :=
  {y | KPCubicHaar.abs K (y : K) = 1 ∧ KPCubicHaar.abs K (1 - (y : K)) = 1}

variable [MeasurableSpace K] [BorelSpace K]

theorem four_regions (μ : Measure Kˣ) (f : Kˣ → ℂ)
    (hs : IntegrableOn f (small K) μ)
    (hn : IntegrableOn f (nearOne K) μ)
    (hl : IntegrableOn f (large K) μ)
    (hr : IntegrableOn f (residue K) μ) :
    Integrable f μ ∧
      ∫ y : Kˣ, f y ∂μ =
        (∫ y in small K, f y ∂μ) + (∫ y in nearOne K, f y ∂μ) +
          (∫ y in large K, f y ∂μ) + (∫ y in residue K, f y ∂μ) := by
  classical
  letI : BorelSpace Kˣ := ⟨by
    change MeasurableSpace.comap Units.val ‹MeasurableSpace K› = borel Kˣ
    rw [BorelSpace.measurable_eq (α := K),
      (Units.isEmbedding_val₀ (G₀ := K)).isInducing.eq_induced, borel_comap]⟩
  have hsmall : ∀ x : K, KPCubicHaar.abs K x < 1 →
      KPCubicHaar.abs K (1 - x) = 1 := by
    intro x hx
    have hv : valuation K x < valuation K 1 :=
      (KPCubicHaar.abs_lt_iff K one_ne_zero).mp (by simpa using hx)
    have hs := (valuation K).map_sub_eq_of_lt_left hv
    have hn : 1 - x ≠ 0 := by
      intro he
      simpa [he] using hs
    simp [KPCubicHaar.abs, hn, hs]
  have hlarge : ∀ x : K, 1 < KPCubicHaar.abs K x →
      KPCubicHaar.abs K (1 - x) = KPCubicHaar.abs K x := by
    intro x hx
    have hn : x ≠ 0 := by
      intro he
      have hf : (1 : ℝ) < 0 := by simpa [he] using hx
      linarith
    have hv : valuation K 1 < valuation K x :=
      (KPCubicHaar.abs_lt_iff K hn).mp (by simpa using hx)
    have hs := (valuation K).map_sub_eq_of_lt_right hv
    have hz : 1 - x ≠ 0 := by
      intro he
      exact ((Valuation.ne_zero_iff (valuation K)).mpr hn) (by simpa only [he, map_zero] using hs.symm)
    simp [KPCubicHaar.abs, hz, hn, hs]
  have hnear : ∀ y : Kˣ, y ∈ nearOne K → KPCubicHaar.abs K (y : K) = 1 := by
    intro y hy
    simpa only [sub_sub_cancel] using hsmall (1 - (y : K)) hy
  have dsn : Disjoint (small K) (nearOne K) := by
    rw [Set.disjoint_left]
    intro y hy hn
    have := hnear y hn
    change KPCubicHaar.abs K (y : K) < 1 at hy
    linarith
  have dsl : Disjoint (small K) (large K) := by
    rw [Set.disjoint_left]
    intro y hy hl
    change KPCubicHaar.abs K (y : K) < 1 at hy
    change 1 < KPCubicHaar.abs K (y : K) at hl
    linarith
  have dnl : Disjoint (nearOne K) (large K) := by
    rw [Set.disjoint_left]
    intro y hn hl
    have := hnear y hn
    change 1 < KPCubicHaar.abs K (y : K) at hl
    linarith
  have dr : Disjoint (small K ∪ nearOne K ∪ large K) (residue K) := by
    rw [Set.disjoint_left]
    intro y hy hr
    rcases hy with (hs | hn) | hl
    · exact (ne_of_lt hs) hr.1
    · exact (ne_of_lt hn) hr.2
    · exact (ne_of_gt hl) hr.1
  have cover : small K ∪ nearOne K ∪ large K ∪ residue K = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    rcases lt_trichotomy (KPCubicHaar.abs K (y : K)) 1 with hs | he | hl
    · exact Or.inl (Or.inl (Or.inl hs))
    · rcases lt_trichotomy (KPCubicHaar.abs K (1 - (y : K))) 1 with hn | hz | hl
      · exact Or.inl (Or.inl (Or.inr hn))
      · exact Or.inr ⟨he, hz⟩
      · have h := hlarge (1 - (y : K)) hl
        simp only [sub_sub_cancel, he] at h
        linarith
    · exact Or.inl (Or.inr hl)
  have mn : MeasurableSet (nearOne K) := by
    have he : nearOne K = (fun y : Kˣ => 1 - (y : K)) ⁻¹'
        {x : K | (valuation K).restrict x < (valuation K).restrict 1} := by
      ext y
      change KPCubicHaar.abs K (1 - (y : K)) < 1 ↔ _
      rw [← KPCubicHaar.abs_one K, KPCubicHaar.abs_lt_iff K one_ne_zero]
      exact (valuation K).restrict_lt_iff.symm
    rw [he]
    exact (((valuation K).isOpen_ball _).preimage
      (continuous_const.sub Units.continuous_val)).measurableSet
  have mc : Continuous (fun y : Kˣ => KPCubicHaar.abs K (y : K)) :=
    (KPCubicHaar.abs_units_locallyConstant K).continuous
  have ms : MeasurableSet (small K) := (isOpen_lt mc continuous_const).measurableSet
  have ml : MeasurableSet (large K) := (isOpen_lt continuous_const mc).measurableSet
  have mr : MeasurableSet (residue K) := by
    have he : residue K = (small K ∪ nearOne K ∪ large K)ᶜ := by
      ext y
      constructor
      · intro hy hz
        exact Set.disjoint_left.mp dr hz hy
      · intro hy
        have hc : y ∈ small K ∪ nearOne K ∪ large K ∪ residue K := by rw [cover]; trivial
        exact hc.resolve_left hy
    rw [he]
    exact ((ms.union mn).union ml).compl
  have hsn := hs.union hn
  have hsnl := hsn.union hl
  have hall := hsnl.union hr
  have hi : Integrable f μ := by
    simpa only [cover, integrableOn_univ] using hall
  refine ⟨hi, ?_⟩
  have dsnl : Disjoint (small K ∪ nearOne K) (large K) := dsl.union_left dnl
  calc
    ∫ y : Kˣ, f y ∂μ = ∫ y in small K ∪ nearOne K ∪ large K ∪ residue K, f y ∂μ := by
      simp [cover]
    _ = (∫ y in small K ∪ nearOne K ∪ large K, f y ∂μ) +
        (∫ y in residue K, f y ∂μ) := setIntegral_union dr mr hsnl hr
    _ = ((∫ y in small K ∪ nearOne K, f y ∂μ) +
        (∫ y in large K, f y ∂μ)) + (∫ y in residue K, f y ∂μ) := by
      rw [setIntegral_union dsnl ml hsn hl]
    _ = _ := by rw [setIntegral_union dsn mn hs hn]

end
end DedekindZetaZeroFree.KPRankOneUnramifiedBetaShells.RegionDecomposition

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.LocalBeta.RamifiedIntegralEvaluation
section







namespace DedekindZetaZeroFree.KPRankOneRamifiedBeta

open scoped ValuativeRel Topology
open MeasureTheory ValuativeRel Topology

noncomputable section

variable (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]

def a : ℂ := (CubicUnitCharacters.residueCard K : ℂ)⁻¹

variable [MeasurableSpace K] [BorelSpace K]

def m (dx : Measure K) : ℝ := (dx (𝒪[K] : Set K)).toReal

def betaIntegrand (η : Kˣ →ₜ* ℂˣ) (u : ℂˣ) (y : Kˣ) : ℂ := by
  classical
  exact if h : (y : K) = 1 then 0 else
    (η y : ℂ) *
      ((u ^ KPCubicExpansion.valuationExponent K
        (Units.mk0 (1 - (y : K)) (sub_ne_zero.mpr (Ne.symm h))) : ℂˣ) : ℂ) *
      (KPCubicHaar.abs K (1 - (y : K)) : ℂ)⁻¹

def betaIntegral (dx : Measure K) (η : Kˣ →ₜ* ℂˣ) (u : ℂˣ) : ℂ :=
  ∫ y : Kˣ, betaIntegrand K η u y ∂KPCubicHaar.multiplicativeHaar K dx

def rationalBeta (dx : Measure K) (ξ : CubicUnitCharacters.Character K)
    (u : ℂ) : ℂ :=
  (m K dx : ℂ) * u ^ (CubicUnitCharacters.conductor K ξ - 1) *
    (u - a K) / (1 - u)

theorem conductor_exists (ξ : CubicUnitCharacters.Character K) :
    ∃ j, CubicUnitCharacters.unitFiltration K j ≤ ξ.toMonoidHom.ker := by
  haveI : T2Space K := CubicUnitCharacters.t2Space_of_isValuativeTopology K
  have ho : IsOpen (ξ.toMonoidHom.ker : Set (𝒪[K])ˣ) :=
    (isOpen_discrete {1}).preimage ξ.continuous
  have hi : (⋂ j, (CubicUnitCharacters.unitFiltration K j : Set (𝒪[K])ˣ)) ⊆ {1} := by
    intro u hu
    have hm : (u : 𝒪[K]) - 1 ∈ ⨅ j : ℕ, 𝓂[K] ^ j := by
      simp only [Submodule.mem_iInf]
      intro j
      exact (CubicUnitCharacters.unitFiltration_mem_iff K j u).mp (Set.mem_iInter.mp hu j)
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ Ideal.IsPrime.ne_top'] at hm
    apply Units.ext
    simpa only [Ideal.mem_bot, sub_eq_zero, Units.val_one] using hm
  exact exists_subset_nhds_of_compactSpace
    (CubicUnitCharacters.unitFiltration_antitone K).directed_ge
    (fun j => (CubicUnitCharacters.unitFiltration K j).isClosed_of_isOpen
      (CubicUnitCharacters.isOpen_unitFiltration K j)) (by
        apply mem_nhdsSet_iff_forall.mpr
        intro x hx
        have : x = 1 := Set.mem_singleton_iff.mp (hi hx)
        simpa [this] using ho.mem_nhds (by simp))

theorem conductor_exact (ξ : CubicUnitCharacters.Character K) (hξ : ξ ≠ 1) :
      1 ≤ CubicUnitCharacters.conductor K ξ ∧
      CubicUnitCharacters.unitFiltration K (CubicUnitCharacters.conductor K ξ) ≤
        ξ.toMonoidHom.ker ∧
      (∀ j < CubicUnitCharacters.conductor K ξ,
        ¬ CubicUnitCharacters.unitFiltration K j ≤ ξ.toMonoidHom.ker) := by
  have hmin : CubicUnitCharacters.unitFiltration K (CubicUnitCharacters.conductor K ξ) ≤
        ξ.toMonoidHom.ker := Nat.sInf_mem
          (show {j | CubicUnitCharacters.unitFiltration K j ≤ ξ.toMonoidHom.ker}.Nonempty from
            conductor_exists K ξ)
  have hlower : ∀ j < CubicUnitCharacters.conductor K ξ,
      ¬ CubicUnitCharacters.unitFiltration K j ≤ ξ.toMonoidHom.ker := by
    intro j hj h
    exact (not_le_of_gt hj) (Nat.sInf_le h)
  refine ⟨?_, hmin, hlower⟩
  by_contra hp
  have hz : CubicUnitCharacters.conductor K ξ = 0 := by omega
  rw [hz] at hmin
  apply hξ
  apply ContinuousMonoidHom.ext
  intro u
  exact hmin (by simp [CubicUnitCharacters.unitFiltration])

open scoped Classical

local instance : T2Space K := CubicUnitCharacters.t2Space_of_isValuativeTopology K

local instance : BorelSpace Kˣ := ⟨by
  change MeasurableSpace.comap Units.val ‹MeasurableSpace K› = borel Kˣ
  rw [(Units.isEmbedding_val₀ (G₀ := K)).eq_induced, borel_comap]
  congr 1
  exact BorelSpace.measurable_eq⟩

local instance : BorelSpace (𝒪[K])ˣ := ⟨by
  have hc : Continuous (fun v : (𝒪[K])ˣ => ((v : 𝒪[K]) : K)) :=
    continuous_subtype_val.comp Units.continuous_val
  have hi : Function.Injective (fun v : (𝒪[K])ˣ => ((v : 𝒪[K]) : K)) := by
    intro v w h
    exact Units.ext (Subtype.ext h)
  change MeasurableSpace.comap Units.val
    (MeasurableSpace.comap Subtype.val ‹MeasurableSpace K›) = borel (𝒪[K])ˣ
  rw [MeasurableSpace.comap_comp, (hc.isClosedEmbedding hi).isEmbedding.eq_induced,
    borel_comap]
  congr 1
  exact BorelSpace.measurable_eq⟩

private lemma units_range : Set.range (Units.val : Kˣ → K) = {0}ᶜ := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩; exact y.ne_zero
  · intro hx; exact ⟨Units.mk0 x hx, rfl⟩
private lemma units_embedding : MeasurableEmbedding (Units.val : Kˣ → K) := by
  letI : T2Space K := CubicUnitCharacters.t2Space_of_isValuativeTopology K
  letI : BorelSpace Kˣ := ⟨by
    change MeasurableSpace.comap Units.val ‹MeasurableSpace K› = borel Kˣ
    rw [@BorelSpace.measurable_eq K _ _ _,
      Units.isEmbedding_val₀.isInducing.eq_induced, borel_comap]⟩
  apply (Units.isEmbedding_val₀ : Topology.IsEmbedding (Units.val : Kˣ → K)).measurableEmbedding
  rw [units_range]; exact (measurableSet_singleton (0 : K)).compl
private lemma units_map_comap (ν : Measure K) (hν : ν {0} = 0) :
    Measure.map Units.val (ν.comap (Units.val : Kˣ → K)) = ν := by
  rw [(units_embedding K).map_comap, units_range]
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  simpa using hν
private lemma power_identity (q : ℝ) (hq : 0 < q) (u : ℂˣ) (s : ℂ)
    (hs : (q : ℂ) ^ s = q * (u : ℂ)) (v : ℤ) :
    ((q ^ (-v) : ℝ) : ℂ) ^ (-s) = ((u ^ v : ℂˣ) : ℂ) * ((q ^ (-v) : ℝ) : ℂ)⁻¹ := by
  rw [Complex.ofReal_zpow]
  have ha : (q : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg hq.le
  rw [← Complex.cpow_int_mul' (by simp [ha, Real.pi_pos]) (by simp [ha, Real.pi_pos.le])]
  rw [show ((-v : ℤ) : ℂ) * (-s) = (v : ℂ) * s by push_cast; ring]
  rw [Complex.cpow_int_mul, hs, mul_zpow]
  simp [map_zpow, zpow_neg, inv_zpow, mul_comm]
private lemma parameter_power (q : ℝ) (hq : 1 < q) (u : ℂˣ) :
    (q : ℂ) ^ (1 + Complex.log (u : ℂ) / (Real.log q : ℂ)) = q * (u : ℂ) := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hl : (Real.log q : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos hq).ne'
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hq0.ne')]
  rw [← Complex.ofReal_log hq0.le]
  rw [show (Real.log q : ℂ) * (1 + Complex.log (u : ℂ) / (Real.log q : ℂ)) =
    (Real.log q : ℂ) + Complex.log (u : ℂ) by field_simp]
  rw [Complex.exp_add, Complex.exp_log u.ne_zero, ← Complex.ofReal_exp, Real.exp_log hq0]
private lemma parameter_strip (q B U : ℝ) (hq : 1 < q)
    (hB : B < 1) (hBU : q⁻¹ / B < U) (hU : U < 1) (hB0 : 0 < B)
    (u : ℂˣ) (hu : ‖(u : ℂ)‖ = U) :
    let s := 1 + Complex.log (u : ℂ) / (Real.log q : ℂ)
    0 < s.re ∧ s.re < 1 ∧ q ^ (-s.re) < B := by
  intro s
  have hq0 := lt_trans zero_lt_one hq
  have hp := parameter_power q hq u
  have hn : q ^ s.re = q * U := by
    have hh := congrArg norm hp
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0, hu] at hh
    exact hh
  have hU0 : 0 < U := by rw [← hu]; exact norm_pos_iff.mpr u.ne_zero
  have hprod : 1 < q * U := by
    have : q⁻¹ < U := lt_trans (by
      rw [lt_div_iff₀ hB0]; nlinarith [inv_pos.mpr hq0]) hBU
    have : 1 / q < U := by simpa [one_div] using this
    exact (div_lt_iff₀ hq0).mp this |>.trans_eq (mul_comm U q)
  have hs0 : 0 < s.re := by
    by_contra h
    have hh := Real.rpow_le_rpow_of_exponent_le hq.le (le_of_not_gt h)
    rw [Real.rpow_zero, hn] at hh
    linarith
  have hs1 : s.re < 1 := by
    by_contra h
    have hh := Real.rpow_le_rpow_of_exponent_le hq.le (le_of_not_gt h)
    rw [Real.rpow_one, hn] at hh
    nlinarith
  refine ⟨hs0, hs1, ?_⟩
  rw [Real.rpow_neg hq0.le, hn]
  have hh := (div_lt_iff₀ hB0).mp hBU
  have : 1 < U * B * q := by
    have hh' := mul_lt_mul_of_pos_right hh hq0
    simpa [inv_mul_cancel₀ hq0.ne', mul_assoc] using hh'
  rw [← one_div, div_lt_iff₀ (mul_pos hq0 hU0)]
  nlinarith
private lemma integrands_agree (η : Kˣ →ₜ* ℂˣ) (u : ℂˣ) (s : ℂ) (hs0 : 0 < s.re)
    (hs : (CubicUnitCharacters.residueCard K : ℂ) ^ s = CubicUnitCharacters.residueCard K * (u : ℂ)) :
    KPRamifiedBeta.integrand K η s ∘ Units.val = betaIntegrand K η u := by
  funext y
  have hq : (0 : ℝ) < CubicUnitCharacters.residueCard K := by
    exact_mod_cast (Finite.card_pos (α := 𝓀[K]))
  by_cases hy : (y : K) = 1
  · simp [Function.comp_def, KPRamifiedBeta.integrand, y.ne_zero, betaIntegrand, hy,
      KPRamifiedBeta.normalizedAbs, show s ≠ 0 by
        intro hz; simp [hz] at hs0]
  · have hd : 1 - (y : K) ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
    let v := KPCubicExpansion.valuationExponent K (Units.mk0 (1 - (y : K)) hd)
    have ha : KPRamifiedBeta.normalizedAbs K (1 - (y : K)) =
        (CubicUnitCharacters.residueCard K : ℝ) ^ (-v) := by
      simp [KPRamifiedBeta.normalizedAbs, hd, v, KPCubicExpansion.valuationExponent]
    have ha' : KPCubicHaar.abs K (1 - (y : K)) =
        (CubicUnitCharacters.residueCard K : ℝ) ^ (-v) := ha
    have hu : Units.mk0 (y : K) y.ne_zero = y := by ext; rfl
    simp only [Function.comp_def, KPRamifiedBeta.integrand, dif_neg y.ne_zero, hu,
      betaIntegrand, dif_neg hy, ha, ha']
    rw [power_identity _ hq u s hs v]
    ring
private lemma density_zero (dx : Measure K) : KPRamifiedBeta.multiplicativeMeasure K dx {0} = 0 := by
  letI : T2Space K := CubicUnitCharacters.t2Space_of_isValuativeTopology K
  simp [KPRamifiedBeta.multiplicativeMeasure, withDensity_apply, KPRamifiedBeta.normalizedAbs]
private lemma rational_agree (dx : Measure K) (ξ : CubicUnitCharacters.Character K)
    (hf : 1 ≤ CubicUnitCharacters.conductor K ξ) (u : ℂ) :
    KPRamifiedBeta.rationalBeta (CubicUnitCharacters.residueCard K : ℝ) (m K dx)
        (CubicUnitCharacters.conductor K ξ) (CubicUnitCharacters.residueCard K * u) =
      rationalBeta K dx ξ u := by
  let q : ℂ := CubicUnitCharacters.residueCard K
  have hq : q ≠ 0 := by
    dsimp [q]; exact_mod_cast (Finite.card_pos (α := 𝓀[K])).ne'
  let f := CubicUnitCharacters.conductor K ξ
  have hp : q⁻¹ ^ f * q ^ (f - 1) = q⁻¹ := by
    rw [show f = (f - 1) + 1 by omega, pow_succ, inv_pow]
    have hh := mul_inv_cancel₀ (pow_ne_zero (f - 1) hq)
    calc
      (q ^ (f - 1))⁻¹ * q⁻¹ * q ^ (f - 1) =
        ((q ^ (f - 1))⁻¹ * q ^ (f - 1)) * q⁻¹ := by ring
      _ = q⁻¹ := by simp [pow_ne_zero _ hq]
  unfold KPRamifiedBeta.rationalBeta rationalBeta a
  simp only [Complex.ofReal_natCast]
  change (m K dx : ℂ) * q⁻¹ ^ f * (q * u) ^ (f - 1) * (q * u - 1) /
    (1 - q⁻¹ * (q * u)) = (m K dx : ℂ) * u ^ (f - 1) * (u - q⁻¹) / (1 - u)
  rw [mul_pow]
  have hd : q⁻¹ * (q * u) = u := by simp [← mul_assoc, hq]
  rw [hd]
  congr 1
  calc
    _ = (m K dx : ℂ) * (q⁻¹ ^ f * q ^ (f - 1)) * u ^ (f - 1) * (q * u - 1) := by ring
    _ = _ := by rw [hp]; field_simp

end
end DedekindZetaZeroFree.KPRankOneRamifiedBeta

namespace DedekindZetaZeroFree

open scoped ValuativeRel Topology
open MeasureTheory ValuativeRel KPRankOneRamifiedBeta

theorem exists_eta_uniformizer_extension
    (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (π : Kˣ) (hπ : valuation K (π : K) = uniformizer K)
    (ξ : CubicUnitCharacters.Character K) (b : ℂˣ) :
    ∃ η : Kˣ →ₜ* ℂˣ, ∀ (k : ℤ) (v : (𝒪[K])ˣ),
      η (π ^ k * KPRankOneCubicProjection.unitInclusion K v) = b ^ k * (ξ v : ℂˣ) := by
  obtain ⟨χ, hχ, hb⟩ := KPRamifiedBetaConductorSeries.exists_character_extension K π hπ ξ b
  refine ⟨χ, fun k v => ?_⟩
  have hχ' : χ (KPRankOneCubicProjection.unitInclusion K v) = (ξ v : ℂˣ) := hχ v
  rw [map_mul, map_zpow, hb, hχ']

theorem betaIntegral_eq_rationalBeta
    (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [MeasurableSpace K] [BorelSpace K]
    (dx : Measure K) [dx.IsAddHaarMeasure]
    (π : Kˣ) (hπ : valuation K (π : K) = uniformizer K)
    (ξ : CubicUnitCharacters.Character K) (hξ : ξ ≠ 1) (b : ℂˣ)
    (η : Kˣ →ₜ* ℂˣ)
    (hη : ∀ (k : ℤ) (v : (𝒪[K])ˣ),
      η (π ^ k * KPRankOneCubicProjection.unitInclusion K v) = b ^ k * (ξ v : ℂˣ)) :
    ∀ u : ℂˣ, ‖a K‖ < ‖(b : ℂ)‖ → ‖(b : ℂ)‖ < 1 →
      ‖a K‖ / ‖(b : ℂ)‖ < ‖(u : ℂ)‖ → ‖(u : ℂ)‖ < 1 →
        Integrable (betaIntegrand K η u) (KPCubicHaar.multiplicativeHaar K dx) ∧
        betaIntegral K dx η u = rationalBeta K dx ξ (u : ℂ) := by
  intro u hab hb1 hbu hu1
  let q : ℝ := CubicUnitCharacters.residueCard K
  have hq : 1 < q := by
    dsimp [q, CubicUnitCharacters.residueCard]
    exact_mod_cast (Finite.one_lt_card (α := 𝓀[K]))
  let s : ℂ := 1 + Complex.log (u : ℂ) / (Real.log q : ℂ)
  have ha : ‖a K‖ = q⁻¹ := by
    simp [a, q, norm_inv, ← Complex.ofReal_natCast, Complex.norm_of_nonneg (show 0 ≤ (CubicUnitCharacters.residueCard K : ℝ) by positivity)]
  have hs := parameter_strip q ‖(b : ℂ)‖ ‖(u : ℂ)‖ hq hb1 (by simpa [ha] using hbu)
    hu1 (norm_pos_iff.mpr b.ne_zero) u rfl
  obtain ⟨hs0, hs1, hsB⟩ := hs
  have hpower := parameter_power q hq u
  have hηunit : ∀ v : (𝒪[K])ˣ,
      η (Units.map (𝒪[K]).subtype.toMonoidHom v) = (ξ v : ℂˣ) := by
    intro v; simpa [KPRankOneCubicProjection.unitInclusion] using hη 0 v
  have hηπ : η π = b := by simpa using hη 1 1
  have hI : Integrable (KPRamifiedBeta.integrand K η s)
      (KPRamifiedBeta.multiplicativeMeasure K dx) :=
    KPRamifiedBetaConductorSeries.integrable_in_joint_strip K dx π hπ ξ η hηunit b hηπ s hs0 hs1 hsB hb1
  have hi := integrands_agree K η u s hs0 hpower
  have hmap : Measure.map Units.val (KPCubicHaar.multiplicativeHaar K dx) =
      KPRamifiedBeta.multiplicativeMeasure K dx :=
    units_map_comap K (KPRamifiedBeta.multiplicativeMeasure K dx) (density_zero K dx)
  have hint : Integrable (betaIntegrand K η u) (KPCubicHaar.multiplicativeHaar K dx) := by
    rw [← hi]
    apply (units_embedding K).integrable_map_iff.mp
    rw [hmap]
    exact hI
  refine ⟨hint, ?_⟩
  have heq : betaIntegral K dx η u = KPRamifiedBeta.betaIntegral K dx η s := by
    unfold betaIntegral KPRamifiedBeta.betaIntegral
    rw [← hi]
    simpa only [Function.comp_def, hmap] using
      ((units_embedding K).integral_map (μ := KPCubicHaar.multiplicativeHaar K dx)
        (KPRamifiedBeta.integrand K η s)).symm
  rw [heq]
  obtain ⟨hf, ht, he⟩ := conductor_exact K ξ hξ
  have hex := he (CubicUnitCharacters.conductor K ξ - 1) (by omega)
  have heval := KPRamifiedBetaConductorSeries.integral_eq_shell_series K dx ξ hξ
    (CubicUnitCharacters.conductor K ξ) hf ht hex η hηunit s hs1 hI
  change KPRamifiedBeta.betaIntegral K dx η s = _ at heval
  have hset : {x : K | x ∈ (valuation K).integer} = (𝒪[K] : Set K) := by ext; rfl
  rw [hset] at heval
  rw [heval]
  have hsum := KPRamifiedBeta.rationalBeta_shell_sum q (m K dx)
    (CubicUnitCharacters.conductor K ξ) hf ((q : ℂ) ^ s)
    (KPRamifiedBetaConductorSeries.beta_geometric_ratio_norm_lt_one q hq s hs1)
  simp only [q, m, Complex.ofReal_natCast] at hsum
  rw [hsum]
  have hpower' : (CubicUnitCharacters.residueCard K : ℂ) ^ s =
      CubicUnitCharacters.residueCard K * (u : ℂ) := hpower
  rw [hpower']
  exact rational_agree K dx ξ hf (u : ℂ)

end DedekindZetaZeroFree

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.UnramifiedBetaResidueRegion
section






open MeasureTheory ValuativeRel
open scoped ENNReal
namespace DedekindZetaZeroFree.KPRankOneUnramifiedBetaShells.RegionDecomposition
noncomputable section
variable (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
 [TopologicalSpace K] [IsNonarchimedeanLocalField K]
 [MeasurableSpace K] [BorelSpace K]
private lemma eq_one (x : K) : KPCubicHaar.abs K x = 1 ↔ valuation K x = 1 := by
  by_cases hx : x = 0
  · simp [hx]
  have hq : (1 : ℝ) < KPCubicUnitIndices.residueCard K := by
    exact_mod_cast (show 1 < KPCubicUnitIndices.residueCard K from lt_of_lt_of_le (by decide) (KPCubicUnitIndices.two_le_residueCard K))
  simp only [KPCubicHaar.abs, if_neg hx]
  rw [zpow_eq_one_iff_right₀ (le_trans zero_le_one hq.le) (ne_of_gt hq)]
  constructor
  · intro h
    have hn : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (valuation K x) ≠ 0 := by simpa using hx
    have he := WithZero.exp_log hn
    rw [h, WithZero.exp_zero] at he
    exact (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).injective (he.symm.trans (map_one _).symm)
  · intro h; simp [h]
local instance : UniformSpace K := IsTopologicalAddGroup.rightUniformSpace K
local instance : IsUniformAddGroup K := isUniformAddGroup_of_addCommGroup (G := K)
private lemma measurable_ball : MeasurableSet {x : K | valuation K x < 1} := by
  have h := (valuation K).isOpen_ball 1
  convert h.measurableSet using 1
  ext x
  exact (valuation K).restrict_lt_one_iff.symm
private lemma ball_ideal : {x : K | valuation K x < 1} =
    (𝒪[K]).subtype '' (IsLocalRing.maximalIdeal (𝒪[K]) : Set (𝒪[K])) := by
  ext x
  constructor
  · intro hx
    have hx' : valuation K x < 1 := hx
    let y : 𝒪[K] := ⟨x, hx'.le⟩
    refine ⟨y, ?_, rfl⟩
    change ¬ IsUnit y
    exact (Valuation.Integer.not_isUnit_iff_valuation_lt_one).mpr hx
  · rintro ⟨y, hy, rfl⟩
    exact (Valuation.Integer.not_isUnit_iff_valuation_lt_one).mp hy
local instance : BorelSpace Kˣ := ⟨by
    change MeasurableSpace.comap Units.val ‹MeasurableSpace K› = borel Kˣ
    calc
      MeasurableSpace.comap Units.val ‹MeasurableSpace K› =
          MeasurableSpace.comap Units.val (borel K) :=
        congrArg (MeasurableSpace.comap Units.val)
          (BorelSpace.measurable_eq (α := K))
      _ = borel Kˣ := by
        rw [(Units.isEmbedding_val₀ (G₀ := K)).isInducing.eq_induced, borel_comap]⟩
private lemma embedding : MeasurableEmbedding (Units.val : Kˣ → K) := by
  apply (Units.isEmbedding_val₀ (G₀ := K)).measurableEmbedding
  have he : Set.range (Units.val : Kˣ → K) = {0}ᶜ := by
    ext x
    simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨u, rfl⟩; exact u.ne_zero, fun h => ⟨Units.mk0 x h, rfl⟩⟩
  rw [he]
  exact (MeasurableSet.singleton 0).compl
private lemma integrand_one (b u : ℂˣ) (y : Kˣ) (hy : y ∈ residue K) :
    rawIntegrand K b u y = 1 := by
  have hv : valuation K (y : K) = 1 := (eq_one K _).mp hy.1
  have hw : valuation K (1 - (y : K)) = 1 := (eq_one K _).mp hy.2
  have hn : 1 - (y : K) ≠ 0 := by intro h; simp [h] at hw
  have he : KPCubicExpansion.valuationExponent K y = 0 := by
    simp [KPCubicExpansion.valuationExponent, hv]
  have hf : KPCubicExpansion.valuationExponent K (Units.mk0 (1 - (y : K)) hn) = 0 := by
    simp [KPCubicExpansion.valuationExponent, hw]
  simp [rawIntegrand, hn, KPRankOneCubicProjection.eta, he, hf, hy.2]
 def R : Set K := {x | valuation K x = 1 ∧ valuation K (1-x) = 1}
private lemma R_diff : R K = (𝒪[K] : Set K) \
    ({x : K | valuation K x < 1} ∪ {x : K | valuation K (1-x) < 1}) := by
  ext x
  change (valuation K x = 1 ∧ valuation K (1-x) = 1) ↔
    (valuation K x ≤ 1 ∧ ¬ (valuation K x < 1 ∨ valuation K (1-x) < 1))
  have hv : valuation K (1-x) ≤ max 1 (valuation K x) := by simpa using (valuation K).map_sub 1 x
  constructor
  · rintro ⟨h1,h2⟩; simp [h1,h2]
  · rintro ⟨h1,h2⟩
    have hn := not_or.mp h2
    have h3 : valuation K (1-x) ≤ 1 := by simpa [max_eq_left h1] using hv
    exact ⟨le_antisymm h1 (not_lt.mp hn.1), le_antisymm h3 (not_lt.mp hn.2)⟩
private lemma R_measurable : MeasurableSet (R K) := by
  rw [R_diff]
  exact (Valued.isClosed_integer K).measurableSet.diff
    ((measurable_ball K).union ((measurable_ball K).preimage (by fun_prop)))
private lemma residue_measurable : MeasurableSet (residue K) := by
  have he : residue K = (Units.val : Kˣ → K) ⁻¹' R K := by
    ext y; exact and_congr (eq_one K _) (eq_one K _)
  rw [he]
  exact (R_measurable K).preimage (embedding K).measurable
private lemma residue_image : (Units.val : Kˣ → K) '' residue K = R K := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩; exact ⟨(eq_one K _).mp hy.1, (eq_one K _).mp hy.2⟩
  · intro hx
    have hn : x ≠ 0 := by intro h; have := hx.1; simp [h] at this
    exact ⟨Units.mk0 x hn, ⟨(eq_one K _).mpr hx.1,(eq_one K _).mpr hx.2⟩,rfl⟩
private lemma residue_mass (dx : Measure K) :
    KPCubicHaar.multiplicativeHaar K dx (residue K) = dx (R K) := by
  rw [KPCubicHaar.multiplicativeHaar, (embedding K).comap_apply, residue_image,
    withDensity_apply _ (R_measurable K)]
  calc
    _ = ∫⁻ x in R K, (1 : ℝ≥0∞) ∂dx := setLIntegral_congr_fun (R_measurable K) (by
      intro x hx; simp [(eq_one K x).mpr hx.1])
    _ = _ := by simp
private lemma R_volume (dx : Measure K) [dx.IsAddHaarMeasure]
    (m : ℝ) (hm : 0 < m) (hvol : dx (𝒪[K] : Set K) = ENNReal.ofReal m) :
    dx.real (R K) = m * (1 - 2 * (KPCubicUnitIndices.residueCard K : ℝ)⁻¹) := by
  let B : Set K := {x | valuation K x < 1}
  let C : Set K := {x | valuation K (1-x) < 1}
  have hB : MeasurableSet B := measurable_ball K
  have hC : MeasurableSet C := hB.preimage (by fun_prop)
  have hBs : B ⊆ (𝒪[K] : Set K) := fun x hx => (show valuation K x < 1 from hx).le
  have hCs : C ⊆ (𝒪[K] : Set K) := by
    intro x hx
    have h := (valuation K).map_sub 1 (1-x)
    have hx' : valuation K (1-x) < 1 := hx
    change valuation K x ≤ 1
    simpa [max_eq_left hx'.le] using h
  have hd : Disjoint B C := by
    rw [Set.disjoint_left]
    intro x hx hy
    have h := (valuation K).map_add x (1-x)
    have hx' : valuation K x < 1 := hx
    have hy' : valuation K (1-x) < 1 := hy
    have : 1 ≤ max (valuation K x) (valuation K (1-x)) := by simpa using h
    exact (not_le_of_gt (max_lt hx' hy')) this
  have hfinite : dx (𝒪[K] : Set K) ≠ ⊤ := by rw [hvol]; exact ENNReal.ofReal_ne_top
  have hBfinite : dx B ≠ ⊤ := ne_top_of_le_ne_top hfinite (measure_mono hBs)
  have hCfinite : dx C ≠ ⊤ := ne_top_of_le_ne_top hfinite (measure_mono hCs)
  have hBmass : dx.real B = m / (KPCubicUnitIndices.residueCard K : ℝ) := by
    have h := NonarchimedeanHaarScaling.residue_index_measure K dx
    rw [← ball_ideal K] at h
    have h' := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, hvol, ENNReal.toReal_ofReal hm.le] at h'
    change (KPCubicUnitIndices.residueCard K : ℝ) * dx.real B = m at h'
    have hq : (KPCubicUnitIndices.residueCard K : ℝ) ≠ 0 := by
      exact_mod_cast (show KPCubicUnitIndices.residueCard K ≠ 0 from by
        have := KPCubicUnitIndices.two_le_residueCard K; omega)
    apply (eq_div_iff hq).mpr
    simpa [mul_comm] using h'
  have hCmass : dx.real C = dx.real B := by
    have he : C = (fun x : K => -1 + x) ⁻¹' B := by
      ext x
      change valuation K (1-x) < 1 ↔ valuation K (-1+x) < 1
      have he : -1+x = -(1-x) := by ring
      rw [he, Valuation.map_neg]
    rw [measureReal_def, he, measure_preimage_add, ← measureReal_def]
  have hU : dx.real (B ∪ C) = dx.real B + dx.real C := by
    rw [measureReal_def, measure_union hd hC, ENNReal.toReal_add hBfinite hCfinite]
    rfl
  rw [R_diff]
  change dx.real ((𝒪[K] : Set K) \ (B ∪ C)) = _
  rw [measureReal_diff (Set.union_subset hBs hCs) (hB.union hC) hfinite,
    hU, hCmass, hBmass, measureReal_def, hvol, ENNReal.toReal_ofReal hm.le]
  ring

theorem residue_region (dx : Measure K) [dx.IsAddHaarMeasure]
    (m : ℝ) (hm : 0 < m)
    (hvol : dx (𝒪[K] : Set K) = ENNReal.ofReal m)
    (b u : ℂˣ) :
    IntegrableOn (rawIntegrand K b u) (residue K)
        (KPCubicHaar.multiplicativeHaar K dx) ∧
      (∫ y in residue K, rawIntegrand K b u y
        ∂KPCubicHaar.multiplicativeHaar K dx) =
        (m : ℂ) * (1 - 2 * rawA K) := by
  have hfinite : KPCubicHaar.multiplicativeHaar K dx (residue K) ≠ ⊤ := by
    rw [residue_mass]
    have hR : R K ⊆ (𝒪[K] : Set K) := fun x hx => hx.1.le
    exact ne_top_of_le_ne_top (by rw [hvol]; exact ENNReal.ofReal_ne_top) (measure_mono hR)
  have he : Set.EqOn (rawIntegrand K b u) (fun _ => (1 : ℂ)) (residue K) :=
    fun y hy => integrand_one K b u y hy
  refine ⟨(integrableOn_const hfinite (C := (1 : ℂ))).congr_fun he.symm (residue_measurable K), ?_⟩
  rw [setIntegral_congr_fun (residue_measurable K) he, integral_const]
  simp only [Measure.real, Measure.restrict_apply_univ, residue_mass,
    R_volume K dx m hm hvol, Complex.real_smul, mul_one]
  change (dx.real (R K) : ℂ) = _
  rw [R_volume K dx m hm hvol]
  simp [rawA]
end
end DedekindZetaZeroFree.KPRankOneUnramifiedBetaShells.RegionDecomposition

end

-- Begin source: DedekindZetaZeroFree.HarmonicAnalysis.Haar.LocalBeta.UnramifiedIntegralEvaluation
section







section
namespace DedekindZetaZeroFree.KPRankOneUnramifiedBetaShells.RegionDecomposition

open MeasureTheory ValuativeRel Filter
open scoped Topology
noncomputable section

variable (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
  [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K]

local instance smallRegionBorelSpaceUnits : BorelSpace Kˣ := ⟨by
  change MeasurableSpace.comap Units.val ‹MeasurableSpace K› = borel Kˣ
  rw [BorelSpace.measurable_eq (α := K),
    (Units.isEmbedding_val₀ (G₀ := K)).isInducing.eq_induced, borel_comap]⟩

private lemma q_gt_one : (1 : ℝ) < KPCubicUnitIndices.residueCard K := by
  exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) (KPCubicUnitIndices.two_le_residueCard K))

private lemma abs_formula (y : Kˣ) : KPCubicHaar.abs K (y : K) =
    (KPCubicUnitIndices.residueCard K : ℝ) ^ (-KPCubicExpansion.valuationExponent K y) := by
  simp [KPCubicHaar.abs, y.ne_zero, KPCubicExpansion.valuationExponent]

private lemma small_iff (y : Kˣ) : y ∈ small K ↔ 0 < KPCubicExpansion.valuationExponent K y := by
  change KPCubicHaar.abs K (y : K) < 1 ↔ _
  rw [abs_formula, zpow_lt_one_iff_right₀ (q_gt_one K)]
  omega

private lemma exponent_locally_constant (y : Kˣ) :
    ∀ᶠ x : Kˣ in nhds y, KPCubicExpansion.valuationExponent K x =
      KPCubicExpansion.valuationExponent K y := by
  letI : TopologicalSpace (ValueGroupWithZero K) := WithZeroTopology.topologicalSpace
  have hv := (IsValuativeTopology.continuous_valuation (R := K)).comp
    (Units.continuous_val (M := K))
  have hn : valuation K (y : K) ≠ 0 := by simp
  have h := (hv.continuousAt (x := y)).tendsto
  change Tendsto (fun x : Kˣ => valuation K (x : K)) (nhds y) (nhds (valuation K (y : K))) at h
  rw [WithZeroTopology.nhds_of_ne_zero hn] at h
  filter_upwards [Filter.tendsto_pure.mp h] with x hx
  simp [KPCubicExpansion.valuationExponent, hx]

private lemma shell_measurable (n : ℤ) :
    MeasurableSet {y : Kˣ | KPCubicExpansion.valuationExponent K y = n} := by
  apply IsOpen.measurableSet
  rw [isOpen_iff_mem_nhds]
  intro y hy
  filter_upwards [exponent_locally_constant K y] with x hx
  exact hx.trans hy

private lemma zero_shell : {y : Kˣ | KPCubicExpansion.valuationExponent K y = 0} =
    {y : Kˣ | (y : K) ∈ 𝒪[K] ∧ ((y⁻¹ : Kˣ) : K) ∈ 𝒪[K]} := by
  ext y
  have hne : (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K)
      (valuation K (y : K)) ≠ 0 := by simp
  have he : KPCubicExpansion.valuationExponent K y = 0 ↔ valuation K (y : K) = 1 := by
    constructor
    · intro h
      have hl : WithZero.log ((IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K)
          (valuation K (y : K))) = 0 := by
        simpa [KPCubicExpansion.valuationExponent] using h
      have hh := WithZero.exp_log hne
      rw [hl, WithZero.exp_zero] at hh
      exact (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).injective (by simpa using hh.symm)
    · intro h
      simp [KPCubicExpansion.valuationExponent, h]
  simp only [Set.mem_setOf_eq, he, Valuation.mem_integer_iff, Units.val_inv_eq_inv_val,
    map_inv₀]
  constructor
  · intro h; simp [h]
  · rintro ⟨h1, h2⟩
    exact le_antisymm h1 ((inv_le_one₀ ((Valuation.ne_zero_iff (valuation K)).mpr y.ne_zero).bot_lt).mp h2)

private lemma rawIntegrand_eq_b_zpow_on_small_region (b u : ℂˣ) (y : Kˣ) (hy : y ∈ small K) :
    rawIntegrand K b u y = (b ^ KPCubicExpansion.valuationExponent K y : ℂˣ) := by
  have hv : valuation K (y : K) < 1 := by
    simpa using (KPCubicHaar.abs_lt_iff K (one_ne_zero : (1 : K) ≠ 0)).mp (by simpa [small] using hy)
  have hs : valuation K (1 - (y : K)) = 1 := by
    simpa only [map_one] using (valuation K).map_sub_eq_of_lt_left
      (x := (1 : K)) (y := (y : K)) (by simpa only [map_one] using hv)
  have hne : 1 - (y : K) ≠ 0 := by
    intro h
    simp [h] at hs
  have he : KPCubicExpansion.valuationExponent K (Units.mk0 (1 - (y : K)) hne) = 0 := by
    simp [KPCubicExpansion.valuationExponent, hs]
  have ha : KPCubicHaar.abs K (1 - (y : K)) = 1 := by
    simp [KPCubicHaar.abs, hne, hs]
  simp [rawIntegrand, hne, he, ha, KPRankOneCubicProjection.eta]

theorem small_region (dx : Measure K) [dx.IsAddHaarMeasure]
    (m : ℝ) (hm : 0 < m)
    (hvol : dx (𝒪[K] : Set K) = ENNReal.ofReal m)
    (b u : ℂˣ) (hb : ‖(b : ℂ)‖ < 1) :
    IntegrableOn (rawIntegrand K b u) (small K)
        (KPCubicHaar.multiplicativeHaar K dx) ∧
      (∫ y in small K, rawIntegrand K b u y
        ∂KPCubicHaar.multiplicativeHaar K dx) =
        (m : ℂ) * (1 - rawA K) * ((b : ℂ) / (1 - (b : ℂ))) := by
  classical
  let ν := KPCubicHaar.multiplicativeHaar K dx
  let shell : ℕ → Set Kˣ := fun j => {y | KPCubicExpansion.valuationExponent K y = (j + 1 : ℕ)}
  have hmeas (j : ℕ) : MeasurableSet (shell j) := shell_measurable K _
  have hdisj : Pairwise (Function.onFun Disjoint shell) := by
    intro i j hij
    change Disjoint (shell i) (shell j)
    rw [Set.disjoint_left]
    intro y hi hj
    change KPCubicExpansion.valuationExponent K y = (i + 1 : ℕ) at hi
    change KPCubicExpansion.valuationExponent K y = (j + 1 : ℕ) at hj
    exact hij (by omega)
  have hcover : (⋃ j, shell j) = small K := by
    ext y
    simp only [Set.mem_iUnion, small_iff]
    constructor
    · rintro ⟨j, hj⟩
      change KPCubicExpansion.valuationExponent K y = (j + 1 : ℕ) at hj
      omega
    · intro h
      refine ⟨(KPCubicExpansion.valuationExponent K y - 1).toNat, ?_⟩
      change KPCubicExpansion.valuationExponent K y = _
      omega
  have hval (j : ℕ) (y : Kˣ) (hy : y ∈ shell j) : rawIntegrand K b u y = (b : ℂ) ^ (j + 1) := by
    have hys : y ∈ small K := by rw [← hcover]; exact Set.mem_iUnion.mpr ⟨j, hy⟩
    rw [rawIntegrand_eq_b_zpow_on_small_region K b u y hys, hy]
    rw [zpow_natCast, Units.val_pow_eq_pow_val]
  haveI : ν.IsHaarMeasure := (kp_rankone_cubic_haar_power_measure K dx m hm hvol).1
  obtain ⟨p, hp⟩ := ValuativeRel.valuation_surjective (K := K) (uniformizer K)
  have hp0 : p ≠ 0 := by
    intro h
    simp [h] at hp
    exact (uniformizer_pos (R := K)).ne' hp.symm
  let π : Kˣ := Units.mk0 p hp0
  have hπ : KPCubicExpansion.valuationExponent K π = 1 :=
    KPCubicExpansion.valuationExponent_uniformizer π hp
  let M : ℝ := m * (1 - (KPCubicUnitIndices.residueCard K : ℝ)⁻¹)
  have hM : 0 ≤ M := le_of_lt (mul_pos hm (sub_pos.mpr (inv_lt_one_of_one_lt₀ (q_gt_one K))))
  have hmass (j : ℕ) : ν (shell j) = ENNReal.ofReal M := by
    have heq : shell j = (fun y : Kˣ => π ^ (-((j + 1 : ℕ) : ℤ)) * y) ⁻¹'
        {y : Kˣ | KPCubicExpansion.valuationExponent K y = 0} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_setOf_eq, KPCubicExpansion.valuationExponent_mul,
        KPCubicExpansion.valuationExponent_zpow, hπ, mul_one]
      change _ ↔ _
      dsimp [shell]
      omega
    rw [heq, measure_preimage_mul, zero_shell]
    exact KPRankOneCubicProjection.unit_mass K dx m hm hvol
  have hfinite (j : ℕ) : ν (shell j) ≠ ⊤ := by rw [hmass]; exact ENNReal.ofReal_ne_top
  have hreal (j : ℕ) : ν.real (shell j) = M := by simp [Measure.real, hmass, ENNReal.toReal_ofReal hM]
  have hi (j : ℕ) : IntegrableOn (rawIntegrand K b u) (shell j) ν :=
    (integrableOn_const (hfinite j) (C := (b : ℂ) ^ (j + 1))).congr_fun
      (fun y hy => (hval j y hy).symm) (hmeas j)
  have hin (j : ℕ) : (∫ y in shell j, ‖rawIntegrand K b u y‖ ∂ν) = M * ‖(b : ℂ)‖ ^ (j + 1) := by
    rw [setIntegral_congr_fun (hmeas j) (fun y hy => congrArg norm (hval j y hy)),
      setIntegral_const, hreal, smul_eq_mul, norm_pow]
  have hs : Summable (fun j : ℕ => ‖(b : ℂ)‖ ^ (j + 1)) := by
    simpa only [pow_succ] using (summable_geometric_of_lt_one (norm_nonneg (b : ℂ)) hb).mul_right ‖(b : ℂ)‖
  have hu : IntegrableOn (rawIntegrand K b u) (⋃ j, shell j) ν :=
    integrableOn_iUnion_of_summable_integral_norm hi (by simpa only [hin] using hs.mul_left M)
  rw [← hcover]
  refine ⟨hu, ?_⟩
  rw [integral_iUnion hmeas hdisj hu]
  simp_rw [setIntegral_congr_fun (hmeas _) (hval _), setIntegral_const, hreal, Complex.real_smul]
  rw [tsum_mul_left]
  have hg : HasSum (fun j : ℕ => (b : ℂ) ^ (j + 1)) ((b : ℂ) / (1 - (b : ℂ))) := by
    simpa only [pow_succ, div_eq_mul_inv, mul_comm] using
      (hasSum_geometric_of_norm_lt_one hb).mul_right (b : ℂ)
  rw [hg.tsum_eq]
  simp [M, rawA, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_inv]

end
end DedekindZetaZeroFree.KPRankOneUnramifiedBetaShells.RegionDecomposition

end

section
namespace DedekindZetaZeroFree.KPRankOneUnramifiedBetaShells.RegionDecomposition
open MeasureTheory ValuativeRel
noncomputable section
variable (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
  [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [mK : MeasurableSpace K] [BorelSpace K]
 instance instMeasurableMulUnramifiedBetaUnits : MeasurableMul Kˣ where
  measurable_const_mul a := by
    apply measurable_comap_iff.mpr
    exact (measurable_const_mul (a : K)).comp MeasurableSpace.le_map_comap
  measurable_mul_const a := by
    apply measurable_comap_iff.mpr
    exact (measurable_mul_const (a : K)).comp MeasurableSpace.le_map_comap
private lemma abs_v (y : Kˣ) :
    KPCubicHaar.abs K (y : K) = (KPCubicUnitIndices.residueCard K : ℝ) ^ (-KPCubicExpansion.valuationExponent K y) := by
  simp [KPCubicHaar.abs, y.ne_zero, KPCubicExpansion.valuationExponent]
private lemma abs_le (y : Kˣ) :
    KPCubicHaar.abs K (y : K) ≤ 1 ↔ valuation K (y : K) ≤ 1 := by
  simpa using not_congr (KPCubicHaar.abs_lt_iff K (x := (1 : K)) y.ne_zero)
private lemma unitSet :
    {y : Kˣ | KPCubicHaar.abs K (y : K) = 1} =
    {y : Kˣ | (y : K) ∈ 𝒪[K] ∧ ((y⁻¹ : Kˣ) : K) ∈ 𝒪[K]} := by
  ext y
  change _ ↔ _ ∧ _
  rw [Valuation.mem_integer_iff, Valuation.mem_integer_iff, ← abs_le K y, ← abs_le K y⁻¹]
  simp only [Units.val_inv_eq_inv_val, KPCubicHaar.abs_inv]
  constructor
  · intro h; change KPCubicHaar.abs K (y : K) = 1 at h; simp [h]
  · rintro ⟨h, hi⟩
    have hp := KPCubicHaar.abs_pos K y.ne_zero
    have h' : 1 ≤ KPCubicHaar.abs K (y : K) := (inv_le_one₀ hp).mp hi
    exact le_antisymm h h'
private lemma shell_mass (dx : Measure K) [dx.IsAddHaarMeasure]
    (m : ℝ) (hm : 0 < m) (hvol : dx (𝒪[K] : Set K) = ENNReal.ofReal m)
    (j : ℕ) :
    (KPCubicHaar.multiplicativeHaar K dx)
      {y : Kˣ | KPCubicHaar.abs K (y : K) = (KPCubicUnitIndices.residueCard K : ℝ) ^ (j + 1)} =
      ENNReal.ofReal (m * (1 - (KPCubicUnitIndices.residueCard K : ℝ)⁻¹)) := by
  have hH := kp_rankone_cubic_haar_power_measure K dx m hm hvol
  letI := hH.1
  obtain ⟨p, hp⟩ := ValuativeRel.valuation_surjective (ValuativeRel.uniformizer K)
  have hp0 : p ≠ 0 := by
    intro h
    subst p
    simpa using hp.symm.trans (by simp : valuation K (0 : K) = 0)
  let π := Units.mk0 p hp0
  have hπ : valuation K (π : K) = ValuativeRel.uniformizer K := hp
  have ha : KPCubicHaar.abs K (π : K) = (KPCubicUnitIndices.residueCard K : ℝ)⁻¹ :=
    KPCubicHaar.abs_uniformizer K π hπ
  have hq : (0 : ℝ) < KPCubicUnitIndices.residueCard K := by
    exact_mod_cast (by have := KPCubicUnitIndices.two_le_residueCard K; omega : 0 < KPCubicUnitIndices.residueCard K)
  have hs : (fun y : Kˣ => π ^ (j + 1) * y) ⁻¹' {y : Kˣ | KPCubicHaar.abs K (y : K) = 1} =
      {y : Kˣ | KPCubicHaar.abs K (y : K) = (KPCubicUnitIndices.residueCard K : ℝ) ^ (j + 1)} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Units.val_mul, Units.val_pow_eq_pow_val,
      KPCubicHaar.abs_mul, KPCubicHaar.abs_pow, ha, inv_pow]
    exact (inv_mul_eq_one₀ (pow_ne_zero _ hq.ne')).trans eq_comm
  rw [← hs, measure_preimage_mul, unitSet K]
  exact hH.2
private lemma large_value (b u : ℂˣ) (y : Kˣ)
    (hy : 1 < KPCubicHaar.abs K (y : K)) :
    rawIntegrand K b u y = ((b * u) ^ KPCubicExpansion.valuationExponent K y : ℂˣ) /
      (KPCubicHaar.abs K (y : K) : ℂ) := by
  have hv : 1 < valuation K (y : K) := by
    simpa only [map_one] using (KPCubicHaar.abs_lt_iff K (x := (1 : K)) y.ne_zero).mp (by simpa using hy)
  have hs : valuation K (1 - (y : K)) = valuation K (y : K) := by
    exact (valuation K).map_sub_eq_of_lt_right (by simpa using hv)
  have hne : 1 - (y : K) ≠ 0 := by
    intro h
    have hv0 := (Valuation.ne_zero_iff (valuation K)).mpr y.ne_zero
    exact hv0 (by simpa [h] using hs.symm)
  have he : KPCubicExpansion.valuationExponent K (Units.mk0 (1 - (y : K)) hne) =
      KPCubicExpansion.valuationExponent K y := by
    simp [KPCubicExpansion.valuationExponent, hs]
  have ha : KPCubicHaar.abs K (1 - (y : K)) = KPCubicHaar.abs K (y : K) := by
    simp [KPCubicHaar.abs, hne, y.ne_zero, hs]
  simp [rawIntegrand, hne, he, ha, KPRankOneCubicProjection.eta, mul_zpow, Units.val_mul]
private lemma shell_value (b u : ℂˣ) (y : Kˣ) (j : ℕ)
    (hy : KPCubicHaar.abs K (y : K) = (KPCubicUnitIndices.residueCard K : ℝ) ^ (j + 1)) :
    rawIntegrand K b u y = (rawA K / ((b : ℂ) * (u : ℂ))) ^ (j + 1) := by
  have hq : (1 : ℝ) < KPCubicUnitIndices.residueCard K := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) (KPCubicUnitIndices.two_le_residueCard K))
  have hv : KPCubicExpansion.valuationExponent K y = -((j + 1 : ℕ) : ℤ) := by
    have h := hy
    rw [abs_v K] at h
    have hi := (zpow_right_inj₀ (lt_trans zero_lt_one hq) hq.ne').mp
      (h.trans (zpow_natCast _ _).symm)
    omega
  rw [large_value K b u y (by rw [hy]; exact one_lt_pow₀ hq (by omega)), hv, hy]
  simp only [zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
    Units.val_mul, Complex.ofReal_pow, Complex.ofReal_natCast, div_pow, rawA, inv_pow]
  ring
private lemma large_cover : large K = ⋃ j : ℕ,
    {y : Kˣ | KPCubicHaar.abs K (y : K) = (KPCubicUnitIndices.residueCard K : ℝ) ^ (j + 1)} := by
  have hq : (1 : ℝ) < KPCubicUnitIndices.residueCard K := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) (KPCubicUnitIndices.two_le_residueCard K))
  ext y
  simp only [large, Set.mem_setOf_eq, Set.mem_iUnion]
  constructor
  · intro h
    rw [abs_v K] at h
    have hi : 0 < -KPCubicExpansion.valuationExponent K y := by
      have h' := (zpow_lt_zpow_iff_right₀ hq).mp
        (show (KPCubicUnitIndices.residueCard K : ℝ) ^ (0 : ℤ) < (KPCubicUnitIndices.residueCard K : ℝ) ^ (-KPCubicExpansion.valuationExponent K y) by simpa only [zpow_zero] using h)
      exact h'
    refine ⟨(-KPCubicExpansion.valuationExponent K y).toNat - 1, ?_⟩
    rw [abs_v K, ← zpow_natCast]
    congr 1
    omega
  · rintro ⟨j, hj⟩
    rw [hj]
    exact one_lt_pow₀ hq (by omega)
 instance instBorelSpaceUnramifiedBetaLargeRegionUnits : BorelSpace Kˣ := by
  constructor
  change MeasurableSpace.comap Units.val ‹MeasurableSpace K› = borel Kˣ
  rw [show mK = borel K from BorelSpace.measurable_eq, Units.isEmbedding_val₀.eq_induced, borel_comap]

theorem large_region (dx : Measure K) [dx.IsAddHaarMeasure]
    (m : ℝ) (hm : 0 < m)
    (hvol : dx (𝒪[K] : Set K) = ENNReal.ofReal m)
    (b u : ℂˣ) (hbu : (KPCubicUnitIndices.residueCard K : ℝ)⁻¹ <
      ‖(b : ℂ)‖ * ‖(u : ℂ)‖) :
    IntegrableOn (rawIntegrand K b u) (large K)
        (KPCubicHaar.multiplicativeHaar K dx) ∧
      (∫ y in large K, rawIntegrand K b u y
        ∂KPCubicHaar.multiplicativeHaar K dx) =
        (m : ℂ) * (1 - rawA K) * (rawA K / ((b : ℂ) * (u : ℂ) - rawA K)) := by
  classical
  let shell := fun j : ℕ => {y : Kˣ | KPCubicHaar.abs K (y : K) =
    (KPCubicUnitIndices.residueCard K : ℝ) ^ (j + 1)}
  let ν := KPCubicHaar.multiplicativeHaar K dx
  let r := rawA K / ((b : ℂ) * (u : ℂ))
  have hq : (1 : ℝ) < KPCubicUnitIndices.residueCard K := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) (KPCubicUnitIndices.two_le_residueCard K))
  have hqp : (0 : ℝ) < KPCubicUnitIndices.residueCard K := lt_trans zero_lt_one hq
  have ha : ‖rawA K‖ = (KPCubicUnitIndices.residueCard K : ℝ)⁻¹ := by
    simp only [rawA, norm_inv, Complex.norm_natCast]
  have hr : ‖r‖ < 1 := by
    dsimp only [r]
    rw [norm_div, norm_mul, ha]
    exact (div_lt_one (mul_pos (norm_pos_iff.mpr b.ne_zero) (norm_pos_iff.mpr u.ne_zero))).mpr hbu
  have hmeas (j : ℕ) : MeasurableSet (shell j) :=
    (isClosed_eq (KPCubicHaar.abs_units_locallyConstant K).continuous continuous_const).measurableSet
  have hdisj : Pairwise (Function.onFun Disjoint shell) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro y hi hj
    have he := (pow_right_inj₀ hqp hq.ne').mp (hi.symm.trans hj)
    exact hij (by omega)
  have hmsh (j : ℕ) : ν (shell j) = ENNReal.ofReal
      (m * (1 - (KPCubicUnitIndices.residueCard K : ℝ)⁻¹)) :=
    shell_mass K dx m hm hvol j
  have hfinite (j : ℕ) : ν (shell j) ≠ ⊤ := by rw [hmsh]; exact ENNReal.ofReal_ne_top
  have hmpos : 0 ≤ m * (1 - (KPCubicUnitIndices.residueCard K : ℝ)⁻¹) := by
    exact mul_nonneg hm.le (sub_nonneg.mpr ((inv_le_one₀ hqp).mpr hq.le))
  have hmass (j : ℕ) : ν.real (shell j) = m * (1 - (KPCubicUnitIndices.residueCard K : ℝ)⁻¹) := by
    rw [Measure.real, hmsh, ENNReal.toReal_ofReal hmpos]
  have hsum := KPRankOneBetaUnramified.ShellIntegrals.geometric_shell_integral ν shell hmeas hdisj
    (m * (1 - (KPCubicUnitIndices.residueCard K : ℝ)⁻¹)) hfinite hmass
    (rawIntegrand K b u) r hr (fun j y hy => shell_value K b u y j hy)
  change IntegrableOn _ (⋃ j, shell j) ν ∧ _ at hsum
  have hcover : (⋃ j, shell j) = large K := (large_cover K).symm
  rw [hcover] at hsum
  refine ⟨hsum.1, ?_⟩
  rw [hsum.2]
  have hg : HasSum (fun j : ℕ => r ^ (j + 1)) (r / (1 - r)) := by
    simpa only [pow_succ, div_eq_mul_inv, mul_comm] using
      (hasSum_geometric_of_norm_lt_one hr).mul_right r
  rw [hg.tsum_eq]
  have hratio : r / (1 - r) = rawA K / ((b : ℂ) * (u : ℂ) - rawA K) := by
    dsimp only [r]
    field_simp
  rw [hratio]
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_inv, Complex.ofReal_natCast, rawA]

end
end DedekindZetaZeroFree.KPRankOneUnramifiedBetaShells.RegionDecomposition

end

section
open MeasureTheory ValuativeRel
namespace DedekindZetaZeroFree.KPRankOneUnramifiedBetaShells.RegionDecomposition
noncomputable section
open scoped Classical
variable (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
  [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K]
 instance instBorelSpaceUnramifiedBetaCoordinatesUnits : BorelSpace Kˣ := ⟨by
  letI := IsTopologicalAddGroup.rightUniformSpace K
  letI := isUniformAddGroup_of_addCommGroup (G := K)
  change MeasurableSpace.comap Units.val ‹MeasurableSpace K› = borel Kˣ
  rw [BorelSpace.measurable_eq (α := K), ← borel_comap]
  rw [← Units.isEmbedding_val₀.isInducing.eq_induced]⟩
private theorem emb : MeasurableEmbedding (fun y : Kˣ => (y : K)) := by
  letI := IsTopologicalAddGroup.rightUniformSpace K
  letI := isUniformAddGroup_of_addCommGroup (G := K)
  exact (IsOpen.isOpenEmbedding_subtypeVal (isClosed_singleton (x := (0 : K))).isOpen_compl).measurableEmbedding.comp
    (unitsHomeomorphNeZero (G₀ := K)).measurableEmbedding
private theorem coords (dx : Measure K) (g : K → ℂ) (hg : g 0 = 0) :
    (Integrable (fun y : Kˣ => g y) (KPCubicHaar.multiplicativeHaar K dx) ↔
      Integrable (fun x => (KPCubicHaar.abs K x)⁻¹ • g x) dx) ∧
    (∫ y : Kˣ, g y ∂KPCubicHaar.multiplicativeHaar K dx) =
      ∫ x, (KPCubicHaar.abs K x)⁻¹ • g x ∂dx := by
  letI := IsTopologicalAddGroup.rightUniformSpace K
  letI := isUniformAddGroup_of_addCommGroup (G := K)
  let ν := dx.withDensity (fun x => ENNReal.ofReal ((KPCubicHaar.abs K x)⁻¹))
  have he := emb K
  have hrange : Set.range (fun y : Kˣ => (y : K)) = ({0} : Set K)ᶜ := by
    ext x
    exact Units.exists_iff_ne_zero (p := (· = x)) |>.trans (by simp)
  have hi : (Set.range (fun y : Kˣ => (y : K))).indicator g = g := by
    funext x; rw [hrange]; by_cases h : x = 0 <;> simp [h, hg]
  have hmeas : Measurable (fun x => ENNReal.ofReal ((KPCubicHaar.abs K x)⁻¹)) :=
    (KPRamifiedBetaConductorSeries.normalizedAbs_measurable K).inv.ennreal_ofReal
  have hsmul : (fun x => (ENNReal.ofReal ((KPCubicHaar.abs K x)⁻¹)).toReal • g x) =
      (fun x => (KPCubicHaar.abs K x)⁻¹ • g x) := by
    funext x
    rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (by
      by_cases h : x = 0
      · simp [h]
      · exact (KPCubicHaar.abs_pos K h).le))]
  constructor
  · change Integrable (g ∘ fun y : Kˣ => (y : K)) (Measure.comap _ ν) ↔ _
    rw [← he.integrable_map_iff, he.map_comap]
    change IntegrableOn g (Set.range (fun y : Kˣ => (y : K))) ν ↔ _
    rw [← integrable_indicator_iff he.measurableSet_range, hi]
    unfold ν
    rw [integrable_withDensity_iff_integrable_smul₀' hmeas.aemeasurable (by simp), hsmul]
  · change (∫ y : Kˣ, g y ∂Measure.comap (fun y : Kˣ => (y : K)) ν) = _
    rw [← he.integral_map g, he.map_comap, ← integral_indicator he.measurableSet_range, hi]
    unfold ν
    rw [integral_withDensity_eq_integral_toReal_smul hmeas (by simp), hsmul]
 def weight (u : ℂˣ) (x : K) : ℂ :=
  if hx : x = 0 then 0 else (u ^ KPCubicExpansion.valuationExponent K (Units.mk0 x hx) : ℂ)
private theorem rawIntegrand_eq_valuationWeight_of_abs_lt_one (b u : ℂˣ) (y : Kˣ)
    (hy : KPCubicHaar.abs K (y : K) < 1) : rawIntegrand K b u y = weight K b y := by
  have hv : valuation K (y : K) < 1 := by
    simpa using (KPCubicHaar.abs_lt_iff K (one_ne_zero : (1 : K) ≠ 0)).mp (by simpa using hy)
  have hs : valuation K (1 - (y : K)) = 1 := by
    simpa only [map_one] using (valuation K).map_sub_eq_of_lt_left
      (x := (1 : K)) (y := (y : K)) (by simpa only [map_one] using hv)
  have hne : 1 - (y : K) ≠ 0 := by intro h; simp [h] at hs
  have he : KPCubicExpansion.valuationExponent K (Units.mk0 (1 - (y : K)) hne) = 0 := by
    simp [KPCubicExpansion.valuationExponent, hs]
  have ha : KPCubicHaar.abs K (1 - (y : K)) = 1 := by simp [KPCubicHaar.abs, hne, hs]
  have hmk : Units.mk0 (y : K) y.ne_zero = y := by ext; rfl
  simp [rawIntegrand, hne, he, ha, KPRankOneCubicProjection.eta, weight, y.ne_zero, hmk]
private theorem near_abs (x : K) (hx : KPCubicHaar.abs K (1 - x) < 1) :
    KPCubicHaar.abs K x = 1 := by
  have hv : valuation K (1 - x) < 1 := by
    simpa using (KPCubicHaar.abs_lt_iff K (one_ne_zero : (1 : K) ≠ 0)).mp (by simpa using hx)
  have hs : valuation K x = 1 := by
    simpa only [sub_sub_cancel, map_one] using (valuation K).map_sub_eq_of_lt_left
      (x := (1 : K)) (y := 1 - x) (by simpa only [map_one] using hv)
  have hn : x ≠ 0 := by intro h; simp [h] at hs
  simp [KPCubicHaar.abs, hn, hs]
private theorem near_value (b u : ℂˣ) (y : Kˣ)
    (hy : KPCubicHaar.abs K (1 - (y : K)) < 1) :
    rawIntegrand K b u y = weight K u (1 - (y : K)) / (KPCubicHaar.abs K (1 - (y : K)) : ℂ) := by
  have ha := near_abs K (y : K) hy
  have hs : valuation K (y : K) = 1 := by
    have hv : valuation K (1 - (y : K)) < 1 := by
      simpa using (KPCubicHaar.abs_lt_iff K (one_ne_zero : (1 : K) ≠ 0)).mp (by simpa using hy)
    simpa only [sub_sub_cancel, map_one] using (valuation K).map_sub_eq_of_lt_left
      (x := (1 : K)) (y := 1 - (y : K)) (by simpa only [map_one] using hv)
  have he : KPCubicExpansion.valuationExponent K y = 0 := by simp [KPCubicExpansion.valuationExponent, hs]
  by_cases hn : 1 - (y : K) = 0
  · simp [rawIntegrand, weight, hn]
  · simp [rawIntegrand, weight, hn, he, KPRankOneCubicProjection.eta]

theorem near_one_region (dx : Measure K) [dx.IsAddHaarMeasure] (m : ℝ) (hm : 0 < m)
    (hvol : dx (𝒪[K] : Set K) = ENNReal.ofReal m) (b u : ℂˣ) (hu : ‖(u : ℂ)‖ < 1) :
    IntegrableOn (rawIntegrand K b u) (nearOne K) (KPCubicHaar.multiplicativeHaar K dx) ∧
      (∫ y in nearOne K, rawIntegrand K b u y ∂KPCubicHaar.multiplicativeHaar K dx) =
        (m : ℂ) * (1 - rawA K) * ((u : ℂ) / (1 - (u : ℂ))) := by
  classical
  letI := IsTopologicalAddGroup.rightUniformSpace K
  letI := isUniformAddGroup_of_addCommGroup (G := K)
  have habs : Measurable (KPCubicHaar.abs K) := KPRamifiedBetaConductorSeries.normalizedAbs_measurable K
  have hsmall : MeasurableSet (small K) := measurableSet_lt (habs.comp (emb K).measurable) measurable_const
  have hnear : MeasurableSet (nearOne K) := measurableSet_lt (habs.comp ((continuous_const.sub Units.continuous_val).measurable)) measurable_const
  let g : K → ℂ := fun x => if KPCubicHaar.abs K x < 1 then weight K u x else 0
  let h : K → ℂ := fun x => if KPCubicHaar.abs K (1-x) < 1 then
    weight K u (1-x) / (KPCubicHaar.abs K (1-x) : ℂ) else 0
  have hg : g 0 = 0 := by simp [g, weight]
  have hh : h 0 = 0 := by simp [h]
  have hgs : (fun y : Kˣ => g y) = (small K).indicator (rawIntegrand K u b) := by
    funext y
    by_cases hy : KPCubicHaar.abs K (y : K) < 1
    · simp [g, small, hy, rawIntegrand_eq_valuationWeight_of_abs_lt_one K u b y hy]
    · simp [g, small, hy]
  have hhn : (fun y : Kˣ => h y) = (nearOne K).indicator (rawIntegrand K b u) := by
    funext y
    by_cases hy : KPCubicHaar.abs K (1 - (y : K)) < 1
    · simp [h, nearOne, hy, near_value K b u y hy]
    · simp [h, nearOne, hy]
  have hw : (fun x => (KPCubicHaar.abs K x)⁻¹ • h x) = h := by
    funext x
    by_cases hx : KPCubicHaar.abs K (1-x) < 1
    · rw [near_abs K x hx]; simp
    · simp [h, hx]
  have ht : (fun x => h (1-x)) = (fun x => (KPCubicHaar.abs K x)⁻¹ • g x) := by
    funext x
    by_cases hx : KPCubicHaar.abs K x < 1
    · simp only [h, sub_sub_cancel, if_pos hx, g]
      simp [hx, Complex.real_smul, div_eq_mul_inv, mul_comm]
    · simp [h, g, hx]
  have hs := small_region K dx m hm hvol u b hu
  have hc := coords K dx g hg
  rw [hgs, integrable_indicator_iff hsmall, integral_indicator hsmall] at hc
  have hi := hc.1.mp hs.1
  have hv := hc.2.symm.trans hs.2
  have he := (Homeomorph.subLeft (1 : K)).measurableEmbedding
  have hp : MeasurePreserving (fun x : K => 1-x) dx dx := by
    have hneg : KPCubicHaar.abs K (-1 : K) = 1 := by
      simp [KPCubicHaar.abs]
    haveI : dx.IsNegInvariant := ⟨by
      change Measure.map (fun x : K => -x) dx = dx
      simpa only [neg_one_mul, hneg, ENNReal.ofReal_one, inv_one, one_smul] using
        NonarchimedeanHaarScaling.map_mul K dx (-1) (by simp)⟩
    exact Measure.measurePreserving_sub_left dx 1
  have hn := coords K dx h hh
  rw [hhn, integrable_indicator_iff hnear, integral_indicator hnear, hw] at hn
  have hi' : Integrable h dx := by
    apply (hp.integrable_comp_emb he).mp
    simpa only [Function.comp_def, ht] using hi
  refine ⟨hn.1.mpr hi', hn.2.trans ?_⟩
  rw [← hp.integral_comp he h, ht]
  exact hv
end
end DedekindZetaZeroFree.KPRankOneUnramifiedBetaShells.RegionDecomposition

end

section

namespace DedekindZetaZeroFree.KPRankOneUnramifiedBetaShells

open MeasureTheory ValuativeRel Filter
open scoped Topology

noncomputable section

variable (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
  [TopologicalSpace K] [IsNonarchimedeanLocalField K]

def aReal : ℝ := (KPCubicUnitIndices.residueCard K : ℝ)⁻¹

def a : ℂ := (KPCubicUnitIndices.residueCard K : ℂ)⁻¹

def integrand (b u : ℂˣ) (y : Kˣ) : ℂ := by
  classical
  exact if h : 1 - (y : K) = 0 then 0 else
    (KPRankOneCubicProjection.eta K b y : ℂ) *
      (u ^ KPCubicExpansion.valuationExponent K (Units.mk0 (1 - (y : K)) h) : ℂ) /
      (KPCubicHaar.abs K (1 - (y : K)) : ℂ)

variable [MeasurableSpace K] [BorelSpace K]

def betaIntegral (dx : Measure K) (b u : ℂˣ) : ℂ :=
  ∫ y : Kˣ, integrand K b u y ∂KPCubicHaar.multiplicativeHaar K dx

def formula (m : ℝ) (b u : ℂ) : ℂ :=
  (m : ℂ) * ((1 - a K) *
    (b / (1 - b) + u / (1 - u) + a K / (b * u - a K)) + 1 - 2 * a K)

def ConvergenceRegion (b u : ℂ) : Prop :=
  aReal K < ‖b‖ ∧ ‖b‖ < 1 ∧ aReal K / ‖b‖ < ‖u‖ ∧ ‖u‖ < 1

private lemma aReal_bounds : 0 < aReal K ∧ aReal K < 1 := by
  have hq : (1 : ℝ) < KPCubicUnitIndices.residueCard K := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) (KPCubicUnitIndices.two_le_residueCard K))
  constructor
  · exact inv_pos.mpr (by linarith)
  · exact inv_lt_one_of_one_lt₀ hq

lemma abs_eq_q_neg_valuation (y : Kˣ) :
    KPCubicHaar.abs K (y : K) =
      (KPCubicUnitIndices.residueCard K : ℝ) ^ (-KPCubicExpansion.valuationExponent K y) := by
  simp [KPCubicHaar.abs, y.ne_zero, KPCubicExpansion.valuationExponent]

theorem integral_three_region (dx : Measure K) [dx.IsAddHaarMeasure]
    (m : ℝ) (hm : 0 < m)
    (hvol : dx (𝒪[K] : Set K) = ENNReal.ofReal m)
    (b u : ℂˣ) (hbu : ConvergenceRegion K b u) :
    Integrable (integrand K b u) (KPCubicHaar.multiplicativeHaar K dx) ∧
      betaIntegral K dx b u = formula K m b u := by
  have hprod : (KPCubicUnitIndices.residueCard K : ℝ)⁻¹ <
      ‖(b : ℂ)‖ * ‖(u : ℂ)‖ := by
    have hbpos : 0 < ‖(b : ℂ)‖ := lt_trans (aReal_bounds K).1 hbu.1
    simpa only [aReal, mul_comm] using (div_lt_iff₀ hbpos).mp hbu.2.2.1
  obtain ⟨hs, hsi⟩ := RegionDecomposition.small_region K dx m hm hvol b u hbu.2.1
  obtain ⟨hn, hni⟩ := RegionDecomposition.near_one_region K dx m hm hvol b u hbu.2.2.2
  obtain ⟨hl, hli⟩ := RegionDecomposition.large_region K dx m hm hvol b u hprod
  obtain ⟨hr, hri⟩ := RegionDecomposition.residue_region K dx m hm hvol b u
  have hparts := RegionDecomposition.four_regions K (KPCubicHaar.multiplicativeHaar K dx)
    (RegionDecomposition.rawIntegrand K b u) hs hn hl hr
  refine ⟨hparts.1, ?_⟩
  change (∫ y : Kˣ, RegionDecomposition.rawIntegrand K b u y
    ∂KPCubicHaar.multiplicativeHaar K dx) = formula K m b u
  rw [hparts.2, hsi, hni, hli, hri]
  change (m : ℂ) * (1 - a K) * ((b : ℂ) / (1 - (b : ℂ))) +
    (m : ℂ) * (1 - a K) * ((u : ℂ) / (1 - (u : ℂ))) +
    (m : ℂ) * (1 - a K) * (a K / ((b : ℂ) * (u : ℂ) - a K)) +
    (m : ℂ) * (1 - 2 * a K) = formula K m b u
  unfold formula
  ring

end
end DedekindZetaZeroFree.KPRankOneUnramifiedBetaShells

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RankOne.CubicBetaAndMellinEvaluation
section









noncomputable section
namespace DedekindZetaZeroFree.RegulatedResidue
open MeasureTheory
open scoped ValuativeRel Topology

theorem residueCard_pos (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    0 < (KPCubicUnitIndices.residueCard K : ℝ) := by
  have h := KPCubicUnitIndices.two_le_residueCard K
  exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) h)

theorem cube_root_norm_bounds (q : ℝ) (hq : 0 < q)
    (t z : ℂˣ) (lam : ℂ) (hz : z ^ 3 = t)
    (hlower : q.rpow (-3 * lam.re) < ‖(t : ℂ)‖)
    (hupper : ‖(t : ℂ)‖ < 1) :
    q.rpow (-lam.re) < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < 1 := by
  have hn : ‖(t : ℂ)‖ = ‖(z : ℂ)‖ ^ 3 := by
    rw [← hz]
    simp
  have hp : q.rpow (-3 * lam.re) = (q.rpow (-lam.re)) ^ 3 := by
    calc
      q.rpow (-3 * lam.re) = q.rpow ((-lam.re) * (3 : ℝ)) := by congr 1; ring
      _ = (q.rpow (-lam.re)).rpow (3 : ℝ) := Real.rpow_mul hq.le _ _
      _ = (q.rpow (-lam.re)) ^ 3 := Real.rpow_natCast _ 3
  rw [hn, hp] at hlower
  rw [hn] at hupper
  constructor
  · exact (pow_lt_pow_iff_left₀ (Real.rpow_pos_of_pos hq (-lam.re)).le
      (norm_nonneg (z : ℂ)) (by decide : (3 : ℕ) ≠ 0)).mp hlower
  · exact (pow_lt_pow_iff_left₀ (norm_nonneg (z : ℂ))
      (by norm_num : (0 : ℝ) ≤ 1) (by decide : (3 : ℕ) ≠ 0)).mp
      (by simpa using hupper)

theorem beta_power_exp_coordinates
    (K : Type*) [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (s : ℂ) (x : Kˣ) :
    (KPCubicHaar.abs K (x : K) : ℂ) ^ (-s) =
      (Complex.exp ((s - 1) *
        (Real.log (CubicUnitCharacters.residueCard K : ℝ) : ℂ))) ^
        KPCubicExpansion.valuationExponent K x /
      (KPCubicHaar.abs K (x : K) : ℂ) := by
  let q : ℝ := CubicUnitCharacters.residueCard K
  let j : ℤ := KPCubicExpansion.valuationExponent K x
  have hq : 0 < q := residueCard_pos K
  have habs : KPCubicHaar.abs K (x : K) = q ^ (-j) := by
    simp [KPCubicHaar.abs, x.ne_zero, KPCubicExpansion.valuationExponent, q, j]
    rfl
  have ha : 0 < KPCubicHaar.abs K (x : K) := KPCubicHaar.abs_pos K x.ne_zero
  have halog : (Real.log (KPCubicHaar.abs K (x : K)) : ℂ) =
      -(j : ℂ) * (Real.log q : ℂ) := by
    rw [habs, Real.log_zpow]
    push_cast
    ring
  have hae : (KPCubicHaar.abs K (x : K) : ℂ) =
      Complex.exp (-(j : ℂ) * (Real.log q : ℂ)) := by
    rw [← halog, ← Complex.ofReal_exp, Real.exp_log ha]
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast ha.ne'),
    ← Complex.ofReal_log ha.le, halog, ← Complex.exp_int_mul, hae,
    ← Complex.exp_sub]
  congr 1
  dsimp [q, j]
  ring

theorem betaFunction_eq_ramified_integrand
    (K : Type*) [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
    (χ : Kˣ →ₜ* ℂˣ) (s : ℂ) (y : Kˣ) :
    (χ y : ℂ) * KPCubicExpansion.betaFunction K s y =
      KPRankOneRamifiedBeta.betaIntegrand K χ
        (Units.mk0 (Complex.exp ((s - 1) *
          (Real.log (CubicUnitCharacters.residueCard K : ℝ) : ℂ)))
          (Complex.exp_ne_zero _)) y := by
  by_cases hy : y = 1
  · subst y
    simp [KPCubicExpansion.betaFunction, KPRankOneRamifiedBeta.betaIntegrand]
  · have hy' : (y : K) ≠ 1 := fun h => hy (Units.ext h)
    rw [KPCubicExpansion.betaFunction, if_neg hy,
      KPRankOneRamifiedBeta.betaIntegrand, dif_neg hy']
    have hp := beta_power_exp_coordinates K s
      (Units.mk0 (1 - (y : K)) (sub_ne_zero.mpr (Ne.symm hy')))
    simp only [Units.val_mk0] at hp
    rw [hp]
    simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0, div_eq_mul_inv]
    ring

theorem betaFunction_eq_unramified_integrand
    (K : Type*) [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
    (b : ℂˣ) (s : ℂ) (y : Kˣ) :
    (KPRankOneCubicProjection.eta K b y : ℂ) * KPCubicExpansion.betaFunction K s y =
      KPRankOneUnramifiedBetaShells.integrand K b
        (Units.mk0 (Complex.exp ((s - 1) *
          (Real.log (CubicUnitCharacters.residueCard K : ℝ) : ℂ)))
          (Complex.exp_ne_zero _)) y := by
  by_cases hy : y = 1
  · subst y
    simp [KPCubicExpansion.betaFunction, KPRankOneUnramifiedBetaShells.integrand]
  · have hy' : 1 - (y : K) ≠ 0 := by
      intro h
      exact hy (Units.ext (sub_eq_zero.mp h).symm)
    rw [KPCubicExpansion.betaFunction, if_neg hy,
      KPRankOneUnramifiedBetaShells.integrand, dif_neg hy']
    have hp := beta_power_exp_coordinates K s (Units.mk0 (1 - (y : K)) hy')
    simp only [Units.val_mk0] at hp
    rw [hp]
    simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0, div_eq_mul_inv]
    ring

theorem uniformizer_unit_decomposition (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (π : Kˣ) (hπ : ValuativeRel.valuation K (π : K) = ValuativeRel.uniformizer K) (x : Kˣ) :
    ∃ (j : ℤ) (u : (𝒪[K])ˣ), x = π ^ j * Units.map (𝒪[K]).subtype.toMonoidHom u := by
  let j := KPCubicExpansion.valuationExponent K x
  let y := π ^ (-j) * x
  have he : KPCubicExpansion.valuationExponent K y = 0 := by
    dsimp [y]
    rw [KPCubicExpansion.valuationExponent_mul, KPCubicExpansion.valuationExponent_zpow,
      KPCubicExpansion.valuationExponent_uniformizer π hπ]
    dsimp [j]
    ring
  have hv : ValuativeRel.valuation K (y : K) = 1 := by
    have hn : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (ValuativeRel.valuation K (y : K)) ≠ 0 := by simp
    have hz : WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (ValuativeRel.valuation K (y : K))) = 0 := by
      simpa [KPCubicExpansion.valuationExponent] using he
    have hh := congrArg WithZero.exp hz
    rw [WithZero.exp_log hn, WithZero.exp_zero] at hh
    exact (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).injective (hh.trans (map_one _).symm)
  let u : (𝒪[K])ˣ :=
    { val := ⟨(y : K), by change ValuativeRel.valuation K (y : K) ≤ 1; rw [hv]⟩
      inv := ⟨((y⁻¹ : Kˣ) : K), by change ValuativeRel.valuation K ((y⁻¹ : Kˣ) : K) ≤ 1; simp [hv]⟩
      val_inv := by apply Subtype.ext; exact y.val_inv
      inv_val := by apply Subtype.ext; exact y.inv_val }
  refine ⟨j, u, ?_⟩
  have hu : Units.map (𝒪[K]).subtype.toMonoidHom u = y := Units.ext rfl
  rw [hu]
  dsimp [y]
  rw [← mul_assoc, ← zpow_add]
  simp

theorem character_eq_eta_of_coordinates
    (K : Type*) [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K] (π : Kˣ)
    (hπ : ValuativeRel.valuation K (π : K) = ValuativeRel.uniformizer K)
    (b : ℂˣ) (χ : Kˣ →ₜ* ℂˣ)
    (hχ : ∀ (j : ℤ) (u : (𝒪[K])ˣ),
      χ (π ^ j * Units.map (𝒪[K]).subtype.toMonoidHom u) = b ^ j) :
    ∀ y : Kˣ, χ y = KPRankOneCubicProjection.eta K b y := by
  intro y
  obtain ⟨j, u, rfl⟩ := uniformizer_unit_decomposition K π hπ y
  rw [hχ]
  exact (KPRankOneCubicProjection.eta_uniformizer_coordinates K b π hπ j u).symm

theorem norm_beta_exp_parameter (q : ℝ) (hq : 0 < q) (s : ℂ) :
    ‖Complex.exp ((s - 1) * (Real.log q : ℂ))‖ = q.rpow (s.re - 1) := by
  change ‖Complex.exp ((s - 1) * (Real.log q : ℂ))‖ = q ^ (s.re - 1 : ℝ)
  rw [Complex.norm_exp, Real.rpow_def_of_pos hq]
  congr 1
  simp [Complex.mul_re]
  ring
theorem joint_strip_geometric_bounds (q : ℝ) (hq : 1 < q) (s : ℂ) (hs : s.re < 1)
    (b : ℂˣ) (hlo : q.rpow (-s.re) < ‖(b : ℂ)‖) (hhi : ‖(b : ℂ)‖ < 1) :
    q⁻¹ < ‖(b : ℂ)‖ ∧ ‖(b : ℂ)‖ < 1 ∧
      q⁻¹ / ‖(b : ℂ)‖ < q.rpow (s.re - 1) ∧ q.rpow (s.re - 1) < 1 := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hb0 : 0 < ‖(b : ℂ)‖ := norm_pos_iff.mpr b.ne_zero
  have hpow : q.rpow (-1) < q.rpow (-s.re) :=
    Real.rpow_lt_rpow_of_exponent_lt hq (by linarith)
  have he : q.rpow (-s.re) * q.rpow (s.re - 1) = q⁻¹ := by
    change q ^ (-s.re) * q ^ (s.re - 1 : ℝ) = q⁻¹
    rw [← Real.rpow_add hq0]
    convert Real.rpow_neg_one q using 1 <;> ring
  change q ^ (-1 : ℝ) < q ^ (-s.re) at hpow
  rw [Real.rpow_neg_one] at hpow
  refine ⟨lt_trans hpow hlo, hhi, ?_,
    Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)⟩
  apply (div_lt_iff₀ hb0).mpr
  rw [← he]
  rw [mul_comm (q.rpow (s.re - 1))]
  exact mul_lt_mul_of_pos_right hlo (Real.rpow_pos_of_pos hq0 _)

end DedekindZetaZeroFree.RegulatedResidue

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.DiagonalKernelEvaluation
section







noncomputable section
namespace DedekindZetaZeroFree.KPTameTransposeLiteralMassTransport.DiagonalLiftGeometry
open scoped NumberField
open NumberField IsDedekindDomain KPLocalExceptionalConstruction
variable (F : Type) [Field F] [NumberField F]
 (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
local notation "W" => KPPGLLocalCover.W F ζ hζ (Sum.inr q)
local notation "N" => KPPGLLocalCover.N F ζ hζ (Sum.inr q)
local notation "L" => KPPGLLocalCover.LowerN F ζ hζ (Sum.inr q)
local notation "A" => KPPGLLocalCover.A F ζ hζ (Sum.inr q)

private theorem w_upper (t : LocalField F q) : W * N t = L t * W := by
  exact (mul_inv_eq_iff_eq_mul).mp
    (KPRankOneJacquetZeroCompactCoefficients.weyl_conjugates_upper F ζ hζ q t)

private theorem lower_diagonal (t : LocalField F q) (p : (LocalField F q)ˣ) :
    L t * A p = A p * L ((p : LocalField F q) * t) := by
  have hw : W * W = 1 := by simpa only [pow_two] using KPPGLLocalCover.W_sq F ζ hζ (Sum.inr q)
  have hl (z : LocalField F q) : L z = W * N z * W := by
    rw [w_upper, mul_assoc, hw, mul_one]
  rw [hl t, hl ((p : LocalField F q) * t)]
  simp only [mul_assoc]
  rw [KPCorrectedBruhatLifts.quotient_weyl_diagonal F ζ hζ (Sum.inr q) p]
  rw [← mul_assoc (N t) (A p⁻¹) W, KPCorrectedBruhatLifts.quotient_upper_diagonal]
  have he : t / (p⁻¹ : (LocalField F q)ˣ) = (p : LocalField F q) * t := by
    simp [div_eq_mul_inv, mul_comm]
  rw [he]
  simp only [← mul_assoc]
  rw [KPCorrectedBruhatLifts.quotient_weyl_diagonal, inv_inv]

private theorem diagonal_upper (p : (LocalField F q)ˣ) (t : LocalField F q) :
    A p * N t = N ((p : LocalField F q) * t) * A p := by
  rw [KPCorrectedBruhatLifts.quotient_upper_diagonal]
  congr 2
  field_simp

private theorem minus_diagonal (z : (LocalField F q)ˣ) :
    A (-1) * A (-z) = A z := by
  have hc (a b : (LocalField F q)ˣ) : (KPHilbert.B3 F ζ hζ (Sum.inr q) a b)^3 = 1 := by
    apply Subtype.ext
    exact (KPHilbert.B3 F ζ hζ (Sum.inr q) a b).property
  have hneg := KubotaDefectSymbolAlgebra.neg_one_left _ _ _
    (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).1 hc (-z)
  rw [KPPGLLocalCover.A_mul, hneg]
  simp

theorem signed_double_kernel_same_diagonal
    (S : CanonicalFiniteInducingData F ζ hζ q)
    (p u : (LocalField F q)ˣ) (x : LocalField F q) :
    KPRankOneShellContinuation.kernelW (LocalField F q) S.borel .minus *
      N (u : LocalField F q) * (A p * W * N x) =
    N (-(u⁻¹ : (LocalField F q)ˣ) : LocalField F q) *
      A (u⁻¹ ^ (2 : ℕ)) * A p * L (x + (p : LocalField F q) / u) * W := by
  have hk : KPRankOneShellContinuation.kernelW (LocalField F q) S.borel .minus = A (-1) * W :=
    (S.openCell S.polarization).weyl_eq
  rw [hk]
  simp only [mul_assoc]
  rw [← mul_assoc W (N (u : LocalField F q)), KPCorrectedBruhatLifts.quotient_weyl_upper]
  simp only [mul_assoc]
  rw [← mul_assoc (A (-1)) (N _), diagonal_upper]
  simp only [Units.val_neg, Units.val_one, neg_one_mul]
  simp only [mul_assoc]
  rw [← mul_assoc (A (-1)) (A _), minus_diagonal]
  rw [← mul_assoc (L _) (A p), lower_diagonal]
  simp only [mul_assoc]
  rw [w_upper]
  rw [← mul_assoc (L _) (L _), ← KPPGLLocalCover.LowerN_add]
  simp only [div_eq_mul_inv, Units.val_inv_eq_inv_val, add_comm, mul_assoc]

theorem diagonalLift_index_zero_eq_eta (π : (LocalField F q)ˣ) (i : Fin 3) :
    KPTameTransposeKernelUnfolding.diagonalLift F ζ hζ q π ((i.val : ℤ), 0) =
      KPTameJacquetTestDuality.eta F ζ hζ q π i := by
  simp [KPTameTransposeKernelUnfolding.diagonalLift, KPTameJacquetTestDuality.eta,
    KPPGLLocalCover.A, KPStandardLocalRootLifts.A]

theorem signed_double_kernel_diagonal_index
    (S : CanonicalFiniteInducingData F ζ hζ q)
    (π u : (LocalField F q)ˣ) (i : Fin 3) (x : LocalField F q) :
    KPRankOneShellContinuation.kernelW (LocalField F q) S.borel .minus *
      N (u : LocalField F q) * (KPTameJacquetTestDuality.eta F ζ hζ q π i * W * N x) =
    N (-(u⁻¹ : (LocalField F q)ˣ) : LocalField F q) *
      A (u⁻¹ ^ (2 : ℕ)) *
      KPTameTransposeKernelUnfolding.diagonalLift F ζ hζ q π ((i.val : ℤ), 0) *
      L (x + (π ^ i.val : (LocalField F q)ˣ) / u) * W := by
  rw [diagonalLift_index_zero_eq_eta]
  exact signed_double_kernel_same_diagonal F ζ hζ q S (π ^ i.val) u x

end DedekindZetaZeroFree.KPTameTransposeLiteralMassTransport.DiagonalLiftGeometry

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.CubicRootResidualIntegrals
section






noncomputable section
namespace DedekindZetaZeroFree.KPTameTransposeLiteralMassTransport.RootResidualGeometry

open ValuativeRel MeasureTheory
open scoped Classical

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

theorem unit_mem_integer_iff_exponent_nonneg (u : Kˣ) :
    (u : K) ∈ (valuation K).integer ↔ 0 ≤ KPCubicExpansion.valuationExponent K u := by
  change valuation K (u : K) ≤ 1 ↔ _
  rw [← (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).map_le_map_iff']
  change IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (valuation K (u : K)) ≤
    IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K 1 ↔ _
  rw [map_one]
  have hn : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
      (valuation K (u : K)) ≠ 0 := by
    simpa using (Units.ne_zero u)
  rw [← WithZero.exp_log hn, WithZero.exp_le_one_iff]
  change WithZero.log _ ≤ 0 ↔ 0 ≤ -WithZero.log _
  omega

theorem exponent_dvd_of_unitCubeClasses
    (u : Kˣ)
    (hu : QuotientGroup.mk' (CubicCharacters.cubes Kˣ) u ∈
      KPTameValuationCoordinates.unitCubeClasses K) :
    3 ∣ KPCubicExpansion.valuationExponent K u := by
  obtain ⟨y, hy, he⟩ := hu
  obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup.mp hy
  obtain ⟨z, rfl⟩ := ha
  obtain ⟨t, rfl⟩ := hb
  have hdiff : (KPRamifiedBeta.unitsInclusion K z * t ^ 3) / u ∈
      CubicCharacters.cubes Kˣ := (QuotientGroup.eq_iff_div_mem).mp he
  obtain ⟨r, hr⟩ := hdiff
  change r ^ 3 = _ at hr
  have hh := congrArg (KPCubicExpansion.valuationExponent K) hr
  have hu0 : KPCubicExpansion.valuationExponent K (KPRamifiedBeta.unitsInclusion K z) = 0 :=
    KPCubicExpansion.valuationExponent_unit z
  simp only [div_eq_mul_inv, KPCubicExpansion.valuationExponent_mul, hu0, zero_add] at hh
  rw [← zpow_natCast r 3, KPCubicExpansion.valuationExponent_zpow,
    ← zpow_natCast t 3, KPCubicExpansion.valuationExponent_zpow,
    ← zpow_neg_one u, KPCubicExpansion.valuationExponent_zpow] at hh
  refine ⟨KPCubicExpansion.valuationExponent K t - KPCubicExpansion.valuationExponent K r, ?_⟩
  omega

theorem cubic_cutoffs_eq (n : ℤ) (hn : 3 ∣ n) (i : Fin 3) :
    n ≤ (i.val : ℤ) ↔ n ≤ 0 := by
  obtain ⟨k, rfl⟩ := hn
  have hi := i.isLt
  omega

theorem diagonal_root_residual_mem_integer_iff
    (π : Kˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
      (valuation K (π : K)) = WithZero.exp (-1 : ℤ))
    (u : Kˣ) (hu : 3 ∣ KPCubicExpansion.valuationExponent K u) (i : Fin 3) :
    ((π ^ i.val : Kˣ) : K) / (u : K) ∈ (valuation K).integer ↔
      (u : K)⁻¹ ∈ (valuation K).integer := by
  have hp : KPCubicExpansion.valuationExponent K π = 1 := by
    simp [KPCubicExpansion.valuationExponent, hπ]
  have hh (j : ℕ) : KPCubicExpansion.valuationExponent K (π ^ j * u⁻¹) =
      (j : ℤ) - KPCubicExpansion.valuationExponent K u := by
    rw [KPCubicExpansion.valuationExponent_mul,
      ← zpow_natCast π j, KPCubicExpansion.valuationExponent_zpow, hp,
      ← zpow_neg_one u, KPCubicExpansion.valuationExponent_zpow]
    ring
  have hz : KPCubicExpansion.valuationExponent K u⁻¹ =
      -KPCubicExpansion.valuationExponent K u := by
    rw [← zpow_neg_one u, KPCubicExpansion.valuationExponent_zpow]
    ring
  simp only [div_eq_mul_inv, ← Units.val_inv_eq_inv_val, ← Units.val_mul]
  change ((π ^ i.val * u⁻¹ : Kˣ) : K) ∈ (valuation K).integer ↔
    ((u⁻¹ : Kˣ) : K) ∈ (valuation K).integer
  rw [unit_mem_integer_iff_exponent_nonneg, unit_mem_integer_iff_exponent_nonneg,
    hh, hz]
  have hc := cubic_cutoffs_eq (KPCubicExpansion.valuationExponent K u) hu i
  omega

section Arithmetic
open scoped NumberField
open NumberField IsDedekindDomain KPLocalExceptionalConstruction
variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q)
  (P : KPLocalStoneVonNeumann.Polarization S.heisenberg)
  (hP : KPTameJacquetTestDuality.IsTamePolarization F ζ hζ q S P)

include hP

theorem tame_borel_coordinate_exponent_dvd
    (b : KPTameJacquetTestDuality.BL F ζ hζ q S P) :
    3 ∣ KPCubicExpansion.valuationExponent (LocalField F q)
      (S.borel.coordinate (KPTameJacquetTestDuality.retractL F ζ hζ q S P b)) := by
  apply exponent_dvd_of_unitCubeClasses
  change QuotientGroup.mk
    (S.borel.coordinate (KPTameJacquetTestDuality.retractL F ζ hζ q S P b)) ∈ _
  rw [← S.cube_class, ← hP]
  exact ⟨S.heisenberg.π (KPTameJacquetTestDuality.retractL F ζ hζ q S P b),
    (KPTameJacquetTestDuality.retractL F ζ hζ q S P b).property, rfl⟩

theorem relative_diagonal_exponent_dvd
    (b : KPTameJacquetTestDuality.BL F ζ hζ q S P) (u : (LocalField F q)ˣ)
    (hb : S.borel.coordinate (KPTameJacquetTestDuality.retractL F ζ hζ q S P b) =
      u⁻¹ ^ (2 : ℕ)) :
    3 ∣ KPCubicExpansion.valuationExponent (LocalField F q) u := by
  have hd := tame_borel_coordinate_exponent_dvd F ζ hζ q S P hP b
  rw [hb, ← zpow_natCast u⁻¹ 2,
    KPCubicExpansion.valuationExponent_zpow,
    ← zpow_neg_one u, KPCubicExpansion.valuationExponent_zpow] at hd
  obtain ⟨n, hn⟩ := hd
  have hv : KPCubicExpansion.valuationExponent (LocalField F q) u % 3 = 0 := by
    omega
  exact (Int.dvd_iff_emod_eq_zero).mpr hv
end Arithmetic

section Haar
variable [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) [μ.IsAddHaarMeasure]

theorem integral_integer_translate_of_support
    (φ : K → ℂ) (hφ : Function.support φ ⊆ (valuation K).integer)
    (a : K) (ha : a ∈ (valuation K).integer) :
    (∫ x in (valuation K).integer, φ (x + a) ∂μ) =
      ∫ x in (valuation K).integer, φ x ∂μ := by
  have ho : MeasurableSet ((valuation K).integer : Set K) :=
    (valuation K).isClosed_integer.measurableSet
  have hind : ((valuation K).integer : Set K).indicator φ = φ := by
    funext x
    by_cases hx : x ∈ (valuation K).integer
    · simp [Set.indicator_of_mem, hx]
    · have hf : φ x = 0 := by
        by_contra hf
        exact hx (hφ hf)
      simp [Set.indicator_of_notMem, hx, hf]
  have htrans : ((valuation K).integer : Set K).indicator (fun x => φ (x + a)) =
      fun x => φ (x + a) := by
    funext x
    by_cases hx : x ∈ (valuation K).integer
    · simp [Set.indicator_of_mem, hx]
    · have hf : φ (x + a) = 0 := by
        by_contra hf
        have hs := hφ hf
        have hd := (valuation K).integer.sub_mem hs ha
        exact hx (by simpa using hd)
      simp [Set.indicator_of_notMem, hx, hf]
  rw [← integral_indicator ho, ← integral_indicator ho, htrans, hind]
  exact integral_add_right_eq_self φ a

theorem integral_integer_translate_of_not_mem
    (φ : K → ℂ) (hφ : Function.support φ ⊆ (valuation K).integer)
    (a : K) (ha : a ∉ (valuation K).integer) :
    (∫ x in (valuation K).integer, φ (x + a) ∂μ) = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  by_contra hf
  have hs := hφ hf
  have hd := (valuation K).integer.sub_mem hs hx
  apply ha
  simpa using hd

theorem diagonal_root_residual_integral_eq
    (π : Kˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
      (valuation K (π : K)) = WithZero.exp (-1 : ℤ))
    (u : Kˣ) (hu : 3 ∣ KPCubicExpansion.valuationExponent K u) (i : Fin 3)
    (φ : K → ℂ) (hφ : Function.support φ ⊆ (valuation K).integer) :
    (∫ x in (valuation K).integer,
      φ (x + ((π ^ i.val : Kˣ) : K) / (u : K)) ∂μ) =
      ∫ x in (valuation K).integer, φ (x + (u : K)⁻¹) ∂μ := by
  have he := diagonal_root_residual_mem_integer_iff K π hπ u hu i
  by_cases h : (u : K)⁻¹ ∈ (valuation K).integer
  · rw [integral_integer_translate_of_support K μ φ hφ _ (he.mpr h),
      integral_integer_translate_of_support K μ φ hφ _ h]
  · rw [integral_integer_translate_of_not_mem K μ φ hφ _ (fun hi => h (he.mp hi)),
      integral_integer_translate_of_not_mem K μ φ hφ _ h]
end Haar

end DedekindZetaZeroFree.KPTameTransposeLiteralMassTransport.RootResidualGeometry

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RelativeBorelRootProfiles
section






noncomputable section
namespace DedekindZetaZeroFree.KPTameTransposeLiteralMassTransport.DiagonalLiftGeometry
open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneRootParameter KPTameJacquetTestDuality
open KPTameTransposeKernelUnfolding KPTameValuationCoordinates KPRankOneShellContinuation
variable (F : Type) [Field F] [NumberField F]
 (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
 (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
 (hP : IsTamePolarization F ζ hζ q S P)

theorem relative_borel_coordinate
 (u : (LocalField F q)ˣ) (b : BL F ζ hζ q S P)
 (hb : (b : ActualCover F ζ hζ q) =
  KPPGLLocalCover.N F ζ hζ (Sum.inr q) (-(u⁻¹ : (LocalField F q)ˣ) : LocalField F q) *
  KPPGLLocalCover.A F ζ hζ (Sum.inr q) (u⁻¹ ^ (2 : ℕ))) :
 S.borel.coordinate (retractL F ζ hζ q S P b) = u⁻¹ ^ (2 : ℕ) := by
  obtain ⟨t, ht⟩ := S.borel.borel_decomposition (inBorel F ζ hζ q S P b)
  have he : (b : ActualCover F ζ hζ q) =
    (S.borel.torus (retractL F ζ hζ q S P b) : ActualCover F ζ hζ q) *
    (S.borel.upperRoot t : ActualCover F ζ hζ q) := congrArg Subtype.val ht
  have hp := congrArg S.borel.projection (he.symm.trans hb)
  have pn : S.borel.projection
      (KPPGLLocalCover.N F ζ hζ (Sum.inr q) (-(u⁻¹ : (LocalField F q)ˣ) : LocalField F q)) =
      Matrix.ProjGenLinGroup.mk (KubotaRankTwo.n (LocalField F q) (-(u⁻¹ : (LocalField F q)ˣ) : LocalField F q)) :=
    (S.openCell P).projection_eq _
  have pa : S.borel.projection (KPPGLLocalCover.A F ζ hζ (Sum.inr q) (u⁻¹ ^ (2 : ℕ))) =
      Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d (LocalField F q) (u⁻¹ ^ (2 : ℕ)) 1) :=
    (S.openCell P).projection_eq _
  rw [map_mul, map_mul, S.borel.torus_projection, S.borel.upperRoot_projection,
    pn, pa, ← map_mul, ← map_mul] at hp
  obtain ⟨c, hc⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hp
  have h11 := congrArg (fun g : GL (Fin 2) (LocalField F q) => g 1 1) hc
  have h00 := congrArg (fun g : GL (Fin 2) (LocalField F q) => g 0 0) hc
  simp [Matrix.mul_apply, Fin.sum_univ_two, KubotaRankTwo.d, KubotaRankTwo.n,
    KPStandardLocalRootLifts.N, KPStandardLocalRootLifts.A,
    Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar, Matrix.diagonal_apply] at h11 h00
  apply Units.ext
  simpa [h11] using h00

theorem eventual_normalized_test_root_profile
    (htame : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ)) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ (i : Fin 3)
      (f : scalarSections F ζ hζ q S P hP .minus),
      IsMinusTest F ζ hζ q S P hP
        (diagonalLift F ζ hζ q π ((i.val : ℤ), 0)) m f → ∀ t : LocalField F q,
      f.val (eta F ζ hζ q π i * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) t) =
        (rootLevelSet F ζ hζ q m).indicator (fun _ => (1 : ℂ)) t := by
  obtain ⟨M, hM⟩ :=
    KPTameJacquetBruhatTests.BruhatGeometry.eventually_actual_raw_bruhat_geometry
      F ζ hζ q S P hP htame π hπ .minus
  refine ⟨M, fun m hm i f hf t => ?_⟩
  obtain ⟨K, hK, hc, hn, hd, hr, ho, hz, hs, hchart⟩ := hM m hm
  by_cases ht : t ∈ rootLevelSet F ζ hζ q m
  · rw [Set.indicator_of_mem ht]
    have hf' := congrArg (fun v : scalarSections F ζ hζ q S P hP .minus =>
      v.val (eta F ζ hζ q π i * KPPGLLocalCover.W F ζ hζ (Sum.inr q)))
        (hf.1 (KPPGLLocalCover.N F ζ hζ (Sum.inr q) t) ht)
    change f.val (_ * KPPGLLocalCover.N F ζ hζ (Sum.inr q) t) = _ at hf'
    rw [← diagonalLift_index_zero_eq_eta, hf.2.2] at hf'
    simpa only [diagonalLift_index_zero_eq_eta] using hf'
  · rw [Set.indicator_of_notMem ht]
    by_contra h
    have hsup := hf.2.1 h
    have hsup' : eta F ζ hζ q π i * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) t ∈ bruhatSupport F ζ hζ q S P π i m := by
      simpa only [diagonalLift_index_zero_eq_eta, testSupport, bruhatSupport] using hsup
    exact ht ((hchart i i t).mp hsup').2

end DedekindZetaZeroFree.KPTameTransposeLiteralMassTransport.DiagonalLiftGeometry

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.DeformedRootProfiles
section






noncomputable section
namespace DedekindZetaZeroFree.KPTameTransposeLiteralMassTransport.DiagonalLiftGeometry
open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneRootParameter KPTameJacquetTestDuality
open KPTameTransposeKernelUnfolding KPTameValuationCoordinates KPRankOneShellContinuation

variable (F : Type) [Field F] [NumberField F]
 (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
 (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
 (hP : IsTamePolarization F ζ hζ q S P)

private theorem scalar_deformation_value
    (f : scalarSections F ζ hζ q S P hP .minus) (s : ℂ)
    (g : ActualCover F ζ hζ q) :
    ((deformedTest F ζ hζ q S P hP f s).val g).val 1 =
      normPower (LocalField F q)
        (S.borel.coordinate (S.borel.retract (S.iwasawa.borelPart g)))
        (sourceParameter .minus s) * f.val g := by
  exact KPTameTransposeKernelUnfoldingRaw.HigherShellCubicUnitConjugation.deformedTest_scalar_value
    F ζ hζ q S P hP (scalarCoordinateEquiv F ζ hζ q S P hP)
    (fun _ _ _ => rfl) f s g

def diagonalAnchorTwist (π : (LocalField F q)ˣ) (i : Fin 3) (s : ℂ) : ℂ :=
  normPower (LocalField F q)
    (S.borel.coordinate (S.borel.retract (S.iwasawa.borelPart
      (eta F ζ hζ q π i * KPPGLLocalCover.W F ζ hζ (Sum.inr q)))))
    (sourceParameter .minus s)

theorem eventual_deformed_test_root_profile
    (htame : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ)) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ (i : Fin 3)
      (f : scalarSections F ζ hζ q S P hP .minus),
      IsMinusTest F ζ hζ q S P hP
        (diagonalLift F ζ hζ q π ((i.val : ℤ), 0)) m f →
      ∀ (s : ℂ) (t : LocalField F q),
      ((deformedTest F ζ hζ q S P hP f s).val
        (eta F ζ hζ q π i * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
          KPPGLLocalCover.N F ζ hζ (Sum.inr q) t)).val 1 =
        diagonalAnchorTwist F ζ hζ q S π i s *
          (rootLevelSet F ζ hζ q m).indicator (fun _ => (1 : ℂ)) t := by
  obtain ⟨M, hM⟩ := eventual_normalized_test_root_profile F ζ hζ q S P hP htame π hπ
  obtain ⟨D, hD⟩ :=
    KPTameTransposeKernelUnfoldingRaw.HigherShellCubicUnitConjugation.eventually_split_subset_open
      F ζ hζ q (S.iwasawa.compact.toOpenSubgroup : Set (ActualCover F ζ hζ q))
      S.iwasawa.compact.toOpenSubgroup.isOpen S.iwasawa.compact.toOpenSubgroup.one_mem
  refine ⟨max M D, fun m hm i f hf s t => ?_⟩
  rw [scalar_deformation_value, hM m ((le_max_left M D).trans hm) i f hf t]
  by_cases ht : t ∈ rootLevelSet F ζ hζ q m
  · have hk := hD m ((le_max_right M D).trans hm) ht
    rw [Set.indicator_of_mem ht]
    unfold diagonalAnchorTwist normPower
    rw [KPTameTransposeKernelUnfoldingRaw.HigherShellCubicUnitConjugation.iwasawa_norm_right_compact
      F ζ hζ q S _ ⟨_, hk⟩]
  · simp only [Set.indicator_of_notMem ht, mul_zero]

theorem diagonalAnchorTwist_eq
    (π : (LocalField F q)ˣ) (i : Fin 3) (s : ℂ) :
    diagonalAnchorTwist F ζ hζ q S π i s =
      normPower (LocalField F q) (π ^ i.val) (sourceParameter .minus s) *
        diagonalAnchorTwist F ζ hζ q S π 0 s := by
  let t : actualTorus F ζ hζ q :=
    ⟨KPPGLLocalCover.A F ζ hζ (Sum.inr q) (π ^ i.val), by
      refine ⟨KubotaRankTwo.d (LocalField F q) (π ^ i.val) 1, ?_, ?_, ?_⟩
      · rfl
      · simp [KubotaRankTwo.d]
      · simp [KubotaRankTwo.d]⟩
  have ht : (S.borel.torus t : ActualCover F ζ hζ q) = eta F ζ hζ q π i := by
    rw [S.torus_full]
    simp [t, eta]
  have hc : S.borel.coordinate (S.borel.retract (S.borel.torus t)) = π ^ i.val := by
    rw [S.borel.retract_torus]
    exact S.coordinate_lift t _ rfl
  have he : eta F ζ hζ q π (0 : Fin 3) = 1 := by
    change KPPGLLocalCover.A F ζ hζ (Sum.inr q) (π ^ 0) = 1
    rw [pow_zero]
    have h1 : KPPGLLocalCover.A F ζ hζ (Sum.inr q) 1 =
        ((S.borel.cubeLift 1 : actualTorus F ζ hζ q) : ActualCover F ζ hζ q) := by
      rw [S.cube_actual]; simp
    rw [h1, map_one]; rfl
  unfold diagonalAnchorTwist normPower
  rw [he, one_mul, ← ht,
    KPTameTransposeKernelUnfoldingRaw.HigherShellCubicUnitConjugation.iwasawa_norm_left_borel
      F ζ hζ q S (S.borel.torus t), hc]
  rw [Real.log_mul (ne_of_gt (localAbs_pos (LocalField F q) _))
    (ne_of_gt (localAbs_pos (LocalField F q) _))]
  push_cast
  rw [mul_add, Complex.exp_add]

theorem eventual_deformed_test_kernel_profile
    (htame : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ)) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ (i : Fin 3)
      (f : scalarSections F ζ hζ q S P hP .minus),
      IsMinusTest F ζ hζ q S P hP
        (diagonalLift F ζ hζ q π ((i.val : ℤ), 0)) m f →
      ∀ (u : (LocalField F q)ˣ) (b : BL F ζ hζ q S P),
      (b : ActualCover F ζ hζ q) =
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) (-(u⁻¹ : (LocalField F q)ˣ) : LocalField F q) *
          KPPGLLocalCover.A F ζ hζ (Sum.inr q) (u⁻¹ ^ (2 : ℕ)) →
      ∀ (s : ℂ) (x : LocalField F q),
      ((deformedTest F ζ hζ q S P hP f s).val
        (kernelW (LocalField F q) S.borel .minus *
          KPPGLLocalCover.N F ζ hζ (Sum.inr q) (u : LocalField F q) *
          (eta F ζ hζ q π i * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
            KPPGLLocalCover.N F ζ hζ (Sum.inr q) x))).val 1 =
        (chi F ζ hζ q S P hP .minus b *
          normPower (LocalField F q) (u⁻¹ ^ (2 : ℕ)) (sourceParameter .minus s)) *
        (diagonalAnchorTwist F ζ hζ q S π i s *
          (rootLevelSet F ζ hζ q m).indicator (fun _ => (1 : ℂ))
            (x + ((π ^ i.val : (LocalField F q)ˣ) : LocalField F q) / (u : LocalField F q))) := by
  obtain ⟨M, hM⟩ := eventual_deformed_test_root_profile F ζ hζ q S P hP htame π hπ
  refine ⟨M, fun m hm i f hf u b hb s x => ?_⟩
  have hc : S.borel.coordinate (S.borel.retract (inBorel F ζ hζ q S P b)) =
      u⁻¹ ^ (2 : ℕ) := relative_borel_coordinate F ζ hζ q S P u b hb
  rw [signed_double_kernel_diagonal_index, ← hb, diagonalLift_index_zero_eq_eta]
  have hw : KPPGLLocalCover.LowerN F ζ hζ (Sum.inr q)
      (x + ((π ^ i.val : (LocalField F q)ˣ) : LocalField F q) / (u : LocalField F q)) *
      KPPGLLocalCover.W F ζ hζ (Sum.inr q) =
      KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
      KPPGLLocalCover.N F ζ hζ (Sum.inr q)
        (x + ((π ^ i.val : (LocalField F q)ˣ) : LocalField F q) / (u : LocalField F q)) := by
    exact ((mul_inv_eq_iff_eq_mul).mp
      (KPRankOneJacquetZeroCompactCoefficients.weyl_conjugates_upper F ζ hζ q _)).symm
  simp only [mul_assoc]
  rw [hw]
  have hcov :=
    KPTameTransposeKernelUnfoldingRaw.HigherShellCubicUnitConjugation.deformedTest_scalar_borel_covariance
      F ζ hζ q S P hP (scalarCoordinateEquiv F ζ hζ q S P hP) (fun _ _ _ => rfl)
      f b s (eta F ζ hζ q π i *
        (KPPGLLocalCover.W F ζ hζ (Sum.inr q) * KPPGLLocalCover.N F ζ hζ (Sum.inr q)
          (x + ((π ^ i.val : (LocalField F q)ˣ) : LocalField F q) / (u : LocalField F q))))
  change ((deformedTest F ζ hζ q S P hP f s).val _).val 1 =
    _ * ((deformedTest F ζ hζ q S P hP f s).val _).val 1 at hcov
  rw [hcov, hc, ← mul_assoc, hM m hm i f hf]
  ring

theorem eventual_deformed_test_outer_mass_transport
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (htame : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ)) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ (i : Fin 3)
      (f₀ fᵢ : scalarSections F ζ hζ q S P hP .minus),
      IsMinusTest F ζ hζ q S P hP (diagonalLift F ζ hζ q π (0, 0)) m f₀ →
      IsMinusTest F ζ hζ q S P hP
        (diagonalLift F ζ hζ q π ((i.val : ℤ), 0)) m fᵢ →
      ∀ (u : (LocalField F q)ˣ) (b : BL F ζ hζ q S P),
      (b : ActualCover F ζ hζ q) =
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) (-(u⁻¹ : (LocalField F q)ˣ) : LocalField F q) *
          KPPGLLocalCover.A F ζ hζ (Sum.inr q) (u⁻¹ ^ (2 : ℕ)) → ∀ s : ℂ,
      (∫ x in lowShell F q,
        ((deformedTest F ζ hζ q S P hP fᵢ s).val
          (kernelW (LocalField F q) S.borel .minus *
            KPPGLLocalCover.N F ζ hζ (Sum.inr q) (u : LocalField F q) *
            (eta F ζ hζ q π i * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
              KPPGLLocalCover.N F ζ hζ (Sum.inr q) x))).val 1 ∂μ) =
        normPower (LocalField F q) (π ^ i.val) (sourceParameter .minus s) *
      (∫ x in lowShell F q,
        ((deformedTest F ζ hζ q S P hP f₀ s).val
          (kernelW (LocalField F q) S.borel .minus *
            KPPGLLocalCover.N F ζ hζ (Sum.inr q) (u : LocalField F q) *
            (eta F ζ hζ q π (0 : Fin 3) * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
              KPPGLLocalCover.N F ζ hζ (Sum.inr q) x))).val 1 ∂μ) := by
  obtain ⟨M, hM⟩ := eventual_deformed_test_kernel_profile F ζ hζ q S P hP htame π hπ
  obtain ⟨D, hD⟩ :=
    KPTameJacquetBruhatTests.BruhatGeometry.eventually_actual_raw_bruhat_geometry
      F ζ hζ q S P hP htame π hπ .minus
  refine ⟨max M D, fun m hm i f₀ fᵢ hf₀ hfᵢ u b hb s => ?_⟩
  have hmM := (le_max_left M D).trans hm
  have hmD := (le_max_right M D).trans hm
  obtain ⟨K, hK, hc, hn, hd, hr, ho, hz, hs, hchart⟩ := hD m hmD
  have hv := RootResidualGeometry.relative_diagonal_exponent_dvd
    F ζ hζ q S P hP b u (relative_borel_coordinate F ζ hζ q S P u b hb)
  have hφ : Function.support
      ((rootLevelSet F ζ hζ q m).indicator (fun _ => (1 : ℂ))) ⊆
      (valuation (LocalField F q)).integer := by
    intro x hx
    apply hs
    by_contra h
    exact hx (Set.indicator_of_notMem h _)
  simp_rw [hM m hmM i fᵢ hfᵢ u b hb,
    hM m hmM (0 : Fin 3) f₀ (by simpa only [Fin.val_zero, Int.ofNat_zero] using hf₀) u b hb]
  simp only [Fin.val_zero, pow_zero, Units.val_one, one_div]
  rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  have heq : (∫ x in lowShell F q,
      (rootLevelSet F ζ hζ q m).indicator (fun _ => (1 : ℂ))
        (x + ((π ^ i.val : (LocalField F q)ˣ) : LocalField F q) / (u : LocalField F q)) ∂μ) =
      ∫ x in lowShell F q,
        (rootLevelSet F ζ hζ q m).indicator (fun _ => (1 : ℂ)) (x + (u : LocalField F q)⁻¹) ∂μ :=
    RootResidualGeometry.diagonal_root_residual_integral_eq (LocalField F q)
      μ π hπ u hv i _ hφ
  rw [heq, diagonalAnchorTwist_eq F ζ hζ q S π i s]
  ring

theorem diagonal_deformation_eq_evaluation_monomial
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (i : Fin 3) (s : ℂ) :
    normPower (LocalField F q) (π ^ i.val) (sourceParameter .minus s) =
      (evaluationUnit (LocalField F q) .minus s : ℂ) ^ (i.val : ℤ) := by
  have hp : localAbs (LocalField F q) π = (residueCardinality (LocalField F q) : ℝ)⁻¹ := by
    simp [localAbs, hπ, Real.rpow_neg_one]
  have hpow : localAbs (LocalField F q) (π ^ i.val) =
      (localAbs (LocalField F q) π) ^ i.val :=
    KPLocalPrincipalSeriesNormWeights.absolute_pow
      (localAbs (LocalField F q)) (localAbs_one _) (localAbs_mul _) π i.val
  rw [normPower, hpow, Real.log_pow, hp, Real.log_inv]
  change Complex.exp (-s * ((i.val : ℝ) * -Real.log
      (residueCardinality (LocalField F q) : ℝ) : ℝ)) =
    (Complex.exp (-s * (Real.log (residueCardinality (LocalField F q) : ℝ) : ℂ)))⁻¹ ^ i.val
  rw [← Complex.exp_neg, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

@[simp] theorem diagonalAnchorTwist_zero (π : (LocalField F q)ˣ) (i : Fin 3) :
    diagonalAnchorTwist F ζ hζ q S π i 0 = 1 := by
  simp [diagonalAnchorTwist, normPower, sourceParameter]

end DedekindZetaZeroFree.KPTameTransposeLiteralMassTransport.DiagonalLiftGeometry

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RootSupportAndAugmentationTransport
section







section
noncomputable section
namespace DedekindZetaZeroFree.KPTameTransposeLiteralMassTransport.DiagonalLiftGeometry

open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneRootParameter KPTameJacquetTestDuality
open KPTameTransposeKernelUnfolding KPTameValuationCoordinates KPRankOneShellContinuation

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
  (hP : IsTamePolarization F ζ hζ q S P)

def diagonalDoubleKernel (π : (LocalField F q)ˣ) (i : Fin 3)
    (f : scalarSections F ζ hζ q S P hP .minus) (s : ℂ)
    (x u : LocalField F q) : ℂ :=
  ((deformedTest F ζ hζ q S P hP f s).val
    (kernelW (LocalField F q) S.borel .minus *
      KPPGLLocalCover.N F ζ hζ (Sum.inr q) u *
      (eta F ζ hζ q π i * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) x))).val 1

def relativeBorelRootChart : Set (LocalField F q) :=
  {u | ∃ (v : (LocalField F q)ˣ), (v : LocalField F q) = u ∧
    ∃ b : BL F ζ hζ q S P, (b : ActualCover F ζ hζ q) =
      KPPGLLocalCover.N F ζ hζ (Sum.inr q) (-(v⁻¹ : (LocalField F q)ˣ) : LocalField F q) *
        KPPGLLocalCover.A F ζ hζ (Sum.inr q) (v⁻¹ ^ (2 : ℕ))}

theorem eventual_u_first_transport_of_integrable_and_chart_support
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (htame : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ)) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ (i : Fin 3)
      (f₀ fᵢ : scalarSections F ζ hζ q S P hP .minus),
      IsMinusTest F ζ hζ q S P hP (diagonalLift F ζ hζ q π (0, 0)) m f₀ →
      IsMinusTest F ζ hζ q S P hP
        (diagonalLift F ζ hζ q π ((i.val : ℤ), 0)) m fᵢ →
      ∀ s : ℂ,
      Integrable (Function.uncurry (diagonalDoubleKernel F ζ hζ q S P hP π 0 f₀ s))
        ((μ.restrict (lowShell F q)).prod μ) →
      Integrable (Function.uncurry (diagonalDoubleKernel F ζ hζ q S P hP π i fᵢ s))
        ((μ.restrict (lowShell F q)).prod μ) →
      (∀ᵐ u ∂μ, u ∉ relativeBorelRootChart F ζ hζ q S P → ∀ x ∈ lowShell F q,
        diagonalDoubleKernel F ζ hζ q S P hP π 0 f₀ s x u = 0 ∧
        diagonalDoubleKernel F ζ hζ q S P hP π i fᵢ s x u = 0) →
      (∫ x in lowShell F q, ∫ u,
        diagonalDoubleKernel F ζ hζ q S P hP π i fᵢ s x u ∂μ ∂μ) =
      (evaluationUnit (LocalField F q) .minus s : ℂ) ^ (i.val : ℤ) *
        (∫ x in lowShell F q, ∫ u,
          diagonalDoubleKernel F ζ hζ q S P hP π 0 f₀ s x u ∂μ ∂μ) := by
  obtain ⟨M, hM⟩ := eventual_deformed_test_outer_mass_transport
    F ζ hζ q S P hP μ htame π hπ
  refine ⟨M, fun m hm i f₀ fᵢ hf₀ hfᵢ s hint₀ hintᵢ hsupport => ?_⟩
  rw [integral_integral_swap hintᵢ, integral_integral_swap hint₀, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hsupport] with u hu
  by_cases hc : u ∈ relativeBorelRootChart F ζ hζ q S P
  · obtain ⟨v, rfl, b, hb⟩ := hc
    simpa only [diagonalDoubleKernel,
      diagonal_deformation_eq_evaluation_monomial F q π hπ i s] using
      hM m hm i f₀ fᵢ hf₀ hfᵢ v b hb s
  · have hz := hu hc
    have hzero₀ : (∫ x in lowShell F q,
        diagonalDoubleKernel F ζ hζ q S P hP π 0 f₀ s x u ∂μ) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro x hx
      exact (hz x hx).1
    have hzeroᵢ : (∫ x in lowShell F q,
        diagonalDoubleKernel F ζ hζ q S P hP π i fᵢ s x u ∂μ) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro x hx
      exact (hz x hx).2
    rw [hzero₀, hzeroᵢ, mul_zero]

end DedekindZetaZeroFree.KPTameTransposeLiteralMassTransport.DiagonalLiftGeometry

end

end

section
noncomputable section
namespace DedekindZetaZeroFree.KPTameTransposeLiteralMassTransport.DiagonalLiftGeometry

open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneRootParameter KPTameJacquetTestDuality
open KPTameTransposeKernelUnfolding KPTameValuationCoordinates KPRankOneShellContinuation

variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)

theorem diagonal_actual_support_lower_row
    (π : (LocalField F q)ˣ) (i : Fin 3) (m : ℕ)
    (hm : KPLocalChartTopology.MatrixChartDepth F q m) (u x : LocalField F q)
    (hg : kernelW (LocalField F q) S.borel .minus *
      KPPGLLocalCover.N F ζ hζ (Sum.inr q) u *
      (eta F ζ hζ q π i * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) x) ∈
      testSupport F ζ hζ q S P (diagonalLift F ζ hζ q π ((i.val : ℤ), 0)) m) :
    u ≠ 0 ∧ ∃ k : KPLocalCube.Gamma F q m,
      x + (π ^ i.val : (LocalField F q)ˣ) / u = k.val 1 0 / k.val 1 1 := by
  obtain ⟨b, k, hk, hg⟩ := hg
  obtain ⟨k, rfl⟩ := hk
  obtain ⟨t, ht⟩ := S.borel.borel_decomposition (inBorel F ζ hζ q S P b)
  let B : GL (Fin 2) (LocalField F q) :=
    KubotaRankTwo.d (LocalField F q) (S.borel.coordinate (retractL F ζ hζ q S P b)) 1 *
      KubotaRankTwo.n (LocalField F q) t.toAdd
  have pb : S.borel.projection b.val = Matrix.ProjGenLinGroup.mk B := by
    have he : (inBorel F ζ hζ q S P b).val =
        (S.borel.torus (S.borel.retract (inBorel F ζ hζ q S P b)) : ActualCover F ζ hζ q) *
          (S.borel.upperRoot t : ActualCover F ζ hζ q) := congrArg Subtype.val ht
    change S.borel.projection ((inBorel F ζ hζ q S P b).val) = _
    rw [he, map_mul, S.borel.torus_projection, S.borel.upperRoot_projection, map_mul]
    rfl
  have pa : S.borel.projection (diagonalLift F ζ hζ q π ((i.val : ℤ), 0)) =
      Matrix.ProjGenLinGroup.mk
        (KubotaRankTwo.d (LocalField F q) (π ^ i.val) 1) := by
    rw [diagonalLift_index_zero_eq_eta]
    exact (S.openCell P).projection_eq _
  have pe : S.borel.projection (eta F ζ hζ q π i) =
      Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d (LocalField F q) (π ^ i.val) 1) :=
    (S.openCell P).projection_eq _
  have pw : S.borel.projection (KPPGLLocalCover.W F ζ hζ (Sum.inr q)) =
      Matrix.ProjGenLinGroup.mk (KPStandardLocalRootLifts.weylSwap (LocalField F q)) :=
    (S.openCell P).projection_eq _
  have pn (z : LocalField F q) : S.borel.projection (KPPGLLocalCover.N F ζ hζ (Sum.inr q) z) =
      Matrix.ProjGenLinGroup.mk (KubotaRankTwo.n (LocalField F q) z) :=
    (S.openCell P).projection_eq _
  have pk : S.borel.projection (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
      (KPLocalCover.sectionMap F ζ hζ (Sum.inr q) k.val)) = Matrix.ProjGenLinGroup.mk k.val :=
    (S.openCell P).projection_eq _
  have pkw : S.borel.projection (kernelW (LocalField F q) S.borel .minus) =
      Matrix.ProjGenLinGroup.mk (KubotaRankTwo.w (LocalField F q)) := by
    rw [kernelW, (S.openCell P).weyl_eq, KPRankOneOpenCellKernel.signedWeyl,
      (S.openCell P).projection_eq, KPRankOneOpenCellKernel.signedWeyl_matrix]
  have hp := congrArg S.borel.projection hg
  simp only [map_mul, pb, pa, pe, pw, pn, pk, pkw] at hp
  have hp' : Matrix.ProjGenLinGroup.mk
      (KubotaRankTwo.w (LocalField F q) * KubotaRankTwo.n (LocalField F q) u *
        KubotaRankTwo.d (LocalField F q) (π ^ i.val) 1 *
          KPStandardLocalRootLifts.weylSwap (LocalField F q) * KubotaRankTwo.n (LocalField F q) x) =
      Matrix.ProjGenLinGroup.mk
        (B * KubotaRankTwo.d (LocalField F q) (π ^ i.val) 1 *
          k.val * KPStandardLocalRootLifts.weylSwap (LocalField F q)) := by
    simpa only [map_mul, mul_assoc] using hp
  have hB10 : B 1 0 = 0 := by simp [B, Matrix.mul_apply, Fin.sum_univ_two]
  have hB11 : B 1 1 ≠ 0 := by simp [B, Matrix.mul_apply, Fin.sum_univ_two]
  have hk11 : k.val 1 1 ≠ 0 := by
    obtain ⟨r, hr⟩ := (hm.2 k.val k.property).1 1
    rw [← hr]
    exact pow_ne_zero _ r.ne_zero
  obtain ⟨hu, he⟩ := KPTameTransposeUnitNumeratorSteps.fullDiagonal_lower_row_constraint
    B k.val (π ^ i.val) (π ^ i.val) 1 u x hB10 hB11 hk11 hp'
  exact ⟨hu, k, he⟩

theorem diagonal_actual_support_residual
    (π : (LocalField F q)ˣ) (i : Fin 3) (m : ℕ)
    (hm : KPLocalChartTopology.MatrixChartDepth F q m) (u x : LocalField F q)
    (hg : kernelW (LocalField F q) S.borel .minus *
      KPPGLLocalCover.N F ζ hζ (Sum.inr q) u *
      (eta F ζ hζ q π i * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) x) ∈
      testSupport F ζ hζ q S P (diagonalLift F ζ hζ q π ((i.val : ℤ), 0)) m) :
    u ≠ 0 ∧ x + (π ^ i.val : (LocalField F q)ˣ) / u ∈ rootLevelSet F ζ hζ q m := by
  obtain ⟨hu, k, hk⟩ := diagonal_actual_support_lower_row F ζ hζ q S P π i m hm u x hg
  obtain ⟨k₀, hk₀, he₀⟩ := k.property
  have hentries := (KPLocalCube.mem_integerCongruence_iff F q m k₀).mp hk₀
  have h11ideal : k₀ 1 1 - 1 ∈ KPLocalCube.maximalIdeal F q ^ m := by
    simpa using hentries 1 1
  have h10ideal : k₀ 1 0 ∈ KPLocalCube.maximalIdeal F q ^ m := by
    simpa using hentries 1 0
  have hisunit : IsUnit (k₀ 1 1) := by
    apply IsLocalRing.isUnit_of_mem_nonunits_one_sub_self
    have hmem : k₀ 1 1 - 1 ∈ KPLocalCube.maximalIdeal F q :=
      Ideal.pow_le_self (by have := hm.1; omega) h11ideal
    change 1 - k₀ 1 1 ∈ KPLocalCube.maximalIdeal F q
    simpa only [neg_sub] using (KPLocalCube.maximalIdeal F q).neg_mem hmem
  obtain ⟨v, hv⟩ := hisunit
  let y : KPLocalCube.LocalIntegers F q := k₀ 1 0 * (↑v⁻¹)
  have hyideal : y ∈ KPLocalCube.maximalIdeal F q ^ m :=
    (KPLocalCube.maximalIdeal F q ^ m).mul_mem_right _ h10ideal
  have hy : (y : LocalField F q) = x + (π ^ i.val : (LocalField F q)ˣ) / u := by
    rw [hk]
    have hratio : k.val 1 0 / k.val 1 1 =
        (k₀ 1 0 : LocalField F q) / (k₀ 1 1 : LocalField F q) := by
      rw [← he₀]
      rfl
    rw [hratio, ← hv]
    change (k₀ 1 0 : LocalField F q) * ((↑v⁻¹ : KPLocalCube.LocalIntegers F q) : LocalField F q) = _
    have hinv : ((↑v⁻¹ : KPLocalCube.LocalIntegers F q) : LocalField F q) =
        ((v : KPLocalCube.LocalIntegers F q) : LocalField F q)⁻¹ :=
      Units.val_inv_eq_inv_val (Units.map (KPLocalCube.LocalIntegers F q).subtype.toMonoidHom v)
    rw [hinv, div_eq_mul_inv]
  refine ⟨hu, ?_⟩
  let n₀ : KPLocalCube.IntegerGL2 F q :=
    ⟨!![1,y;0,1], !![1,-y;0,1], by
      ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply], by
      ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply]⟩
  have hn₀ : n₀ ∈ KPLocalCube.integerCongruence F q m := by
    rw [KPLocalCube.mem_integerCongruence_iff]
    intro a b
    fin_cases a <;> fin_cases b <;> simp [n₀, hyideal]
  have hn : KubotaRankTwo.n (LocalField F q)
      (x + (π ^ i.val : (LocalField F q)ˣ) / u) ∈ KPLocalCube.Gamma F q m := by
    refine ⟨n₀, hn₀, ?_⟩
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [n₀, KPLocalCube.integerInclusion, Matrix.GeneralLinearGroup.map_apply,
        KubotaRankTwo.n, hy]
  exact ⟨⟨_, hn⟩, rfl⟩

theorem diagonalDoubleKernel_ne_zero_support
    (hP : IsTamePolarization F ζ hζ q S P)
    (π : (LocalField F q)ˣ) (i : Fin 3) (m : ℕ)
    (hm : KPLocalChartTopology.MatrixChartDepth F q m)
    (f : scalarSections F ζ hζ q S P hP .minus)
    (hf : IsMinusTest F ζ hζ q S P hP
      (diagonalLift F ζ hζ q π ((i.val : ℤ), 0)) m f)
    (s : ℂ) (x u : LocalField F q)
    (hne : diagonalDoubleKernel F ζ hζ q S P hP π i f s x u ≠ 0) :
    u ≠ 0 ∧ x + (π ^ i.val : (LocalField F q)ˣ) / u ∈ rootLevelSet F ζ hζ q m := by
  apply diagonal_actual_support_residual F ζ hζ q S P π i m hm u x
  exact KPTameTransposeKernelUnfoldingRaw.HigherShellCubicUnitConjugation.deformedTest_support_of_minusTest
    F ζ hζ q S P hP (scalarCoordinateEquiv F ζ hζ q S P hP)
    (fun _ _ _ => rfl) _ m f hf s hne

theorem diagonalDoubleKernel_ne_zero_radial_cutoff
    (hP : IsTamePolarization F ζ hζ q S P)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (i : Fin 3) (m : ℕ) (hm : KPLocalChartTopology.MatrixChartDepth F q m)
    (hs : rootLevelSet F ζ hζ q m ⊆ (valuation (LocalField F q)).integer)
    (f : scalarSections F ζ hζ q S P hP .minus)
    (hf : IsMinusTest F ζ hζ q S P hP
      (diagonalLift F ζ hζ q π ((i.val : ℤ), 0)) m f)
    (s : ℂ) (x : LocalField F q) (hx : x ∈ lowShell F q)
    (u : (LocalField F q)ˣ)
    (hne : diagonalDoubleKernel F ζ hζ q S P hP π i f s x u ≠ 0) :
    KPCubicExpansion.valuationExponent (LocalField F q) u ≤ (i.val : ℤ) := by
  have hr := hs (diagonalDoubleKernel_ne_zero_support F ζ hζ q S P hP
    π i m hm f hf s x u hne).2
  have hratio : ((π ^ i.val * u⁻¹ : (LocalField F q)ˣ) : LocalField F q) ∈
      (valuation (LocalField F q)).integer := by
    have ht := (valuation (LocalField F q)).integer.sub_mem hr hx
    simpa only [add_sub_cancel_left, Units.val_mul, Units.val_inv_eq_inv_val,
      div_eq_mul_inv] using ht
  have he := (RootResidualGeometry.unit_mem_integer_iff_exponent_nonneg
    (LocalField F q) (π ^ i.val * u⁻¹)).mp hratio
  have hp : KPCubicExpansion.valuationExponent (LocalField F q) π = 1 := by
    simp [KPCubicExpansion.valuationExponent, hπ]
  rw [KPCubicExpansion.valuationExponent_mul,
    ← zpow_natCast π i.val, KPCubicExpansion.valuationExponent_zpow, hp,
    ← zpow_neg_one u, KPCubicExpansion.valuationExponent_zpow] at he
  omega

theorem diagonalDoubleKernel_locallyConstant
    (hP : IsTamePolarization F ζ hζ q S P)
    (π : (LocalField F q)ˣ) (i : Fin 3)
    (f : scalarSections F ζ hζ q S P hP .minus) (s : ℂ) :
    IsLocallyConstant (Function.uncurry (diagonalDoubleKernel F ζ hζ q S P hP π i f s)) := by
  let f' := deformedTest F ζ hζ q S P hP f s
  have hlc : IsLocallyConstant (fun g : ActualCover F ζ hζ q => (f'.val g).val 1) := by
    obtain ⟨J, hJ⟩ := f'.property.2
    rw [IsLocallyConstant.iff_exists_open]
    intro g
    refine ⟨{z | g⁻¹ * z ∈ J},
      J.isOpen.preimage (continuous_const.mul continuous_id), ?_, ?_⟩
    · simpa using J.one_mem
    · intro z hz
      have he := congrFun (hJ (g⁻¹ * z) hz) g
      have he' := congrArg (fun v : InducedModule P => v.val 1) he
      change (f'.val (g * (g⁻¹ * z))).val 1 = (f'.val g).val 1 at he'
      simpa only [mul_inv_cancel_left] using he'
  have hn : Continuous (KPPGLLocalCover.N F ζ hζ (Sum.inr q)) := by
    have he : KPPGLLocalCover.N F ζ hζ (Sum.inr q) =
        fun t => (S.borel.upperRoot (Multiplicative.ofAdd t) : ActualCover F ζ hζ q) := by
      funext t
      exact ((S.openCell P).upper_eq t).symm
    rw [he]
    exact continuous_subtype_val.comp (S.borel.upperRoot_continuous.comp continuous_ofAdd)
  have hc : Continuous (fun z : LocalField F q × LocalField F q =>
      kernelW (LocalField F q) S.borel .minus *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) z.2 *
        (eta F ζ hζ q π i * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
          KPPGLLocalCover.N F ζ hζ (Sum.inr q) z.1)) :=
    (continuous_const.mul (hn.comp continuous_snd)).mul
      (continuous_const.mul (hn.comp continuous_fst))
  exact hlc.comp_continuous hc

theorem diagonal_actual_support_exponent_dvd
    (hP : IsTamePolarization F ζ hζ q S P)
    (π : (LocalField F q)ˣ) (i : Fin 3) (m : ℕ)
    (hm : KPLocalChartTopology.MatrixChartDepth F q m)
    (u : (LocalField F q)ˣ) (x : LocalField F q)
    (hg : kernelW (LocalField F q) S.borel .minus *
      KPPGLLocalCover.N F ζ hζ (Sum.inr q) u *
      (eta F ζ hζ q π i * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
        KPPGLLocalCover.N F ζ hζ (Sum.inr q) x) ∈
      testSupport F ζ hζ q S P (diagonalLift F ζ hζ q π ((i.val : ℤ), 0)) m) :
    3 ∣ KPCubicExpansion.valuationExponent (LocalField F q) u := by
  obtain ⟨b, k, hk, hg⟩ := hg
  obtain ⟨k, rfl⟩ := hk
  obtain ⟨t, ht⟩ := S.borel.borel_decomposition (inBorel F ζ hζ q S P b)
  let z := S.borel.coordinate (retractL F ζ hζ q S P b)
  have pb : S.borel.projection b.val = Matrix.ProjGenLinGroup.mk
      (KubotaRankTwo.d (LocalField F q) z 1 * KubotaRankTwo.n (LocalField F q) t.toAdd) := by
    have he : (inBorel F ζ hζ q S P b).val =
        (S.borel.torus (S.borel.retract (inBorel F ζ hζ q S P b)) : ActualCover F ζ hζ q) *
          (S.borel.upperRoot t : ActualCover F ζ hζ q) := congrArg Subtype.val ht
    change S.borel.projection ((inBorel F ζ hζ q S P b).val) = _
    rw [he, map_mul, S.borel.torus_projection, S.borel.upperRoot_projection, map_mul]
    rfl
  have pa : S.borel.projection (eta F ζ hζ q π i) =
      Matrix.ProjGenLinGroup.mk (KubotaRankTwo.d (LocalField F q) (π ^ i.val) 1) :=
    (S.openCell P).projection_eq _
  have pw : S.borel.projection (KPPGLLocalCover.W F ζ hζ (Sum.inr q)) =
      Matrix.ProjGenLinGroup.mk (KPStandardLocalRootLifts.weylSwap (LocalField F q)) :=
    (S.openCell P).projection_eq _
  have pn (v : LocalField F q) : S.borel.projection (KPPGLLocalCover.N F ζ hζ (Sum.inr q) v) =
      Matrix.ProjGenLinGroup.mk (KubotaRankTwo.n (LocalField F q) v) :=
    (S.openCell P).projection_eq _
  have pk : S.borel.projection (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
      (KPLocalCover.sectionMap F ζ hζ (Sum.inr q) k.val)) = Matrix.ProjGenLinGroup.mk k.val :=
    (S.openCell P).projection_eq _
  have pkw : S.borel.projection (kernelW (LocalField F q) S.borel .minus) =
      Matrix.ProjGenLinGroup.mk (KubotaRankTwo.w (LocalField F q)) := by
    rw [kernelW, (S.openCell P).weyl_eq, KPRankOneOpenCellKernel.signedWeyl,
      (S.openCell P).projection_eq, KPRankOneOpenCellKernel.signedWeyl_matrix]
  rw [diagonalLift_index_zero_eq_eta] at hg
  have hp := congrArg S.borel.projection hg
  simp only [map_mul, pb, pa, pw, pn, pk, pkw] at hp
  have hp' : Matrix.ProjGenLinGroup.mk
      (KubotaRankTwo.w (LocalField F q) * KubotaRankTwo.n (LocalField F q) u *
        KubotaRankTwo.d (LocalField F q) (π ^ i.val) 1 *
          KPStandardLocalRootLifts.weylSwap (LocalField F q) * KubotaRankTwo.n (LocalField F q) x) =
      Matrix.ProjGenLinGroup.mk
        (KubotaRankTwo.d (LocalField F q) z 1 * KubotaRankTwo.n (LocalField F q) t.toAdd *
          KubotaRankTwo.d (LocalField F q) (π ^ i.val) 1 *
          k.val * KPStandardLocalRootLifts.weylSwap (LocalField F q)) := by
    simpa only [map_mul, mul_assoc] using hp
  obtain ⟨c, hc⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hp'
  have h10 := congrArg (fun g : GL (Fin 2) (LocalField F q) => g 1 0) hc
  simp [Matrix.mul_apply, Fin.sum_univ_two, KubotaRankTwo.w, KubotaRankTwo.n,
    KubotaRankTwo.d, KPStandardLocalRootLifts.weylSwap,
    Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar, Matrix.diagonal_apply] at h10
  have hd := congrArg Matrix.GeneralLinearGroup.det hc
  simp only [map_mul, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin] at hd
  have detd (v : (LocalField F q)ˣ) : Matrix.GeneralLinearGroup.det
      (KubotaRankTwo.d (LocalField F q) v 1) = v := by
    apply Units.ext
    simp [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
  have detn (v : LocalField F q) : Matrix.GeneralLinearGroup.det
      (KubotaRankTwo.n (LocalField F q) v) = 1 := by
    apply Units.ext
    simp [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
  have detw : Matrix.GeneralLinearGroup.det (KubotaRankTwo.w (LocalField F q)) = 1 := by
    apply Units.ext
    simp [Matrix.GeneralLinearGroup.val_det_apply, KubotaRankTwo.w, Matrix.det_fin_two]
  have detswap : Matrix.GeneralLinearGroup.det
      (KPStandardLocalRootLifts.weylSwap (LocalField F q)) = -1 := by
    apply Units.ext
    simp [Matrix.GeneralLinearGroup.val_det_apply, KPStandardLocalRootLifts.weylSwap,
      Matrix.det_fin_two]
  simp only [detd, detn, detw, detswap, one_mul, mul_one] at hd
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h10
  have hd' : c ^ 2 = z * Matrix.GeneralLinearGroup.det k.val := by
    apply mul_left_cancel (a := π ^ i.val)
    simpa [mul_assoc, mul_comm, mul_left_comm] using hd
  obtain ⟨r, hr⟩ := (hm.2 k.val k.property).1 1
  have huc : u * c = r ^ 3 := Units.ext (h10.trans hr.symm)
  obtain ⟨d, hdv⟩ := (hm.2 k.val k.property).2
  change d ^ 3 = Matrix.GeneralLinearGroup.det k.val at hdv
  have he₁ := congrArg (KPCubicExpansion.valuationExponent (LocalField F q)) huc
  have he₂ := congrArg (KPCubicExpansion.valuationExponent (LocalField F q)) hd'
  rw [← hdv] at he₂
  simp only [KPCubicExpansion.valuationExponent_mul] at he₁ he₂
  rw [← zpow_natCast c 2, KPCubicExpansion.valuationExponent_zpow,
    ← zpow_natCast d 3, KPCubicExpansion.valuationExponent_zpow] at he₂
  rw [← zpow_natCast r 3, KPCubicExpansion.valuationExponent_zpow] at he₁
  obtain ⟨a, ha⟩ := RootResidualGeometry.tame_borel_coordinate_exponent_dvd
    F ζ hζ q S P hP b
  change KPCubicExpansion.valuationExponent (LocalField F q) z = 3 * a at ha
  apply (Int.dvd_iff_emod_eq_zero).mpr
  omega

private theorem unitCubeClasses_of_exponent_dvd
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (u : (LocalField F q)ˣ) (hu : 3 ∣ KPCubicExpansion.valuationExponent (LocalField F q) u) :
    QuotientGroup.mk' (CubicCharacters.cubes (LocalField F q)ˣ) u ∈
      unitCubeClasses (LocalField F q) := by
  obtain ⟨n, hn⟩ := hu
  let v := u * (π ^ n) ^ (-3 : ℤ)
  have hp : KPCubicExpansion.valuationExponent (LocalField F q) π = 1 := by
    simp [KPCubicExpansion.valuationExponent, hπ]
  have hv : KPCubicExpansion.valuationExponent (LocalField F q) v = 0 := by
    dsimp [v]
    rw [KPCubicExpansion.valuationExponent_mul,
      KPCubicExpansion.valuationExponent_zpow,
      KPCubicExpansion.valuationExponent_zpow, hp, hn]
    ring
  have hvv : valuation (LocalField F q) (v : LocalField F q) = 1 := by
    let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
    have hnz : e (valuation (LocalField F q) (v : LocalField F q)) ≠ 0 := by
      simp [e, v.ne_zero]
    have hl : WithZero.log (e (valuation (LocalField F q) (v : LocalField F q))) = 0 := by
      change -WithZero.log (e (valuation (LocalField F q) (v : LocalField F q))) = 0 at hv
      omega
    apply e.injective
    change e (valuation (LocalField F q) (v : LocalField F q)) = e 1
    rw [map_one, ← WithZero.exp_log hnz, hl, WithZero.exp_zero]
  let v₀ : (valuation (LocalField F q)).integer := ⟨v, hvv.le⟩
  have hvunit : IsUnit v₀ :=
    (Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.integer.integers (valuation (LocalField F q)))).mpr hvv
  obtain ⟨w, hw⟩ := hvunit
  have he : KPRamifiedBeta.unitsInclusion (LocalField F q) w = v := by
    apply Units.ext
    exact congrArg Subtype.val hw
  have hu' : u = KPRamifiedBeta.unitsInclusion (LocalField F q) w * (π ^ n) ^ 3 := by
    rw [he]
    dsimp [v]
    simp only [zpow_neg, zpow_ofNat]
    group
  change QuotientGroup.mk' (CubicCharacters.cubes (LocalField F q)ˣ) u ∈
    ((KPRamifiedBeta.unitsInclusion (LocalField F q)).range ⊔
    CubicCharacters.cubes (LocalField F q)ˣ).map
    (QuotientGroup.mk' (CubicCharacters.cubes (LocalField F q)ˣ))
  exact ⟨u, hu' ▸ Subgroup.mul_mem_sup ⟨w, rfl⟩ ⟨π ^ n, rfl⟩, rfl⟩

private theorem relativeBorelRootChart_of_exponent_dvd
    (hP : IsTamePolarization F ζ hζ q S P)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (u : (LocalField F q)ˣ) (hu : 3 ∣ KPCubicExpansion.valuationExponent (LocalField F q) u) :
    (u : LocalField F q) ∈ relativeBorelRootChart F ζ hζ q S P := by
  let a : actualTorus F ζ hζ q :=
    ⟨KPPGLLocalCover.A F ζ hζ (Sum.inr q) (u⁻¹ ^ (2 : ℕ)), by
      refine ⟨KubotaRankTwo.d (LocalField F q) (u⁻¹ ^ (2 : ℕ)) 1, ?_, ?_, ?_⟩
      · rfl
      · simp [KubotaRankTwo.d]
      · simp [KubotaRankTwo.d]⟩
  have ha : S.borel.coordinate a = u⁻¹ ^ (2 : ℕ) := S.coordinate_lift a _ rfl
  have hc : S.cubeClassEquiv (S.heisenberg.π a) ∈ unitCubeClasses (LocalField F q) := by
    rw [S.cube_class, ha]
    change QuotientGroup.mk' (CubicCharacters.cubes (LocalField F q)ˣ) (u⁻¹ ^ (2 : ℕ)) ∈ _
    have hcu := unitCubeClasses_of_exponent_dvd F q π hπ u hu
    simpa only [map_pow, map_inv] using
      (unitCubeClasses (LocalField F q)).pow_mem
        ((unitCubeClasses (LocalField F q)).inv_mem hcu) 2
  have hL : a ∈ HL F ζ hζ q S P := by
    rw [← hP] at hc
    obtain ⟨d, hd, he⟩ := hc
    change S.heisenberg.π a ∈ P.L
    exact S.cubeClassEquiv.injective he ▸ hd
  let b₀ : S.borel.B :=
    S.borel.upperRoot (Multiplicative.ofAdd (-(u⁻¹ : (LocalField F q)ˣ) : LocalField F q)) *
      S.borel.torus a
  have hb₀ : b₀ ∈ (HL F ζ hζ q S P).comap S.borel.retract := by
    change S.borel.retract b₀ ∈ HL F ζ hζ q S P
    dsimp [b₀]
    rw [map_mul, S.borel.retract_upperRoot, S.borel.retract_torus, one_mul]
    exact hL
  refine ⟨u, rfl, ⟨b₀, ⟨b₀, hb₀, rfl⟩⟩, ?_⟩
  change (b₀ : ActualCover F ζ hζ q) = _
  change (S.borel.upperRoot (Multiplicative.ofAdd (-(u⁻¹ : (LocalField F q)ˣ) : LocalField F q)) : ActualCover F ζ hζ q) *
    (S.borel.torus a : ActualCover F ζ hζ q) = _
  rw [S.torus_full]
  congr 1
  exact (S.openCell P).upper_eq _

theorem diagonalDoubleKernel_ne_zero_mem_relativeBorelRootChart
    (hP : IsTamePolarization F ζ hζ q S P)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ))
    (i : Fin 3) (m : ℕ) (hm : KPLocalChartTopology.MatrixChartDepth F q m)
    (f : scalarSections F ζ hζ q S P hP .minus)
    (hf : IsMinusTest F ζ hζ q S P hP
      (diagonalLift F ζ hζ q π ((i.val : ℤ), 0)) m f)
    (s : ℂ) (x u : LocalField F q)
    (hne : diagonalDoubleKernel F ζ hζ q S P hP π i f s x u ≠ 0) :
    u ∈ relativeBorelRootChart F ζ hζ q S P := by
  have hu := (diagonalDoubleKernel_ne_zero_support F ζ hζ q S P hP
    π i m hm f hf s x u hne).1
  let v := Units.mk0 u hu
  have hg := KPTameTransposeKernelUnfoldingRaw.HigherShellCubicUnitConjugation.deformedTest_support_of_minusTest
    F ζ hζ q S P hP (scalarCoordinateEquiv F ζ hζ q S P hP)
    (fun _ _ _ => rfl) _ m f hf s hne
  exact relativeBorelRootChart_of_exponent_dvd F ζ hζ q S P hP π hπ v
    (diagonal_actual_support_exponent_dvd F ζ hζ q S P hP π i m hm v x hg)

theorem eventual_u_first_transport_of_integrable
    (hP : IsTamePolarization F ζ hζ q S P)
    (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
    (htame : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
    (π : (LocalField F q)ˣ)
    (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
      (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ)) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ (i : Fin 3)
      (f₀ fᵢ : scalarSections F ζ hζ q S P hP .minus),
      IsMinusTest F ζ hζ q S P hP (diagonalLift F ζ hζ q π (0, 0)) m f₀ →
      IsMinusTest F ζ hζ q S P hP
        (diagonalLift F ζ hζ q π ((i.val : ℤ), 0)) m fᵢ →
      ∀ s : ℂ,
      Integrable (Function.uncurry (diagonalDoubleKernel F ζ hζ q S P hP π 0 f₀ s))
        ((μ.restrict (lowShell F q)).prod μ) →
      Integrable (Function.uncurry (diagonalDoubleKernel F ζ hζ q S P hP π i fᵢ s))
        ((μ.restrict (lowShell F q)).prod μ) →
      (∫ x in lowShell F q, ∫ u,
        diagonalDoubleKernel F ζ hζ q S P hP π i fᵢ s x u ∂μ ∂μ) =
      (evaluationUnit (LocalField F q) .minus s : ℂ) ^ (i.val : ℤ) *
        (∫ x in lowShell F q, ∫ u,
          diagonalDoubleKernel F ζ hζ q S P hP π 0 f₀ s x u ∂μ ∂μ) := by
  obtain ⟨M, hM⟩ := eventual_u_first_transport_of_integrable_and_chart_support
    F ζ hζ q S P hP μ htame π hπ
  obtain ⟨D, hD⟩ := KPTameJacquetBruhatTests.TestConstruction.eventually_matrixChartDepth F q
  refine ⟨max M D, fun m hm i f₀ fᵢ hf₀ hfᵢ s hint₀ hintᵢ => ?_⟩
  have hdepth := hD m ((le_max_right M D).trans hm)
  apply hM m ((le_max_left M D).trans hm) i f₀ fᵢ hf₀ hfᵢ s hint₀ hintᵢ
  apply Filter.Eventually.of_forall
  intro u hu x hx
  constructor
  · by_contra h
    exact hu (diagonalDoubleKernel_ne_zero_mem_relativeBorelRootChart F ζ hζ q S P hP
      π hπ 0 m hdepth f₀ (by simpa only [Fin.val_zero, Int.ofNat_zero] using hf₀) s x u h)
  · by_contra h
    exact hu (diagonalDoubleKernel_ne_zero_mem_relativeBorelRootChart F ζ hζ q S P hP
      π hπ i m hdepth fᵢ hfᵢ s x u h)

end DedekindZetaZeroFree.KPTameTransposeLiteralMassTransport.DiagonalLiftGeometry

end

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Intertwining.RadialMajorantsAndProductIntegrability
section







section
noncomputable section
namespace DedekindZetaZeroFree.KPTameTransposeLiteralMassTransport.DiagonalLiftGeometry
open scoped Classical
open MeasureTheory ValuativeRel
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
 [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

theorem exterior_abs_measurable : Measurable (KPCubicHaar.abs K) := by
 unfold KPCubicHaar.abs
 simpa only [KPCubicUnitIndices.residueCard, CubicUnitCharacters.residueCard] using
   KPRamifiedBetaConductorSeries.normalizedAbs_measurable K

private theorem exterior_shells : {u : K | 1 ≤ KPCubicHaar.abs K u} =
 ⋃ n : ℕ, {u : K | KPCubicHaar.abs K u = (Nat.card 𝓀[K] : ℝ)^n} := by
 ext u
 simp only [Set.mem_iUnion, Set.mem_setOf_eq]
 constructor
 · intro hu
   have hu0 : u ≠ 0 := by intro h; subst u; simp [KPCubicHaar.abs] at hu; norm_num at hu
   let z := WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (valuation K u))
   have he : KPCubicHaar.abs K u = (Nat.card 𝓀[K] : ℝ)^z := by
     simp [KPCubicHaar.abs, hu0, KPCubicUnitIndices.residueCard, z]
   have hz : 0 ≤ z := by
     by_contra hn
     have hlt : (Nat.card 𝓀[K] : ℝ)^z < 1 := zpow_lt_one_of_neg₀
       (by exact_mod_cast (Finite.one_lt_card (α := 𝓀[K]))) (by omega)
     rw [← he] at hlt
     exact (not_lt_of_ge hu) hlt
   refine ⟨z.toNat, ?_⟩
   rw [he, ← zpow_natCast, Int.toNat_of_nonneg hz]
 · rintro ⟨n, hn⟩
   rw [hn]
   exact one_le_pow₀ (by exact_mod_cast (Finite.one_lt_card (α := 𝓀[K])).le)

theorem exterior_abs_rpow_integrable
 (μ : Measure K) [μ.IsAddHaarMeasure] (a : ℝ) (ha : a < -1) :
 IntegrableOn (fun u : K => ((KPCubicHaar.abs K u ^ a : ℝ) : ℂ))
   {u : K | 1 ≤ KPCubicHaar.abs K u} μ := by
 let Q : ℝ := Nat.card 𝓀[K]
 let shell : ℕ → Set K := fun n => {u | KPCubicHaar.abs K u = Q^n}
 let bound : ℕ → ℝ := fun n => (Q^a)^n
 have hQ : 1 < Q := by dsimp [Q]; exact_mod_cast (Finite.one_lt_card (α := 𝓀[K]))
 have hQ0 : 0 < Q := lt_trans zero_lt_one hQ
 have hm (n : ℕ) : MeasurableSet (shell n) := measurableSet_eq_fun (exterior_abs_measurable K) measurable_const
 have hmass (n : ℕ) : μ {u : K | KPCubicHaar.abs K u ≤ Q^n} =
   ENNReal.ofReal (Q^n) * μ ((valuation K).integer : Set K) := by
   simpa only [zpow_natCast] using NonarchimedeanHaarScaling.closedBall_measure K μ (n : ℤ)
 have hO : μ ((valuation K).integer : Set K) ≠ ⊤ :=
   (IsNonarchimedeanLocalField.isCompact_closedBall K 1).measure_lt_top.ne
 have hfinite (n : ℕ) : μ (shell n) ≠ ⊤ := by
   apply ne_top_of_le_ne_top (b := μ {u : K | KPCubicHaar.abs K u ≤ Q^n})
   · rw [hmass]
     exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hO
   · exact measure_mono (fun _ h => le_of_eq h)
 have hr : Q^(a+1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hQ (by linarith)
 have hs : Summable (fun n : ℕ => μ.real ((valuation K).integer : Set K) * (Q^(a+1))^n) :=
   (summable_geometric_of_lt_one (Real.rpow_nonneg hQ0.le _) hr).mul_left _
 have hsum : Summable (fun n : ℕ => μ.real (shell n) * bound n) := by
   apply Summable.of_nonneg_of_le (fun n => mul_nonneg ENNReal.toReal_nonneg (by positivity)) (fun n => ?_) hs
   have hl : μ.real (shell n) ≤ Q^n * μ.real ((valuation K).integer : Set K) := by
     have hh := measureReal_mono (μ := μ) (s₁ := shell n)
       (s₂ := {u : K | KPCubicHaar.abs K u ≤ Q^n}) (fun _ h => le_of_eq h)
       (by rw [hmass]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hO)
     simpa [measureReal_def, hmass, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hQ0.le n)] using hh
   calc
    μ.real (shell n) * bound n ≤ (Q^n * μ.real ((valuation K).integer : Set K)) * bound n := mul_le_mul_of_nonneg_right hl (by positivity)
    _ = μ.real ((valuation K).integer : Set K) * (Q^(a+1))^n := by
      dsimp [bound]
      rw [Real.rpow_add hQ0, Real.rpow_one, mul_pow]
      ring
 rw [exterior_shells K]
 apply KPRamifiedBetaConductorSeries.integrableOn_shell_union_of_bounds μ _
   (((exterior_abs_measurable K).pow_const a).complex_ofReal.aestronglyMeasurable) shell hm hfinite bound
 · intro n; positivity
 · intro n u hu
   change KPCubicHaar.abs K u = Q^n at hu
   rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by rw [hu]; positivity) a), hu]
   dsimp [bound]
   rw [Real.rpow_pow_comm hQ0.le]
 · exact hsum
end DedekindZetaZeroFree.KPTameTransposeLiteralMassTransport.DiagonalLiftGeometry

end

end

section
noncomputable section
namespace DedekindZetaZeroFree.KPTameTransposeLiteralMassTransport.DiagonalLiftGeometry
open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPTameJacquetTestDuality KPTameTransposeLiteral
open KPTameTransposeKernelUnfolding KPRankOneShellContinuation
variable (F : Type) [Field F] [NumberField F]
 (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
 (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
 (hP : IsTamePolarization F ζ hζ q S P)

private theorem np_mul (a b : (LocalField F q)ˣ) (s : ℂ) :
 normPower (LocalField F q) (a*b) s =
 normPower (LocalField F q) a s * normPower (LocalField F q) b s := by
 simp only [normPower, localAbs_mul, Real.log_mul
   (ne_of_gt (localAbs_pos _ _)) (ne_of_gt (localAbs_pos _ _)), Complex.ofReal_add,
   mul_add, Complex.exp_add]

private theorem chiH_mul (a b : HL F ζ hζ q S P) :
 chiH F ζ hζ q S P hP .minus (a*b) =
 chiH F ζ hζ q S P hP .minus a * chiH F ζ hζ q S P hP .minus b := by
 simp only [chiH, map_mul, Units.val_mul, Subgroup.coe_mul, np_mul]
 ring

private theorem cube_weight (y : (LocalField F q)ˣ) (hc :
 (S.borel.cubeLift y : actualTorus F ζ hζ q) ∈ HL F ζ hζ q S P) :
 chiH F ζ hζ q S P hP .minus ⟨S.borel.cubeLift y, hc⟩ =
 normPower (LocalField F q) (y^3) (1/3) := by
 let c : HL F ζ hζ q S P := ⟨S.borel.cubeLift y, hc⟩
 have hw : ((weylHL F ζ hζ q S P hP c).val : actualTorus F ζ hζ q) =
   (S.borel.cubeLift y⁻¹ : actualTorus F ζ hζ q) := by
   change S.borel.weyl (S.borel.cubeLift y) = _
   rw [← S.borel.weylCenter_coe, S.borel.weyl_cube]
 have hp := P.extends_center (weylHL F ζ hζ q S P hP c)
   (show ((weylHL F ζ hζ q S P hP c).val : actualTorus F ζ hζ q) ∈ S.heisenberg.C from hw ▸ (S.borel.cubeLift y⁻¹).property)
 have he : (⟨(weylHL F ζ hζ q S P hP c).val, hw ▸ (S.borel.cubeLift y⁻¹).property⟩ : S.heisenberg.C) = S.borel.cubeLift y⁻¹ := Subtype.ext hw
 rw [he] at hp
 change (P.ωL (weylHL F ζ hζ q S P hP c) : ℂ) * _ = _
 rw [hp, S.borel.exceptional_cube, S.borel.cube_coordinate]
 simp only [normPower]
 have ha : localAbs (LocalField F q) (y ^ 3)⁻¹ = (localAbs (LocalField F q) (y ^ 3))⁻¹ := by
   apply eq_inv_of_mul_eq_one_left
   rw [← localAbs_mul, inv_mul_cancel, localAbs_one]
 rw [inv_pow, ha, Real.log_inv,
   Complex.ofReal_neg, ← Complex.exp_add]
 congr 1
 ring

include hP in
private theorem tame_coordinate_unit_cube (h : HL F ζ hζ q S P) :
 ∃ (u : (KPTameCompact.O F q)ˣ) (y : (LocalField F q)ˣ),
 S.borel.coordinate h.val = KPTameCompact.unitInclusion F q u * y^3 := by
 have hm : QuotientGroup.mk' (CubicCharacters.cubes (LocalField F q)ˣ)
   (S.borel.coordinate h.val) ∈ KPTameValuationCoordinates.unitCubeClasses (LocalField F q) := by
   change QuotientGroup.mk (S.borel.coordinate h.val) ∈ _
   rw [← S.cube_class, ← hP]
   exact ⟨S.heisenberg.π h.val, h.property, rfl⟩
 obtain ⟨z, hz, he⟩ := hm
 obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup.mp hz
 obtain ⟨u, rfl⟩ := ha
 obtain ⟨c, rfl⟩ := hb
 have hd := (QuotientGroup.eq_iff_div_mem).mp he
 obtain ⟨r, hr⟩ := hd
 change r^3 = _ at hr
 refine ⟨u, c / r, ?_⟩
 change S.borel.coordinate h.val = KPRamifiedBeta.unitsInclusion (LocalField F q) u * (c/r)^3
 rw [div_pow]
 change r^3 = KPRamifiedBeta.unitsInclusion (LocalField F q) u * c^3 / S.borel.coordinate h.val at hr
 rw [hr]
 apply Units.ext
 simp only [div_eq_mul_inv, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
 field_simp
 <;> ring

theorem normalized_minus_chiH_norm
 (hnormalized : RawNormalizedExtension F ζ hζ q S P)
 (h : HL F ζ hζ q S P) :
 ‖chiH F ζ hζ q S P hP .minus h‖ =
   (localAbs (LocalField F q) (S.borel.coordinate h.val)) ^ (1/3 : ℝ) := by
 obtain ⟨u, y, hy⟩ := tame_coordinate_unit_cube F ζ hζ q S P hP h
 have hc := KPTameTransposeKernelUnfoldingRaw.HigherShellCubicUnitConjugation.CubicUnitConjugationAtoms.cubeLift_mem_HL F ζ hζ q S P y
 let c : HL F ζ hζ q S P := ⟨S.borel.cubeLift y, hc⟩
 let a := h * c⁻¹
 have ha : S.borel.coordinate a.val = KPTameCompact.unitInclusion F q u := by
   simp only [a, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, c, S.borel.cube_coordinate, hy]
   group
 have hu : valuation (LocalField F q) (S.borel.coordinate a.val : LocalField F q) = 1 := by
   rw [ha]
   exact (Valuation.integer.integers (valuation (LocalField F q))).valuation_unit u
 have hn := KPTameTransposeUnitNumeratorSteps.normalizedExtension_coordinate_unit_chiH_norm F ζ hζ q S P hP hnormalized .minus a hu
 have hh : h = a*c := by dsimp [a]; group
 rw [hh, chiH_mul, norm_mul, hn, one_mul, cube_weight]
 have he : localAbs (LocalField F q) (S.borel.coordinate (a*c).val) =
   localAbs (LocalField F q) (y^3) := by
   rw [Subgroup.coe_mul, map_mul]
   change localAbs (LocalField F q) (S.borel.coordinate a.val * S.borel.coordinate (S.borel.cubeLift y)) = _
   rw [ha, S.borel.cube_coordinate, localAbs_mul]
   have hv : valuation (LocalField F q) (KPTameCompact.unitInclusion F q u : LocalField F q) = 1 :=
     (Valuation.integer.integers (valuation (LocalField F q))).valuation_unit u
   simp [localAbs, hv]
 rw [he, normPower, Complex.norm_exp]
 simp only [Complex.mul_re, Complex.div_re, Complex.one_re, Complex.ofReal_re,
   Complex.ofReal_im, Complex.one_im, mul_zero, sub_zero, zero_div, mul_one,
   one_pow, add_zero]
 rw [Real.rpow_def_of_pos (localAbs_pos _ _)]
 congr 1
 norm_num [Complex.normSq, Complex.ofReal_re, Complex.ofReal_im]
 ring

private theorem np_norm (a : (LocalField F q)ˣ) (s : ℂ) :
 ‖normPower (LocalField F q) a s‖ = localAbs (LocalField F q) a ^ s.re := by
 rw [normPower, Complex.norm_exp, Real.rpow_def_of_pos (localAbs_pos _ _)]
 simp [Complex.mul_re]
 ring

theorem eventual_deformed_test_kernel_norm_profile
 (htame : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
 (hnormalized : RawNormalizedExtension F ζ hζ q S P)
 (π : (LocalField F q)ˣ)
 (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
   (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ)) :
 ∃ M : ℕ, ∀ m ≥ M, ∀ (i : Fin 3)
 (f : scalarSections F ζ hζ q S P hP .minus),
 IsMinusTest F ζ hζ q S P hP (diagonalLift F ζ hζ q π ((i.val : ℤ),0)) m f →
 ∀ (u : (LocalField F q)ˣ) (b : BL F ζ hζ q S P),
 (b : ActualCover F ζ hζ q) =
   KPPGLLocalCover.N F ζ hζ (Sum.inr q) (-(u⁻¹ : (LocalField F q)ˣ) : LocalField F q) *
   KPPGLLocalCover.A F ζ hζ (Sum.inr q) (u⁻¹ ^ (2 : ℕ)) →
 ∀ (s : ℂ) (x : LocalField F q),
 ‖((deformedTest F ζ hζ q S P hP f s).val
   (kernelW (LocalField F q) S.borel .minus *
     KPPGLLocalCover.N F ζ hζ (Sum.inr q) (u : LocalField F q) *
     (eta F ζ hζ q π i * KPPGLLocalCover.W F ζ hζ (Sum.inr q) *
       KPPGLLocalCover.N F ζ hζ (Sum.inr q) x))).val 1‖ =
 localAbs (LocalField F q) u ^ (2*s.re - 2/3) *
   ‖diagonalAnchorTwist F ζ hζ q S π i s‖ *
   (rootLevelSet F ζ hζ q m).indicator (fun _ => (1 : ℝ))
     (x + ((π^i.val : (LocalField F q)ˣ) : LocalField F q) / (u : LocalField F q)) := by
 obtain ⟨M, hM⟩ := eventual_deformed_test_kernel_profile F ζ hζ q S P hP htame π hπ
 refine ⟨M, fun m hm i f hf u b hb s x => ?_⟩
 rw [hM m hm i f hf u b hb s x]
 have hc := relative_borel_coordinate F ζ hζ q S P u b hb
 have hn := normalized_minus_chiH_norm F ζ hζ q S P hP hnormalized (retractL F ζ hζ q S P b)
 have ha : localAbs (LocalField F q) (u⁻¹^2) = localAbs (LocalField F q) u ^ (-2 : ℝ) := by
   have hi : localAbs (LocalField F q) u⁻¹ = (localAbs (LocalField F q) u)⁻¹ := by
     apply eq_inv_of_mul_eq_one_left
     rw [← localAbs_mul, inv_mul_cancel, localAbs_one]
   rw [pow_two, localAbs_mul, hi]
   rw [Real.rpow_neg (le_of_lt (localAbs_pos _ _)), Real.rpow_two]
   ring
 have hw : ‖chi F ζ hζ q S P hP .minus b *
   normPower (LocalField F q) (u⁻¹^2) (KPRankOneShellContinuation.sourceParameter .minus s)‖ =
   localAbs (LocalField F q) u ^ (2*s.re - 2/3) := by
   rw [norm_mul, chi, hn, hc, np_norm, ha, ← Real.rpow_mul (le_of_lt (localAbs_pos _ _)),
     ← Real.rpow_mul (le_of_lt (localAbs_pos _ _)), ← Real.rpow_add (localAbs_pos _ _)]
   congr 1
   simp [KPRankOneShellContinuation.sourceParameter]
   ring
 rw [norm_mul, hw, norm_mul]
 simp only [Units.val_pow_eq_pow_val]
 by_cases hx : x + ((π^i.val : (LocalField F q)ˣ) : LocalField F q) / (u : LocalField F q) ∈ rootLevelSet F ζ hζ q m
 · simp only [Units.val_pow_eq_pow_val] at hx
   simp only [Set.indicator_of_mem hx, norm_one, mul_one]
 · simp only [Units.val_pow_eq_pow_val] at hx
   simp only [Set.indicator_of_notMem hx, norm_zero, mul_zero]
end DedekindZetaZeroFree.KPTameTransposeLiteralMassTransport.DiagonalLiftGeometry

end

end

section
noncomputable section
namespace DedekindZetaZeroFree.KPTameTransposeLiteralMassTransport.DiagonalLiftGeometry
open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPTameJacquetTestDuality KPTameTransposeLiteral
open KPTameTransposeKernelUnfolding KPRankOneShellContinuation
variable (F : Type) [Field F] [NumberField F]
 (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
 (S : CanonicalFiniteInducingData F ζ hζ q) (P : Polarization S.heisenberg)
 (hP : IsTamePolarization F ζ hζ q S P)

private theorem abs_unit_eq (u : (LocalField F q)ˣ) :
 KPCubicHaar.abs (LocalField F q) (u : LocalField F q) = localAbs (LocalField F q) u := by
 rw [KPCubicHaar.abs, if_neg (Units.ne_zero u)]
 unfold localAbs KPCubicUnitIndices.residueCard residueCardinality
 exact (Real.rpow_intCast _ _).symm

theorem eventual_diagonalDoubleKernel_product_integrable
 (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
 (htame : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
 (hnormalized : RawNormalizedExtension F ζ hζ q S P)
 (π : (LocalField F q)ˣ)
 (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
   (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ)) :
 ∃ M : ℕ, ∀ m ≥ M, ∀ (i : Fin 3)
 (f : scalarSections F ζ hζ q S P hP .minus),
 IsMinusTest F ζ hζ q S P hP (diagonalLift F ζ hζ q π ((i.val : ℤ),0)) m f →
 ∀ s : ℂ, convergenceHalfPlane .minus s →
 Integrable (Function.uncurry (diagonalDoubleKernel F ζ hζ q S P hP π i f s))
   ((μ.restrict (lowShell F q)).prod μ) := by
 obtain ⟨M, hM⟩ := eventual_deformed_test_kernel_norm_profile F ζ hζ q S P hP htame hnormalized π hπ
 obtain ⟨D, hD⟩ := KPTameJacquetBruhatTests.TestConstruction.eventually_matrixChartDepth F q
 obtain ⟨E, hE⟩ := KPTameJacquetBruhatTests.BruhatGeometry.eventually_actual_raw_bruhat_geometry F ζ hζ q S P hP htame π hπ .minus
 refine ⟨max M (max D E), fun m hm i f hf s hs => ?_⟩
 have hmM := (le_max_left M (max D E)).trans hm
 have hmD := (le_max_left D E).trans ((le_max_right M (max D E)).trans hm)
 have hmE := (le_max_right D E).trans ((le_max_right M (max D E)).trans hm)
 have hdepth := hD m hmD
 obtain ⟨K, hK, hc, hn, hd, hr, ho, hz, hroot, hchart⟩ := hE m hmE
 let ext : Set (LocalField F q) := {u | 1 ≤ KPCubicHaar.abs (LocalField F q) u}
 let A := ‖diagonalAnchorTwist F ζ hζ q S π i s‖
 let R : LocalField F q → ℝ := fun u => KPCubicHaar.abs (LocalField F q) u ^ (2*s.re - 2/3)
 have hmext : MeasurableSet ext := by
   exact measurableSet_le measurable_const (exterior_abs_measurable (LocalField F q))
 have hint : Integrable (ext.indicator R) μ := by
   apply (integrable_indicator_iff hmext).mpr
   exact (exterior_abs_rpow_integrable (LocalField F q) μ (2*s.re-2/3) (by dsimp [convergenceHalfPlane] at hs; linarith)).re
 have hOfinite : μ (lowShell F q) ≠ ⊤ :=
   (IsNonarchimedeanLocalField.isCompact_closedBall (LocalField F q) 1).measure_lt_top.ne
 letI : IsFiniteMeasure (μ.restrict (lowShell F q)) := ⟨by simpa using lt_top_iff_ne_top.mpr hOfinite⟩
 have hprod := (integrable_const A (μ := μ.restrict (lowShell F q))).mul_prod hint
 apply hprod.mono' ((diagonalDoubleKernel_locallyConstant F ζ hζ q S P hP π i f s).continuous.aestronglyMeasurable)
 have hxAE : ∀ᵐ z : LocalField F q × LocalField F q ∂((μ.restrict (lowShell F q)).prod μ), z.1 ∈ lowShell F q := by
   apply (Measure.ae_prod_iff_ae_ae (((valuation (LocalField F q)).isClosed_integer).measurableSet.preimage measurable_fst)).mpr
   filter_upwards [ae_restrict_mem ((valuation (LocalField F q)).isClosed_integer).measurableSet] with x hx
   exact Filter.Eventually.of_forall (fun _ => hx)
 filter_upwards [hxAE] with z hz
 by_cases hne : diagonalDoubleKernel F ζ hζ q S P hP π i f s z.1 z.2 = 0
 · simp only [Function.uncurry, hne, norm_zero]
   exact mul_nonneg (norm_nonneg _) (Set.indicator_nonneg (fun _ _ => Real.rpow_nonneg (by unfold KPCubicHaar.abs; split_ifs <;> positivity) _) _)
 · obtain ⟨u, hu, b, hb⟩ := diagonalDoubleKernel_ne_zero_mem_relativeBorelRootChart
     F ζ hζ q S P hP π hπ i m hdepth f hf s z.1 z.2 hne
   have hcut := diagonalDoubleKernel_ne_zero_radial_cutoff F ζ hζ q S P hP π hπ i m hdepth hroot f hf s z.1 hz u (by simpa [hu] using hne)
   have hdvd := RootResidualGeometry.relative_diagonal_exponent_dvd F ζ hζ q S P hP b u (relative_borel_coordinate F ζ hζ q S P u b hb)
   have hle : KPCubicExpansion.valuationExponent (LocalField F q) u ≤ 0 :=
     (RootResidualGeometry.cubic_cutoffs_eq _ hdvd i).mp hcut
   have hext : z.2 ∈ ext := by
     rw [← hu]
     change 1 ≤ KPCubicHaar.abs (LocalField F q) (u : LocalField F q)
     rw [abs_unit_eq, localAbs]
     apply Real.one_le_rpow (by exact_mod_cast (Finite.one_lt_card (α := 𝓀[LocalField F q])).le)
     dsimp [KPCubicExpansion.valuationExponent] at hle
     exact_mod_cast (neg_nonpos.mp hle)
   have hp := hM m hmM i f hf u b hb s z.1
   change ‖diagonalDoubleKernel F ζ hζ q S P hP π i f s z.1 (u : LocalField F q)‖ = _ at hp
   have hextu : (u : LocalField F q) ∈ ext := hu ▸ hext
   rw [Function.uncurry, ← hu, hp, Set.indicator_of_mem hextu]
   change _ ≤ A * R (u : LocalField F q)
   have hInd : (rootLevelSet F ζ hζ q m).indicator (fun _ => (1 : ℝ))
     (z.1 + ((π^i.val : (LocalField F q)ˣ) : LocalField F q)/(u : LocalField F q)) ≤ 1 := by
     exact Set.indicator_le_self' (fun _ _ => zero_le_one) _
   dsimp [A, R]
   rw [abs_unit_eq]
   calc
    _ ≤ localAbs (LocalField F q) u ^ (2*s.re-2/3) * ‖diagonalAnchorTwist F ζ hζ q S π i s‖ * 1 :=
      mul_le_mul_of_nonneg_left hInd (mul_nonneg (Real.rpow_nonneg (localAbs_pos _ _).le _) (norm_nonneg _))
    _ = _ := by ring

theorem eventual_u_first_transport
 (μ : Measure (LocalField F q)) [μ.IsAddHaarMeasure]
 (htame : ringChar (KPTameCompact.O F q ⧸ KPTameCompact.p F q) ≠ 3)
 (hnormalized : RawNormalizedExtension F ζ hζ q S P)
 (π : (LocalField F q)ˣ)
 (hπ : IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (LocalField F q)
   (valuation (LocalField F q) (π : LocalField F q)) = WithZero.exp (-1 : ℤ)) :
 ∃ M : ℕ, ∀ m ≥ M, ∀ (i : Fin 3)
 (f₀ fᵢ : scalarSections F ζ hζ q S P hP .minus),
 IsMinusTest F ζ hζ q S P hP (diagonalLift F ζ hζ q π (0,0)) m f₀ →
 IsMinusTest F ζ hζ q S P hP (diagonalLift F ζ hζ q π ((i.val : ℤ),0)) m fᵢ →
 ∀ s : ℂ, convergenceHalfPlane .minus s →
 (∫ x in lowShell F q, ∫ u,
   diagonalDoubleKernel F ζ hζ q S P hP π i fᵢ s x u ∂μ ∂μ) =
 (evaluationUnit (LocalField F q) .minus s : ℂ) ^ (i.val : ℤ) *
   (∫ x in lowShell F q, ∫ u,
     diagonalDoubleKernel F ζ hζ q S P hP π 0 f₀ s x u ∂μ ∂μ) := by
 obtain ⟨M, hM⟩ := eventual_u_first_transport_of_integrable F ζ hζ q S P hP μ htame π hπ
 obtain ⟨D, hD⟩ := eventual_diagonalDoubleKernel_product_integrable F ζ hζ q S P hP μ htame hnormalized π hπ
 refine ⟨max M D, fun m hm i f₀ fᵢ hf₀ hfᵢ s hs => ?_⟩
 apply hM m ((le_max_left M D).trans hm) i f₀ fᵢ hf₀ hfᵢ s
 · exact hD m ((le_max_right M D).trans hm) 0 f₀ (by simpa only [Fin.val_zero, Int.ofNat_zero] using hf₀) s hs
 · exact hD m ((le_max_right M D).trans hm) i fᵢ hfᵢ s hs

end DedekindZetaZeroFree.KPTameTransposeLiteralMassTransport.DiagonalLiftGeometry

end

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Kubota.UniformizerHilbertPowers
section






noncomputable section
namespace DedekindZetaZeroFree.KPTameLiteralNormalizationAtomic.DiagonalArithmetic
open scoped NumberField Classical
open NumberField IsDedekindDomain MeasureTheory ValuativeRel
open KPLocalExceptionalConstruction KPLocalStoneVonNeumann KPLocalPrincipalSeries
open KPRankOneRootParameter KPTameJacquetTestDuality
open KPTameTransposeKernelUnfolding KPTameValuationCoordinates
variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
  (S : CanonicalFiniteInducingData F ζ hζ q)

theorem uniformizer_hilbert_powers (π : (LocalField F q)ˣ) (a b : ℤ) :
    KPHilbert.B3 F ζ hζ (Sum.inr q) (π ^ a) (π ^ b) = 1 := by
  obtain ⟨hL, hR, _, _, _, ha⟩ := KPHilbert.B3_laws F ζ hζ (Sum.inr q)
  let L : (LocalField F q)ˣ →* rootsOfUnity 3 F :=
    { toFun := fun x => KPHilbert.B3 F ζ hζ (Sum.inr q) x (π ^ b)
      map_one' := KubotaDefectSymbolAlgebra.one_left _ _ _ hL _
      map_mul' := fun x y => hL x y _ }
  let R : (LocalField F q)ˣ →* rootsOfUnity 3 F :=
    { toFun := KPHilbert.B3 F ζ hζ (Sum.inr q) π
      map_one' := KubotaDefectSymbolAlgebra.one_right _ _ _ hR _
      map_mul' := hR π }
  change L (π ^ a) = 1
  rw [map_zpow]
  change R (π ^ b) ^ a = 1
  rw [map_zpow]
  simp [R, (ha π).1]

include S in
theorem diagonal_lift_scalar (π : (LocalField F q)ˣ) (a b : ℤ) :
    diagonalLift F ζ hζ q π (a,b) =
      KPPGLLocalCover.A F ζ hζ (Sum.inr q) (π ^ (a-b)) := by
  have hm : KPScalarSplitCentral.scalarMatrix F (Sum.inr q) (π ^ b) *
      KubotaRankTwo.d (LocalField F q) (π ^ (a-b)) 1 =
      KubotaRankTwo.d (LocalField F q) (π ^ a) (π ^ b) := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    change (Matrix.scalar (Fin 2) ((π ^ b : (LocalField F q)ˣ) : LocalField F q) *
      !![((π ^ (a-b) : (LocalField F q)ˣ) : LocalField F q), 0; 0, 1]) i j = _
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar, Matrix.diagonal_apply]
    rw [← zpow_add₀ (Units.ne_zero π)]
    congr 1
    omega
  have hs : KPLocalCover.sigmaTwo F ζ hζ (Sum.inr q)
      (KPScalarSplitCentral.scalarMatrix F (Sum.inr q) (π ^ b))
      (KubotaRankTwo.d (LocalField F q) (π ^ (a-b)) 1) = 1 := by
    have hX (x y : (LocalField F q)ˣ) : KubotaRankTwo.X (LocalField F q)
        (KubotaRankTwo.d (LocalField F q) x y) = y := by
      apply Units.ext
      simp [KubotaRankTwo.X, KubotaRankTwo.x]
    have hXs (x : (LocalField F q)ˣ) : KubotaRankTwo.X (LocalField F q)
        (KPScalarSplitCentral.scalarMatrix F (Sum.inr q) x) = x := by
      apply Units.ext
      change (if (Matrix.scalar (Fin 2) (x : LocalField F q)) 1 0 = 0 then
        (Matrix.scalar (Fin 2) (x : LocalField F q)) 1 1 else
        (Matrix.scalar (Fin 2) (x : LocalField F q)) 1 0) = _
      simp [Matrix.scalar, Matrix.diagonal_apply]
    have hd (x y : (LocalField F q)ˣ) : KubotaRankTwo.det (LocalField F q)
        (KubotaRankTwo.d (LocalField F q) x y) = x*y := by
      apply Units.ext
      simp [KubotaRankTwo.det]
    simp only [KPLocalCover.sigmaTwo, KubotaElementaryLastArgument.tau, hm, hX, hXs,
      KubotaRankTwo.det, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin]
    rw [show (π ^ b / π ^ b : (LocalField F q)ˣ) = 1 by simp,
      show (π ^ b / (1 * (π ^ b) ^ 2) : (LocalField F q)ˣ) = π ^ (-b) by
        rw [one_mul, div_eq_mul_inv, ← zpow_natCast, ← zpow_mul, ← zpow_neg, ← zpow_add];
        congr 1; norm_num; ring,
      show (π ^ b : (LocalField F q)ˣ) ^ 2 = π ^ (b*2) by
        rw [← zpow_natCast, ← zpow_mul]; norm_num]
    simp [uniformizer_hilbert_powers, KubotaDefectSymbolAlgebra.one_left _ _ _
      (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).1]
  have he := congrArg (KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q))
    (KPLocalCover.sectionMap_mul F ζ hζ (Sum.inr q)
      (KPScalarSplitCentral.scalarMatrix F (Sum.inr q) (π ^ b))
      (KubotaRankTwo.d (LocalField F q) (π ^ (a-b)) 1))
  rw [hs, hm, map_one, one_mul, map_mul] at he
  have hone : KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
      (KPLocalCover.sectionMap F ζ hζ (Sum.inr q)
        (KPScalarSplitCentral.scalarMatrix F (Sum.inr q) (π ^ b))) = 1 :=
    S.split_scalars (π ^ b)
  rw [hone, one_mul] at he
  exact he.symm

end DedekindZetaZeroFree.KPTameLiteralNormalizationAtomic.DiagonalArithmetic

end

end

-- Begin source: DedekindZetaZeroFree.Metaplectic.Torus.InverseRootCentralSheetValues
section







set_option maxHeartbeats 1000000
noncomputable section
namespace DedekindZetaZeroFree.TameInverseRootValueAudit
open scoped NumberField Classical
open NumberField IsDedekindDomain KPLocalExceptionalConstruction
open KPTameJacquetTestDuality KPTameTransposeKernelUnfolding
open KPTameLiteralNormalizationAtomic.DiagonalArithmetic
variable (F : Type) [Field F] [NumberField F]
  (ζ : F) (hζ : IsPrimitiveRoot ζ 12) (q : HeightOneSpectrum (𝓞 F))
local notation "W" => KPPGLLocalCover.W F ζ hζ (Sum.inr q)
local notation "N" => KPPGLLocalCover.N F ζ hζ (Sum.inr q)
local notation "A" => KPPGLLocalCover.A F ζ hζ (Sum.inr q)
local notation "C" => KPPGLLocalCover.centralInjection F ζ hζ (Sum.inr q)
omit [NumberField F] in
private theorem phase_reduction (e : rootsOfUnity 3 F) (i : Fin 3) :
    e ^ (-8 * ((i.val : ℤ)+1)) = e ^ ((i.val : ℤ)+1) := by
  have h3 : e ^ 3 = 1 := by
    apply Subtype.ext
    exact e.property
  calc
    _ = e ^ ((-8 * ((i.val : ℤ)+1)) % 3) := zpow_eq_zpow_emod' _ h3
    _ = e ^ (((i.val : ℤ)+1) % 3) := by congr 1; omega
    _ = _ := (zpow_eq_zpow_emod' _ h3).symm

private theorem hilbert_centre_phase (π u : (LocalField F q)ˣ) (i : Fin 3) :
    (KPHilbert.B3 F ζ hζ (Sum.inr q)
      ((π ^ ((i.val : ℤ)+1) / u)⁻¹ ^ (2 : ℕ))
      (π ^ (2*((i.val : ℤ)+1)))) ^ 2 =
    KPHilbert.B3 F ζ hζ (Sum.inr q) π u ^ ((i.val : ℤ)+1) := by
  let := Fintype.ofFinite (IsLocalRing.ResidueField (KPTameCompact.O F q))
  let B := KPHilbert.B3 F ζ hζ (Sum.inr q)
  obtain ⟨hL, hR, hsk, _, _, ha⟩ := KPHilbert.B3_laws F ζ hζ (Sum.inr q)
  let BL : (LocalField F q)ˣ →* rootsOfUnity 3 F :=
    { toFun := fun a => B a (π ^ (2*((i.val : ℤ)+1)))
      map_one' := KubotaDefectSymbolAlgebra.one_left _ _ _ hL _
      map_mul' := fun a b => hL a b _ }
  let BR : (LocalField F q)ˣ →* rootsOfUnity 3 F :=
    { toFun := fun b => B u b
      map_one' := KubotaDefectSymbolAlgebra.one_right _ _ _ hR _
      map_mul' := hR u }
  change BL ((π ^ ((i.val : ℤ)+1) / u)⁻¹ ^ (2 : ℕ)) ^ 2 = _
  rw [map_pow, map_inv, map_div]
  have hp : BL (π ^ ((i.val : ℤ)+1)) = 1 := by
    exact uniformizer_hilbert_powers F ζ hζ q π _ _
  rw [hp, one_div]
  change ((B u (π ^ (2*((i.val : ℤ)+1))))⁻¹⁻¹ ^ 2) ^ 2 = _
  rw [inv_inv]
  change (BR (π ^ (2*((i.val : ℤ)+1))) ^ 2) ^ 2 = _
  rw [map_zpow]
  change ((B u π ^ (2*((i.val : ℤ)+1))) ^ 2) ^ 2 = _
  dsimp only [B]
  rw [hsk u π]
  simp only [← zpow_natCast, ← zpow_mul, inv_zpow, ← zpow_neg]
  convert phase_reduction F (B π u) i using 1
  congr 1
  ring

private theorem A_inv (p : (LocalField F q)ˣ) : (A p)⁻¹ = A p⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [KPPGLLocalCover.A_mul]
  have hB : KPHilbert.B3 F ζ hζ (Sum.inr q) p p⁻¹ = 1 := by
    obtain ⟨hL, hR, _, _, _, ha⟩ := KPHilbert.B3_laws F ζ hζ (Sum.inr q)
    let R : (LocalField F q)ˣ →* rootsOfUnity 3 F :=
      { toFun := KPHilbert.B3 F ζ hζ (Sum.inr q) p
        map_one' := KubotaDefectSymbolAlgebra.one_right _ _ _ hR _
        map_mul' := hR p }
    change R p⁻¹ = 1
    rw [map_inv]
    simp [R, (ha p).1]
  rw [hB, one_pow, map_one, one_mul, mul_inv_cancel]
  change KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
    (KPStandardLocalRootLifts.A F ζ hζ (Sum.inr q) 1) = 1
  rw [KPStandardLocalRootLifts.A_one, map_one]

private theorem actual_centre_factorization
    (S : CanonicalFiniteInducingData F ζ hζ q)
    (π u : (LocalField F q)ˣ) (i : Fin 3) :
    KPRankOneShellContinuation.kernelW (LocalField F q) S.borel .minus *
      N ((π ^ ((i.val : ℤ)+1) / u : (LocalField F q)ˣ) : LocalField F q) *
      (eta F ζ hζ q π i * W * N (-(u : LocalField F q)/(π : LocalField F q))) *
      (diagonalLift F ζ hζ q π (-1, (i.val : ℤ)+1) * W)⁻¹ =
    C (KPHilbert.B3 F ζ hζ (Sum.inr q) π u ^ ((i.val : ℤ)+1)) *
      N (-(u : LocalField F q) / ((π ^ ((i.val : ℤ)+1) : (LocalField F q)ˣ) : LocalField F q)) *
      A (u^2) := by
  let := Fintype.ofFinite (IsLocalRing.ResidueField (KPTameCompact.O F q))
  let v := π ^ ((i.val : ℤ)+1) / u
  have hr : -(u : LocalField F q)/(π : LocalField F q) +
      ((π ^ i.val : (LocalField F q)ˣ) : LocalField F q)/(v : LocalField F q) = 0 := by
    dsimp [v]
    simp only [zpow_add, zpow_one, Units.val_div_eq_div_val, Units.val_mul,
      zpow_natCast, Units.val_pow_eq_pow_val]
    field_simp
    ring
  rw [KPTameTransposeLiteralMassTransport.DiagonalLiftGeometry.signed_double_kernel_diagonal_index]
  rw [hr]
  have hl : KPPGLLocalCover.LowerN F ζ hζ (Sum.inr q) 0 = 1 := by
    change KPPGLLocalCover.coverQuotient F ζ hζ (Sum.inr q)
      (KPStandardLocalRootLifts.LowerN F ζ hζ (Sum.inr q) 0) = 1
    rw [KPStandardLocalRootLifts.LowerN_zero, map_one]
  rw [hl, mul_one, diagonal_lift_scalar F ζ hζ q S, diagonal_lift_scalar F ζ hζ q S]
  simp only [mul_inv_rev]
  have hc : (π ^ ((i.val : ℤ) - 0) : (LocalField F q)ˣ) *
      (π ^ (-1 - ((i.val : ℤ) + 1)) : (LocalField F q)ˣ)⁻¹ =
      π ^ (2*((i.val : ℤ)+1)) := by
    rw [← zpow_neg, ← zpow_add]
    congr 1
    ring
  have hb : KPHilbert.B3 F ζ hζ (Sum.inr q)
      (π ^ ((i.val : ℤ) - 0)) (π ^ (-1 - ((i.val : ℤ)+1)))⁻¹ = 1 := by
    rw [← zpow_neg]
    exact uniformizer_hilbert_powers F ζ hζ q π _ _
  have he : N (-(v⁻¹ : (LocalField F q)ˣ) : LocalField F q) * A (v⁻¹^2) *
      A (π ^ ((i.val : ℤ) - 0)) * W * W⁻¹ * (A (π ^ (-1 - ((i.val : ℤ) + 1))))⁻¹ =
      N (-(v⁻¹ : (LocalField F q)ˣ) : LocalField F q) * A (v⁻¹^2) *
        (A (π ^ ((i.val : ℤ) - 0)) * (A (π ^ (-1 - ((i.val : ℤ) + 1))))⁻¹) := by group
  change N (-(v⁻¹ : (LocalField F q)ˣ) : LocalField F q) * A (v⁻¹^2) *
    A (π ^ ((i.val : ℤ)-0)) * W * (W⁻¹ * (A (π ^ (-1-((i.val : ℤ)+1))))⁻¹) = _
  rw [← mul_assoc, he, A_inv, KPPGLLocalCover.A_mul, hb,
    one_pow, map_one, one_mul, hc]
  rw [mul_assoc, KPPGLLocalCover.A_mul, hilbert_centre_phase]
  have ht : v⁻¹ ^ 2 * π ^ (2*((i.val : ℤ)+1)) = u^2 := by
    dsimp [v]
    rw [inv_div, div_pow]
    have hp : (π ^ ((i.val : ℤ)+1)) ^ 2 = π ^ (2*((i.val : ℤ)+1)) := by
      rw [← zpow_natCast _ 2, ← zpow_mul]
      congr 1
      ring
    rw [hp, div_mul_cancel]
  have hn : (-(v⁻¹ : (LocalField F q)ˣ) : LocalField F q) =
      -(u : LocalField F q)/((π ^ ((i.val : ℤ)+1) : (LocalField F q)ˣ) : LocalField F q) := by
    simp [v, inv_div, Units.val_div_eq_div_val, neg_div]
  have hcomm : Commute (N (-(v⁻¹ : (LocalField F q)ˣ) : LocalField F q))
      (C (KPHilbert.B3 F ζ hζ (Sum.inr q) π u ^ ((i.val : ℤ)+1))) := by
    apply Commute.symm
    have hh : C (KPHilbert.B3 F ζ hζ (Sum.inr q) π u ^ ((i.val : ℤ)+1)) ∈
        Subgroup.center (ActualCover F ζ hζ q) :=
      KPPGLLocalCover.centralInjection_range_le_center F ζ hζ (Sum.inr q) ⟨_, rfl⟩
    have he := (Subgroup.mem_center_iff.mp hh)
      (N (-(v⁻¹ : (LocalField F q)ˣ) : LocalField F q))
    exact he.symm
  rw [ht, ← mul_assoc, hcomm.eq, hn]

theorem actual_full_inverse_root_factorization
    (S : CanonicalFiniteInducingData F ζ hζ q)
    (π u w : (LocalField F q)ˣ) (i : Fin 3) (t : LocalField F q)
    (hw : (w : LocalField F q) = (u : LocalField F q) + (π : LocalField F q)*t) :
    KPRankOneShellContinuation.kernelW (LocalField F q) S.borel .minus *
      N ((π ^ ((i.val : ℤ)+1) / w : (LocalField F q)ˣ) : LocalField F q) *
      (eta F ζ hζ q π i * W * N (-(u : LocalField F q)/(π : LocalField F q))) =
    C (KPHilbert.B3 F ζ hζ (Sum.inr q) π w ^ ((i.val : ℤ)+1)) *
      N (-(w : LocalField F q) / ((π ^ ((i.val : ℤ)+1) : (LocalField F q)ˣ) : LocalField F q)) *
      A (w^2) * (diagonalLift F ζ hζ q π (-1, (i.val : ℤ)+1) * W * N t) := by
  have hx : -(u : LocalField F q)/(π : LocalField F q) =
      -(w : LocalField F q)/(π : LocalField F q)+t := by
    rw [hw]
    field_simp
    ring
  have hc := actual_centre_factorization F ζ hζ q S π w i
  have he := (mul_inv_eq_iff_eq_mul).mp hc
  rw [hx, KPPGLLocalCover.N_add]
  calc
    _ = (KPRankOneShellContinuation.kernelW (LocalField F q) S.borel .minus *
        N ((π ^ ((i.val : ℤ)+1) / w : (LocalField F q)ˣ) : LocalField F q) *
        (eta F ζ hζ q π i * W * N (-(w : LocalField F q)/(π : LocalField F q)))) * N t := by group
    _ = _ := by rw [he]; group

theorem hilbert_shift_by_cube
    (π u y w : (LocalField F q)ˣ) (hw : w = u*y^3) :
    KPHilbert.B3 F ζ hζ (Sum.inr q) π w =
      KPHilbert.B3 F ζ hζ (Sum.inr q) π u := by
  rw [hw, (KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.1,
    ((KPHilbert.B3_laws F ζ hζ (Sum.inr q)).2.2.2.2.1 π y).2, mul_one]

theorem normalized_centre_torus_value
    (S : CanonicalFiniteInducingData F ζ hζ q)
    (P : KPLocalStoneVonNeumann.Polarization S.heisenberg)
    (hP : IsTamePolarization F ζ hζ q S P)
    (hnormalized : KPTameTransposeLiteral.RawNormalizedExtension F ζ hζ q S P)
    (π : (LocalField F q)ˣ) (u : (KPTameCompact.O F q)ˣ) (i : Fin 3) :
    ∃ h : HL F ζ hζ q S P,
      (h.val : ActualCover F ζ hζ q) =
        C (KPHilbert.B3 F ζ hζ (Sum.inr q) π (KPTameCompact.unitInclusion F q u) ^ ((i.val : ℤ)+1)) *
          A ((KPTameCompact.unitInclusion F q u)^2) ∧
      chiH F ζ hζ q S P hP .minus h =
        (ordinaryIota F ζ hζ (KPHilbert.B3 F ζ hζ (Sum.inr q) π
          (KPTameCompact.unitInclusion F q u) ^ ((i.val : ℤ)+1)) : ℂ) := by
  let e := KPHilbert.B3 F ζ hζ (Sum.inr q) π (KPTameCompact.unitInclusion F q u) ^ ((i.val : ℤ)+1)
  let a : actualTorus F ζ hζ q :=
    ⟨ActualFiniteTorus.normalWord F ζ hζ q e (KPTameCompact.unitInclusion F q (u^2)),
      (ActualFiniteTorus.actual_torus_normal_form F ζ hζ q).1 e _⟩
  have ha : a ∈ HL F ζ hζ q S P :=
    ActualFiniteBorel.LowShellUnitCharts.unit_word_mem_HL F ζ hζ q S P hP e (u^2)
  let h : HL F ζ hζ q S P := ⟨a, ha⟩
  refine ⟨h, ?_, ?_⟩
  · change C e * A (KPTameCompact.unitInclusion F q (u^2)) = _
    rw [map_pow]
  · exact ActualFiniteBorel.LowShellUnitCharts.normalized_chiH_word F ζ hζ q S
      P hP hnormalized h e (u^2) rfl .minus

end DedekindZetaZeroFree.TameInverseRootValueAudit

end

end
