-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib
public import DZ436.P0273
public import DZ436.P0319

@[expose] public section

-- Begin source: DedekindZetaZeroFree.Geometry.HyperbolicActionMetricAndVolume
section






namespace DedekindZetaZeroFree.KPArch

noncomputable section

open scoped Matrix

open MeasureTheory

abbrev H3 := ℂ × ℝ

def height (z : H3) : ℝ := Real.exp z.2

def actionDenominator (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) (z : H3) : ℝ :=
  ‖g 1 0 * z.1 + g 1 1‖ ^ 2 + ‖g 1 0‖ ^ 2 * height z ^ 2

def action (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) (z : H3) : H3 :=
  (((g 0 0 * z.1 + g 0 1) * star (g 1 0 * z.1 + g 1 1) +
      g 0 0 * star (g 1 0) * (height z ^ 2 : ℝ)) /
      (actionDenominator g z : ℂ),
    Real.log (‖(g : Matrix (Fin 2) (Fin 2) ℂ).det‖ * height z /
      actionDenominator g z))

abbrev Space (d : ℕ) := Fin d → H3

def productAction (d : ℕ) (g : Fin d → Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (z : Space d) : Space d := fun i => action (g i) (z i)

theorem actionDenominator_pos (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) (z : H3) :
    0 < actionDenominator g z := by
  have hy : 0 < height z := Real.exp_pos _
  have hd := g.det_ne_zero
  by_cases hc : g 1 0 = 0
  · have hd' : g 1 1 ≠ 0 := by
      intro h
      apply hd
      simp [Matrix.det_fin_two, hc, h]
    simpa [actionDenominator, hc] using sq_pos_of_pos (norm_pos_iff.mpr hd')
  · unfold actionDenominator
    exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hc)) (sq_pos_of_pos hy))

theorem action_height (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) (z : H3) :
    height (action g z) =
      ‖(g : Matrix (Fin 2) (Fin 2) ℂ).det‖ * height z /
        (‖g 1 0 * z.1 + g 1 1‖ ^ 2 + ‖g 1 0‖ ^ 2 * height z ^ 2) := by
  change Real.exp (Real.log _) = _
  apply Real.exp_log
  exact div_pos (mul_pos (norm_pos_iff.mpr g.det_ne_zero) (Real.exp_pos _))
    (actionDenominator_pos g z)

def den (a b : ℂ) (x : ℂ) (Y : ℝ) : ℂ :=
  (a*x+b)*star (a*x+b)+a*star a*(Y:ℂ)

def num (a b c d : ℂ) (x : ℂ) (Y : ℝ) : ℂ :=
  (a*x+b)*star (c*x+d)+a*star c*(Y:ℂ)

private lemma den_comp (a b c d C D x : ℂ) (Y : ℝ) :
    (C*num a b c d x Y+D*den c d x Y)*star (C*num a b c d x Y+D*den c d x Y)+
      C*star C*((a*d-b*c)*star (a*d-b*c)*(Y:ℂ)) =
        den (C*a+D*c) (C*b+D*d) x Y * den c d x Y := by
  simp only [num, den, star_add, star_mul, star_sub, star_star, Complex.star_def,
    Complex.conj_ofReal]
  simp only [Complex.conj_conj]
  ring

private lemma num_comp (a b c d A B C D x : ℂ) (Y : ℝ) :
    (A*num a b c d x Y+B*den c d x Y)*star (C*num a b c d x Y+D*den c d x Y)+
      A*star C*((a*d-b*c)*star (a*d-b*c)*(Y:ℂ)) =
        num (A*a+B*c) (A*b+B*d) (C*a+D*c) (C*b+D*d) x Y * den c d x Y := by
  simp only [num, den, star_add, star_mul, star_sub, star_star, Complex.star_def,
    Complex.conj_ofReal]
  simp only [Complex.conj_conj]
  ring

private lemma norm_cast (a : ℂ) : (‖a‖ ^ 2 : ℝ) = (a*star a : ℂ) := by
  simpa [Complex.normSq_eq_norm_sq] using (Complex.mul_conj a).symm

private lemma den_eq (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) (z : H3) :
    (actionDenominator g z : ℂ) = den (g 1 0) (g 1 1) z.1 (height z ^ 2) := by
  simp only [actionDenominator, Complex.ofReal_add, Complex.ofReal_mul, norm_cast, den]

private lemma fst_eq (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) (z : H3) :
    (action g z).1 = num (g 0 0) (g 0 1) (g 1 0) (g 1 1) z.1 (height z ^ 2) /
      den (g 1 0) (g 1 1) z.1 (height z ^ 2) := by
  simp [action, num, ← den_eq]

private lemma height_sq (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) (z : H3) :
    ((height (action g z) ^ 2 : ℝ) : ℂ) =
      ((g : Matrix (Fin 2) (Fin 2) ℂ).det * star ((g : Matrix (Fin 2) (Fin 2) ℂ).det) *
      ((height z ^ 2 : ℝ) : ℂ)) / (actionDenominator g z : ℂ)^2 := by
  rw [action_height]
  change (( (‖(g : Matrix (Fin 2) (Fin 2) ℂ).det‖ * height z / actionDenominator g z)^2 : ℝ) : ℂ) = _
  simp only [div_pow, mul_pow, Complex.ofReal_div, Complex.ofReal_mul, norm_cast,
    Complex.ofReal_pow]
  rw [← Complex.ofReal_pow, norm_cast]

private lemma den_mul (g h : Matrix.GeneralLinearGroup (Fin 2) ℂ) (z : H3) :
    (actionDenominator g (action h z) : ℂ) * (actionDenominator h z : ℂ) =
      (actionDenominator (g*h) z : ℂ) := by
  have hd : (actionDenominator h z : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (actionDenominator_pos h z)
  rw [den_eq, den, fst_eq, height_sq]
  simp only [star_add, star_mul, star_div]
  rw [← den_eq h z]
  simp only [Complex.star_def, Complex.conj_ofReal]
  rw [den_eq (g*h) z]
  simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.det_fin_two]
  have hc := den_comp (h 0 0) (h 0 1) (h 1 0) (h 1 1) (g 1 0) (g 1 1) z.1 (height z ^ 2)
  rw [← den_eq h z] at hc
  simp only [map_div₀, Complex.conj_ofReal]
  simp only [star_add, star_mul, Complex.star_def] at hc
  simp only [Complex.conj_ofReal] at hc
  field_simp
  linear_combination hc

private lemma fst_mul (g h : Matrix.GeneralLinearGroup (Fin 2) ℂ) (z : H3) :
    (action g (action h z)).1 = (action (g*h) z).1 := by
  have hd : (actionDenominator h z : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (actionDenominator_pos h z)
  have hg : (actionDenominator g (action h z) : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (actionDenominator_pos g (action h z))
  rw [fst_eq g, ← den_eq g, num, fst_eq h, height_sq, fst_eq (g*h)]
  rw [← den_eq h, ← den_eq (g*h), ← den_mul g h z]
  simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.det_fin_two, star_add, star_mul, Complex.star_def]
  simp only [map_div₀, Complex.conj_ofReal]
  have hc := num_comp (h 0 0) (h 0 1) (h 1 0) (h 1 1)
    (g 0 0) (g 0 1) (g 1 0) (g 1 1) z.1 (height z ^ 2)
  rw [← den_eq h z] at hc
  simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal] at hc
  simp only [num, star_add, star_mul, star_star, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_conj] at hc ⊢
  field_simp
  linear_combination hc

theorem action_laws (g h : Matrix.GeneralLinearGroup (Fin 2) ℂ) (z : H3) :
    action 1 z = z ∧ action (g * h) z = action g (action h z) := by
  constructor
  · apply Prod.ext
    · simp [action, actionDenominator]
    · simp [action, actionDenominator, height]
  · apply Prod.ext
    · exact (fst_mul g h z).symm
    · apply Real.exp_injective
      change height (action (g*h) z) = height (action g (action h z))
      have hd : actionDenominator h z ≠ 0 := ne_of_gt (actionDenominator_pos h z)
      have hg : actionDenominator g (action h z) ≠ 0 :=
        ne_of_gt (actionDenominator_pos g (action h z))
      have hm : actionDenominator g (action h z) * actionDenominator h z =
          actionDenominator (g*h) z := by exact_mod_cast den_mul g h z
      rw [action_height (g*h), action_height g]
      change ‖((g*h) : Matrix.GeneralLinearGroup (Fin 2) ℂ).val.det‖ * height z /
          actionDenominator (g*h) z =
        ‖g.val.det‖ * height (action h z) / actionDenominator g (action h z)
      rw [action_height h]
      change ‖((g*h) : Matrix.GeneralLinearGroup (Fin 2) ℂ).val.det‖ * height z /
          actionDenominator (g*h) z =
        ‖g.val.det‖ * (‖h.val.det‖ * height z / actionDenominator h z) /
          actionDenominator g (action h z)
      rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul, norm_mul, ← hm]
      field_simp

theorem scalar_action (a : ℂˣ) (z : H3) :
    action (Matrix.GeneralLinearGroup.scalar (Fin 2) a) z = z := by
  have ha : ‖(a : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr a.ne_zero
  have hac : ((‖(a : ℂ)‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 ha
  have hc : (a : ℂ) * star (a : ℂ) = (‖(a : ℂ)‖ ^ 2 : ℝ) := by
    simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj (a : ℂ)
  apply Prod.ext
  · simp only [action, actionDenominator, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply, Matrix.diagonal_apply, Fin.reduceEq, if_true, if_false,
      zero_mul, zero_add, norm_zero, zero_pow, mul_zero, add_zero, star_zero]
    norm_num only [OfNat.ofNat_ne_zero, zero_pow, zero_mul, add_zero]
    rw [show (a : ℂ) * z.1 * star (a : ℂ) =
      z.1 * ((‖(a : ℂ)‖ ^ 2 : ℝ) : ℂ) by rw [← hc]; ring]
    exact mul_div_cancel_right₀ _ hac
  · simp only [action, actionDenominator, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply, Matrix.diagonal_apply, Fin.reduceEq, if_true, if_false,
      zero_mul, zero_add, norm_zero, zero_pow, mul_zero, add_zero, star_zero,
      Matrix.det_fin_two, norm_mul, sub_zero]
    norm_num only [OfNat.ofNat_ne_zero, zero_pow, zero_mul, add_zero]
    rw [show ‖(a : ℂ)‖ * ‖(a : ℂ)‖ = ‖(a : ℂ)‖ ^ 2 by ring,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 ha)]
    exact Real.log_exp _

private lemma actionDenominator_contDiff (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    ContDiff ℝ ⊤ (actionDenominator g) := by
  unfold actionDenominator height
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  change ContDiff ℝ ⊤ (fun z : H3 =>
    Complex.reCLM (g 1 0 * z.1 + g 1 1) * Complex.reCLM (g 1 0 * z.1 + g 1 1) +
    Complex.imCLM (g 1 0 * z.1 + g 1 1) * Complex.imCLM (g 1 0 * z.1 + g 1 1) +
    _)
  fun_prop

 lemma action_contDiff (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    ContDiff ℝ ⊤ (action g) := by
  have hd := actionDenominator_contDiff g
  unfold action
  apply ContDiff.prodMk
  · simp only [div_eq_mul_inv]
    apply ContDiff.mul
    · unfold height
      change ContDiff ℝ ⊤ (fun x : H3 =>
        (g 0 0 * x.1 + g 0 1) * Complex.conjCLE (g 1 0 * x.1 + g 1 1) +
        g 0 0 * star (g 1 0) * Complex.ofRealCLM (Real.exp x.2 ^ 2))
      fun_prop
    · simpa only [Function.comp_def, Pi.inv_apply, Complex.ofRealCLM_apply,
        Complex.ofReal_inv] using
        Complex.ofRealCLM.contDiff.comp
          (hd.inv (fun z => ne_of_gt (actionDenominator_pos g z)))
  · apply ContDiff.log
    · apply ContDiff.div
      · unfold height
        fun_prop
      · exact hd
      · intro z
        exact ne_of_gt (actionDenominator_pos g z)
    · intro z
      exact ne_of_gt (div_pos (mul_pos (norm_pos_iff.mpr g.det_ne_zero)
        (Real.exp_pos _)) (actionDenominator_pos g z))

theorem productAction_contDiff (d : ℕ) (g : Fin d → Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    ContDiff ℝ ⊤ (productAction d g) := by
  apply contDiff_pi.mpr
  intro i
  exact (action_contDiff (g i)).comp (contDiff_apply ℝ (fun _ : Fin d => H3) i)

end

end DedekindZetaZeroFree.KPArch

section

namespace DedekindZetaZeroFree.KPArch

noncomputable section
open scoped Matrix
open MeasureTheory

def metric (d : ℕ) (z v : Space d) : ℝ :=
  ∑ i, ((height (z i))⁻¹ ^ 2 * ‖(v i).1‖ ^ 2 + (v i).2 ^ 2)

def volumeDensity (d : ℕ) (z : Space d) : ℝ :=
  ∏ i, (height (z i))⁻¹ ^ 2

def hyperbolicVolume (d : ℕ) : Measure (Space d) :=
  volume.withDensity (fun z => ENNReal.ofReal (volumeDensity d z))

abbrev SplitSpace (d : ℕ) := (Fin (d + 1) → ℂ) × ℝ × (Fin d → ℝ)

def shape (d : ℕ) (b : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  Fin.snoc b (-∑ i, b i)

def splitCoordinates (d : ℕ) (p : SplitSpace d) : Space (d + 1) :=
  fun i => (p.1 i, p.2.1 + shape d p.2.2 i)

theorem complex_places_of_primitive_twelfth_root (F : Type) [Field F]
    [NumberField F] (ζ12 : F) (hζ12 : IsPrimitiveRoot ζ12 12) :
    NumberField.InfinitePlace.nrRealPlaces F = 0 ∧
      NumberField.InfinitePlace.nrComplexPlaces F = Module.finrank ℚ F / 2 ∧
      0 < NumberField.InfinitePlace.nrComplexPlaces F := by
  have hr := NumberField.InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt
    (by norm_num : 2 < 12) hζ12
  have hn := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank F
  have hp := Module.finrank_pos (R := ℚ) (M := F)
  refine ⟨hr, ?_, ?_⟩
  · omega
  · omega

private def norm2 (a : ℂ) : ℂ := a*star a
private def N (a b c d x : ℂ) (Y : ℝ) : ℂ :=
  (a*x+b)*star (c*x+d)+a*star c*(Y:ℂ)
private def D (c d x : ℂ) (Y : ℝ) : ℂ :=
  norm2 (c*x+d)+norm2 c*(Y:ℂ)
private def dN (a b c d x v : ℂ) (Y w : ℝ) : ℂ :=
  a*v*star (c*x+d)+(a*x+b)*star (c*v)+a*star c*(2*(Y:ℂ)*(w:ℂ))
private def dD (c d x v : ℂ) (Y w : ℝ) : ℂ :=
  c*v*star (c*x+d)+(c*x+d)*star (c*v)+c*star c*(2*(Y:ℂ)*(w:ℂ))
private lemma metric_alg (a b c d x v : ℂ) (Y w : ℝ) :
    norm2 (dN a b c d x v Y w * D c d x Y - N a b c d x Y*dD c d x v Y w) +
      norm2 (a*d-b*c)*(Y:ℂ)*((w:ℂ)*D c d x Y-dD c d x v Y w)^2 =
      norm2 (a*d-b*c)*D c d x Y^2*(norm2 v+(Y:ℂ)*(w:ℂ)^2) := by
  simp only [norm2, N, D, dN, dD, star_mul, star_add, star_sub, star_star,
    Complex.star_def, Complex.conj_ofReal]
  simp only [map_sub, map_mul, map_add, map_ofNat, Complex.conj_conj]
  ring

private def path (z v : H3) (t : ℝ) : H3 := z + t • v
private lemma path_deriv (z v : H3) : HasDerivAt (path z v) v 0 := by
  exact ((hasDerivAt_id (0:ℝ)).smul_const v).const_add z |>.congr_deriv (by simp)
private lemma norm2_cast (a : ℂ) : norm2 a = (‖a‖^2 : ℝ) := by
  simpa [norm2, Complex.normSq_eq_norm_sq] using Complex.mul_conj a
private lemma D_cast (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) (z : H3) :
    D (g 1 0) (g 1 1) z.1 (height z ^ 2) = (actionDenominator g z : ℂ) := by
  simp [D, norm2_cast, actionDenominator]
private lemma dD_real (c d x v : ℂ) (Y w : ℝ) :
    (Complex.re (dD c d x v Y w) : ℂ) = dD c d x v Y w := by
  apply Complex.ext <;> simp [dD, Complex.mul_re, Complex.mul_im, Complex.star_def] <;> ring
private lemma path_x (z v : H3) : HasDerivAt (fun t => (path z v t).1) v.1 0 :=
  (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt _ (path_deriv z v)
private lemma path_u (z v : H3) : HasDerivAt (fun t => (path z v t).2) v.2 0 :=
  (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt _ (path_deriv z v)
private lemma path_Y (z v : H3) :
    HasDerivAt (fun t => height (path z v t)^2) (2 * height z^2 * v.2) 0 := by
  convert ((path_u z v).exp.pow 2) using 1
  · rfl
  · simp [path, height]
    ring
private lemma path_N (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) (z v : H3) :
    HasDerivAt (fun t => N (g 0 0) (g 0 1) (g 1 0) (g 1 1) (path z v t).1
      (height (path z v t)^2))
      (dN (g 0 0) (g 0 1) (g 1 0) (g 1 1) z.1 v.1 (height z^2) v.2) 0 := by
  have hx := path_x z v
  have hy := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _ (path_Y z v)
  have hc := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _
    ((hx.const_mul (g 1 0)).add_const (g 1 1))
  convert (((hx.const_mul (g 0 0)).add_const (g 0 1)).mul hc).add
    (hy.const_mul (g 0 0 * star (g 1 0))) using 1
  · rfl
  · simp [N, dN, path, Complex.star_def]
private lemma path_D (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) (z v : H3) :
    HasDerivAt (fun t => D (g 1 0) (g 1 1) (path z v t).1 (height (path z v t)^2))
      (dD (g 1 0) (g 1 1) z.1 v.1 (height z^2) v.2) 0 := by
  have hx := (path_x z v).const_mul (g 1 0) |>.add_const (g 1 1)
  have hy := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _ (path_Y z v)
  have hc := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ hx
  convert (hx.mul hc).add (hy.const_mul (g 1 0 * star (g 1 0))) using 1
  · rfl
  · simp [D, norm2, dD, path, Complex.star_def]
private lemma path_R (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) (z v : H3) :
    HasDerivAt (fun t => actionDenominator g (path z v t))
      (Complex.re (dD (g 1 0) (g 1 1) z.1 v.1 (height z^2) v.2)) 0 := by
  simpa only [Function.comp_def, Complex.reCLM_apply, D_cast, Complex.ofReal_re] using
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ (path_D g z v)
private def diffX (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) (z v : H3) : ℂ :=
  (dN (g 0 0) (g 0 1) (g 1 0) (g 1 1) z.1 v.1 (height z^2) v.2 *
      (actionDenominator g z : ℂ) -
    N (g 0 0) (g 0 1) (g 1 0) (g 1 1) z.1 (height z^2) *
      dD (g 1 0) (g 1 1) z.1 v.1 (height z^2) v.2) /
      (actionDenominator g z : ℂ)^2
private def diffU (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) (z v : H3) : ℝ :=
  v.2 - Complex.re (dD (g 1 0) (g 1 1) z.1 v.1 (height z^2) v.2) / actionDenominator g z
private lemma path_action (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) (z v : H3) :
    HasDerivAt (fun t => action g (path z v t)) (diffX g z v, diffU g z v) 0 := by
  have hr := path_R g z v
  have hy := (path_u z v).exp
  have hn : actionDenominator g z ≠ 0 := ne_of_gt (actionDenominator_pos g z)
  have hc : (actionDenominator g z : ℂ) ≠ 0 := by exact_mod_cast hn
  have hdet : ‖(g : Matrix (Fin 2) (Fin 2) ℂ).det‖ ≠ 0 := norm_ne_zero_iff.mpr g.det_ne_zero
  have hx := (path_N g z v).div (path_D g z v) (by simpa [path, D_cast] using hc)
  have hu := ((hy.const_mul ‖(g : Matrix (Fin 2) (Fin 2) ℂ).det‖).div hr
    (by simpa [path] using hn)).log (by
      simpa [path, height] using
        div_ne_zero (mul_ne_zero hdet (ne_of_gt (Real.exp_pos z.2))) hn)
  convert hx.prodMk hu using 1
  · funext t
    apply Prod.ext
    · simp [action, N, D_cast]
    · rfl
  · apply Prod.ext
    · simp [diffX, path, D_cast]
    · simp only [diffU, path, zero_smul, add_zero, height, Real.exp_pos,
        Pi.div_apply, ne_eq, Real.exp_ne_zero, not_false_eq_true, mul_one, Prod.snd_add,
        Prod.snd_smul, Prod.snd_zero]
      field_simp
private lemma action_diff (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) (z v : H3)
    (hg : DifferentiableAt ℝ (action g) z) :
    fderiv ℝ (action g) z v = (diffX g z v, diffU g z v) := by
  have hp := path_deriv z v
  have hg' : HasFDerivAt (action g) (fderiv ℝ (action g) z) (path z v 0) := by
    simpa [path] using hg.hasFDerivAt
  have hcomp := hg'.comp_hasDerivAt 0 hp
  have h := (path_action g z v).deriv.symm.trans hcomp.deriv
  simpa [Function.comp_def, path] using h.symm
private lemma rankOne_metric (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) (z v : H3) :
    (height (action g z))⁻¹ ^ 2 * ‖diffX g z v‖^2 + (diffU g z v)^2 =
      (height z)⁻¹ ^ 2 * ‖v.1‖^2 + v.2^2 := by
  have hy : height z ≠ 0 := ne_of_gt (Real.exp_pos _)
  have hdet : ‖(g : Matrix (Fin 2) (Fin 2) ℂ).det‖ ≠ 0 := norm_ne_zero_iff.mpr g.det_ne_zero
  have hd : actionDenominator g z ≠ 0 := ne_of_gt (actionDenominator_pos g z)
  have hyc : (height z : ℂ) ≠ 0 := by exact_mod_cast hy
  have hdc : (actionDenominator g z : ℂ) ≠ 0 := by exact_mod_cast hd
  have hdetc : (‖(g : Matrix (Fin 2) (Fin 2) ℂ).det‖ : ℂ) ≠ 0 := by exact_mod_cast hdet
  have h := metric_alg (g 0 0) (g 0 1) (g 1 0) (g 1 1) z.1 v.1 (height z^2) v.2
  rw [D_cast] at h
  have ht : norm2 (g 0 0*g 1 1-g 0 1*g 1 0) =
      (‖(g : Matrix (Fin 2) (Fin 2) ℂ).det‖ : ℂ)^2 := by
    rw [norm2_cast, Matrix.det_fin_two, Complex.ofReal_pow]
  rw [ht, Complex.ofReal_pow] at h
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_inv]
  rw [← Complex.ofReal_pow ‖diffX g z v‖, ← Complex.ofReal_pow ‖v.1‖,
    ← norm2_cast, ← norm2_cast]
  rw [action_height]
  change (↑(‖(g : Matrix (Fin 2) (Fin 2) ℂ).det‖ * height z / actionDenominator g z) : ℂ)⁻¹ ^ 2 * _ + _ = _
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_inv]
  unfold diffX diffU
  simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_pow,
    dD_real, norm2, star_div, star_sub, star_mul, Complex.star_def,
    Complex.conj_ofReal, map_pow]
  simp only [norm2, star_mul, Complex.star_def] at h
  simp only [map_div₀, map_pow, Complex.conj_ofReal]
  field_simp
  simp only [map_sub, map_mul, Complex.conj_ofReal] at h ⊢
  linear_combination h

theorem metric_invariant (d : ℕ) (g : Fin d → Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (z v : Space d) :
    metric d (productAction d g z) (fderiv ℝ (productAction d g) z v) =
      metric d z v := by
  have ha (i : Fin d) : DifferentiableAt ℝ (action (g i)) (z i) :=
    (action_contDiff (g i)).differentiable (by simp) (z i)
  have hp : fderiv ℝ (productAction d g) z =
      ContinuousLinearMap.pi (fun i =>
        (fderiv ℝ (action (g i)) (z i)).comp (ContinuousLinearMap.proj i)) := by
    unfold productAction
    change fderiv ℝ (fun z : Space d => fun i => (action (g i) ∘ (fun z : Space d => z i)) z) z = _
    rw [fderiv_pi (fun i => (ha i).comp z (differentiableAt_apply i z))]
    congr 1
    funext i
    rw [fderiv_comp z (ha i) (differentiableAt_apply i z)]
    congr 1
    change fderiv ℝ (ContinuousLinearMap.proj i : Space d →L[ℝ] H3) z = _
    exact (ContinuousLinearMap.proj i : Space d →L[ℝ] H3).hasFDerivAt.fderiv
  unfold metric
  rw [hp]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, action_diff (g i) (z i) (v i) (ha i)]
  exact rankOne_metric (g i) (z i) (v i)

private abbrev Idx (d : ℕ) := (i : Fin d) × (Fin 2 ⊕ Unit)
private def B (d : ℕ) : Module.Basis (Idx d) ℝ (Space d) :=
  Pi.basis (fun _ => Complex.basisOneI.prod (Module.Basis.singleton Unit ℝ))
private def weights (d : ℕ) (z : Space d) (i : Idx d) : ℝ :=
  match i.2 with
  | Sum.inl _ => (height (z i.1))⁻¹ ^ 2
  | Sum.inr _ => 1
private def Q (d : ℕ) (z : Space d) : QuadraticForm ℝ (Space d) :=
  (QuadraticMap.weightedSumSquares ℝ (weights d z)).comp (B d).equivFun.toLinearMap
private lemma Q_eq (d : ℕ) (z v : Space d) : Q d z v = metric d z v := by
  simp only [Q, QuadraticMap.comp_apply, LinearEquiv.coe_coe,
    Module.Basis.equivFun_apply, QuadraticMap.weightedSumSquares_apply,
    Fintype.sum_sigma, Fintype.sum_sum_type, Fin.sum_univ_two, Fintype.sum_unique,
    weights, B, Pi.basis_repr, Module.Basis.prod_repr_inl, Module.Basis.prod_repr_inr,
    Complex.coe_basisOneI_repr, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Module.Basis.singleton_repr, smul_eq_mul, one_mul, metric]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring
private lemma w_discr {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) :
    QuadraticForm.discr' (QuadraticMap.weightedSumSquares ℝ w) = ∏ i, w i := by
  have hm : QuadraticForm.toMatrix' (QuadraticMap.weightedSumSquares ℝ w) = Matrix.diagonal w := by
    ext i j
    simp only [QuadraticForm.toMatrix', LinearMap.toMatrix₂'_apply,
      QuadraticMap.associated_apply, QuadraticMap.weightedSumSquares_apply,
      Pi.add_apply, smul_eq_mul]
    have hsum : (∑ x, w x * (((Pi.single i 1 : ι → ℝ) x + (Pi.single j 1 : ι → ℝ) x) *
        ((Pi.single i 1 : ι → ℝ) x + (Pi.single j 1 : ι → ℝ) x))) =
        w i + w j + (if i = j then 2 * w i else 0) := by
      simp_rw [add_mul, mul_add, Finset.sum_add_distrib]
      simp [Pi.single_apply, Finset.sum_ite_irrel, mul_ite, ite_mul]
      split_ifs <;> simp_all <;> ring
    rw [hsum, invOf_smul_eq_iff, two_smul]
    simp [Pi.single_apply, Matrix.diagonal_apply]
    split_ifs <;> ring
  rw [QuadraticForm.discr', hm, Matrix.det_diagonal]
private lemma Q_discr (d : ℕ) (z : Space d) :
    (Q d z).discr (B d) = volumeDensity d z ^ 2 := by
  have hm : (Q d z).toMatrix (B d) =
      QuadraticForm.toMatrix' (QuadraticMap.weightedSumSquares ℝ (weights d z)) := by
    ext i j
    simp [Q, QuadraticForm.toMatrix, QuadraticForm.toMatrix',
      LinearMap.toMatrix₂_apply, LinearMap.toMatrix₂'_apply,
      QuadraticMap.associated_comp]
    congr 2 <;> ext k <;> simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
  rw [QuadraticForm.discr, hm, ← QuadraticForm.discr', w_discr]
  simp only [Fintype.prod_sigma, Fintype.prod_sum_type, Fin.prod_univ_two,
    Fintype.prod_unique, weights, mul_one, volumeDensity, ← Finset.prod_mul_distrib]
  simp only [← pow_two, Finset.prod_pow, ← pow_mul]
private lemma density_pos (d : ℕ) (z : Space d) : 0 < volumeDensity d z := by
  unfold volumeDensity
  apply Finset.prod_pos
  intro i _
  exact sq_pos_of_pos (inv_pos.mpr (Real.exp_pos _))
private lemma jacobian_metric (d : ℕ) (f : Space d → Space d) (z : Space d)
    (hm : ∀ v, metric d (f z) (fderiv ℝ f z v) = metric d z v) :
    |(fderiv ℝ f z).det| * volumeDensity d (f z) = volumeDensity d z := by
  have hq : (Q d (f z)).comp (fderiv ℝ f z).toLinearMap = Q d z := by
    ext v
    simpa only [QuadraticMap.comp_apply, ContinuousLinearMap.coe_coe, Q_eq] using hm v
  have hh := QuadraticForm.discr_comp (b := B d) (B d) (Q d (f z)) (fderiv ℝ f z).toLinearMap
  rw [hq, Q_discr, Q_discr, LinearMap.det_toMatrix] at hh
  change volumeDensity d z ^ 2 =
    (fderiv ℝ f z).det * (fderiv ℝ f z).det * volumeDensity d (f z) ^ 2 at hh
  have ha : (|(fderiv ℝ f z).det| * volumeDensity d (f z)) ^ 2 = volumeDensity d z ^ 2 := by
    rw [mul_pow, sq_abs]
    nlinarith [hh]
  exact (sq_eq_sq₀ (mul_nonneg (abs_nonneg _) (le_of_lt (density_pos d (f z))))
    (le_of_lt (density_pos d z))).mp ha
private lemma action_inv (g : Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    Function.LeftInverse (action g⁻¹) (action g) := by
  intro z
  rw [← (action_laws g⁻¹ g z).2, inv_mul_cancel, (action_laws g g z).1]
private lemma product_bij (d : ℕ) (g : Fin d → Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    Function.Bijective (productAction d g) := by
  have h : Function.LeftInverse (productAction d (fun i => (g i)⁻¹)) (productAction d g) := by
    intro z
    funext i
    exact action_inv (g i) (z i)
  have h' : Function.RightInverse (productAction d (fun i => (g i)⁻¹)) (productAction d g) := by
    intro z
    funext i
    simpa only [productAction, inv_inv] using action_inv ((g i)⁻¹) (z i)
  exact ⟨h.injective, h'.surjective⟩
theorem hyperbolicVolume_invariant (d : ℕ) (g : Fin d → Matrix.GeneralLinearGroup (Fin 2) ℂ) :
    Measure.map (productAction d g) (hyperbolicVolume d) = hyperbolicVolume d := by
  letI : (volume : Measure H3).IsAddHaarMeasure := by
    change ((volume : Measure ℂ).prod (volume : Measure ℝ)).IsAddHaarMeasure
    infer_instance
  letI : (volume : Measure (Space d)).IsAddHaarMeasure := by
    change (Measure.pi (fun _ : Fin d => (volume : Measure H3))).IsAddHaarMeasure
    exact MeasureTheory.Measure.pi.isAddHaarMeasure _
  have hc := (productAction_contDiff d g).continuous
  have hb := product_bij d g
  have hd : ∀ z, DifferentiableAt ℝ (productAction d g) z :=
    fun z => (productAction_contDiff d g).differentiable (by simp) z
  have hj (z : Space d) := jacobian_metric d (productAction d g) z (metric_invariant d g z)
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hc.measurable hs]
  unfold hyperbolicVolume
  rw [withDensity_apply _ (hc.measurable hs), withDensity_apply _ hs]
  have hi : productAction d g '' (productAction d g ⁻¹' s) = s :=
    Set.image_preimage_eq s hb.surjective
  conv_rhs => rw [← hi]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure (Space d)) (hc.measurable hs)
    (fun z _ => (hd z).hasFDerivAt.hasFDerivWithinAt) hb.injective.injOn]
  apply setLIntegral_congr_fun (hc.measurable hs)
  intro z _
  dsimp only
  rw [← ENNReal.ofReal_mul (abs_nonneg _), hj]

theorem volumeDensity_split (d : ℕ) (p : SplitSpace d) :
    volumeDensity (d + 1) (splitCoordinates d p) =
      Real.exp (-2 * (d + 1 : ℝ) * p.2.1) := by
  have hs : ∑ i, shape d p.2.2 i = 0 := by
    simp [shape, Fin.sum_univ_succAbove, Fin.sum_univ_castSucc]
  have he (u : ℝ) : (Real.exp u)⁻¹ ^ 2 = Real.exp (-2 * u) := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul]
    congr 1
    ring
  simp only [volumeDensity, height, splitCoordinates, he]
  rw [← Real.exp_sum]
  congr 1
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, hs, mul_zero,
    add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

private def shearB (d : ℕ) (p : ℝ × (Fin d → ℝ)) : ℝ × (Fin d → ℝ) :=
  (p.1, fun i => p.2 i + p.1)
private lemma shearB_mp (d : ℕ) : MeasurePreserving (shearB d) := by
  change MeasurePreserving (fun p : ℝ × (Fin d → ℝ) => (id p.1, fun i => p.2 i + p.1))
    (volume.prod volume) (volume.prod volume)
  apply MeasurePreserving.skew_product (MeasurePreserving.id (volume : Measure ℝ))
    (g := fun (t : ℝ) (b : Fin d → ℝ) => fun i => b i + t)
  ·
    fun_prop
  · filter_upwards [] with t
    exact (measurePreserving_add_right (volume : Measure (Fin d → ℝ)) (fun _ => t)).map_eq
private def shearT (d : ℕ) (p : ℝ × (Fin d → ℝ)) : ℝ × (Fin d → ℝ) :=
  (p.1 - ∑ i, p.2 i, p.2)
private lemma shearT_mp (d : ℕ) : MeasurePreserving (shearT d) := by
  have h := MeasurePreserving.skew_product (MeasurePreserving.id (volume : Measure (Fin d → ℝ)))
    (g := fun b t => t + (-∑ i, b i)) (by fun_prop)
    (Filter.Eventually.of_forall (fun b => (measurePreserving_add_right volume (-∑ i, b i)).map_eq))
  change MeasurePreserving (fun p : ℝ × (Fin d → ℝ) => (p.1 - ∑ i, p.2 i, p.2))
    (volume.prod volume) (volume.prod volume)
  simpa only [Function.comp_def, sub_eq_add_neg, Prod.swap_prod_mk,
    Prod.fst_swap, Prod.snd_swap, id_eq] using
    (Measure.measurePreserving_swap (μ := volume) (ν := volume)).comp
      (h.comp (Measure.measurePreserving_swap (μ := volume) (ν := volume)))
private lemma scaleT_mp (d : ℕ) : MeasurePreserving
    (fun p : ℝ × (Fin d → ℝ) => ((d+1 : ℝ)*p.1, p.2))
    (ENNReal.ofReal (d+1 : ℝ) • volume) volume := by
  have hn : (d+1 : ℝ) ≠ 0 := by positivity
  have h : MeasurePreserving (fun t : ℝ => (d+1 : ℝ)*t)
      (ENNReal.ofReal (d+1 : ℝ) • volume) volume := by
    constructor
    · fun_prop
    · rw [Measure.map_smul _ (by fun_prop)]
      simpa [abs_of_pos (show 0 < (d+1 : ℝ) by positivity)] using Real.smul_map_volume_mul_left hn
  have hh := h.prod (MeasurePreserving.id (volume : Measure (Fin d → ℝ)))
  change MeasurePreserving (Prod.map (fun t : ℝ => (d+1 : ℝ)*t) id)
    (ENNReal.ofReal (d+1 : ℝ) • volume.prod volume) (volume.prod volume)
  simpa only [Measure.prod_smul_left] using hh

private lemma shape_mp (d : ℕ) : MeasurePreserving
    (fun p : ℝ × (Fin d → ℝ) => fun i => p.1 + shape d p.2 i)
    (ENNReal.ofReal (d+1 : ℝ) • volume) volume := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) (Fin.last d)
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => ℝ) (Fin.last d)).symm
  have hh := he.comp ((shearT_mp d).comp ((scaleT_mp d).comp
    ((shearB_mp d).smul_measure (ENNReal.ofReal (d+1 : ℝ)))))
  convert hh using 1
  funext p i
  simp only [Function.comp_def, shearB, shearT, Prod.map_apply, id_eq]
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [shape, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.insertNth,
      Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  · simp [shape, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.insertNth,
      add_comm]
private lemma split_mp (d : ℕ) : MeasurePreserving (splitCoordinates d)
    (ENNReal.ofReal (d+1 : ℝ) • volume) volume := by
  have hh := (MeasurePreserving.id (volume : Measure (Fin (d+1) → ℂ))).prod (shape_mp d)
  have he := (volume_measurePreserving_arrowProdEquivProdArrow ℂ ℝ (Fin (d+1))).symm
  have hc := he.comp hh
  change MeasurePreserving (splitCoordinates d)
    (ENNReal.ofReal (d+1 : ℝ) • volume.prod volume) volume
  rw [Measure.prod_smul_right] at hc
  convert hc using 1
  funext p i
  rfl

private lemma weighted_map {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {f : A → B} (hf : MeasurePreserving f μ ν)
    (ρ : B → ENNReal) (hρ : Measurable ρ) :
    Measure.map f (μ.withDensity (ρ ∘ f)) = ν.withDensity ρ := by
  ext s hs
  rw [Measure.map_apply hf.measurable hs, withDensity_apply _ (hf.measurable hs),
    withDensity_apply _ hs]
  rw [← hf.map_eq]
  rw [← lintegral_indicator (hf.measurable hs), ← lintegral_indicator hs,
    lintegral_map (hρ.indicator hs) hf.measurable]
  congr 1

theorem hyperbolicVolume_split (d : ℕ) :
    Measure.map (splitCoordinates d)
      (volume.withDensity (fun p : SplitSpace d =>
        ENNReal.ofReal ((d + 1 : ℝ) * Real.exp (-2 * (d + 1 : ℝ) * p.2.1)))) =
      hyperbolicVolume (d + 1) := by
  have hr : Measurable (fun z : Space (d+1) => ENNReal.ofReal (volumeDensity (d+1) z)) := by
    unfold volumeDensity height
    fun_prop
  have h := weighted_map (split_mp d) _ hr
  unfold hyperbolicVolume
  rw [← h]
  congr 1
  rw [withDensity_smul_measure]
  rw [← withDensity_smul _ (hr.comp (split_mp d).measurable)]
  congr 1
  ext p
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_def, volumeDensity_split]
  rw [ENNReal.ofReal_mul (by positivity)]

end
end DedekindZetaZeroFree.KPArch

end

end

-- Begin source: DedekindZetaZeroFree.Geometry.Hyperbolic.Cotangent.LogarithmicCoframe
section







noncomputable section

open scoped ContDiff

namespace DedekindZetaZeroFree.CotangentLogCoframe

abbrev Index (d : ℕ) := Fin d × Fin 3

abbrev RealCoefficients (d : ℕ) := EuclideanSpace ℝ (Index d)

abbrev ComplexCoefficients (d : ℕ) := EuclideanSpace ℂ (Index d)

def C (d : ℕ) (p : HyperbolicChart.Space d) :
    HyperbolicChart.Space d ≃L[ℝ] RealCoefficients d :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun u => WithLp.toLp 2 (fun ik =>
        ![u (ik.1, 2), Real.exp (-p (ik.1, 2)) * u (ik.1, 0),
          Real.exp (-p (ik.1, 2)) * u (ik.1, 1)] ik.2)
      invFun := fun v => WithLp.toLp 2 (fun ik =>
        ![Real.exp (p (ik.1, 2)) * v (ik.1, 1),
          Real.exp (p (ik.1, 2)) * v (ik.1, 2), v (ik.1, 0)] ik.2)
      map_add' := by
        intro u w
        ext ik
        obtain ⟨i, k⟩ := ik
        fin_cases k <;> simp [mul_add]
      map_smul' := by
        intro a u
        ext ik
        obtain ⟨i, k⟩ := ik
        fin_cases k <;> simp [mul_assoc, mul_comm, mul_left_comm]
      left_inv := by
        intro v
        ext ik
        obtain ⟨i, k⟩ := ik
        fin_cases k <;> simp [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
          one_mul]
      right_inv := by
        intro u
        ext ik
        obtain ⟨i, k⟩ := ik
        fin_cases k <;> simp [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
          one_mul] }

def H (d : ℕ) (p : HyperbolicChart.Space d) :
    RealCoefficients d ≃L[ℝ] HyperbolicChart.Space d :=
  (C d p).symm

theorem C_apply (d : ℕ) (p u : HyperbolicChart.Space d) (i : Fin d) :
    (C d p u) (i, 0) = u (i, 2) ∧
    (C d p u) (i, 1) = Real.exp (-p (i, 2)) * u (i, 0) ∧
    (C d p u) (i, 2) = Real.exp (-p (i, 2)) * u (i, 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [C]

theorem H_apply (d : ℕ) (p : HyperbolicChart.Space d)
    (v : RealCoefficients d) (i : Fin d) :
    (H d p v) (i, 0) = Real.exp (p (i, 2)) * v (i, 1) ∧
    (H d p v) (i, 1) = Real.exp (p (i, 2)) * v (i, 2) ∧
    (H d p v) (i, 2) = v (i, 0) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [H, C]

theorem contDiff_C (d : ℕ) :
    ContDiff ℝ ∞ (fun p : HyperbolicChart.Space d =>
      (C d p).toContinuousLinearMap) := by
  rw [contDiff_clm_apply_iff]
  intro u
  rw [show (fun p : HyperbolicChart.Space d => (C d p).toContinuousLinearMap u) =
      fun p => WithLp.toLp 2 (fun ik : Index d =>
        ![u (ik.1, 2), Real.exp (-p (ik.1, 2)) * u (ik.1, 0),
          Real.exp (-p (ik.1, 2)) * u (ik.1, 1)] ik.2) from rfl]
  rw [contDiff_piLp]
  intro ik
  obtain ⟨i, k⟩ := ik
  fin_cases k <;> simp <;> fun_prop

theorem contDiff_H (d : ℕ) :
    ContDiff ℝ ∞ (fun p : HyperbolicChart.Space d =>
      (H d p).toContinuousLinearMap) := by
  rw [contDiff_clm_apply_iff]
  intro v
  rw [show (fun p : HyperbolicChart.Space d => (H d p).toContinuousLinearMap v) =
      fun p => WithLp.toLp 2 (fun ik : Index d =>
        ![Real.exp (p (ik.1, 2)) * v (ik.1, 1),
          Real.exp (p (ik.1, 2)) * v (ik.1, 2), v (ik.1, 0)] ik.2) from rfl]
  rw [contDiff_piLp]
  intro ik
  obtain ⟨i, k⟩ := ik
  fin_cases k <;> simp <;> fun_prop

private lemma exp_mul_exp (t a b : ℝ) :
    (Real.exp (-t) * a) * (Real.exp (-t) * b) = Real.exp (-2 * t) * (a * b) := by
  have h : Real.exp (-t) * Real.exp (-t) = Real.exp (-2 * t) := by
    rw [← Real.exp_add]
    ring_nf
  calc (Real.exp (-t) * a) * (Real.exp (-t) * b)
      = (Real.exp (-t) * Real.exp (-t)) * (a * b) := by ring
    _ = Real.exp (-2 * t) * (a * b) := by rw [h]

theorem inner_C (d : ℕ) (p u w : HyperbolicChart.Space d) :
    inner ℝ (C d p u) (C d p w) = HyperbolicChart.metric d p u w := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, HyperbolicChart.metric]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_three]
  obtain ⟨hu0, hu1, hu2⟩ := C_apply d p u i
  obtain ⟨hw0, hw1, hw2⟩ := C_apply d p w i
  rw [hu0, hu1, hu2, hw0, hw1, hw2]
  simp only [RCLike.inner_apply', Real.ringHom_apply]
  rw [exp_mul_exp, exp_mul_exp]
  ring

def A (d : ℕ) : HyperbolicChart.Space d ≃L[ℝ] KPArch.Space d :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p i =>
        ((p (i, 0) : ℂ) + Complex.I * (p (i, 1) : ℂ), p (i, 2))
      invFun := fun z => WithLp.toLp 2 (fun ik =>
        ![(z ik.1).1.re, (z ik.1).1.im, (z ik.1).2] ik.2)
      map_add' := by
        intro p q
        ext i <;> simp [Complex.ofReal_add] <;> ring
      map_smul' := by
        intro a p
        ext i <;> simp [Complex.ofReal_mul] <;> ring
      left_inv := by
        intro z
        ext ik
        obtain ⟨i, k⟩ := ik
        fin_cases k <;> simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      right_inv := by
        intro z
        ext i
        · simp [Complex.re_add_im, mul_comm Complex.I]
        · simp }

theorem A_apply (d : ℕ) (p : HyperbolicChart.Space d) (i : Fin d) :
    A d p i = ((p (i, 0) : ℂ) + Complex.I * (p (i, 1) : ℂ), p (i, 2)) := by
  rfl

theorem metric_A (d : ℕ) (p u : HyperbolicChart.Space d) :
    KPArch.metric d (A d p) (A d u) = HyperbolicChart.metric d p u u := by
  rw [KPArch.metric, HyperbolicChart.metric]
  apply Finset.sum_congr rfl
  intro i _
  rw [A_apply d p i, A_apply d u i]
  have he : ((Real.exp (p (i, 2)))⁻¹) ^ 2 = Real.exp (-2 * p (i, 2)) := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul]
    congr 1
    ring
  simp only [KPArch.height, he, Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

def j (d : ℕ) : HyperbolicChart.Cotangent d ≃ₗ[ℂ] ComplexCoefficients d where
  toFun W := WithLp.toLp 2 (fun ik => W ik.1 ik.2)
  invFun v := fun i k => v (i, k)
  map_add' := by
    intro U W
    ext ik
    simp
  map_smul' := by
    intro a W
    ext ik
    simp
  left_inv := by
    intro W
    ext i k
    simp
  right_inv := by
    intro v
    ext ik
    simp

theorem j_apply (d : ℕ) (W : HyperbolicChart.Cotangent d)
    (i : Fin d) (k : Fin 3) :
    j d W (i, k) = W i k := by
  rfl

theorem inner_j (d : ℕ) (U W : HyperbolicChart.Cotangent d) :
    inner ℂ (j d U) (j d W) = HyperbolicChart.pairing d U W := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, HyperbolicChart.pairing]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  rw [j_apply, j_apply, RCLike.inner_apply']
  rfl

end DedekindZetaZeroFree.CotangentLogCoframe

end

end

-- Begin source: DedekindZetaZeroFree.Eisenstein.SpectralTheory.GenuineSections.ChartEllipticity
section







noncomputable section
open scoped Classical ENNReal
open MeasureTheory Topology

namespace DedekindZetaZeroFree.KPLocalizedFormGraph

namespace ChartEnergyGeometry
open HyperbolicChart Matrix
open scoped Matrix
 def arch (d : ℕ) (p : Space d) : KPArch.Space d :=
  fun i => (⟨p (i,0), p (i,1)⟩, p (i,2))
 def real (d : ℕ) (p : KPArch.Space d) : Space d :=
  WithLp.toLp 2 (fun ik => ![(p ik.1).1.re, (p ik.1).1.im, (p ik.1).2] ik.2)
 def archL (d : ℕ) : Space d →L[ℝ] KPArch.Space d :=
  LinearMap.toContinuousLinearMap {
    toFun := arch d
    map_add' := by intro x y; ext i <;> simp [arch, Complex.add_re, Complex.add_im]; rfl
    map_smul' := by intro a x; ext i : 1; apply Prod.ext <;> simp [arch, Complex.real_smul]; apply Complex.ext <;> simp }
 def realL (d : ℕ) : KPArch.Space d →L[ℝ] Space d :=
  LinearMap.toContinuousLinearMap {
    toFun := real d
    map_add' := by
      intro x y; ext ⟨i,k⟩; fin_cases k <;> simp [real]
    map_smul' := by
      intro a x; ext ⟨i,k⟩; fin_cases k <;> simp [real, Complex.real_smul] }

private lemma arch_real' (d : ℕ) (x : KPArch.Space d) : arch d (real d x) = x := by
  ext i <;> simp [real, arch]
 def scaleL (d : ℕ) (w : Fin d × Fin 3 → ℝ) : Space d →L[ℝ] Space d :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => WithLp.toLp 2 (fun j => w j * x j)
    map_add' := by intro x y; ext j; simp [mul_add]
    map_smul' := by intro a x; ext j; simp; ring }
private lemma scaleL_apply (d : ℕ) (w : Fin d × Fin 3 → ℝ) (z : Space d) (j) :
    scaleL d w z j = w j * z j := rfl
 def frame (d : ℕ) (x : Space d) : Space d →L[ℝ] Space d :=
  scaleL d (fun j => if j.2 = 2 then 1 else Real.exp (x (j.1, 2)))
 def unframe (d : ℕ) (x : Space d) : Space d →L[ℝ] Space d :=
  scaleL d (fun j => if j.2 = 2 then 1 else (Real.exp (x (j.1, 2)))⁻¹)
private lemma frame_unframe (d : ℕ) (x z : Space d) : frame d x (unframe d x z) = z := by
  ext j
  simp only [frame, unframe, scaleL_apply]
  split_ifs <;> simp [Real.exp_ne_zero, ← mul_assoc]
private lemma metric_frame (d : ℕ) (x z : Space d) :
    KPArch.metric d (arch d x) (arch d (frame d x z)) = ‖z‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  simp only [KPArch.metric, KPArch.height, arch, frame, scaleL_apply,
    Fin.sum_univ_three, Fin.reduceEq, ite_true, ite_false, one_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  field_simp
private lemma sum_norm_basis (d : ℕ) (L : Space d →L[ℝ] ℂ)
    (e : Space d ≃ₗᵢ[ℝ] Space d) :
    (∑ j, ‖L (e (EuclideanSpace.basisFun (Fin d × Fin 3) ℝ j))‖ ^ 2) =
    ∑ j, ‖L (EuclideanSpace.basisFun (Fin d × Fin 3) ℝ j)‖ ^ 2 := by
  simp_rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hr := ((EuclideanSpace.basisFun (Fin d × Fin 3) ℝ).map e).norm_dual
    (Complex.reCLM.comp L)
  have hi := ((EuclideanSpace.basisFun (Fin d × Fin 3) ℝ).map e).norm_dual
    (Complex.imCLM.comp L)
  rw [(EuclideanSpace.basisFun (Fin d × Fin 3) ℝ).norm_dual (Complex.reCLM.comp L)] at hr
  rw [(EuclideanSpace.basisFun (Fin d × Fin 3) ℝ).norm_dual (Complex.imCLM.comp L)] at hi
  simpa only [OrthonormalBasis.map_apply, ContinuousLinearMap.comp_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, pow_two] using congrArg₂ (· + ·) hr.symm hi.symm
private lemma metric_unframe (d : ℕ) (x z : Space d) :
    ‖unframe d x z‖ ^ 2 = KPArch.metric d (arch d x) (arch d z) := by
  rw [← metric_frame d x (unframe d x z), frame_unframe]
theorem transport_sum (d : ℕ) (x y : Space d) (J : Space d →L[ℝ] Space d)
    (hm : ∀ z, KPArch.metric d (arch d y) (arch d (J z)) =
      KPArch.metric d (arch d x) (arch d z)) (L : Space d →L[ℝ] ℂ) :
    (∑ j, ‖L (J (frame d x (EuclideanSpace.basisFun (Fin d × Fin 3) ℝ j)))‖ ^ 2) =
      ∑ j, ‖L (frame d y (EuclideanSpace.basisFun (Fin d × Fin 3) ℝ j))‖ ^ 2 := by
  let E : Space d →ₗᵢ[ℝ] Space d := {
    toLinearMap := ((unframe d y).comp (J.comp (frame d x))).toLinearMap
    norm_map' := by
      intro z
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      change ‖unframe d y (J (frame d x z))‖ ^ 2 = ‖z‖ ^ 2
      rw [metric_unframe, hm, metric_frame] }
  have hh := sum_norm_basis d (L.comp (frame d y)) (E.toLinearIsometryEquiv rfl)
  simpa only [LinearIsometry.toLinearIsometryEquiv_apply, ContinuousLinearMap.comp_apply,
    E, LinearIsometry.coe_mk, ContinuousLinearMap.coe_coe, frame_unframe] using hh
private lemma frame_basis (d : ℕ) (x : Space d) (i : Fin d) (k : Fin 3) :
    frame d x (EuclideanSpace.basisFun (Fin d × Fin 3) ℝ (i,k)) =
      (if k = 2 then 1 else Real.exp (x (i,2))) • coordinateVector d i k := by
  ext j
  simp only [frame, scaleL_apply, EuclideanSpace.basisFun_apply,
    PiLp.single_apply, coordinateVector, PiLp.smul_apply,
    WithLp.ofLp_toLp, smul_eq_mul]
  by_cases h : j = (i,k)
  · subst j; simp
  · simp [h, Ne.symm h]
theorem differential_sum (d : ℕ) (g : Space d → ℂ) (x : Space d) :
    (∑ i, ∑ k, ‖differential d g x i k‖ ^ 2) =
      ∑ j, ‖fderiv ℝ g x (frame d x (EuclideanSpace.basisFun (Fin d × Fin 3) ℝ j))‖ ^ 2 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Fin.sum_univ_three, differential, frame_basis, Fin.reduceEq,
    ite_true, ite_false, one_smul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, coordinateDerivative, map_smul,
    Complex.real_smul, Complex.ofReal_one, one_mul]
  simp
  ring
 def realAction (d : ℕ) (a : Fin d → Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (x : Space d) : Space d := real d (KPArch.productAction d a (arch d x))
private lemma realAction_deriv (d : ℕ) (a : Fin d → Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (x : Space d) :
    HasFDerivAt (realAction d a)
      ((realL d).comp ((fderiv ℝ (KPArch.productAction d a) (arch d x)).comp (archL d))) x := by
  exact (realL d).hasFDerivAt.comp x
    (((KPArch.productAction_contDiff d a).differentiable (by simp) (arch d x)).hasFDerivAt.comp x
      (archL d).hasFDerivAt)
private lemma realAction_metric (d : ℕ) (a : Fin d → Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (x z : Space d) :
    KPArch.metric d (arch d (realAction d a x)) (arch d (fderiv ℝ (realAction d a) x z)) =
      KPArch.metric d (arch d x) (arch d z) := by
  rw [(realAction_deriv d a x).fderiv]
  change KPArch.metric d (arch d (real d _)) (arch d (real d _)) = _
  rw [arch_real', arch_real']
  exact KPArch.metric_invariant d a (arch d x) (arch d z)
theorem differential_invariant (d : ℕ) (a : Fin d → Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (g : Space d → ℂ) (x : Space d) (c : ℂ)
    (hg : DifferentiableAt ℝ g x) (hy : DifferentiableAt ℝ g (realAction d a x))
    (heq : (g ∘ realAction d a) =ᶠ[nhds x] fun z => c * g z) (hc : ‖c‖ = 1) :
    (∑ i, ∑ k, ‖differential d g (realAction d a x) i k‖ ^ 2) =
      ∑ i, ∑ k, ‖differential d g x i k‖ ^ 2 := by
  have hd : (fderiv ℝ g (realAction d a x)).comp (fderiv ℝ (realAction d a) x) =
      c • fderiv ℝ g x := by
    rw [← fderiv_comp x hy (realAction_deriv d a x).differentiableAt]
    rw [Filter.EventuallyEq.fderiv_eq heq]
    exact (hg.hasFDerivAt.const_smul c).fderiv
  rw [differential_sum, differential_sum]
  rw [← transport_sum d x (realAction d a x) (fderiv ℝ (realAction d a) x)
    (realAction_metric d a x) (fderiv ℝ g (realAction d a x))]
  apply Finset.sum_congr rfl
  intro j hj
  have hh := congrArg (fun L : Space d →L[ℝ] ℂ => L
    (frame d x (EuclideanSpace.basisFun (Fin d × Fin 3) ℝ j))) hd
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, norm_mul, hc, one_mul] using congrArg (fun z : ℂ => ‖z‖ ^ 2) hh
theorem gram_inv_bound {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℝ) (hB : Function.Injective B.mulVec) (L : m → ℝ) :
    let G := B.transpose * B
    let η := B.transpose *ᵥ L
    η ⬝ᵥ (G⁻¹ *ᵥ η) ≤ L ⬝ᵥ L := by
  dsimp
  have hp : (B.transpose * B).PosDef := by
    apply Matrix.posDef_iff_dotProduct_mulVec.mpr
    refine ⟨by simpa using Matrix.isHermitian_conjTranspose_mul_self B, ?_⟩
    intro x hx
    have hBx : B *ᵥ x ≠ 0 := by
      intro hh
      exact hx (hB (by simpa using hh))
    have hn : 0 ≤ (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
      simpa using dotProduct_self_star_nonneg (B *ᵥ x)
    have hp : 0 < (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := lt_of_le_of_ne hn
      (Ne.symm (dotProduct_self_eq_zero.not.mpr hBx))
    simpa only [star_trivial, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose] using hp
  let q := (B.transpose * B)⁻¹ *ᵥ (B.transpose *ᵥ L)
  have hq : (B.transpose * B) *ᵥ q = B.transpose *ᵥ L := by
    dsimp [q]
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit), one_mulVec]
  have he : (B.transpose *ᵥ L) ⬝ᵥ q = (B *ᵥ q) ⬝ᵥ (B *ᵥ q) := by
    rw [← hq, ← mulVec_mulVec, dotProduct_comm, dotProduct_mulVec,
      vecMul_transpose]
  have hl : (B.transpose *ᵥ L) ⬝ᵥ q = L ⬝ᵥ (B *ᵥ q) := by
    rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have hn : 0 ≤ (L - B *ᵥ q) ⬝ᵥ (L - B *ᵥ q) := by
    simpa using dotProduct_self_star_nonneg (L - B *ᵥ q)
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (B *ᵥ q) L] at hn
  change (B.transpose *ᵥ L) ⬝ᵥ q ≤ _
  linarith

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
private theorem expand (L : EuclideanSpace ℝ m →L[ℝ] ℝ) (z : EuclideanSpace ℝ m) :
    L z = ∑ k, L (EuclideanSpace.basisFun m ℝ k) * z k := by
  conv_lhs => rw [← (EuclideanSpace.basisFun m ℝ).sum_repr z]
  simp only [map_sum, map_smul, EuclideanSpace.basisFun_repr, smul_eq_mul]
  congr 1
  funext k
  ring
 theorem jacobian_bound (J : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m)
    (hJ : Function.Injective J) (L : EuclideanSpace ℝ m →L[ℝ] ℝ) :
    let B : Matrix m n ℝ := fun k r => J (EuclideanSpace.basisFun n ℝ r) k
    let η := fun r => L (J (EuclideanSpace.basisFun n ℝ r))
    η ⬝ᵥ ((B.transpose * B)⁻¹ *ᵥ η) ≤ ∑ k, (L (EuclideanSpace.basisFun m ℝ k)) ^ 2 := by
  dsimp
  let B : Matrix m n ℝ := fun k r => J (EuclideanSpace.basisFun n ℝ r) k
  have hB (z : n → ℝ) : B *ᵥ z = ⇑(J (WithLp.toLp 2 z)) := by
    ext k
    conv_rhs => rw [← (EuclideanSpace.basisFun n ℝ).sum_repr (WithLp.toLp 2 z)]
    simp [B, mulVec, dotProduct, map_sum, map_smul, mul_comm]
  have hinj : Function.Injective B.mulVec := by
    intro a b hab
    simp only [hB] at hab
    have hh := hJ (WithLp.ofLp_injective 2 hab)
    exact WithLp.toLp_injective 2 hh
  have he : (fun r => L (J (EuclideanSpace.basisFun n ℝ r))) =
      B.transpose *ᵥ (fun k => L (EuclideanSpace.basisFun m ℝ k)) := by
    ext r
    rw [expand L]
    simp only [mulVec, dotProduct, transpose_apply, B]
    apply Finset.sum_congr rfl
    intro k hk
    exact mul_comm _ _
  rw [he]
  simpa only [dotProduct, sq, B] using gram_inv_bound B hinj
    (fun k => L (EuclideanSpace.basisFun m ℝ k))

 theorem pullback_metric (d n : ℕ) (y : Space d)
    (J : EuclideanSpace ℝ (Fin n) →L[ℝ] KPArch.Space d) :
    let T := (unframe d y).comp ((realL d).comp J)
    let B : Matrix (Fin d × Fin 3) (Fin n) ℝ :=
      fun k r => T (EuclideanSpace.basisFun (Fin n) ℝ r) k
    (fun j k => (KPArch.metric d (arch d y) (J (EuclideanSpace.single j 1 + EuclideanSpace.single k 1)) -
      KPArch.metric d (arch d y) (J (EuclideanSpace.single j 1)) -
      KPArch.metric d (arch d y) (J (EuclideanSpace.single k 1))) / 2) = B.transpose * B := by
  dsimp
  ext j k
  have hm (z : KPArch.Space d) : KPArch.metric d (arch d y) z =
      ‖unframe d y (real d z)‖ ^ 2 := by
    rw [metric_unframe, arch_real']
  simp only [hm]
  change (‖(unframe d y) ((realL d) (J (_ + _)))‖ ^ 2 -
    ‖(unframe d y) ((realL d) (J _))‖ ^ 2 -
    ‖(unframe d y) ((realL d) (J _))‖ ^ 2) / 2 = _
  simp only [map_add]
  rw [norm_add_sq_real]
  simp only [mul_apply, transpose_apply, ContinuousLinearMap.comp_apply,
    EuclideanSpace.basisFun_apply]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct]
  change (_ + 2 * (∑ z : Fin d × Fin 3,
    ((unframe d y) ((realL d) (J (EuclideanSpace.single k 1)))) z *
    ((unframe d y) ((realL d) (J (EuclideanSpace.single j 1)))) z) + _ - _ - _) / 2 =
    ∑ z : Fin d × Fin 3,
    ((unframe d y) ((realL d) (J (EuclideanSpace.single j 1)))) z *
    ((unframe d y) ((realL d) (J (EuclideanSpace.single k 1)))) z
  rw [show (∑ z, ((unframe d y) ((realL d) (J (EuclideanSpace.single k 1)))) z *
    ((unframe d y) ((realL d) (J (EuclideanSpace.single j 1)))) z) =
    ∑ z, ((unframe d y) ((realL d) (J (EuclideanSpace.single j 1)))) z *
    ((unframe d y) ((realL d) (J (EuclideanSpace.single k 1)))) z by
      apply Finset.sum_congr rfl; intro z hz; ring]
  ring

end ChartEnergyGeometry

end DedekindZetaZeroFree.KPLocalizedFormGraph

end

end

-- Begin source: DedekindZetaZeroFree.Geometry.Hyperbolic.Archimedean.RealCoordinatesAndVolume
section






noncomputable section
open scoped Classical ENNReal
open MeasureTheory Topology
namespace DedekindZetaZeroFree.KPArchRealCoordinates
variable (d : ℕ)

def coordinates : EuclideanSpace ℝ (Fin (d * 3)) ≃ₜ KPArch.Space d where
  toFun p i :=
    (⟨p (finProdFinEquiv (i, 0)), p (finProdFinEquiv (i, 1))⟩,
      p (finProdFinEquiv (i, 2)))
  invFun z := WithLp.toLp 2 (fun k =>
    let ik := finProdFinEquiv.symm k
    if ik.2 = 0 then (z ik.1).1.re
    else if ik.2 = 1 then (z ik.1).1.im else (z ik.1).2)
  left_inv := by
    intro p
    apply PiLp.ext
    intro k
    obtain ⟨⟨i,j⟩, rfl⟩ := finProdFinEquiv.surjective k
    fin_cases j <;> simp
  right_inv := by
    intro z
    funext i
    apply Prod.ext
    · apply Complex.ext <;> simp
    · simp
  continuous_toFun := by
    apply continuous_pi
    intro i
    apply Continuous.prodMk
    · have hr := (EuclideanSpace.proj (𝕜 := ℝ) (finProdFinEquiv (i, (0 : Fin 3)))).continuous
      have hi := (EuclideanSpace.proj (𝕜 := ℝ) (finProdFinEquiv (i, (1 : Fin 3)))).continuous
      convert (Complex.continuous_ofReal.comp hr).add
        ((Complex.continuous_ofReal.comp hi).mul (continuous_const (y := Complex.I))) using 1
      funext p
      apply Complex.ext <;> simp
    · exact (EuclideanSpace.proj (finProdFinEquiv (i, 2))).continuous
  continuous_invFun := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin (d * 3) => ℝ)).comp
    apply continuous_pi
    intro k
    dsimp only
    split_ifs
    · exact Complex.continuous_re.comp (continuous_fst.comp (continuous_apply _))
    · exact Complex.continuous_im.comp (continuous_fst.comp (continuous_apply _))
    · exact continuous_snd.comp (continuous_apply _)

def density (p : EuclideanSpace ℝ (Fin (d * 3))) : ℝ :=
  KPArch.volumeDensity (d) (coordinates d p)

theorem coordinate_volume : Measure.map (coordinates d) volume =
    (volume : Measure (KPArch.Space d)) := by
  let e := (coordinates d).symm.toMeasurableEquiv.trans
    (MeasurableEquiv.toLp 2 (Fin (d * 3) → ℝ)).symm
  have he : MeasurePreserving e (volume : Measure (KPArch.Space d)) volume := by
    refine ⟨e.measurable, ?_⟩
    apply Eq.symm
    apply Measure.pi_eq
    intro s hs
    rw [MeasurableEquiv.map_apply]
    have hpre : e ⁻¹' Set.pi Set.univ s = Set.pi Set.univ
        (fun i : Fin (d) =>
          (Complex.measurableEquivRealProd ⁻¹'
            (s (finProdFinEquiv (i, 0)) ×ˢ s (finProdFinEquiv (i, 1)))) ×ˢ
            s (finProdFinEquiv (i, 2))) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
        Set.mem_prod, Complex.measurableEquivRealProd_apply]
      change (∀ k, (if (finProdFinEquiv.symm k).2 = 0 then (z (finProdFinEquiv.symm k).1).1.re
        else if (finProdFinEquiv.symm k).2 = 1 then (z (finProdFinEquiv.symm k).1).1.im
        else (z (finProdFinEquiv.symm k).1).2) ∈ s k) ↔ _
      constructor
      · intro h i
        exact ⟨⟨by simpa using h (finProdFinEquiv (i, 0)),
          by simpa using h (finProdFinEquiv (i, 1))⟩,
          by simpa using h (finProdFinEquiv (i, 2))⟩
      · intro h k
        obtain ⟨⟨i,j⟩, rfl⟩ := finProdFinEquiv.surjective k
        fin_cases j
        · simpa using (h i).1.1
        · simpa using (h i).1.2
        · simpa using (h i).2
    rw [hpre, volume_pi_pi]
    simp_rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp_rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
        ((hs _ |>.prod (hs _)).nullMeasurableSet), Measure.volume_eq_prod, Measure.prod_prod]
    rw [← finProdFinEquiv.prod_comp]
    simp only [Fintype.prod_prod_type, Fin.prod_univ_three]
  have ht := (PiLp.volume_preserving_toLp (Fin (d * 3))).comp he
  have hf : WithLp.toLp 2 ∘ e = (coordinates d).symm := rfl
  rw [hf] at ht
  exact (ht.symm (coordinates d).symm.toMeasurableEquiv).map_eq

theorem density_smooth : ContDiff ℝ (⊤ : ℕ∞) (density d) := by
  unfold density KPArch.volumeDensity KPArch.height
  apply contDiff_prod
  intro i hi
  exact (((EuclideanSpace.proj (finProdFinEquiv (i, (2 : Fin 3)))).contDiff.exp).inv
    (fun p => ne_of_gt (Real.exp_pos _))).pow 2

theorem density_positive (p : EuclideanSpace ℝ (Fin (d * 3))) :
    0 < density d p := by
  unfold density KPArch.volumeDensity KPArch.height
  apply Finset.prod_pos
  intro i hi
  exact pow_pos (inv_pos.mpr (Real.exp_pos _)) 2

theorem metric_volume : Measure.map (coordinates d)
    (volume.withDensity (fun p => ENNReal.ofReal (density d p))) =
      KPArch.hyperbolicVolume (d) := by
  ext s hs
  rw [Measure.map_apply (coordinates d).continuous.measurable hs,
    withDensity_apply _ ((coordinates d).continuous.measurable hs),
    KPArch.hyperbolicVolume, withDensity_apply _ hs]
  have hm := coordinate_volume d
  have hg : Measurable (fun z : KPArch.Space d =>
      s.indicator (fun z => ENNReal.ofReal (KPArch.volumeDensity (d) z)) z) := by
    apply Measurable.indicator _ hs
    apply ENNReal.measurable_ofReal.comp
    unfold KPArch.volumeDensity KPArch.height
    fun_prop
  rw [← lintegral_indicator hs, ← hm, lintegral_map hg (coordinates d).continuous.measurable]
  rw [← lintegral_indicator ((coordinates d).continuous.measurable hs)]
  rfl

end DedekindZetaZeroFree.KPArchRealCoordinates

end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.NormalizedCuspHeightsAndHoroballSeparation
section






noncomputable section

open scoped Classical nonZeroDivisors

namespace DedekindZetaZeroFree.KPCusp

def complexPlace (F : Type*) [Field F] [NumberField F]
    (i : Fin (NumberField.InfinitePlace.nrComplexPlaces F)) :
    NumberField.InfinitePlace F :=
  ((Fintype.equivFin {w : NumberField.InfinitePlace F // w.IsComplex}).symm i).val

end DedekindZetaZeroFree.KPCusp

end

section

noncomputable section
open scoped Classical nonZeroDivisors

namespace DedekindZetaZeroFree.KPCusp

abbrev Row (F : Type*) [Field F] := {r : F × F // r ≠ 0}

def scaleRow (F : Type*) [Field F] (a : Fˣ) (r : Row F) : Row F :=
  ⟨(a : F) • r.val, smul_ne_zero (Units.ne_zero a) r.property⟩

def flag (F : Type*) [Field F] (r : Row F) : Submodule F (F × F) :=
  LinearMap.ker
    ({ toFun := fun v => r.val.1 * v.1 + r.val.2 * v.2
       map_add' := by intros; simp only [Prod.fst_add, Prod.snd_add]; ring
       map_smul' := by
         intros
         simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
         ring } : (F × F) →ₗ[F] F)

def content (F : Type*) [Field F] [NumberField F]
    (J : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) (r : Row F) :
    FractionalIdeal (NumberField.RingOfIntegers F)⁰ F :=
  FractionalIdeal.spanSingleton (NumberField.RingOfIntegers F)⁰ r.val.1 +
    FractionalIdeal.spanSingleton (NumberField.RingOfIntegers F)⁰ r.val.2 * J

def rowDenominator (F : Type*) [Field F] [NumberField F] (r : Row F)
    (i : Fin (NumberField.InfinitePlace.nrComplexPlaces F)) (z : KPArch.H3) : ℝ :=
  ‖(complexPlace F i).embedding r.val.1 * z.1 +
      (complexPlace F i).embedding r.val.2‖ ^ 2 +
    ‖(complexPlace F i).embedding r.val.1‖ ^ 2 * KPArch.height z ^ 2

def normalizedHeight (F : Type*) [Field F] [NumberField F]
    (J : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) (r : Row F)
    (z : KPArch.Space (NumberField.InfinitePlace.nrComplexPlaces F)) : ℝ :=
  (FractionalIdeal.absNorm (content F J r) : ℝ) *
    (∏ i, KPArch.height (z i)) / (∏ i, rowDenominator F r i (z i))

def horoball (F : Type*) [Field F] [NumberField F]
    (J : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) (r : Row F) (T : ℝ) :
    Set (KPArch.Space (NumberField.InfinitePlace.nrComplexPlaces F)) :=
  {z | T < normalizedHeight F J r z}

private theorem content_ne_zero (F : Type*) [Field F] [NumberField F]
    (J : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) (hJ : J ≠ 0)
    (r : Row F) : content F J r ≠ 0 := by
  intro h
  change _ + _ = 0 at h
  rw [← FractionalIdeal.sup_eq_add] at h
  have hs := sup_eq_bot_iff.mp h
  have hc : r.val.1 = 0 := FractionalIdeal.spanSingleton_eq_zero_iff.mp hs.1
  have hd : r.val.2 = 0 := FractionalIdeal.spanSingleton_eq_zero_iff.mp
    ((mul_eq_zero.mp hs.2).resolve_right hJ)
  exact r.property (Prod.ext hc hd)

private theorem rowDenominator_pos (F : Type*) [Field F] [NumberField F]
    (r : Row F) (i : Fin (NumberField.InfinitePlace.nrComplexPlaces F))
    (z : KPArch.H3) : 0 < rowDenominator F r i z := by
  have hy : 0 < KPArch.height z := Real.exp_pos _
  by_cases hc : r.val.1 = 0
  · have hd : r.val.2 ≠ 0 := by
      intro hd
      exact r.property (Prod.ext hc hd)
    have hd' : (complexPlace F i).embedding r.val.2 ≠ 0 :=
      (map_ne_zero (complexPlace F i).embedding).mpr hd
    simpa [rowDenominator, hc] using sq_pos_of_pos (norm_pos_iff.mpr hd')
  · have hc' : (complexPlace F i).embedding r.val.1 ≠ 0 := (map_ne_zero (complexPlace F i).embedding).mpr hc
    exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hc')) (sq_pos_of_pos hy))

theorem normalizedHeight_pos (F : Type*) [Field F] [NumberField F]
    (J : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) (hJ : J ≠ 0)
    (r : Row F) (z : KPArch.Space (NumberField.InfinitePlace.nrComplexPlaces F)) :
    0 < normalizedHeight F J r z := by
  have hn : 0 < FractionalIdeal.absNorm (content F J r) :=
    lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _) (Ne.symm
      (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (content_ne_zero F J hJ r)))
  unfold normalizedHeight
  exact div_pos (mul_pos (by exact_mod_cast hn)
    (Finset.prod_pos fun i _ => Real.exp_pos _))
    (Finset.prod_pos fun i _ => rowDenominator_pos F r i (z i))

private theorem complex_norm_product (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0) (x : F) :
    (∏ i, ‖(complexPlace F i).embedding x‖ ^ 2) = (|Algebra.norm ℚ x| : ℝ) := by
  letI : NumberField.IsTotallyComplex F := NumberField.nrRealPlaces_eq_zero_iff.mp hF
  rw [← Rat.cast_abs, ← NumberField.InfinitePlace.prod_eq_abs_norm]
  simp only [NumberField.IsTotallyComplex.mult_eq]
  let e : Fin (NumberField.InfinitePlace.nrComplexPlaces F) ≃ NumberField.InfinitePlace F :=
    (Fintype.equivFin {w : NumberField.InfinitePlace F // w.IsComplex}).symm.trans
      (Equiv.subtypeUnivEquiv fun w => NumberField.IsTotallyComplex.isComplex w)
  exact Fintype.prod_equiv e _ _ (fun i => by
    simp [e, complexPlace, NumberField.InfinitePlace.norm_embedding_eq])

private theorem content_scale (F : Type*) [Field F] [NumberField F]
    (J : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)
    (a : Fˣ) (r : Row F) : content F J (scaleRow F a r) =
      FractionalIdeal.spanSingleton (NumberField.RingOfIntegers F)⁰ (a : F) * content F J r := by
  simp only [content, scaleRow, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    mul_add, ← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton]

private theorem rowDenominator_scale (F : Type*) [Field F] [NumberField F]
    (a : Fˣ) (r : Row F) (i : Fin (NumberField.InfinitePlace.nrComplexPlaces F))
    (z : KPArch.H3) : rowDenominator F (scaleRow F a r) i z =
      ‖(complexPlace F i).embedding (a : F)‖ ^ 2 * rowDenominator F r i z := by
  simp only [rowDenominator, scaleRow, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    map_mul]
  rw [show (complexPlace F i).embedding (a : F) * (complexPlace F i).embedding r.val.1 * z.1 +
      (complexPlace F i).embedding (a : F) * (complexPlace F i).embedding r.val.2 =
      (complexPlace F i).embedding (a : F) *
        ((complexPlace F i).embedding r.val.1 * z.1 + (complexPlace F i).embedding r.val.2) by ring]
  simp only [norm_mul]
  ring

theorem normalizedHeight_scale (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (J : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)
    (a : Fˣ) (r : Row F)
    (z : KPArch.Space (NumberField.InfinitePlace.nrComplexPlaces F)) :
    normalizedHeight F J (scaleRow F a r) z = normalizedHeight F J r z := by
  have hn : (|Algebra.norm ℚ (a : F)| : ℝ) ≠ 0 := by
    simp only [ne_eq, abs_eq_zero, Rat.cast_eq_zero, Algebra.norm_eq_zero_iff]
    exact a.ne_zero
  simp only [normalizedHeight, content_scale, map_mul,
    FractionalIdeal.absNorm_span_singleton, Rat.cast_mul, rowDenominator_scale,
    Finset.prod_mul_distrib, complex_norm_product F hF]
  rw [Rat.cast_abs, mul_assoc, mul_div_mul_left _ _ hn]

private theorem row_proportional (F : Type*) [Field F] (r r' : Row F)
    (hq : flag F r = flag F r') : ∃ a : Fˣ, r' = scaleRow F a r := by
  have hv : (-r.val.2, r.val.1) ∈ flag F r := by
    change r.val.1 * (-r.val.2) + r.val.2 * r.val.1 = 0
    ring
  rw [hq] at hv
  change r'.val.1 * (-r.val.2) + r'.val.2 * r.val.1 = 0 at hv
  by_cases hc : r.val.1 = 0
  · have hd : r.val.2 ≠ 0 := by
      intro hd
      exact r.property (Prod.ext hc hd)
    have hc' : r'.val.1 = 0 := by
      simpa [hc, hd] using hv
    have hd' : r'.val.2 ≠ 0 := by
      intro hd'
      exact r'.property (Prod.ext hc' hd')
    refine ⟨Units.mk0 (r'.val.2 / r.val.2) (div_ne_zero hd' hd), ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · simp [scaleRow, hc, hc']
    · simp [scaleRow, div_mul_cancel₀ _ hd]
  · have hc' : r'.val.1 ≠ 0 := by
      intro hc'
      have hd' : r'.val.2 = 0 := by simpa [hc', hc] using hv
      exact r'.property (Prod.ext hc' hd')
    refine ⟨Units.mk0 (r'.val.1 / r.val.1) (div_ne_zero hc' hc), ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · simp [scaleRow, div_mul_cancel₀ _ hc]
    · simp only [scaleRow, Prod.smul_snd, smul_eq_mul, Units.val_mk0]
      field_simp
      linear_combination hv

theorem normalizedHeight_eq_of_flag_eq (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (J : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F)
    (r r' : Row F) (hq : flag F r = flag F r')
    (z : KPArch.Space (NumberField.InfinitePlace.nrComplexPlaces F)) :
    normalizedHeight F J r z = normalizedHeight F J r' z := by
  obtain ⟨a, rfl⟩ := row_proportional F r r' hq
  exact (normalizedHeight_scale F hF J a r z).symm

private theorem gram (a b c d : ℂ) : ‖a * d - b * c‖ ^ 2 ≤
    (‖a‖ ^ 2 + ‖b‖ ^ 2) * (‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have h := Complex.normSq_nonneg (a * star c + b * star d)
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im] at *
  nlinarith
private theorem rowDenominator_product_lower_bound (F : Type*) [Field F] [NumberField F] (r r' : Row F)
    (i : Fin (NumberField.InfinitePlace.nrComplexPlaces F)) (z : KPArch.H3) :
    ‖(complexPlace F i).embedding (r.val.1 * r'.val.2 - r.val.2 * r'.val.1)‖ ^ 2 *
      KPArch.height z ^ 2 ≤ rowDenominator F r i z * rowDenominator F r' i z := by
  let e := (complexPlace F i).embedding
  have h := gram (e r.val.1 * z.1 + e r.val.2)
    (e r.val.1 * (KPArch.height z : ℂ))
    (e r'.val.1 * z.1 + e r'.val.2)
    (e r'.val.1 * (KPArch.height z : ℂ))
  have he : (e r.val.1 * z.1 + e r.val.2) * (e r'.val.1 * (KPArch.height z : ℂ)) -
      (e r.val.1 * (KPArch.height z : ℂ)) * (e r'.val.1 * z.1 + e r'.val.2) =
      -(e (r.val.1 * r'.val.2 - r.val.2 * r'.val.1) * (KPArch.height z : ℂ)) := by
    simp only [map_sub, map_mul]
    ring
  rw [he] at h
  simpa only [rowDenominator, e, norm_neg, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos z.2), KPArch.height, mul_pow] using h

private theorem norm_antitone (F : Type*) [Field F] [NumberField F]
    {I J : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F}
    (hI : I ≠ 0) (h : I ≤ J) : FractionalIdeal.absNorm J ≤ FractionalIdeal.absNorm I := by
  have hJ : J ≠ 0 := fun hj => hI (le_antisymm (hj ▸ h) bot_le)
  have hh : I * J⁻¹ ≤ 1 := by
    calc I * J⁻¹ ≤ J * J⁻¹ := mul_le_mul' h le_rfl
         _ = 1 := mul_inv_cancel₀ hJ
  obtain ⟨K, hK⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hh
  have hK0 : K ≠ ⊥ := by
    intro hk
    have : I * J⁻¹ = 0 := by simpa [hk] using hK.symm
    exact (mul_ne_zero hI (inv_ne_zero hJ)) this
  have hn : (1 : ℚ) ≤ FractionalIdeal.absNorm (I * J⁻¹) := by
    rw [← hK, FractionalIdeal.coeIdeal_absNorm]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hK0)
  have hjpos : 0 < FractionalIdeal.absNorm J :=
    lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg J)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr hJ))
  rw [map_mul, map_inv₀, ← div_eq_mul_inv] at hn
  simpa only [one_mul] using (le_div_iff₀ hjpos).mp hn

private theorem determinant_ne_zero (F : Type*) [Field F] (r r' : Row F)
    (hq : flag F r ≠ flag F r') : r.val.1 * r'.val.2 - r.val.2 * r'.val.1 ≠ 0 := by
  intro hd
  apply hq
  by_cases hc : r.val.1 = 0
  · have hr : r.val.2 ≠ 0 := fun h => r.property (Prod.ext hc h)
    have hc' : r'.val.1 = 0 := by simpa [hc, hr] using hd
    have hr' : r'.val.2 ≠ 0 := fun h => r'.property (Prod.ext hc' h)
    ext v
    change (r.val.1 * v.1 + r.val.2 * v.2 = 0) ↔
      (r'.val.1 * v.1 + r'.val.2 * v.2 = 0)
    simp [hc, hc', hr, hr']
  · have hc' : r'.val.1 ≠ 0 := by
      intro hh
      have h2 : r'.val.2 = 0 := by simpa [hh, hc] using hd
      exact r'.property (Prod.ext hh h2)
    ext v
    change (r.val.1 * v.1 + r.val.2 * v.2 = 0) ↔
      (r'.val.1 * v.1 + r'.val.2 * v.2 = 0)
    have he : r.val.1 * (r'.val.1 * v.1 + r'.val.2 * v.2) =
        r'.val.1 * (r.val.1 * v.1 + r.val.2 * v.2) := by
      linear_combination v.2 * hd
    constructor
    · intro hv
      have hz : r.val.1 * (r'.val.1 * v.1 + r'.val.2 * v.2) = 0 := by rw [he, hv, mul_zero]
      exact (mul_eq_zero.mp hz).resolve_left hc
    · intro hv
      have hz : r'.val.1 * (r.val.1 * v.1 + r.val.2 * v.2) = 0 := by rw [← he, hv, mul_zero]
      exact (mul_eq_zero.mp hz).resolve_left hc'

private theorem determinant_content_le (F : Type*) [Field F] [NumberField F]
    (J : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) (r r' : Row F) :
    FractionalIdeal.spanSingleton (NumberField.RingOfIntegers F)⁰
      (r.val.1 * r'.val.2 - r.val.2 * r'.val.1) * J ≤ content F J r * content F J r' := by
  apply FractionalIdeal.spanSingleton_mul_le_iff.mpr
  intro v hv
  have hc : ∀ s : Row F, s.val.1 ∈ content F J s := by
    intro s
    exact (show FractionalIdeal.spanSingleton (NumberField.RingOfIntegers F)⁰ s.val.1 ≤ content F J s from
      by unfold content; rw [← FractionalIdeal.sup_eq_add]; exact le_sup_left)
      (FractionalIdeal.mem_spanSingleton_self _ _)
  have hd : ∀ s : Row F, s.val.2 * v ∈ content F J s := by
    intro s
    apply (show FractionalIdeal.spanSingleton (NumberField.RingOfIntegers F)⁰ s.val.2 * J ≤ content F J s from
      by unfold content; rw [← FractionalIdeal.sup_eq_add]; exact le_sup_right)
    exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) hv
  have h1 := FractionalIdeal.mul_mem_mul (hc r) (hd r')
  have h2 := FractionalIdeal.mul_mem_mul (hd r) (hc r')
  have hs := Submodule.sub_mem (content F J r * content F J r').val h1 h2
  change r.val.1 * (r'.val.2 * v) - r.val.2 * v * r'.val.1 ∈ content F J r * content F J r' at hs
  convert hs using 1 <;> ring

theorem normalizedHeight_product_le_norm_twist (F : Type*) [Field F] [NumberField F]
    (hF : NumberField.InfinitePlace.nrRealPlaces F = 0)
    (J : FractionalIdeal (NumberField.RingOfIntegers F)⁰ F) (hJ : J ≠ 0)
    (r r' : Row F) (hq : flag F r ≠ flag F r')
    (z : KPArch.Space (NumberField.InfinitePlace.nrComplexPlaces F)) :
    normalizedHeight F J r z * normalizedHeight F J r' z ≤
      (FractionalIdeal.absNorm J : ℝ) := by
  let δ := r.val.1 * r'.val.2 - r.val.2 * r'.val.1
  have hδ : δ ≠ 0 := determinant_ne_zero F r r' hq
  have hn := norm_antitone F
    (mul_ne_zero (FractionalIdeal.spanSingleton_eq_zero_iff.not.mpr hδ) hJ)
    (determinant_content_le F J r r')
  simp only [map_mul, FractionalIdeal.absNorm_span_singleton] at hn
  have hnR : (FractionalIdeal.absNorm (content F J r) : ℝ) *
      (FractionalIdeal.absNorm (content F J r') : ℝ) ≤
      (|Algebra.norm ℚ δ| : ℝ) * (FractionalIdeal.absNorm J : ℝ) := by
    exact_mod_cast hn
  have hg : (|Algebra.norm ℚ δ| : ℝ) * (∏ i, KPArch.height (z i)) ^ 2 ≤
      (∏ i, rowDenominator F r i (z i)) * (∏ i, rowDenominator F r' i (z i)) := by
    rw [← complex_norm_product F hF δ, ← Finset.prod_pow, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun i _ => rowDenominator_product_lower_bound F r r' i (z i))
  have hd : 0 < (∏ i, rowDenominator F r i (z i)) :=
    Finset.prod_pos fun i _ => rowDenominator_pos F r i (z i)
  have hd' : 0 < (∏ i, rowDenominator F r' i (z i)) :=
    Finset.prod_pos fun i _ => rowDenominator_pos F r' i (z i)
  have hj : 0 ≤ (FractionalIdeal.absNorm J : ℝ) := by
    exact_mod_cast FractionalIdeal.absNorm_nonneg J
  unfold normalizedHeight
  rw [div_mul_div_comm, div_le_iff₀ (mul_pos hd hd')]
  calc
    _ = ((FractionalIdeal.absNorm (content F J r) : ℝ) *
        (FractionalIdeal.absNorm (content F J r') : ℝ)) *
        (∏ i, KPArch.height (z i)) ^ 2 := by ring
    _ ≤ ((|Algebra.norm ℚ δ| : ℝ) * (FractionalIdeal.absNorm J : ℝ)) *
        (∏ i, KPArch.height (z i)) ^ 2 := mul_le_mul_of_nonneg_right hnR (sq_nonneg _)
    _ = (FractionalIdeal.absNorm J : ℝ) *
        ((|Algebra.norm ℚ δ| : ℝ) * (∏ i, KPArch.height (z i)) ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hg hj

end DedekindZetaZeroFree.KPCusp

end
end

end

-- Begin source: DedekindZetaZeroFree.Adeles.Quotients.ArithmeticProperActionsAndOrbifoldCharts
section







namespace DedekindZetaZeroFree.KPArithmeticAction

noncomputable section
open scoped MatrixGroups Pointwise
open NumberField

instance projectiveTopology : TopologicalSpace PGL(2, ℂ) := by
  unfold Matrix.ProjGenLinGroup
  infer_instance

instance hyperbolicGLAction : MulAction (GL (Fin 2) ℂ) KPArch.H3 where
  smul := KPArch.action
  one_smul z := (KPArch.action_laws 1 1 z).1
  mul_smul g h z := (KPArch.action_laws g h z).2

instance hyperbolicProjectiveAction : MulAction PGL(2, ℂ) KPArch.H3 :=
  Matrix.ProjGenLinGroup.mulActionOfGL KPArch.scalar_action

abbrev ProjectiveGroup (d : ℕ) := Fin d → PGL(2, ℂ)

instance productProjectiveAction (d : ℕ) : MulAction (ProjectiveGroup d) (KPArch.Space d) where
  smul g z := fun i => g i • z i
  one_smul z := by
    funext i
    change (1 : PGL(2, ℂ)) • z i = z i
    exact one_smul _ _
  mul_smul g h z := by
    funext i
    change (g i * h i) • z i = g i • (h i • z i)
    exact mul_smul _ _ _

instance projectiveTopologicalGroup : IsTopologicalGroup PGL(2, ℂ) :=
  inferInstanceAs (IsTopologicalGroup
    (GL (Fin 2) ℂ ⧸ Subgroup.center (GL (Fin 2) ℂ)))

instance projectiveT2 : T2Space PGL(2, ℂ) := by
  have he : (Subgroup.center (GL (Fin 2) ℂ) : Set (GL (Fin 2) ℂ)) =
      ⋂ g : GL (Fin 2) ℂ, {h | g * h = h * g} := by
    ext h
    simp [Subgroup.mem_center_iff]
  haveI : IsClosed (Subgroup.center (GL (Fin 2) ℂ) : Set (GL (Fin 2) ℂ)) := by
    rw [he]
    exact isClosed_iInter (fun g => isClosed_eq (continuous_const.mul continuous_id)
      (continuous_id.mul continuous_const))
  exact inferInstanceAs (T2Space (GL (Fin 2) ℂ ⧸ Subgroup.center (GL (Fin 2) ℂ)))

instance productContinuousConstSMul (d : ℕ) :
    ContinuousConstSMul (ProjectiveGroup d) (KPArch.Space d) where
  continuous_const_smul g := by
    classical
    choose h hh using fun i => Matrix.ProjGenLinGroup.mk_surjective (g i)
    have hg : g = fun i => Matrix.ProjGenLinGroup.mk (h i) := by
      funext i
      exact (hh i).symm
    rw [hg]
    exact (KPArch.productAction_contDiff d h).continuous

section HyperbolicProperAction

set_option maxHeartbeats 1000000

open Matrix

open scoped Matrix.Norms.Operator

def hyperbolicGLSection (z : KPArch.H3) : GL (Fin 2) ℂ :=
  GeneralLinearGroup.mkOfDetNeZero !![(KPArch.height z : ℂ), z.1; 0, 1] (by
    simpa [Matrix.det_fin_two, KPArch.height] using (Real.exp_ne_zero z.2))

theorem hyperbolicGLSection_action (z : KPArch.H3) :
    KPArch.action (hyperbolicGLSection z) (0, 0) = z := by
  ext
  · simp [KPArch.action, KPArch.actionDenominator, KPArch.height, hyperbolicGLSection]
  · simp [KPArch.action, KPArch.actionDenominator, KPArch.height, hyperbolicGLSection,
      Matrix.det_fin_two, abs_of_pos (Real.exp_pos _)]

theorem hyperbolicGLAction_continuous :
    Continuous (fun p : GL (Fin 2) ℂ × KPArch.H3 => KPArch.action p.1 p.2) := by
  have hc (i j : Fin 2) : Continuous (fun p : GL (Fin 2) ℂ × KPArch.H3 => p.1 i j) :=
    (Units.continuous_val.comp continuous_fst).matrix_elem i j
  have hh : Continuous (fun p : GL (Fin 2) ℂ × KPArch.H3 => KPArch.height p.2) := by
    unfold KPArch.height
    fun_prop
  have hd : Continuous (fun p : GL (Fin 2) ℂ × KPArch.H3 =>
      KPArch.actionDenominator p.1 p.2) := by
    unfold KPArch.actionDenominator
    fun_prop
  have hn : ∀ p : GL (Fin 2) ℂ × KPArch.H3,
      KPArch.actionDenominator p.1 p.2 ≠ 0 :=
    fun p => ne_of_gt (KPArch.actionDenominator_pos p.1 p.2)
  apply Continuous.prodMk
  · exact (((hc 0 0 |>.mul continuous_snd.fst |>.add (hc 0 1)).mul
      (hc 1 0 |>.mul continuous_snd.fst |>.add (hc 1 1)).star).add
        (((hc 0 0).mul (hc 1 0).star).mul (Complex.continuous_ofReal.comp (hh.pow 2)))).div
          (Complex.continuous_ofReal.comp hd) (fun p => by exact_mod_cast hn p)
  · have hp : ∀ p : GL (Fin 2) ℂ × KPArch.H3,
        ‖(p.1 : Matrix (Fin 2) (Fin 2) ℂ).det‖ * KPArch.height p.2 /
          KPArch.actionDenominator p.1 p.2 ≠ 0 := by
      intro p
      exact ne_of_gt (div_pos (mul_pos (norm_pos_iff.mpr p.1.det_ne_zero)
        (Real.exp_pos _)) (KPArch.actionDenominator_pos p.1 p.2))
    exact ((((Units.continuous_val.comp continuous_fst).matrix_det).norm.mul hh).div hd hn).log hp

instance hyperbolicContinuousSMul : @ContinuousSMul PGL(2, ℂ) KPArch.H3
    hyperbolicProjectiveAction.toSMul projectiveTopology inferInstance where
  continuous_smul := by
    apply ((QuotientGroup.isOpenQuotientMap_mk
      (N := Subgroup.center (GL (Fin 2) ℂ))).prodMap
        IsOpenQuotientMap.id).isQuotientMap.continuous_iff.mpr
    exact hyperbolicGLAction_continuous

instance hyperbolicPretransitive : MulAction.IsPretransitive PGL(2, ℂ) KPArch.H3 where
  exists_smul_eq x y := by
    refine ⟨Matrix.ProjGenLinGroup.mk (hyperbolicGLSection y) *
      (Matrix.ProjGenLinGroup.mk (hyperbolicGLSection x))⁻¹, ?_⟩
    rw [mul_smul]
    have hx : Matrix.ProjGenLinGroup.mk (hyperbolicGLSection x) • (0, 0) = x :=
      hyperbolicGLSection_action x
    conv_lhs => arg 2; arg 2; rw [← hx]
    rw [inv_smul_smul]
    exact hyperbolicGLSection_action y

instance productContinuousSMul (d : ℕ) : ContinuousSMul (ProjectiveGroup d) (KPArch.Space d) where
  continuous_smul := by
    apply continuous_pi
    intro i
    exact continuous_smul.comp ((continuous_apply i |>.comp continuous_fst).prodMk
      (continuous_apply i |>.comp continuous_snd))

private theorem row_det_identity (a b c d : ℂ) :
    ‖a * d - b * c‖ ^ 2 = (‖a‖ ^ 2 + ‖b‖ ^ 2) * (‖c‖ ^ 2 + ‖d‖ ^ 2) -
      ‖a * star c + b * star d‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

 theorem origin_fixed_row (g : GL (Fin 2) ℂ) (h : KPArch.action g (0, 0) = (0, 0)) :
    (‖g 0 0‖ ^ 2 + ‖g 0 1‖ ^ 2 = ‖(g : Matrix (Fin 2) (Fin 2) ℂ).det‖) ∧
    (‖g 1 0‖ ^ 2 + ‖g 1 1‖ ^ 2 = ‖(g : Matrix (Fin 2) (Fin 2) ℂ).det‖) := by
  have hd := KPArch.actionDenominator_pos g (0, 0)
  have hbottom : 0 < ‖g 1 0‖ ^ 2 + ‖g 1 1‖ ^ 2 := by
    simpa [KPArch.actionDenominator, KPArch.height, add_comm] using hd
  have ht := congrArg Prod.snd h
  have hb : ‖g 1 0‖ ^ 2 + ‖g 1 1‖ ^ 2 = ‖(g : Matrix (Fin 2) (Fin 2) ℂ).det‖ := by
    have hh := congrArg Real.exp ht
    have hx := KPArch.action_height g (0, 0)
    change KPArch.height (KPArch.action g (0, 0)) = Real.exp 0 at hh
    rw [hx, Real.exp_zero] at hh
    simp only [KPArch.height, Real.exp_zero, mul_one, mul_zero, zero_add, norm_zero,
      zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero] at hh
    have he := (div_eq_one_iff_eq (by nlinarith : ‖g 1 1‖ ^ 2 + ‖g 1 0‖ ^ 2 * 1 ^ 2 ≠ 0)).mp hh
    nlinarith
  have hn := congrArg Prod.fst h
  have hz : g 0 0 * star (g 1 0) + g 0 1 * star (g 1 1) = 0 := by
    simp only [KPArch.action, KPArch.actionDenominator, KPArch.height, Real.exp_zero,
      mul_zero, zero_add, one_pow, Complex.ofReal_one, mul_one] at hn
    have hh : (‖g 1 1‖ ^ 2 + ‖g 1 0‖ ^ 2 : ℝ) ≠ 0 := by linarith
    simpa only [add_comm] using
      (div_eq_zero_iff).mp hn |>.resolve_right (by exact_mod_cast hh)
  refine ⟨?_, hb⟩
  have hi := row_det_identity (g 0 0) (g 0 1) (g 1 0) (g 1 1)
  rw [← Matrix.det_fin_two, hz, norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, hb] at hi
  have hp : 0 < ‖(g : Matrix (Fin 2) (Fin 2) ℂ).det‖ := norm_pos_iff.mpr g.det_ne_zero
  nlinarith

def normalizedMatrixSet : Set (Matrix (Fin 2) (Fin 2) ℂ) :=
  {A | ‖A.det‖ = 1 ∧ ∀ i j, ‖A i j‖ ≤ 1}

private theorem normalizedMatrixSet_compact : IsCompact normalizedMatrixSet := by
  have hc : IsClosed normalizedMatrixSet := by
    change IsClosed ({A : Matrix (Fin 2) (Fin 2) ℂ | ‖A.det‖ = 1} ∩
      {A | ∀ i j, ‖A i j‖ ≤ 1})
    apply IsClosed.inter
    · exact isClosed_eq continuous_id.matrix_det.norm continuous_const
    · have he : {A : Matrix (Fin 2) (Fin 2) ℂ | ∀ i j, ‖A i j‖ ≤ 1} =
          ⋂ i : Fin 2, ⋂ j : Fin 2, {A : Matrix (Fin 2) (Fin 2) ℂ | ‖A i j‖ ≤ 1} := by
        ext A
        simp
      change IsClosed {A : Matrix (Fin 2) (Fin 2) ℂ | ∀ i j, ‖A i j‖ ≤ 1}
      rw [he]
      exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_le ((show Continuous (fun A : Matrix (Fin 2) (Fin 2) ℂ => A i j) from continuous_id.matrix_elem i j).norm)
          continuous_const
  apply (isCompact_pi_infinite fun _ : Fin 2 =>
    isCompact_pi_infinite fun _ : Fin 2 => isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset hc
  intro A hA i j
  simpa [Metric.mem_closedBall, dist_zero_right] using hA.2 i j

def normalizedMatrixGL (A : normalizedMatrixSet) : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero A (by
    have h := A.property.1
    exact norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero))

private theorem normalizedMatrixGL_continuous : Continuous normalizedMatrixGL := by
  apply Units.isOpenEmbedding_val.isEmbedding.isInducing.continuous_iff.mpr
  exact continuous_subtype_val

 theorem normalized_representative (g : GL (Fin 2) ℂ)
    (h : KPArch.action g (0, 0) = (0, 0)) :
    ∃ A : normalizedMatrixSet, Matrix.ProjGenLinGroup.mk (normalizedMatrixGL A) =
      Matrix.ProjGenLinGroup.mk g := by
  let t := Real.sqrt ‖(g : Matrix (Fin 2) (Fin 2) ℂ).det‖
  have ht : 0 < t := Real.sqrt_pos.mpr (norm_pos_iff.mpr g.det_ne_zero)
  have ht2 : t ^ 2 = ‖(g : Matrix (Fin 2) (Fin 2) ℂ).det‖ := Real.sq_sqrt (norm_nonneg _)
  let u : ℂˣ := Units.mk0 (t⁻¹ : ℂ) (by exact_mod_cast inv_ne_zero (ne_of_gt ht))
  let B : GL (Fin 2) ℂ := Matrix.GeneralLinearGroup.scalar (Fin 2) u * g
  have he (i j : Fin 2) : B i j = (t⁻¹ : ℂ) * g i j := by
    simp [B, Matrix.GeneralLinearGroup.scalar, Matrix.scalar, Matrix.mul_apply,
      Matrix.diagonal, u]
  have hn (i j : Fin 2) : ‖B i j‖ = t⁻¹ * ‖g i j‖ := by
    rw [he, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  have hd : (B : Matrix (Fin 2) (Fin 2) ℂ).det = (t⁻¹ : ℂ) ^ 2 *
      (g : Matrix (Fin 2) (Fin 2) ℂ).det := by
    simp only [Matrix.det_fin_two, he]
    ring
  have hd1 : ‖(B : Matrix (Fin 2) (Fin 2) ℂ).det‖ = 1 := by
    rw [hd, norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht, inv_pow, ← ht2]
    exact inv_mul_cancel₀ (pow_ne_zero _ (ne_of_gt ht))
  have hb (i j : Fin 2) : ‖B i j‖ ≤ 1 := by
    rw [hn]
    obtain ⟨hr0, hr1⟩ := origin_fixed_row g h
    have hg : ‖g i j‖ ≤ t := by
      fin_cases i <;> fin_cases j <;> norm_num only [Fin.isValue, Fin.mk_zero, Fin.mk_one] <;>
        nlinarith [sq_nonneg ‖g 0 0‖, sq_nonneg ‖g 0 1‖,
          sq_nonneg ‖g 1 0‖, sq_nonneg ‖g 1 1‖, norm_nonneg (g 0 0),
          norm_nonneg (g 0 1), norm_nonneg (g 1 0), norm_nonneg (g 1 1)]
    exact (inv_mul_le_iff₀ ht).mpr (by simpa using hg)
  refine ⟨⟨B, hd1, hb⟩, ?_⟩
  have hm : normalizedMatrixGL ⟨B, hd1, hb⟩ = B := Units.ext rfl
  rw [hm]
  simp [B, map_mul]

theorem hyperbolic_origin_stabilizer_compact :
    IsCompact (MulAction.stabilizer PGL(2, ℂ) ((0, 0) : KPArch.H3) : Set PGL(2, ℂ)) := by
  let f : normalizedMatrixSet → PGL(2, ℂ) :=
    fun A => Matrix.ProjGenLinGroup.mk (normalizedMatrixGL A)
  have hf : Continuous f := QuotientGroup.continuous_mk.comp normalizedMatrixGL_continuous
  letI : CompactSpace normalizedMatrixSet := isCompact_iff_compactSpace.mp normalizedMatrixSet_compact
  have hfc : IsCompact (Set.range f) := isCompact_range hf
  have hc : IsClosed (MulAction.stabilizer PGL(2, ℂ) ((0, 0) : KPArch.H3) : Set PGL(2, ℂ)) :=
    isClosed_eq (continuous_id.smul continuous_const) continuous_const
  apply hfc.of_isClosed_subset hc
  intro g hg
  obtain ⟨a, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g
  exact normalized_representative a hg

theorem product_origin_stabilizer_compact (d : ℕ) :
    IsCompact (MulAction.stabilizer (ProjectiveGroup d)
      (fun _ => (0, 0) : KPArch.Space d) : Set (ProjectiveGroup d)) := by
  have he : (MulAction.stabilizer (ProjectiveGroup d)
      (fun _ => (0, 0) : KPArch.Space d) : Set (ProjectiveGroup d)) =
      {g | ∀ i : Fin d, g i ∈
        (MulAction.stabilizer PGL(2, ℂ) ((0, 0) : KPArch.H3) : Set PGL(2, ℂ))} := by
    ext g
    simp only [MulAction.mem_stabilizer_iff, Set.mem_setOf_eq]
    exact funext_iff
  rw [he]
  exact isCompact_pi_infinite fun _ : Fin d => hyperbolic_origin_stabilizer_compact

end HyperbolicProperAction

end
end DedekindZetaZeroFree.KPArithmeticAction

section

namespace DedekindZetaZeroFree.KPArithmeticAction

noncomputable section
open scoped MatrixGroups Pointwise
open NumberField

theorem productProjectiveAction_mk (d : ℕ)
    (g : Fin d → GL (Fin 2) ℂ) (z : KPArch.Space d) :
    (fun i => Matrix.ProjGenLinGroup.mk (g i)) • z = KPArch.productAction d g z := by
  rfl

abbrev factors (F : Type) [Field F] [NumberField F] := Fintype.card (InfinitePlace F)

def place (F : Type) [Field F] [NumberField F] (i : Fin (factors F)) : InfinitePlace F :=
  (Fintype.equivFin (InfinitePlace F)).symm i

def archProjectiveEmbedding (F : Type) [Field F] [NumberField F] :
    KPCuspArithmetic.PGL2 F →* ProjectiveGroup (factors F) where
  toFun g i := Matrix.ProjGenLinGroup.map (place F i).embedding g
  map_one' := by funext i; simp
  map_mul' g h := by funext i; simp

abbrev OrbitSpace (d : ℕ) (Γ : Subgroup (ProjectiveGroup d)) :=
  Quotient (MulAction.orbitRel Γ (KPArch.Space d))

def orbitProjection (d : ℕ) (Γ : Subgroup (ProjectiveGroup d)) :
    KPArch.Space d → OrbitSpace d Γ := Quotient.mk _

def localOrbitRel (d : ℕ) (Γ : Subgroup (ProjectiveGroup d))
    (z : KPArch.Space d) (U : Set (KPArch.Space d)) : Setoid U :=
  (MulAction.orbitRel (MulAction.stabilizer Γ z) (KPArch.Space d)).comap Subtype.val

structure OrbifoldChart (d : ℕ) (Γ : Subgroup (ProjectiveGroup d)) (z : KPArch.Space d) where
  neighborhood : Set (KPArch.Space d)
  isOpen : IsOpen neighborhood
  center_mem : z ∈ neighborhood
  finite_stabilizer : Finite (MulAction.stabilizer Γ z)
  invariant : ∀ g : MulAction.stabilizer Γ z,
    (fun w : KPArch.Space d => g • w) '' neighborhood = neighborhood
  separated : ∀ g : Γ,
    ((fun w : KPArch.Space d => g • w) '' neighborhood ∩ neighborhood).Nonempty →
      g ∈ MulAction.stabilizer Γ z
  image_open : IsOpen (orbitProjection d Γ '' neighborhood)
  quotientChart : Quotient (localOrbitRel d Γ z neighborhood) ≃ₜ
    (orbitProjection d Γ '' neighborhood)
  quotientChart_mk : ∀ w : neighborhood,
    (quotientChart (Quotient.mk _ w)).val = orbitProjection d Γ w.val

section HyperbolicProperAction
set_option maxHeartbeats 1000000
open Matrix
open scoped Matrix.Norms.Operator

theorem hyperbolicGLSection_continuous : Continuous hyperbolicGLSection := by
  apply Units.isOpenEmbedding_val.isEmbedding.isInducing.continuous_iff.mpr
  change Continuous (fun z : KPArch.H3 => !![(KPArch.height z : ℂ), z.1; 0, 1])
  unfold KPArch.height
  fun_prop

def hyperbolicProjectiveSection (z : KPArch.H3) : PGL(2, ℂ) :=
  Matrix.ProjGenLinGroup.mk (hyperbolicGLSection z)

theorem hyperbolicProjectiveSection_continuous : Continuous hyperbolicProjectiveSection :=
  QuotientGroup.continuous_mk.comp hyperbolicGLSection_continuous

def productProjectiveSection (d : ℕ) (z : KPArch.Space d) : ProjectiveGroup d :=
  fun i => hyperbolicProjectiveSection (z i)

theorem productProjectiveSection_continuous (d : ℕ) : Continuous (productProjectiveSection d) := by
  exact continuous_pi fun i => hyperbolicProjectiveSection_continuous.comp (continuous_apply i)

theorem productProjectiveSection_action (d : ℕ) (z : KPArch.Space d) :
    productProjectiveSection d z • (fun _ => (0, 0)) = z := by
  funext i
  exact hyperbolicGLSection_action (z i)

open Set in
open scoped Pointwise in
theorem compact_transporter_of_section {G X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace X] [MulAction G X]
    (o : X) (s : X → G) (hs : Continuous s) (ho : ∀ x, s x • o = x)
    (hH : IsCompact (MulAction.stabilizer G o : Set G))
    {K L : Set X} (hK : IsCompact K) (hL : IsCompact L) :
    IsCompact {g : G | ((fun x => g • x) '' K ∩ L).Nonempty} := by
  have he : {g : G | ((fun x => g • x) '' K ∩ L).Nonempty} =
      (s '' L) * (MulAction.stabilizer G o : Set G) * (s '' K)⁻¹ := by
    ext g
    constructor
    · rintro ⟨y, ⟨x, hx, rfl⟩, hy⟩
      let h := (s (g • x))⁻¹ * g * s x
      have hfix : h ∈ MulAction.stabilizer G o := by
        change h • o = o
        simp only [h, mul_smul, ho]
        exact inv_smul_eq_iff.mpr (ho (g • x)).symm
      have hg : s (g • x) * h * (s x)⁻¹ = g := by
        simp [h, mul_assoc]
      rw [← hg]
      exact Set.mul_mem_mul (Set.mul_mem_mul (mem_image_of_mem s hy) hfix)
        (by simpa only [Set.mem_inv, inv_inv] using mem_image_of_mem s hx)
    · rintro ⟨a, ⟨b, ⟨y, hy, rfl⟩, h, hh, rfl⟩, c, hc, rfl⟩
      obtain ⟨x, hx, hxc⟩ := hc
      have he : c = (s x)⁻¹ := by
        exact inv_eq_iff_eq_inv.mp hxc.symm
      subst c
      refine ⟨y, ⟨x, hx, ?_⟩, hy⟩
      have hh' : h • o = o := hh
      calc
        (s y * h * (s x)⁻¹) • x = s y • (h • ((s x)⁻¹ • x)) := by simp [mul_smul]
        _ = s y • (h • o) := by rw [inv_smul_eq_iff.mpr (ho x).symm]
        _ = y := by rw [hh', ho]
  rw [he]
  exact ((hL.image hs).mul hH).mul (hK.image hs).inv

open Set in

theorem properlyDiscontinuous_of_section {G X : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [TopologicalSpace X] [MulAction G X]
    (o : X) (s : X → G) (hs : Continuous s) (ho : ∀ x, s x • o = x)
    (hH : IsCompact (MulAction.stabilizer G o : Set G))
    (Γ : Subgroup G) [DiscreteTopology Γ] : ProperlyDiscontinuousSMul Γ X := by
  constructor
  intro K L hK hL
  let T : Set G := {g : G | ((fun x => g • x) '' K ∩ L).Nonempty}
  have hT : IsCompact T := compact_transporter_of_section o s hs ho hH hK hL
  have hΓ : IsClosed (Γ : Set G) := Subgroup.isClosed_of_discreteTopology
  have hf : (Subtype.val ⁻¹' T : Set Γ).Finite := by
    exact (Topology.IsClosedEmbedding.isCompact_preimage
      (show Topology.IsClosedEmbedding (Subtype.val : Γ → G) from hΓ.isClosedEmbedding_subtypeVal) hT).finite (isDiscrete_iff_discreteTopology.mpr inferInstance)
  exact hf

end HyperbolicProperAction

end
end DedekindZetaZeroFree.KPArithmeticAction

end

end
