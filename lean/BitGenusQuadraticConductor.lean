module

public import BitGenusQuadraticCharacter
public import GenusStarkCompletionGerm
public import RiemannJensen.Dedekind.EulerProductBridge

@[expose] public section

/-! Determine the primitive level from the functional equations. Once the
even character and the ordinary Euler product are known, the completed
identity is entire. Comparing it at s and s + 1 cancels the root number. -/
noncomputable section
namespace BitGenusQuadraticConductor
open RiemannJensen NumberField Complex DirichletCharacter
open BitGenusQuadraticCharacter
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000
set_option synthInstance.maxHeartbeats 850000

/-- The pole-cleared rational factor, with its values at 0 and 1 filled in. -/
private def rationalXi (s : ℂ) :=
  (s * (s-1) * completedRiemannZeta₀ s + 1) / 2

private theorem rationalXi_entire : Differentiable ℂ rationalXi := by
  exact (((differentiable_id.mul (differentiable_id.sub_const 1)).mul
    differentiable_completedZeta₀).add_const 1).div_const 2

private theorem rationalXi_symm (s : ℂ) : rationalXi (1-s) = rationalXi s := by
  unfold rationalXi
  rw [completedRiemannZeta₀_one_sub]
  ring

private theorem rationalXi_product (s : ℂ) (s0 : s ≠ 0) (s1 : s ≠ 1) :
    rationalXi s = s * (s-1) / 2 * completedRiemannZeta s := by
  have off := sub_ne_zero.mpr (Ne.symm s1)
  rw [rationalXi, completedRiemannZeta_eq]
  field_simp
  ring

variable (K : Type) [Field K] [NumberField K] {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m)

private theorem completed (r : dedekindRealPlaces K = 2) (c : dedekindComplexPlaces K = 0)
    (ne : χ ≠ 1) (ev : χ.Even)
    (fac : ∀ s : ℂ, 1 < s.re → dedekindZeta K s = riemannZeta s * χ.LFunction s) (s : ℂ) :
    entireDedekindXi K s =
      (dedekindDiscriminantAbs K : ℂ) ^ (s/2) * (rationalXi s * completedLFunction χ s) := by
  let D : ℂ := dedekindDiscriminantAbs K
  have d0 : D ≠ 0 := ofReal_ne_zero.mpr (dedekindDiscriminantAbs_pos K).ne'
  have diff : Differentiable ℂ (fun z : ℂ => D ^ (z/2) *
      (rationalXi z * completedLFunction χ z)) :=
    ((differentiable_id.div_const 2).const_cpow (Or.inl d0)).mul
      (rationalXi_entire.mul (differentiable_completedLFunction ne))
  refine holomorphic_eqOn_of_open_agreement Set.univ {z : ℂ | 1 < z.re}
    (entireDedekindXi K) (fun z => D ^ (z/2) * (rationalXi z * completedLFunction χ z))
    isOpen_univ isPreconnected_univ (isOpen_lt continuous_const continuous_re)
    ⟨2, by norm_num⟩ (Set.subset_univ _) (entireDedekindXi_entire K).differentiableOn
    diff.differentiableOn ?_ (Set.mem_univ s)
  intro z hz
  change 1 < z.re at hz
  have z0 : z ≠ 0 := by rintro rfl; norm_num at hz
  have z1 : z ≠ 1 := by rintro rfl; norm_num at hz
  have gamma := Gammaℝ_ne_zero_of_re_pos (zero_lt_one.trans hz)
  dsimp only [D]
  rw [entireDedekindXi_eq_product_of_one_lt_re K z hz, r, c, pow_zero, mul_one,
    rawDedekindZeta, fac z hz, riemannZeta_def_of_ne_zero z0,
    LFunction_eq_completed_div_gammaFactor χ z (Or.inl z0), ev.gammaFactor_def,
    rationalXi_product z z0 z1, dedekindGammaR]
  field_simp

private theorem scale (r : dedekindRealPlaces K = 2) (c : dedekindComplexPlaces K = 0)
    (ne : χ ≠ 1) (prim : χ.IsPrimitive) (inv : χ⁻¹ = χ) (ev : χ.Even)
    (fac : ∀ s : ℂ, 1 < s.re → dedekindZeta K s = riemannZeta s * χ.LFunction s)
    (s : ℂ) (hs : 1 < s.re) :
    (dedekindDiscriminantAbs K : ℂ) ^ (s - 1/2) = (m : ℂ) ^ (s - 1/2) * rootNumber χ := by
  let D : ℂ := dedekindDiscriminantAbs K
  have nz : D ≠ 0 := ofReal_ne_zero.mpr (dedekindDiscriminantAbs_pos K).ne'
  have off : s ≠ 1 := by rintro rfl; norm_num at hs
  have nonzero : entireDedekindXi K s ≠ 0 := by
    rw [Ne, GenusStarkCompletionGerm.xi_zero_iff K (zero_lt_one.trans hs) off]
    exact analyticDedekindZeta_ne_zero_of_one_lt_re K hs
  have eq := completed K χ r c ne ev fac
  rw [eq] at nonzero
  have n₁ : rationalXi s * completedLFunction χ s ≠ 0 := right_ne_zero_of_mul nonzero
  have n₂ : D ^ ((1-s)/2) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl nz)
  have symmetry := entireDedekindXi_functional K s
  rw [eq, eq, rationalXi_symm, prim.completedLFunction_one_sub, inv] at symmetry
  apply mul_left_cancel₀ n₂
  apply mul_right_cancel₀ n₁
  rw [← cpow_add _ _ nz, show (1-s)/2 + (s-1/2) = s/2 by ring]
  exact symmetry.symm.trans (by dsimp only [D]; ring)

theorem level (r : dedekindRealPlaces K = 2) (c : dedekindComplexPlaces K = 0)
    (ne : χ ≠ 1) (prim : χ.IsPrimitive) (inv : χ⁻¹ = χ) (ev : χ.Even)
    (fac : ∀ s : ℂ, 1 < s.re → dedekindZeta K s = riemannZeta s * χ.LFunction s) :
    m = (NumberField.discr K).natAbs := by
  let D : ℂ := dedekindDiscriminantAbs K
  have nz : D ≠ 0 := ofReal_ne_zero.mpr (dedekindDiscriminantAbs_pos K).ne'
  have mn : (m : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  have a := scale K χ r c ne prim inv ev fac 2 (by norm_num)
  have b := scale K χ r c ne prim inv ev fac 3 (by norm_num)
  rw [show (3:ℂ) - 1/2 = (2-1/2)+1 by ring,
    cpow_add _ _ nz, cpow_add _ _ mn, cpow_one, cpow_one] at b
  have equal : D = (m : ℂ) := by
    apply mul_left_cancel₀ (show D ^ ((2:ℂ)-1/2) ≠ 0 from cpow_ne_zero_iff.mpr (Or.inl nz))
    exact b.trans (by rw [show D ^ ((2:ℂ)-1/2) = _ from a]; ring)
  have real : (m : ℝ) = dedekindDiscriminantAbs K := by
    exact ofReal_injective (by rw [ofReal_natCast]; exact equal.symm)
  rw [dedekindDiscriminantAbs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at real
  exact_mod_cast real

end BitGenusQuadraticConductor
set_option linter.hashCommand false in
#print axioms BitGenusQuadraticConductor.level
