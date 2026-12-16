module
public import RiemannJensen.Dedekind.ContinuedZeta
@[expose] public section

/-! Astra 6.2. Transfer of a double zero between the ordinary zeta
continuation and the pole-cleared completion in the open critical strip. -/
noncomputable section
namespace GenusStarkCompletionGerm
open RiemannJensen Complex
open scoped Topology
variable (K : Type) [Field K] [NumberField K]

def factor (s : ℂ) : ℂ :=
  s*(s-1)/2 * (dedekindDiscriminantAbs K : ℂ)^(s/2) *
    dedekindGammaR s ^ dedekindRealPlaces K * dedekindGammaC s ^ dedekindComplexPlaces K

private theorem gammaC_ne {s : ℂ} (p : 0 < s.re) : Gammaℂ s ≠ 0 := by
  rw [Gammaℂ_def]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (cpow_ne_zero_iff.mpr (Or.inl
    (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero))))) (Gamma_ne_zero_of_re_pos p)

theorem xi_zero_iff {s : ℂ} (p : 0 < s.re) (off : s ≠ 1) :
    entireDedekindXi K s = 0 ↔ analyticDedekindZeta K s = 0 := by
  rw [entireDedekindXi_eq_product_of_pos_re K s p off]
  have s0 : s ≠ 0 := by rintro rfl; norm_num at p
  have nz : factor K s ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero
    (div_ne_zero (mul_ne_zero s0 (sub_ne_zero.mpr off)) (by norm_num))
    (cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr (dedekindDiscriminantAbs_pos K).ne'))))
    (pow_ne_zero _ (Gammaℝ_ne_zero_of_re_pos p))) (pow_ne_zero _ (gammaC_ne p))
  exact mul_eq_zero.trans (or_iff_right nz)

theorem zeta_simple {s : ℂ} (p : 0 < s.re) (off : s ≠ 1)
    (h : entireDedekindXi K s = 0 → deriv (entireDedekindXi K) s ≠ 0)
    (r : analyticDedekindZeta K s = 0) : deriv (analyticDedekindZeta K) s ≠ 0 := by
  intro d
  have gr := ((differentiable_Gammaℝ_inv s).inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos p)))
  have gc := ((differentiable_Gammaℂ_inv s).inv (inv_ne_zero (gammaC_ne p)))
  change DifferentiableAt ℂ (fun t => ((Gammaℝ t)⁻¹)⁻¹) s at gr
  change DifferentiableAt ℂ (fun t => ((Gammaℂ t)⁻¹)⁻¹) s at gc
  have gr' : DifferentiableAt ℂ Gammaℝ s := by simpa only [inv_inv] using gr
  have gc' : DifferentiableAt ℂ Gammaℂ s := by simpa only [inv_inv] using gc
  have dn : (dedekindDiscriminantAbs K : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (dedekindDiscriminantAbs_pos K).ne'
  have diff : DifferentiableAt ℂ (factor K) s :=
    (((((differentiableAt_id.mul (differentiableAt_id.sub_const _)).div_const _).mul
      ((differentiableAt_id.div_const _).const_cpow (Or.inl dn))).mul (gr'.pow _)).mul (gc'.pow _))
  have nh := isOpen_compl_singleton.mem_nhds (show s ∈ ({1}ᶜ : Set ℂ) from off)
  have germ : entireDedekindXi K =ᶠ[𝓝 s] (fun t => factor K t * analyticDedekindZeta K t) := by
    filter_upwards [nh,(isOpen_lt continuous_const Complex.continuous_re).mem_nhds p] with t ht hp
    exact entireDedekindXi_eq_product_of_pos_re K t hp ht
  have hd := diff.hasDerivAt.mul (((analyticDedekindZeta_holomorphic K) s off).differentiableAt nh).hasDerivAt
  apply h ((xi_zero_iff K p off).mpr r)
  exact germ.deriv_eq.trans (hd.deriv.trans (by rw [r,d]; ring))

end GenusStarkCompletionGerm
#print axioms GenusStarkCompletionGerm.zeta_simple
