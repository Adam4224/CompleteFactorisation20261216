module
public import GenusQuarticAnalyticInputs
@[expose] public section

/-! Astra 6.2. Stark's double-zero test on the actual Dedekind zero divisor. -/
noncomputable section
namespace GenusStarkZeroCopies
open RiemannJensen GenusQuarticAnalyticInputs Complex
open scoped Topology
variable (K : Type) [Field K] [NumberField K]
local notation "G" => entireDedekindXi K

theorem nonzero_right {z : ℂ} (h : 1 < z.re) : G z ≠ 0 := by
  have p := zero_lt_one.trans h
  have z0 : z ≠ 0 := by rintro rfl; norm_num at h
  have z1 : z ≠ 1 := by rintro rfl; norm_num at h
  have gr : dedekindGammaR z ≠ 0 := by
    rw [dedekindGammaR, Gammaℝ_def]
    exact mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero)))
      (Gamma_ne_zero_of_re_pos (by simpa using half_pos p))
  have gc : dedekindGammaC z ≠ 0 := by
    rw [dedekindGammaC, Gammaℂ_def]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (cpow_ne_zero_iff.mpr (Or.inl
      (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero))))) (Gamma_ne_zero_of_re_pos p)
  rw [entireDedekindXi_eq_product_of_one_lt_re K z h]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (div_ne_zero (mul_ne_zero z0 (sub_ne_zero.mpr z1)) (by norm_num))
    (cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr (dedekindDiscriminantAbs_pos K).ne'))))
    (pow_ne_zero _ gr)) (pow_ne_zero _ gc))
    (EulerProductBridge.P6B.ZetaNeZero.dedekindZeta_ne_zero K h)

theorem reflected_deriv (z : ℂ) : deriv G (1-z) = -deriv G z := by
  have h := ((entireDedekindXi_entire K _).hasDerivAt.comp z ((hasDerivAt_id z).const_sub 1))
  have e : (fun x : ℂ => G (1-x)) = G := funext (entireDedekindXi_functional K)
  change HasDerivAt (fun x : ℂ => G (1-x)) _ z at h
  rw [e] at h
  simpa using (congrArg Neg.neg h.deriv).symm

theorem order_two {z : ℂ} (r : G z = 0) (d : deriv G z = 0) :
    2 ≤ analyticOrderNatAt G z := by
  have a := (entireDedekindXi_entire K).analyticAt
  have finite := AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (U := Set.univ)
    (fun x _ => a x) isPreconnected_univ (Set.mem_univ (0 : ℂ)) (Set.mem_univ z)
    (by rw [(a 0).analyticOrderAt_eq_zero.mpr (GenusQuarticCompletion.endpoints K).1]; simp)
  have h : ((2:ℕ) : ENat) ≤ analyticOrderAt G z := by
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (a z)).mpr
    intro i hi
    interval_cases i <;> simpa [r,d]
  rw [← Nat.cast_analyticOrderNatAt finite] at h
  exact_mod_cast h

def kernel (u : ℝ) (z : ℂ) : ℝ :=
  (((u:ℂ)-z)⁻¹).re + (((u:ℂ)-(1-z))⁻¹).re

theorem kernel_nonneg {u : ℝ} (hu : 1 < u) (i : RootCopies K) : 0 ≤ kernel u i.1.val := by
  have upper : i.1.val.re ≤ 1 := le_of_not_gt (fun h => nonzero_right K h i.1.property)
  have lower : 0 ≤ i.1.val.re := by
    by_contra! h
    have h' : 1 < (1-i.1.val).re := by simp; linarith
    exact nonzero_right K h' ((entireDedekindXi_functional K _).trans i.1.property)
  unfold kernel
  simp only [inv_re, sub_re, ofReal_re, one_re]
  exact add_nonneg (div_nonneg (by linarith) (normSq_nonneg _))
    (div_nonneg (by linarith) (normSq_nonneg _))

theorem kernel_sum {u : ℝ} (hu : 1 < u) :
    HasSum (fun i : RootCopies K => kernel u i.1.val) (2*(logDeriv G (u:ℂ)).re) := by
  obtain ⟨B,h⟩ := GenusQuarticHadamard.logDeriv_hasSum K
  have nz := nonzero_right K (z := (u:ℂ)) hu
  have h₁ := h (u:ℂ) nz
  have h₂ := h (1-(u:ℂ)) (by rwa [entireDedekindXi_functional])
  have ld : logDeriv G (1-(u:ℂ)) = -logDeriv G (u:ℂ) := by
    rw [logDeriv_apply,logDeriv_apply,reflected_deriv,entireDedekindXi_functional,neg_div]
  have diff := (h₁.sub h₂).map Complex.reCLM Complex.reCLM.continuous
  apply (copies K).hasSum_iff.mp
  convert diff using 1
  · funext i
    let z := GenusQuarticHadamard.zero K i
    have e : 1-(u:ℂ)-z = -((u:ℂ)-(1-z)) := by ring
    change kernel u z = ((1/((u:ℂ)-z)+1/z)-(1/(1-(u:ℂ)-z)+1/z)).re
    rw [e]
    simp only [kernel,one_div,inv_neg,Complex.sub_re,Complex.add_re,Complex.neg_re]
    ring
  · change _ = ((logDeriv G (u:ℂ)-B) - (logDeriv G (1-(u:ℂ))-B)).re
    rw [ld]
    simp
    <;> ring

/-- A double zero and its reflected double zero consume at least this much
of the logarithmic derivative. All four copies belong to the actual divisor. -/
theorem double_zero_cost {β u : ℝ} (half : 1/2 < β) (hi : β < 1) (hu : 1 < u)
    (r : G (β:ℂ) = 0) (d : deriv G (β:ℂ) = 0) :
    2 / (u-β) ≤ (logDeriv G (u:ℂ)).re := by
  classical
  let z : ℂ := β
  let w : ℂ := 1-z
  have rw₀ : G w = 0 := (entireDedekindXi_functional K z).trans r
  have dw : deriv G w = 0 := by rw [show w = 1-z from rfl, reflected_deriv, d, neg_zero]
  have nz := order_two K r d
  have nw := order_two K rw₀ dw
  let a : RootCopies K := ⟨⟨z,r⟩,⟨0,lt_of_lt_of_le (by decide : 0 < 2) nz⟩⟩
  let b : RootCopies K := ⟨⟨z,r⟩,⟨1,nz⟩⟩
  let c : RootCopies K := ⟨⟨w,rw₀⟩,⟨0,lt_of_lt_of_le (by decide : 0 < 2) nw⟩⟩
  let e : RootCopies K := ⟨⟨w,rw₀⟩,⟨1,nw⟩⟩
  have zw : z ≠ w := by
    intro h
    have eq := congrArg Complex.re h
    change β = (1-(β:ℂ)).re at eq
    simp only [Complex.sub_re,Complex.one_re,Complex.ofReal_re] at eq
    linarith
  have ab : a ≠ b := fun h => by
    have := congrArg (fun i : RootCopies K => i.2.val) h
    exact Nat.zero_ne_one this
  have ce : c ≠ e := fun h => by
    have := congrArg (fun i : RootCopies K => i.2.val) h
    exact Nat.zero_ne_one this
  have ne {i j : RootCopies K} (h : i.1.val ≠ j.1.val) : i ≠ j :=
    fun eq => h (congrArg (fun t : RootCopies K => t.1.val) eq)
  have ac : a ≠ c := ne zw
  have ae : a ≠ e := ne zw
  have bc : b ≠ c := ne zw
  have be : b ≠ e := ne zw
  have H := kernel_sum K hu
  have bound := H.summable.sum_le_tsum {a,b,c,e} (fun i _ => kernel_nonneg K hu i)
  rw [H.tsum_eq] at bound
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
    Finset.mem_singleton, ab, ac, ae, bc, be, ce, or_self, not_false_eq_true] at bound
  change kernel u z + (kernel u z + (kernel u w + kernel u w)) ≤ _ at bound
  have kz : kernel u z = (u-β)⁻¹ + (u-(1-β))⁻¹ := by
    simp only [kernel,z,← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_inv,Complex.ofReal_re]
  have kw : kernel u w = kernel u z := by simp [kernel,w,add_comm]
  rw [kw,kz] at bound
  have pos : 0 ≤ (u-(1-β))⁻¹ := inv_nonneg.mpr (by linarith)
  rw [div_eq_mul_inv]
  linarith

theorem simple {β d : ℝ} (dp : 0 < d) (half : 1/2 < β) (lo : 1-d ≤ β) (hi : β < 1)
    (budget : (logDeriv G ((1+3*d:ℝ):ℂ)).re ≤ 11/(24*d)) (r : G (β:ℂ) = 0) :
    deriv G (β:ℂ) ≠ 0 := by
  intro h
  have cost := double_zero_cost K (u:=1+3*d) half hi (by linarith) r h
  have pos : 0 < 1+3*d-β := by linarith
  have rel := (div_le_div_iff₀ pos (by positivity : 0 < 24*d)).mp (cost.trans budget)
  linarith

end GenusStarkZeroCopies
#print axioms GenusStarkZeroCopies.kernel_sum
#print axioms GenusStarkZeroCopies.simple
