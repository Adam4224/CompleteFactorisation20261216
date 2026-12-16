module

public import BitGenusCMTrace
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-! Rescale the two complex embeddings so that the imaginary part
of the ordinary Hermitian product is exactly the integral polarization. -/
noncomputable section
namespace BitGenusCM
open LPPActualPicard LPPIntegralClass LPPWeilFieldModel LPPQuarticRealSubfield
open LPPWeilBox LPPWeilRootPairing LPPPositiveCMType LPPPositiveCMPlace LPPWeilGaloisQuartic
open LPPNativeDeligne LPPNativeDeligneConditions LPPTraceDualLattice LPPIntegralTrace
open LPPPolarizedTrace LPPPolarizedInvolution LPPPrincipalLattice LPPDeligneTraceForm
open LPPDeligneFrobenius BitGenusWittCM
open scoped ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000

open scoped InnerProductSpace
variable {p : ℕ} {a b : ℤ} {R : Regular p a b}

abbrev V := EuclideanSpace ℂ (Fin 2)
def E (z w : V) : ℝ := (inner ℂ z w).im

namespace CM
variable (C : CMChoice R) (J : Pairs p a b)

def root : Fin 2 → Roots p a b := ![C.high,C.low]
def σ (j : Fin 2) := place C (root C j)

theorem im_pos (j : Fin 2) : 0 < (σ C j (iota p a b)).im := by
  fin_cases j
  · exact C.high_oriented
  · exact C.low_oriented

theorem re_zero (j : Fin 2) : (σ C j (iota p a b)).re = 0 :=
  imaginary R (emb C (root C j))

def factor (j : Fin 2) := (σ C j J.1.beta).re * (σ C j (iota p a b)).im

theorem factor_pos (j : Fin 2) : 0 < factor C J j := mul_pos (J.2 _) (im_pos C j)

def scale (j : Fin 2) := Real.sqrt (2 / factor C J j)

theorem scale_pos (j : Fin 2) : 0 < scale C J j :=
  Real.sqrt_pos.mpr (div_pos (by norm_num) (factor_pos C J j))

theorem scale_sq (j : Fin 2) : scale C J j ^ 2 * factor C J j = 2 := by
  have h := factor_pos C J j
  rw [scale,Real.sq_sqrt (by positivity),div_mul_cancel₀ _ h.ne']

def vector : LPPIntegralClass.CM p a b →ₗ[ℚ] V where
  toFun x := WithLp.toLp 2 (fun j => (scale C J j : ℂ) * σ C j x)
  map_add' x y := by
    ext j
    change (scale C J j : ℂ) * σ C j (x+y) = _ + _
    rw [map_add,mul_add]
    rfl
  map_smul' r x := by
    apply PiLp.ext
    intro j
    change (scale C J j : ℂ) * σ C j (r • x) = r • ((scale C J j : ℂ) * σ C j x)
    rw [map_smul,mul_smul_comm]

theorem vector_apply (x : LPPIntegralClass.CM p a b) (j : Fin 2) :
    vector C J x j = (scale C J j : ℂ) * σ C j x := rfl

theorem vector_injective : Function.Injective (vector C J) := by
  intro x y e
  have h := congrArg (fun z : V => z 0) e
  apply (quarticEquiv R.large R.box R.regular).symm.injective
  let : Fact (Irreducible (Quartic p a b)) := ⟨LPPWeilIrreducible.actual R.large R.box R.regular⟩
  apply (emb C (root C 0)).injective
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (scale_pos C J 0).ne') h

def coeff : LPPIntegralClass.CM p a b :=
  (↑J.1.beta⁻¹ : LPPIntegralClass.CM p a b) * etaInv (p:ℤ) a b

theorem coeff_spec (j : Fin 2) :
    σ C j (coeff J) * ((factor C J j : ℂ) * Complex.I) = 1 := by
  have e : (factor C J j : ℂ) * Complex.I =
      σ C j ((J.1.beta : LPPIntegralClass.CM p a b) * iota p a b) := by
    rw [map_mul]
    apply Complex.ext <;>
      simp [factor,Complex.mul_re,Complex.mul_im,re_zero,real_image R J.1.real]
  have inv : iota p a b * etaInv (p:ℤ) a b = 1 :=
    etaInverse _ _ _ (positiveDenominator R.large R.box).ne'
  rw [e,← map_mul,coeff,mul_mul_mul_comm,Units.inv_mul,mul_comm (etaInv _ _ _),inv,one_mul,map_one]

theorem coeff_apply (j : Fin 2) (z : ℂ) :
    (scale C J j ^ 2) * z.im = 2 * (σ C j (coeff J) * z).re := by
  have e : 2 * σ C j (coeff J) = -(scale C J j : ℂ)^2 * Complex.I := by
    apply mul_right_cancel₀ (b := (factor C J j : ℂ) * Complex.I)
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr (factor_pos C J j).ne') Complex.I_ne_zero)
    rw [mul_assoc,coeff_spec,mul_one,mul_mul_mul_comm,Complex.I_mul_I]
    have q : (scale C J j : ℂ)^2 * (factor C J j : ℂ) = 2 := by
      exact_mod_cast scale_sq C J j
    rw [neg_mul,q]
    ring
  have g := congrArg Complex.re (congrArg (· * z) e)
  rw [mul_assoc] at g
  simpa [Complex.mul_re,Complex.mul_im,← Complex.ofReal_pow] using g.symm

theorem trace_term (x y : LPPIntegralClass.CM p a b) (j : Fin 2) :
    (vector C J y j * conj (vector C J x j)).im =
      2 * (σ C j (coeff J * (y * bar p a b x))).re := by
  rw [map_mul,map_mul,embedding_conjugate R,← coeff_apply,vector_apply,vector_apply,
    map_mul,Complex.conj_ofReal,mul_mul_mul_comm,← sq,← Complex.ofReal_pow]
  rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]

theorem form (x y : LPPIntegralClass.CM p a b) :
    E (vector C J x) (vector C J y) = (lambdaTrace (p:ℤ) a b J.1.beta x y : ℝ) := by
  have eq : lambdaTrace (p:ℤ) a b J.1.beta x y =
      Algebra.trace ℚ (LPPIntegralClass.CM p a b) (coeff J * (y * bar p a b x)) := by
    unfold lambdaTrace paired tracePair coeff bar
    congr 1
    ring
  rw [E,PiLp.inner_apply,Fin.sum_univ_two,RCLike.inner_apply,RCLike.inner_apply,
    Complex.add_im,eq,real_trace C]
  exact congrArg₂ (· + ·) (trace_term C J x y 0) (trace_term C J x y 1)

def period : J.1.ideal →ₗ[ℤ] V :=
  ((vector C J).restrictScalars ℤ).comp (J.1.ideal.subtype.restrictScalars ℤ)

theorem period_injective : Function.Injective (period C J) :=
  (vector_injective C J).comp Subtype.val_injective

theorem integral (x y : J.1.ideal) :
    E (period C J x) (period C J y) =
      (principal R.large R.box R.regular J.1 x y : ℝ) := by
  have h := form C J x.val y.val
  rw [← principal_eq R.large R.box R.regular J.1 x y,Rat.cast_intCast] at h
  exact h

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.integral
