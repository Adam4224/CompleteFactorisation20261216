module

public import BitGenusCMSlopeTrace

@[expose] public section

/-! The map between two scaled period spaces and an integral map on
the source together give a scalar multiple of its Hermitian form. -/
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

open BitGenusPeriodic LPPInvertibleLattice
open scoped nonZeroDivisors
namespace CM
variable (C : CMChoice R) {I J : Pairs p a b} (c : (LPPIntegralClass.CM p a b)ˣ)
open BitGenusRosati

def gain (I J : Pairs p a b) (i : Fin 2) :=
  (scale C J i : ℂ) / scale C I i * σ C i c

def across (I J : Pairs p a b) : Module.End ℂ V where
  toFun z := WithLp.toLp 2 (fun i => gain C c I J i * z i)
  map_add' z w := by apply PiLp.ext;intro i;exact mul_add _ _ _
  map_smul' r z := by apply PiLp.ext;intro i;exact mul_left_comm _ _ _

theorem across_apply (I J : Pairs p a b) (x : V) (i) :
    across C c I J x i = gain C c I J i * x i := rfl

theorem across_vector (I J : Pairs p a b) (x : LPPIntegralClass.CM p a b) :
    across C c I J (vector C I x) = vector C J (c*x) := by
  apply PiLp.ext
  intro i
  rw [across_apply,gain,vector_apply,vector_apply,map_mul]
  have n := Complex.ofReal_ne_zero.mpr (scale_pos C I i).ne'
  field_simp

theorem scale_eq (I : Pairs p a b) (i : Fin 2) :
    (scale C I i : ℂ)^2 * factor C I i = 2 := by exact_mod_cast scale_sq C I i

theorem gain_sq (I J : Pairs p a b) (i : Fin 2) :
    gain C c I J i * conj (gain C c I J i) = σ C i (ratio I J c) := by
  have beta (L : Pairs p a b) : (factor C L i : ℂ) =
      σ C i L.1.beta * (σ C i (iota p a b)).im := by
    have t : ((σ C i L.1.beta).re:ℂ) = σ C i L.1.beta := by
      apply Complex.ext <;> simp [real_image R L.1.real]
    rw [factor,Complex.ofReal_mul,t]

  have e : σ C i (ratio I J c) * factor C J i =
      (σ C i c * conj (σ C i c)) * factor C I i := by
    rw [beta,beta,← mul_assoc,← map_mul,ratio_spec,map_mul,← mul_assoc]
    change σ C i (c.val * bar p a b c) * _ * _ = _
    rw [map_mul,embedding_conjugate R]
  have n := Complex.ofReal_ne_zero.mpr (scale_pos C I i).ne'
  have k := Complex.ofReal_ne_zero.mpr (factor_pos C J i).ne'
  rw [gain,map_mul,map_div₀,Complex.conj_ofReal,Complex.conj_ofReal,mul_mul_mul_comm,← sq,div_pow]
  apply mul_right_cancel₀ k
  rw [e]
  field_simp
  linear_combination (σ C i c * conj (σ C i c)) * scale_eq C J i -
    (σ C i c * conj (σ C i c)) * scale_eq C I i

theorem across_balanced (h : Sends I J c) :
    ∃ (s : LPPIntegralClass.CM p a b) (m n : ℕ), 0 < m ∧ 0 < n ∧ Sends I I s ∧
      ∀ x y : V, (m:ℂ)*inner ℂ (across C c I J x) (across C c I J y) +
      2*inner ℂ (diagonal C s x) (diagonal C s y) = n*inner ℂ x y := by
  obtain ⟨s,m,n,hm,hn,hs,k⟩ := complement C c h
  refine ⟨s,m,n,hm,hn,hs,fun x y => ?_⟩
  simp only [PiLp.inner_apply,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have v := k i
  rw [← gain_sq C c I J i] at v
  simp only [RCLike.inner_apply,across_apply,component,map_mul]
  linear_combination (y i * conj (x i)) * v

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.across_balanced
