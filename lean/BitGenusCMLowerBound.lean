module

public import BitGenusCMAnalyticDet

@[expose] public section

/-! At every positive extension degree, two copies of the periodic lattice subgroup exceed the projective fixed-point bound. -/
noncomputable section
namespace BitGenusCM
open LPPActualPicard LPPIntegralClass LPPWeilFieldModel LPPQuarticRealSubfield
open LPPWeilBox LPPWeilRootPairing LPPPositiveCMType LPPPositiveCMPlace LPPWeilGaloisQuartic
open LPPNativeDeligne LPPNativeDeligneConditions LPPTraceDualLattice LPPIntegralTrace
open LPPPolarizedTrace LPPPolarizedInvolution LPPPrincipalLattice LPPDeligneTraceForm
open LPPDeligneFrobenius BitGenusWittCM
open scoped ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000

open scoped InnerProductSpace
variable {p : ℕ} {a b : ℤ} {R : Regular p a b}

open BitGenusPeriodic Periods
namespace CM
variable [Fact p.Prime] (D : Common R) (J : Pairs p a b)

open Periods.Normalized


omit [Fact p.Prime] in
theorem abs_root (C : CMChoice R) (i : Fin 2) :
    ‖σ C i (rationalRoot p a b)‖^2 = p := by
  rw [← Complex.normSq_eq_norm_sq]
  apply Complex.ofReal_injective
  rw [Complex.normSq_eq_conj_mul_self,← embedding_conjugate R,← map_mul,norm_root,map_natCast,
    Complex.ofReal_natCast]

theorem gap {q r : ℝ} (h : 8100 ≤ q) (pos : 0 ≤ r) (le : 3*r ≤ 4*q+15)
    (x y : ℂ) (a : ‖x‖^2 = q) (b : ‖y‖^2 = q) :
    r^2 < 2 * (‖x-1‖^2 * ‖y-1‖^2) := by
  have g (z : ℂ) (e : ‖z‖^2 = q) : 95*q ≤ 100*‖z-1‖^2 := by
    have u := norm_sub_norm_le z (1:ℂ)
    rw [norm_one] at u
    have v : 90 ≤ ‖z‖ := by nlinarith [norm_nonneg z]
    nlinarith [mul_self_le_mul_self (show 0 ≤ ‖z‖-1 by linarith) u]
  have c := mul_le_mul (g x a) (g y b) (by linarith) (by positivity)
  have t : 100*r ≤ 134*q := by linarith
  nlinarith [mul_self_le_mul_self (by positivity) t,show 0 < q^2 by nlinarith]

theorem count_lower (ord : ¬(p:ℤ)∣b) {n : ℕ} (hn : 0 < n) (C : CMChoice R) :
    ((4*(p^n+3)+3)/3)^2 < 2 * Nat.card {y : A J // (F J)^[n] y = y} := by
  have large : 8100 ≤ p^n :=
    R.large.trans (Nat.le_self_pow hn.ne' p)
  have bound : 3*((4*(p^n+3)+3)/3) ≤ 4*p^n+15 := by omega
  let x := fun i => σ C i (rationalRoot p a b)^n
  have t (i) : ‖x i‖^2 = (p:ℝ)^n := by
    unfold x
    rw [norm_pow,pow_right_comm,abs_root]
  rw [card_fixed J R ord _ hn]
  apply (Nat.cast_lt (α := ℝ)).mp
  have h (z : ℤ) : (z.natAbs : ℝ) = |(z:ℝ)| := by simp
  rw [Nat.cast_mul,Nat.cast_ofNat,h,lattice_det J C,Fin.prod_univ_two,Nat.cast_pow]
  simp only [denominator,map_sub,map_pow,map_one,abs_mul,abs_of_nonneg (sq_nonneg (_:ℝ))]
  exact gap (r := (((4*(p^n+3)+3)/3 : ℕ) : ℝ)) (by exact_mod_cast large) (by positivity) (by exact_mod_cast bound)
    (x 0) (x 1) (t 0) (t 1)

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.count_lower
