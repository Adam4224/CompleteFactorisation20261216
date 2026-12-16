module

public import BitGenusCMIntegralScalar
public import BitGenusCMAction

@[expose] public section

/-! An integral positive real multiplier has two positive eigenvalues.
Their first two power sums determine a complementary integral multiplier. -/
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

theorem ratio_sends (R : Regular p a b) (h : Sends I J c) : Sends I I (ratio I J c) := by
  intro x
  rw [← ratio_action R h.lattice c (fun _ => rfl) x]
  exact Subtype.property _

theorem trace_pair {r : LPPIntegralClass.CM p a b} (h : Sends I I r)
    (pos : Positive r) :
    ∃ t : ℕ, 0 < t ∧ (t:ℝ) = 2*(σ C 0 r).re + 2*(σ C 1 r).re := by
  let z := LinearMap.trace ℤ _ h.lattice
  have e : (z:ℝ) = 2*(σ C 0 r).re + 2*(σ C 1 r).re := by
    have q := real_trace C r
    rw [← scalar_trace R h.lattice r (fun _ => rfl),Rat.cast_intCast] at q
    exact q
  have p : 0 < (z:ℝ) := by
    rw [e]
    exact add_pos (mul_pos (by norm_num) (pos _)) (mul_pos (by norm_num) (pos _))
  have a : 0 < z := by exact_mod_cast p
  exact ⟨z.toNat,by omega,by rw [← e]; exact_mod_cast Int.toNat_of_nonneg a.le⟩

theorem complement (h : Sends I J c) :
    ∃ (s : LPPIntegralClass.CM p a b) (m n : ℕ), 0 < m ∧ 0 < n ∧ Sends I I s ∧
      ∀ i, (m:ℂ)*σ C i (ratio I J c) + 2*(σ C i s * conj (σ C i s)) = n := by
  let r := ratio I J c
  have real : bar p a b r = r := ratio_real I J c
  have pos : Positive r := ratio_positive R I J c
  have hr : Sends I I r := ratio_sends c R h
  obtain ⟨t,ht,e⟩ := trace_pair C hr pos
  obtain ⟨w,hw,v⟩ := trace_pair C (hr.comp hr)
    (positive_product R real real pos pos)
  let s := (t:LPPIntegralClass.CM p a b)-2*r
  have hs : Sends I I s := by
    intro x
    unfold s
    rw [sub_mul,← nsmul_eq_mul,mul_assoc,two_mul]
    exact I.1.ideal.sub_mem (I.1.ideal.toAddSubgroup.nsmul_mem x.property _)
      (I.1.ideal.add_mem (hr x) (hr x))
  refine ⟨s,4*t,t^2+2*w,by positivity,by positivity,hs,fun i => ?_⟩
  have a (i) : (σ C i r).im = 0 := real_image R real _
  simp only [map_mul,Complex.mul_re,a,mul_zero,sub_zero] at v
  have eq (i) : σ C i r = ((σ C i r).re:ℂ) := by
    apply Complex.ext <;> simp [a]
  change ((4*t:ℕ):ℂ)*σ C i r + 2*(σ C i s * conj (σ C i s)) = _
  unfold s
  simp only [map_sub (σ C i),map_natCast (σ C i),map_mul (σ C i),map_ofNat (σ C i)]
  rw [eq i]
  simp only [map_sub,map_mul,map_natCast,map_ofNat,Complex.conj_ofReal]
  have e' := congrArg Complex.ofReal e
  have v' := congrArg Complex.ofReal v
  push_cast at e' v' ⊢
  rw [e',v']
  fin_cases i <;> norm_num <;> ring

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.complement
