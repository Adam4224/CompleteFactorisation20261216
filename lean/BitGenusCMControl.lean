module

public import BitGenusCMRecovery

@[expose] public section

/-! The CM action satisfies the integral recovery and uniform growth
conditions of the nondegeneracy criterion. -/
noncomputable section
namespace BitGenusCM
open LPPActualPicard LPPIntegralClass LPPWeilFieldModel LPPQuarticRealSubfield
open LPPWeilBox LPPWeilRootPairing LPPPositiveCMType LPPPositiveCMPlace LPPWeilGaloisQuartic
open LPPNativeDeligne LPPNativeDeligneConditions LPPTraceDualLattice LPPIntegralTrace
open LPPPolarizedTrace LPPPolarizedInvolution LPPPrincipalLattice LPPDeligneTraceForm
open LPPDeligneFrobenius BitGenusWittCM
open scoped ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000

open scoped InnerProductSpace
variable {p : ℕ} {a b : ℤ} {R : Regular p a b}

open Module Periods Periods.Normalized
open LPPIntegralFrobenius
namespace CM
variable (C : CMChoice R)

def actions : Actions := fun i => Φ C ^ i.val

theorem power_apply (n : ℕ) (x : V) :
    (Φ C ^ n) x = diagonal C (rationalRoot p a b ^ n) x := by
  induction n with
  | zero => rw [pow_zero,pow_zero,diagonal_one]; rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,ih,diagonal_mul]
    rfl

theorem action_eq (i : Fin 4) (x : V) :
    actions C i x = diagonal C (powers R i) x := by rw [actions,power_apply,powers_eq]

theorem combo_eq (u : Fin 4 → ℕ) (x : V) :
    combo (actions C) u x = diagonal C (valueZ R (fun i => ↑(u i))) x := by
  simp only [combo,diagZ,natCast_zsmul,action_eq]

variable (J : Pairs p a b)

theorem action_integral : Integral (periods C J) (actions C) := by
  intro i m
  have e (n : ℕ) : ∃ b, (Φ C ^ n) ((periods C J).ι m) = (periods C J).ι b := by
    induction n with
    | zero => exact ⟨m,by rw [pow_zero]; rfl⟩
    | succ n ih =>
      obtain ⟨b,hb⟩ := ih
      rw [pow_succ',mul_apply_eq_comp,hb]
      exact (frobSim J C).period _
  exact e _

variable [Fact p.Prime] (D : Common R)

theorem acts_good (i : Fin 4) {x : V} (hx : x ∈ openLifts D J) :
    diagonal D.choice (powers R i) x ∈ openLifts D J := by
  rw [← action_eq,actions]
  generalize i.val = n
  induction n with
  | zero => rw [pow_zero]; exact hx
  | succ n ih => rw [pow_succ',mul_apply_eq_comp]; exact Φ_preserves D J ih

theorem recovery : (sectionData D J).Recovers (actions D.choice) := by
  intro u v ne
  let U := valueZ R (fun i => ↑(u i))
  let V' := valueZ R (fun i => ↑(v i))
  have hn : U - V' ≠ 0 := by
    apply sub_ne_zero.mpr
    exact fun e => ne (funext fun i => Int.ofNat_injective (congrFun (valueZ_inj e) i))
  obtain ⟨c,w,hc,hw⟩ := inverseZ R hn
  refine ⟨c,hc,fun x hx => ?_⟩
  rw [combo_eq,combo_eq,← diagonal_sub] at hx
  let y := diagonal D.choice (U-V') x
  have h : diagonal D.choice (valueZ R w) y ∈ openLifts D J := by
    rw [diagZ]
    exact (openLifts D J).sum_mem (fun i _ => (openLifts D J).zsmul_mem (acts_good J D i hx) _)
  have e : diagonal D.choice (c : LPPIntegralClass.CM p a b) x = c • x := by
    apply PiLp.ext
    intro i
    rw [component,map_natCast]
    exact (nsmul_eq_mul c (x i)).symm
  unfold y at h
  rw [← diagonal_mul,hw,e] at h
  exact h

theorem controlled : ∃ C, (sectionData D J).Controlled (actions D.choice) C := by
  let N := sectionData D J
  let L := surface D J
  obtain ⟨d,hd,h⟩ := (verschSim J D.choice).growth N (prime_two D)
  have e (r : ℕ) (x : V) (hx : x ∈ L.rational) :
      N.size x ^ (d^r) ≤ N.size ((Φ D.choice ^ r) x) ∧ (Φ D.choice ^ r) x ∈ L.rational := by
    induction r with
    | zero => rw [pow_zero,pow_zero,pow_one]; exact ⟨le_rfl,hx⟩
    | succ r ih =>
      rw [pow_succ,pow_mul,pow_succ',mul_apply_eq_comp]
      exact ⟨(pow_le_pow_left₀ zero_le ih.1 _).trans (h _ ih.2),
        linear_rat _ (frobSim J D.choice).period ih.2⟩
  refine ⟨d^4,fun i x hx => ?_⟩
  have le := Nat.pow_le_pow_right hd i.isLt.le
  exact (pow_le_pow_of_le_one zero_le (N.size_le (prime_two D) hx) le).trans (e i.val x hx).1

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.controlled
