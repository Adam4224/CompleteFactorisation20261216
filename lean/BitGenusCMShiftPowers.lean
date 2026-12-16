module

public import BitGenusCMSingleShift

@[expose] public section

/-! Iteration of the congruence along a rational displacement. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
open Real Periods

namespace Periods
open Riemann
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic}
open Normalized
variable {O : ValuationSubring ℂ} {n m k : ℕ}

variable {F G : V → ℂ}

variable {f g : Fn L O} {N : L.Normalized O} {v x : V}

open Precision
variable {μ : O.ValueGroup} {z : Q L} {P : V → ℂ}


namespace Vicinity
variable (h : Vicinity N P z μ)
include h

theorem iterated :
    ∃ (g : Q L → Precision.Ring O μ) (a : Precision.Ring O μ),
      (∀ x y, g (x+y) = g x * g y) ∧ (∀ i, g (L.period i) = 1) ∧
      a ^ 2 = cut O μ (P z.val) ∧
      ∀ (k : ℕ) (y : Q L), cut O μ (shift 1 y.val N.f.unitary (k • z.val)) =
        a^(k^2) * g y ^ k * cut O μ (N.f.unitary y.val) := by
  obtain ⟨g,a,u,add,per,ha,e⟩ := h.shift_law
  let B (x : Q L) := g x * cut O μ (phase x.val z.val)
  have mulB (x y : Q L) : B (x+y) = B x * B y := by
    unfold B
    rw [add,show (x+y).val = x.val+y.val from rfl,phase_add,
      Precision.mul μ (val_phase O x.property z.property).le (val_phase O y.property z.property).le]
    ring
  let f (x : Q L) := cut O μ (N.f.unitary x.val)
  have step (x : Q L) : f (x+z) = a * B x * f x := by
    have eq : phase x.val z.val * shift 1 x.val N.f.unitary z.val = N.f.unitary (x+z).val := by
      rw [shift,pow_one,phase_neg',mul_inv_cancel_left₀ (phase_ne _ _),add_comm]
      rfl
    unfold f B
    rw [← eq,Precision.mul μ (val_phase O x.property z.property).le (by
      rw [shift_mag x.property z.property]
      exact N.integral h.frame.two (L.rational.add_mem z.property x.property)),e]
    ring
  have key : B z = a^2 := by
    obtain ⟨w,hw,_,hw₁,_⟩ := N.center 0
    let t : Q L := ⟨w,hw⟩
    have sym (x : Q L) : f (-x) = f x := congrArg (cut O μ) (N.symmetric x.val)
    have ft : f t = 1 := by unfold f; rw [show N.f.unitary t.val = 1 from hw₁,Precision.one]
    have r := step (-(t+z))
    rw [neg_add,neg_add_cancel_right,sym,← neg_add,sym,step,ft,mul_one] at r
    have v : B (-(t+z)) * (B t * B z) = 1 := by
      rw [← mulB,← mulB,neg_add_cancel]
      have g₀ : g 0 = 1 := by simpa using per 0
      simp [B,g₀]
    linear_combination B z * r + a^2 * v
  have nB (k : ℕ) : B (k • z) = a ^ (2*k) := by
    induction k with
    | zero =>
      have g₀ : g 0 = 1 := by simpa using per 0
      simp [B,g₀]
    | succ k ih => rw [succ_nsmul,mulB,ih,key,Nat.mul_succ,pow_add]
  have it (k : ℕ) (x : Q L) : f (x+k • z) = a^(k^2) * B x^k * f x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [succ_nsmul,← add_assoc,step,mulB,nB,ih,
        show (k+1)^2 = k^2 + 2*k + 1 by ring,pow_add,pow_add,pow_succ (B x)]
      ring
  refine ⟨g,a,add,per,ha,fun k y => ?_⟩
  have s := L.rational.nsmul_mem z.property k
  rw [shift,pow_one,Precision.mul μ (val_phase O y.property (L.rational.neg_mem s)).le
    (N.integral h.frame.two (L.rational.add_mem s y.property)),add_comm (k • z.val)]
  change _ * f (y+k • z) = _
  rw [it]
  unfold B f
  have p : cut O μ (phase y.val (-(k • z.val))) * cut O μ (phase y.val z.val)^k = 1 := by
    rw [← power μ (val_phase O y.property z.property).le,← phase_nsmul',
      ← Precision.mul μ (val_phase O y.property (L.rational.neg_mem s)).le
        (val_phase O y.property s).le,← phase_add',neg_add_cancel,phase_zero',Precision.one]
  rw [mul_pow]
  linear_combination a ^ (k^2) * g y ^ k * cut O μ (N.f.unitary y.val) * p
end Vicinity

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Vicinity.iterated
