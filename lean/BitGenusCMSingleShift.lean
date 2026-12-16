module

public import BitGenusCMDisplacement

@[expose] public section

/-! Removing the second theta factor gives the multiplier for a single translate at any valuation precision. -/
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

theorem shift_law :
    ∃ (g : Q L → Precision.Ring O μ) (a : Precision.Ring O μ),
      (∀ x, IsUnit (g x)) ∧ (∀ x y, g (x+y) = g x * g y) ∧
      (∀ i, g (L.period i) = 1) ∧ a ^ 2 = cut O μ (P z.val) ∧
      ∀ y : Q L, cut O μ (shift 1 y.val N.f.unitary z.val) =
        a * g y * cut O μ (N.f.unitary y.val) := by
  obtain ⟨g,u,add,e⟩ := h.character
  have p := Precision.unit μ h.unit
  have per (i : M) : g (L.period i) = 1 := by
    have q : L.Twisted O 2 (L.period i).val P := by
      refine ⟨h.level.hol,fun b x => ?_,h.level.bound⟩
      change _ = phase (L.ι b) (L.ι i) ^ 2 * _
      rw [sq,← phase_add',phase_even,one_mul,h.level.law]
    have a := e (L.period i) _ q
    rw [h.origin,Precision.one,mul_one] at a
    exact p.mul_left_inj.mp (a.symm.trans (one_mul _).symm)
  obtain ⟨w,hw,hw₂,b,_⟩ := N.center 0
  let t : Q L := ⟨w,hw⟩
  have t₂ : g t * g t = 1 := by
    rw [← add]
    rw [← map_nsmul,two_smul,L.proj_zero] at hw₂
    obtain ⟨m,hm⟩ := hw₂
    rw [show t+t = L.period m from Subtype.ext hm.symm,per]
  let R (y : Q L) := cut O μ (shift 1 y.val N.f.unitary z.val)
  have base (y : Q L) : R y * R t =
      g y * g t * cut O μ (P z.val) * cut O μ (N.f.unitary y.val) := by
    have q := e (y+t) _ (N.twisted h.frame.two y.property hw)
    rw [twin_zero,b,mul_one,twin,Precision.mul μ (by
      rw [shift_mag y.property z.property]; exact N.integral h.frame.two (L.rational.add_mem z.property y.property))
      (by rw [shift_mag hw z.property]; exact N.integral h.frame.two (L.rational.add_mem z.property hw)),add] at q
    exact q
  have r : R t ^ 2 = cut O μ (P z.val) := by
    rw [sq,base,t₂,one_mul,show N.f.unitary t.val = 1 from b,Precision.one,mul_one]
  have ur : IsUnit (R t) := isUnit_of_mul_isUnit_left (show IsUnit (R t * R t) by
    rw [← sq,r]; exact p)
  refine ⟨g,R t * g t,u,add,per,by rw [mul_pow,r,sq (g t),t₂,mul_one],fun y => ?_⟩
  change R y = _
  apply ur.mul_left_inj.mp
  rw [base,← r]
  ring
end Vicinity

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Vicinity.shift_law
