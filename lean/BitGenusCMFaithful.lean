module

public import BitGenusCMKernelCharacter

@[expose] public section

/-! The projective coordinates separate all points of order prime to p. -/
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

namespace Normalized
variable (N : L.Normalized O)



open Projective
variable {N}
namespace Frame
variable (T : N.Frame)

theorem kernel_phase {z : Q L} (hz : T.uniformize z = 0) (m : M) :
    rho O (L.period m) z ^ 2 = 1 := by
  obtain ⟨a,ha,e⟩ := T.kernel_character hz
  let t := mid (L.hpoint m)
  have eq (x : Q L) : N.coord (x+t) 0 = rho O (L.period m) x * N.coord x m := by
    unfold t
    rw [N.coord_shift,L.per_zero,rho_zero,one_mul,zero_add]
  obtain ⟨w,hw,hu⟩ := N.value_unit
  let b : Q L := ⟨w,(L.rational_iff _).mpr ⟨2,by decide,hw⟩⟩
  let x := mid b - t
  have nz : N.coord x m ≠ 0 := by
    intro h
    have l := eq x
    rw [h,mul_zero,show x+t = mid b from sub_add_cancel _ _,coord,L.per_zero,
      rho_zero,one_mul,hp_zero,add_zero,twice_mid] at l
    exact one_ne_zero (hu.symm.trans l)
  have r := eq (x+z)
  have s : rho O z t ^ 4 = (rho O (L.period m) z)⁻¹ := by
    rw [show 4 = 2*2 by decide,pow_mul,sq (rho O z t),← rho_add',show t+t = L.hpoint m from twice_mid _,
      sq,← rho_add',hp_twice,rho_swap]
  rw [add_right_comm,e,e,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,eq,
    rho_add',rho_add',mul_pow,s] at r
  have u : (rho O (L.period m) z)⁻¹ = rho O (L.period m) z := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero ha
      (pow_ne_zero 4 (rho_ne O z x))) (rho_ne O (L.period m) x)) nz)
    linear_combination r
  rw [sq,← u]
  exact (congrArg ((rho O (L.period m) z)⁻¹ * ·) u).trans (inv_mul_cancel₀ (rho_ne _ _ _))

theorem faithful {z : Q L} (hz : T.uniformize z = 0) {n : ℕ} (unit : O.valuation n = 1)
    (tor : n • L.proj z.val = 0) : L.proj z.val = 0 := by
  rw [← map_nsmul,L.proj_zero] at tor
  obtain ⟨b,hb⟩ := tor
  rw [L.proj_zero]
  apply (L.self_dual z.val).mpr
  intro i
  apply (L.phase_full _ _).mp
  have v := val_phase O (L.rational_period i) z.property
  apply unramified_root unit (by rw [map_pow,v,one_pow])
  · rw [← pow_mul,mul_comm,pow_mul,← phase_nsmul',← hb,sq,← phase_add',phase_even]
  rw [red_pow v.le]
  exact T.kernel_phase hz i
end Frame

end Normalized

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.Frame.faithful
