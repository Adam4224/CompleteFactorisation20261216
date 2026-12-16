module

public import BitGenusCMSimilitude

@[expose] public section

/-! Translation laws and centering for the product attached to a similitude. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 8500
open Real Periods

namespace Periods
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic}
variable {p k n : ℕ}

namespace Similitude
variable (S : L.Similitude p)

theorem τ_unitary (f : L.Section ε) (m : M) (z : V) :
    τ (L.ι m) f.unitary z = L.χ ε m * f.unitary z := by
  rw [τ,phase_neg',f.unitary_period]
  field_simp [phase_ne]

theorem τ_shift (f : L.Section ε) (m : M) (w z : V) :
    τ (L.ι m) (τ w f.unitary) z =
      phase (L.ι m) w ^ 2 * (L.χ ε m * τ w f.unitary z) := by
  rw [τ_comm,τ,τ_unitary,τ]
  ring

variable [NeZero k]
theorem τ_combine (e : 2*p+n = k^2) (F G : V → ℂ) (m : M) (z : V) :
    τ (k • L.ι m) (S.combine k n F G) z =
      τ (S.A (L.ι m)) F (S.A (divV k z)) ^ 2 * τ (L.ι m) G (divV k z) ^ n := by
  have ph : phase (k • L.ι m) (-z) = phase (L.ι m) (-divV k z) ^ (2*p+n) := by
    rw [e,sq,phase_nsmul,pow_mul,← phase_nsmul' _ (-divV k z),smul_neg,mul_divV]
  rw [τ,ph,combine,divV_add,divV_mul,map_add,τ,τ,← map_neg,S.phase_scale,
    pow_add,mul_comm 2 p,pow_mul]
  ring

theorem twisted (e : 2*p+2*n = k^2) (f : L.Section ε) (u w : V) (m : M) (z : V) :
    τ (k • L.ι m) (S.combine k (2*n) (τ u f.unitary) (τ w f.unitary)) z =
      phase (L.ι m) ((2:ℕ) • S.B u + (2*n) • w) ^ 2 *
        S.combine k (2*n) (τ u f.unitary) (τ w f.unitary) z := by
  obtain ⟨b,hb⟩ := S.period m
  rw [S.τ_combine e,combine,hb,τ_shift,τ_shift,← hb,S.phase_adj,
    phase_add',phase_nsmul',phase_nsmul',pow_mul]
  have h (q : M) : L.χ ε q ^ 2 = 1 := (sq _).trans (L.χ_sq ε q)
  simp only [mul_pow,pow_mul,h,one_mul]
  ring

theorem center_fixed (e : 2*p+2*n = k^2) (f : L.Section ε) (u w : V) :
    L.Fixed k (τ (-divV k ((2:ℕ) • S.B u + (2*n) • w))
      (S.combine k (2*n) (τ u f.unitary) (τ w f.unitary))) := by
  intro b
  funext z
  rw [τ_comm,phase_nsmul,← phase_nsmul',smul_neg,mul_divV,phase_neg',τ,S.twisted e,τ]
  field_simp [phase_ne]

end Similitude
end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Similitude.center_fixed
