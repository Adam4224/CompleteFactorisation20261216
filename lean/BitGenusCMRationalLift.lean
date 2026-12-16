module

public import BitGenusCMScalarGrowth

@[expose] public section

/-! Projective equivalence of branches has a rational lift through the two
original CM lattices. No Tate or Torelli input is used. -/
noncomputable section
namespace BitGenusCM
open LPPActualPicard LPPWeilBox BitGenusWittCM BitGenusPeriodic Periods
open Periods.Normalized BitGenusTheta BitGenusGeometricMark Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000

namespace CM
variable {p : ℕ} {a b : ℤ} {R : Regular p a b} [Fact p.Prime]
variable (D : Common R) (J : Pairs p a b)
variable (ord : ¬(p:ℤ) ∣ b) (reg : ¬∃d : ℤ, d^2 = deltaTwo p a b)
variable {D J ord reg} {I : Pairs p a b} {P : Chart D I ord reg} {Q : Chart D J ord reg}
variable {e : (thetaSet D I ord reg).S ≃ (thetaSet D J ord reg).S}

theorem PeriodicIso.inverse_rational (u : PeriodicIso P Q) :
    Sends.Rational u.iso.symm.toAddMonoidHom := by
  obtain ⟨m,hm,h⟩ := lattice_index J R I
  have n : (m:LPPIntegralClass.CM p a b) ≠ 0 := by
    intro z
    have t := congrArg (σ D.choice 0) z
    rw [map_natCast,map_zero] at t
    exact (Nat.cast_ne_zero.mpr hm.ne' : (m:ℂ) ≠ 0) t
  have c := unit_cm R n
  have s := Sends.natural m h
  exact u.rational_of_growth n s (scalar_growth c.unit s D)

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.PeriodicIso.inverse_rational
