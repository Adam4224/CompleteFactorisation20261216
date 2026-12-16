module

public import BitGenusCMScalarIsometry
public import BitGenusCMScaledPairing

@[expose] public section

/-! Realization of the polarized CM lattices as a family of genus-two
Jacobians in the original periodic and marked-quintic interfaces. -/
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
open BitGenusRosati BitGenusLatticeCurves BitGenusCurveDescent

variable {D J ord reg} {I : Pairs p a b} {P : Chart D I ord reg} {Q : Chart D J ord reg}

theorem PeriodicIso.small (u : PeriodicIso P Q) : SmallMap R I J := by
  obtain ⟨m,hm,c,h,e⟩ := u.inverse_rational
  exact integral_inverse R ord h u.iso.symm hm e (u.scaled_adjoint h e)

theorem small_of_related (h : BitGenusThetaSections.Related P.line.branches Q.line.branches) : SmallMap R I J := by
  obtain ⟨u⟩ := periodic_iso h
  exact u.small

theorem lift_input : LiftInput := by
  intro p _ _ _ a b R ord reg D _ I J h
  exact small_of_related (P := chosenChart D I ord reg) (Q := chosenChart D J ord reg) h

theorem chart_input : ChartInput := charts_of_lift lift_input

theorem jacobian_input : JacobianInput := jacobian chart_input

theorem realization_input : RealizationInput := realization chart_input

theorem rational_charts : BitGenusPlaneRealization.RationalCharts :=
  BitGenusLatticeCurves.charts realization_input

theorem odd_orbit : BitGenusPlaneExceptions.OddOrbitInput := orbit chart_input

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.lift_input
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.jacobian_input
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.realization_input
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.rational_charts
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.odd_orbit
