module

public import BitGenusCMQuintic
public import BitGenusThetaPoleData
public import BitGenusCMRealization

@[expose] public section

/-! The same constructed projective line supplies all the local pole
data and the periodic Jacobian. Only comparison between lattices remains. -/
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
open BitGenusThetaSections BitGenusCurveDescent

namespace Chart
variable {D J ord reg} (P : Chart D J ord reg) (r : Mark (curve D J ord reg))
open BitGenusDelignePolarization BitGenusLatticeCurves BitGenusRosati

theorem poles : Nonempty (P.line.LocalData r) := by
  obtain ⟨f,y,d,e,odd,nz,g⟩ := P.quintic r
  exact Quintic.local_data
    ⟨P.line.cover r (ramification D J ord reg),BitGenusTheta.two R.large,f,d,e,odd,nz⟩ g

def projection (P : Chart D J ord reg) : (rational D J ord reg).Projection where
  x := P.line.q
  onto := P.line.onto
  fibers := P.line.fibers
  base := P.line.base

theorem marked [NeZero p] :
    ∃ A : Coordinates p (Closure p) r, ∀ u, (A.e u).val.1 = P.line.x r u :=
  P.line.coordinates r ((Classical.choice (P.poles r)).functions (ramification D J ord reg))
    (ramification D J ord reg) (BitGenusTheta.two R.large)

end Chart
open BitGenusDelignePolarization BitGenusLatticeCurves BitGenusRosati

def chosenChart := Classical.choice (chart_exists D J ord reg)

theorem individual [NeZero p] :
    Nonempty (BitGenusTwistCounts.Jacobian (curve D J ord reg) J) ∧
      ∀ r : Mark (curve D J ord reg), ∃ A : Coordinates p (Closure p) r,
        ∀ u, (A.e u).val.1 = (chosenChart D J ord reg).line.x r u :=
  ⟨⟨(rational D J ord reg).jacobian R ord (chosenChart D J ord reg).projection⟩,
    fun r => (chosenChart D J ord reg).marked r⟩

def LiftInput : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] [Fact (1<p)] (a b : ℤ) (R : Regular p a b),
    ∀ (ord : ¬(p:ℤ)∣b) (reg : ¬∃d : ℤ,d^2=deltaTwo p a b),
    ∀ D : Common R, (∀ I, Polarized D I) → ∀ I J,
      Related (chosenChart D I ord reg).line.branches (chosenChart D J ord reg).line.branches →
        SmallMap R I J

theorem charts_of_lift (h : LiftInput) : ChartInput := by
  intro p _ _ _ a b R ord reg D s
  exact ⟨fun I => (chosenChart D I ord reg).line,
    fun I r => (chosenChart D I ord reg).poles r,h p a b R ord reg D s⟩

theorem jacobian_of_lift (h : LiftInput) : JacobianInput := jacobian (charts_of_lift h)

theorem realization_of_lift (h : LiftInput) : RealizationInput := realization (charts_of_lift h)

end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.individual
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.realization_of_lift
