module

public import BitGenusCMThetaCurve
public import BitGenusThetaSurface

@[expose] public section

/-! Reduction of the original realization input to coordinate and comparison data on the constructed curves. -/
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


open BitGenusGeometricMark BitGenusCurveDescent BitGenusThetaSections
open BitGenusDelignePolarization BitGenusLatticeCurves BitGenusRosati

/-- The two coordinate constructions and the comparison still required on the explicit periodic divisor. -/
structure Charts (D : Common R) (ord : ¬(p:ℤ) ∣ b) (reg : ¬∃d : ℤ,d^2 = deltaTwo p a b) where
  line : ∀ I, Line p (Closure p) (curve D I ord reg)
  poles : ∀ I r, Nonempty ((line I).LocalData r)
  lift : ∀ I J, Related (line I).branches (line J).branches → SmallMap R I J

variable {D} {ord : ¬(p:ℤ) ∣ b} {reg : ¬∃d : ℤ,d^2 = deltaTwo p a b}

def Charts.projection (C : Charts D ord reg) (I : Pairs p a b) :
    (rational D I ord reg).Projection where
  x := (C.line I).q
  onto := (C.line I).onto
  fibers := (C.line I).fibers
  base := (C.line I).base

variable [NeZero p]

theorem Charts.marked (C : Charts D ord reg) (I : Pairs p a b)
    (r : Mark (curve D I ord reg)) :
    ∃ A : Coordinates p (Closure p) r, ∀ u, (A.e u).val.1 = (C.line I).x r u :=
  (C.line I).coordinates r ((Classical.choice (C.poles I r)).functions (ramification D I ord reg))
    (ramification D I ord reg) (BitGenusTheta.two R.large)

def Charts.family (C : Charts D ord reg) : Family R where
  curve I := CM.curve D I ord reg
  traces I := CM.traces D I ord reg
  coordinates I r := (C.marked I r).choose
  reflect I J r s e := by
    obtain ⟨e⟩ := e
    apply BitGenusRosati.isometry R ord reg
    exact C.lift I J (Line.related _ _ r s _ _ (C.marked I r).choose_spec
      (C.marked J s).choose_spec (BitGenusTheta.two R.large) e)

def Charts.jacobians (C : Charts D ord reg) : JacobianFamily R where
  curve I := CM.curve D I ord reg
  jacobian I := (rational D I ord reg).jacobian R ord (C.projection I)
  coordinates := C.family.coordinates
  reflect := C.family.reflect

def ChartInput : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] [Fact (1<p)] (a b : ℤ) (R : Regular p a b),
    ∀ (ord : ¬(p:ℤ)∣b) (reg : ¬∃d : ℤ,d^2=deltaTwo p a b),
    ∀ D : Common R, (∀ I, Polarized D I) → Nonempty (Charts D ord reg)

theorem jacobian (h : ChartInput) : JacobianInput := by
  intro p _ _ _ a b R ord reg D s
  obtain ⟨C⟩ := h p a b R ord reg D s
  exact ⟨C.jacobians⟩

theorem realization (h : ChartInput) : RealizationInput := by
  intro p _ _ _ a b R ord reg D s
  obtain ⟨C⟩ := h p a b R ord reg D s
  exact ⟨C.family⟩

theorem orbit (h : ChartInput) : BitGenusPlaneExceptions.OddOrbitInput :=
  BitGenusLatticeCurves.oddOrbit (realization h)
end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.realization
