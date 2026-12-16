module

public import BitGenusCMNoSubgroup
public import BitGenusThetaRealization

@[expose] public section

/-! The actual periodic divisor, its Abel fibres, a rational branch, six geometric branches and both lattice trace identities. -/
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


open BitGenusGeometricMark BitGenusAbelCount
variable (ord : ¬(p:ℤ) ∣ b) (reg : ¬∃d : ℤ, d^2 = deltaTwo p a b)

def rational : BitGenusTheta.Rational J :=
  rationalTheta D J ord (intersections D J ord reg)

def curve := (rational D J ord reg).curve R ord

theorem support_eq : (rational D J ord reg).divisor.S = divisor D J ord := by
  ext x
  change x - -offset D J ord ∈ support D J ↔ x + offset D J ord ∈ support D J
  rw [sub_neg_eq_add]

def abel : Abel (curve D J ord reg).invol (A J) := (rational D J ord reg).divisor.abel

theorem abel_F (x : (curve D J ord reg).Point × (curve D J ord reg).Point) :
    (abel D J ord reg).d (pairF (curve D J ord reg).F x) =
      F J ((abel D J ord reg).d x) :=
  (rational D J ord reg).divisor.acts (rational D J ord reg).stable x

theorem ramification : Nat.card {u // (curve D J ord reg).invol u = u} = 6 :=
  BitGenusTheta.six R ord (rational D J ord reg)

theorem mark : Nonempty (Mark (curve D J ord reg)) :=
  BitGenusTheta.early_mark R ord (rational D J ord reg)

theorem counts :
    (Nat.card (Points (curve D J ord reg) 1) : ℤ) = (p:ℤ)+1-a ∧
    (Nat.card (Points (curve D J ord reg) 2) : ℤ) = (p:ℤ)^2+1-(a^2-2*(b+2*(p:ℤ))) :=
  BitGenusTraceDynamics.counts_without_projection R ord (rational D J ord reg)

theorem traces (n : ℕ) (hn : n = 1 ∨ n = 2) :
    (Nat.card (Points (curve D J ord reg) n) : ℤ) =
      (p:ℤ)^n + 1 - Matrix.trace ((integerMatrix R J)^n) := by
  rcases hn with rfl|rfl
  · rw [pow_one,pow_one,BitGenusLatticeTraces.first]
    exact (counts D J ord reg).1
  · rw [BitGenusLatticeTraces.second]
    exact (counts D J ord reg).2
end CM
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.CM.traces
