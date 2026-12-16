module

public import LPPNativeDeligneConditions

@[expose] public section

/-! Traces on each polarized lattice. Rationalizing a lattice gives the
same multiplication operator for every Picard class. Its first two power
traces can be evaluated entirely in the double quadratic order. -/
noncomputable section
namespace BitGenusLatticeTraces
open LPPActualPicard LPPNativeDeligne LPPIntegralClass LPPWeilFieldModel
open LPPInvertibleLattice LPPDeligneFrobenius LPPIntegralFrobenius LPPQuadraticOrder
open LPPTraceDualLattice LPPIntegralTrace Module
open scoped nonZeroDivisors
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 900000

variable {p : ℕ} {a b : ℤ}

theorem trace_pow (R : Regular p a b) (I : Pairs p a b) (n : ℕ) :
    Matrix.trace ((integerMatrix R I)^n) =
      Algebra.trace ℤ (FullOrder (p : ℤ) a b) (unitRoot (p : ℤ) a b ^ n) := by
  let f := inclusionZ p a b I.1.ideal
  let : IsLocalizedModule ℤ⁰ f :=
    latticeLocalization R.large R.box R.regular I.1.ideal I.1.beta I.1.product
  let B := latticeBasis R I
  let Q := B.ofIsLocalizedModule ℚ ℤ⁰ f
  have same : (Int.castRingHom ℚ).mapMatrix (integerMatrix R I) =
      Algebra.leftMulMatrix Q (rationalRoot p a b) := by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul,
      integerMatrix, LinearMap.toMatrix_apply]
    change (Int.castRingHom ℚ) (B.repr (frobeniusI p a b I.1.ideal (B j)) i) =
      Q.repr (multiplication p a b (Q j)) i
    dsimp only [Q]
    rw [Basis.ofIsLocalizedModule_apply, ← mult_on_lattice, Basis.ofIsLocalizedModule_repr_apply]
    rfl
  apply (Int.cast_injective (α := ℚ))
  rw [← rationalTraceInt, map_pow, Algebra.trace_eq_matrix_trace Q, map_pow]
  change (Int.castRingHom ℚ) (Matrix.trace ((integerMatrix R I)^n)) =
    Matrix.trace ((Algebra.leftMulMatrix Q (rationalRoot p a b))^n)
  rw [AddMonoidHom.map_trace, ← RingHom.mapMatrix_apply, map_pow, same]

theorem first (R : Regular p a b) (I : Pairs p a b) :
    Matrix.trace (integerMatrix R I) = a := by
  simpa only [pow_one, unitRoot, traceTower, traceGen] using trace_pow R I 1

theorem second (R : Regular p a b) (I : Pairs p a b) :
    Matrix.trace ((integerMatrix R I)^2) = a^2 - 2*(b + 2*(p:ℤ)) := by
  rw [trace_pow, traceTower, unitRoot, traceGenSq, map_sub, traceGenSq,
    two_mul (algebraMap ℤ (RealOrder a b) (p : ℤ)), map_add, traceConst]
  ring

end BitGenusLatticeTraces
set_option linter.hashCommand false in
#print axioms BitGenusLatticeTraces.first
set_option linter.hashCommand false in
#print axioms BitGenusLatticeTraces.second
