module

public import LPPNativeDeligneConditions
public import Batteries.Tactic.OpenPrivate
import all LPPIntegralClass

@[expose] public section

/-! An integral isometry over a finite extension already intertwines the
original Frobenius. In the regular ordinary box every positive Frobenius
power generates the same quartic field. -/
noncomputable section
namespace BitGenusPowerIsometry
open LPPActualPicard LPPIntegralClass LPPDeligneTraceForm LPPDeligneFrobenius
open LPPIntegralFrobenius LPPWeilBox LPPWeilFieldModel LPPWeilRootPairing
open LPPQuarticRealSubfield LPPTraceField LPPIntegralTrace LPPTraceDualLattice
open private onIdeal extension coeF from LPPIntegralClass
open scoped IntermediateField
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 900000

variable {p : ℕ} {a b : ℤ}

def PowerIso (I J : Lattice p a b) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ e : I.ideal ≃ₗ[ℤ] J.ideal,
    (∀ x, e (((frobeniusI p a b I.ideal)^n) x) = ((frobeniusI p a b J.ideal)^n) (e x)) ∧
    (∀ x y : I.ideal, lambdaTrace (p:ℤ) a b J.beta (e x:CM p a b) (e y:CM p a b) =
      lambdaTrace (p:ℤ) a b I.beta (x:CM p a b) (y:CM p a b))

theorem coe_pow (I : Lattice p a b) (x : I.ideal) (n : ℕ) :
    (((frobeniusI p a b I.ideal)^n) x : CM p a b) = rationalRoot p a b ^ n * (x:CM p a b) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, coeF, ih, pow_succ', mul_assoc]

theorem generates (R : Regular p a b) (prime : p.Prime) (ord : ¬(p:ℤ)∣b)
    (reg : ¬∃d : ℤ,d^2=deltaTwo p a b) {n : ℕ} (pos : 0 < n)
    (E : CM p a b →ₗ[ℚ] CM p a b)
    (h : ∀ z, E (rationalRoot p a b ^ n * z) = rationalRoot p a b ^ n * E z) :
    ∀ z, E (rationalRoot p a b * z) = rationalRoot p a b * E z := by
  let : Fact (Irreducible (Quartic p a b)) := ⟨LPPWeilIrreducible.actual R.large R.box R.regular⟩
  let : Fact (Irreducible (TracePolynomial a b)) := ⟨traceIrreducible R.regular⟩
  let Q : QuarticField p a b ≃ₐ[ℚ] CM p a b := quarticEquiv R.large R.box R.regular
  have root : Q (pi p a b) = rationalRoot p a b := quarticEquivRoot R.large R.box R.regular
  let S : Subalgebra ℚ (QuarticField p a b) := {
    carrier := {x | ∀ z, E (Q x * z) = Q x * E z}
    add_mem' := by
      intro x y hx hy z
      rw [map_add, add_mul, E.map_add, hx z, hy z, add_mul]
    mul_mem' := by
      intro x y hx hy z
      rw [map_mul Q, mul_assoc, hx (Q y * z), hy z, mul_assoc]
    algebraMap_mem' := by
      intro x z
      rw [Q.commutes, ← Algebra.smul_def, E.map_smul, Algebra.smul_def] }
  have le : Algebra.adjoin ℚ ({(pi p a b)^n} : Set (QuarticField p a b)) ≤ S := by
    apply Algebra.adjoin_le
    rintro x (rfl : x = _)
    change ∀ z, E (Q (pi p a b ^ n) * z) = Q (pi p a b ^ n) * E z
    rw [map_pow,root]
    exact h
  have gen := LPPWeilPrimitive.positivePowersGenerate prime R.large R.box R.regular reg ord pos
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (IsAlgebraic.of_finite ℚ (pi p a b ^ n)), gen] at le
  have mem : pi p a b ∈ S := le (show pi p a b ∈ (⊤ : IntermediateField ℚ (QuarticField p a b)) from trivial)
  rw [← root]
  exact mem

theorem integral (R : Regular p a b) (prime : p.Prime) (ord : ¬(p:ℤ)∣b)
    (reg : ¬∃d : ℤ,d^2=deltaTwo p a b) {I J : Lattice p a b}
    (iso : PowerIso I J) : IntegralIso I J := by
  obtain ⟨n,pos,e,commute,pairing⟩ := iso
  obtain ⟨E,Eeq⟩ := extension R.large R.box R.regular I J e
  let left : CM p a b →ₗ[ℚ] CM p a b := LinearMap.mulLeft ℚ (rationalRoot p a b ^ n)
  have hmul := generates R prime ord reg pos E
    (onIdeal R.large R.box R.regular I (E.comp left) (left.comp E) (by
      intro x
      change E (rationalRoot p a b ^ n * (x:CM p a b)) = rationalRoot p a b ^ n * E (x:CM p a b)
      rw [← coe_pow I x, Eeq, Eeq, commute, coe_pow J]))
  refine ⟨e, fun x => Subtype.ext ?_, pairing⟩
  rw [← Eeq, coeF, hmul, Eeq, coeF]

end BitGenusPowerIsometry
set_option linter.hashCommand false in
#print axioms BitGenusPowerIsometry.integral
