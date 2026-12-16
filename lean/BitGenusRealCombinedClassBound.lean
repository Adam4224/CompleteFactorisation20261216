module

public import BitGenusRealClassBound
public import BitGenusInputDedekindFormula
public import LPPActualConductorSharp

@[expose] public section

/-! Astra 6.2. The relative ordinary class-number bound with the
actual conductor factor in the genus-two Picard estimate. -/
noncomputable section
namespace BitGenusRealCombinedClassBound

open NumberField LPPActualPicard LPPActualConductor LPPActualIdealClassGroups
open LPPActualClassNumber LPPActualConductorSharp LPPIntegralTrace
open LPPTraceField LPPCMMajorOrder LPPWeilFieldModel LPPWeilBox LPPQuarticRealSubfield
open BitGenusInputNarrowClasses BitGenusInputRealConductorUnits BitGenusInputConductorUnits
open scoped Polynomial
set_option maxHeartbeats 11000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 1600000
set_option synthInstance.maxSize 255
set_option autoImplicit false

variable {p : ℕ} {a b : ℤ}
  [Fact (Irreducible (Quartic p a b))] [Fact (Irreducible (TracePolynomial a b))]
variable (R : Regular p a b)

local notation "F" => TraceOrder a b
local notation "L" => QuarticField p a b

theorem relative_class_numbers :
    ((classNumber L:ℝ)/classNumber F)*(indexRatio R*actualFraction R) ≤
      ((Nat.card (PicGroup p a b):ℝ)*(orderUnits R).range.index)/
        ((Nat.card (ordinaryClasses a b):ℝ)*(traceOrderUnits a b).range.index) := by
  letI : Finite (ConductorAlgebra R) := quotientFinite R
  letI : Finite (ordinaryClasses a b) := BitGenusRealClassBound.finite_classes R
  let x : ℝ := (Nat.card (PicGroup p a b):ℝ)*(orderUnits R).range.index
  let y : ℝ := (Nat.card (ordinaryClasses a b):ℝ)*(traceOrderUnits a b).range.index
  let m : ℝ := classNumber L
  let n : ℝ := classNumber F
  let A : ℝ := Nat.card (ConductorAlgebra R)ˣ
  let B : ℝ := Nat.card (realIntegers R)ˣ
  let C : ℝ := Nat.card (fullResidues R)ˣ
  let D : ℝ := Nat.card (realResidues R)ˣ
  have cpos : 0<C := by dsimp only [C]; exact_mod_cast (Nat.card_pos : 0<Nat.card (fullResidues R)ˣ)
  have bpos : 0<B := by dsimp only [B]; exact_mod_cast (Nat.card_pos : 0<Nat.card (realIntegers R)ˣ)
  have npos : 0<n := by
    dsimp only [n]
    change (0:ℝ)<Fintype.card (ClassGroup (𝓞 F))
    exact_mod_cast Fintype.card_pos
  have classpos : (0:ℝ)<Nat.card (ordinaryClasses a b) := by
    exact_mod_cast (Nat.card_pos_iff.mpr ⟨⟨(1:ordinaryClasses a b)⟩,inferInstance⟩)
  have indexpos : (0:ℝ)<(traceOrderUnits a b).range.index := Nat.cast_pos.mpr (traceUnit_index_pos R)
  have ypos : 0<y := mul_pos classpos indexpos
  have full : x*C=m*A := by
    dsimp only [x,C,m,A]
    unfold classNumber
    rw [←Nat.card_eq_fintype_card]
    exact_mod_cast BitGenusInputDedekindFormula.exact_formula R
  have real : y*D≤n*B := by
    dsimp only [y,D,n,B]
    unfold classNumber
    rw [←Nat.card_eq_fintype_card]
    exact_mod_cast BitGenusRealClassBound.upper R
  rw [←units_normalize R]
  change (m/n)*(A*D/(B*C)) ≤ x/y
  rw [div_mul_div_comm]
  apply (div_le_div_iff₀ (mul_pos npos (mul_pos bpos cpos)) ypos).mpr
  calc
    m*(A*D)*y = (m*A)*(y*D) := by ring
    _ ≤ (m*A)*(n*B) := mul_le_mul_of_nonneg_left real (by dsimp only [m,A]; positivity)
    _ = x*(n*(B*C)) := by rw [←full]; ring

end BitGenusRealCombinedClassBound

set_option linter.hashCommand false in
#print axioms BitGenusRealCombinedClassBound.relative_class_numbers
