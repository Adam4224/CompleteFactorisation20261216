module

public import BitGenusInputConductorClass
public import BitGenusInputConductorUnits

@[expose] public section

/-! Astra 6.2. Dedekind's class-number formula for the quartic order
with the actual conductor residue rings and the maximal unit index. -/
noncomputable section
namespace BitGenusInputDedekindFormula

open NumberField LPPActualPicard LPPActualConductor LPPWeilBox
open LPPWeilFieldModel LPPQuarticRealSubfield LPPTraceField LPPActualIdealClassGroups
open BitGenusInputConductorClass BitGenusInputConductorUnits LPPConductorPicardKernel
open scoped Polynomial

variable {p : ℕ} {a b : ℤ}
  [Fact (Irreducible (Quartic p a b))] [Fact (Irreducible (TracePolynomial a b))]

theorem exact_formula (R : Regular p a b) :
    Nat.card (PicGroup p a b) * (orderUnits R).range.index * Nat.card (fullResidues R)ˣ =
      Nat.card (ClassGroup (𝓞 (QuarticField p a b))) * Nat.card (ConductorAlgebra R)ˣ := by
  have h := class_cardinality R
  rw [subgroup_cardinality] at h
  calc
    _ = Nat.card (PicGroup p a b) * (Nat.card (fullResidues R)ˣ * (orderUnits R).range.index) := by ac_rfl
    _ = _ := h

theorem finite_order_classes (R : Regular p a b) : Finite (PicGroup p a b) := by
  letI : Finite (ConductorAlgebra R) := quotientFinite R
  have positive : 0 < Nat.card (ClassGroup (𝓞 (QuarticField p a b))) * Nat.card (ConductorAlgebra R)ˣ :=
    Nat.mul_pos Nat.card_pos Nat.card_pos
  rw [←exact_formula R] at positive
  exact (Nat.card_pos_iff.mp (Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right positive))).2

end BitGenusInputDedekindFormula

set_option linter.hashCommand false in
#print axioms BitGenusInputDedekindFormula.exact_formula
