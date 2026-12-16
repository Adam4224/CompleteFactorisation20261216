module

public import BitGenusNormPolarizedMass
public import BitGenusRealCombinedClassBound

@[expose] public section

/-! Astra 6.2. The exact Picard mass at the caller after the normalized
relative regulator comparison for the two maximal fields. -/
noncomputable section
namespace BitGenusNormPicardAssembly
open NumberField LPPActualPicard LPPActualClassNumber LPPWeilBox LPPWeilFieldModel
open LPPQuarticRealSubfield LPPTraceField LPPActualIdealClassGroups LPPPicardQuintics
open BitGenusInputNarrowClasses BitGenusInputRealConductorUnits BitGenusInputConductorUnits
open BitGenusNormOrderUnits
set_option autoImplicit false
set_option maxHeartbeats 2600000
variable {p : ℕ} {a b : ℤ}
  [Fact (Irreducible (Quartic p a b))] [Fact (Irreducible (TracePolynomial a b))]
variable (R : Regular p a b)
local notation "F" => TraceOrder a b
local notation "L" => QuarticField p a b

def RegulatorComparison : Prop :=
    (regulator L/regulator F)*((Units.torsionOrder F:ℝ)/Units.torsionOrder L)*
      (((orderUnits R).range.index:ℝ)/(traceOrderUnits a b).range.index) ≤
    ((realNorm R).range.index:ℝ)/rootCount p a b

private theorem ratio_identity (a b c d e f : ℝ) :
    (a*b/c)/(d*e/f)=(a/d)*((b/e)*(f/c)) := by
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

private theorem combine {A B t h i g j n w s : ℝ} (h0 : 0≤h/g) (t0 : 0≤t)
    (gpos : 0<g) (wpos : 0<w) (hw : h*n≤4*g*s)
    (cls : A*B≤h*i/(g*j)) (units : t*(i/j)≤n/w) : (A*t*B)/4≤s/w := by
  calc
    _ = (A*B)*t/4 := by ring
    _ ≤ ((h*i)/(g*j))*t/4 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right cls t0) (by norm_num)
    _ = (h/g)*(t*(i/j))/4 := by simp only [div_eq_mul_inv,mul_inv_rev]; ring
    _ ≤ (h/g)*(n/w)/4 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left units h0) (by norm_num)
    _ = (h*n)/(4*g*w) := by simp only [div_eq_mul_inv,mul_inv_rev]; ring
    _ ≤ s/w := by
      apply (div_le_div_iff₀ (mul_pos (mul_pos (by norm_num) gpos) wpos) wpos).mpr
      exact (mul_le_mul_of_nonneg_right hw wpos.le).trans_eq (by ring)

theorem mass_of_comparison (units : RegulatorComparison R) :
    (actualRatio R*(indexRatio R*actualFraction R))/4 ≤ mass R := by
  let h : ℝ := Nat.card (PicGroup p a b)
  let g : ℝ := Nat.card (ordinaryClasses a b)
  let i : ℝ := (orderUnits R).range.index
  let j : ℝ := (traceOrderUnits a b).range.index
  let t := (regulator L/regulator F)*((Units.torsionOrder F:ℝ)/Units.torsionOrder L)
  let n : ℝ := (realNorm R).range.index
  let w : ℝ := rootCount p a b
  let s : ℝ := Nat.card (PicStar R)
  have reg_nonneg (E : Type) [Field E] [NumberField E] : 0≤regulator E := abs_nonneg _
  have t0 : 0≤t := mul_nonneg (div_nonneg (reg_nonneg L) (reg_nonneg F))
    (div_nonneg (Nat.cast_nonneg (Units.torsionOrder F)) (Nat.cast_nonneg (Units.torsionOrder L)))
  have gpos : 0<g := by
    letI := BitGenusRealClassBound.finite_classes R
    exact Nat.cast_pos.mpr (Nat.card_pos (α:=ordinaryClasses a b))
  have wpos : 0<w := by
    letI := LPPIntegralAutomorphisms.finiteRootUnits R.large R.box R.regular
    letI : Nonempty (LPPIntegralAutomorphisms.RootUnit p a b) :=
      ⟨⟨1, ⟨1, by decide, one_pow _⟩⟩⟩
    exact Nat.cast_pos.mpr Nat.card_pos
  have hw : h*n≤4*g*s := by
    dsimp only [h,n,g,s]
    exact_mod_cast BitGenusNormPolarizedMass.count R
  have h0 : 0≤h/g := div_nonneg (Nat.cast_nonneg (Nat.card (PicGroup p a b))) gpos.le
  have eq : actualRatio R=((classNumber L:ℝ)/classNumber F)*t := by
    exact ratio_identity (classNumber L) (regulator L) (Units.torsionOrder L)
      (classNumber F) (regulator F) (Units.torsionOrder F)
  have cls := BitGenusRealCombinedClassBound.relative_class_numbers R
  change _ ≤ (h*i)/(g*j) at cls
  change t*(i/j) ≤ n/w at units
  change _ ≤ s/w
  rw [eq]
  exact combine h0 t0 gpos wpos hw cls units
end BitGenusNormPicardAssembly
set_option linter.hashCommand false in
#print axioms BitGenusNormPicardAssembly.mass_of_comparison
