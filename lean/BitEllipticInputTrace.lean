module

public import EllipticSeparableOrdinaryMass

@[expose] public section

/-! Astra 6.2. Transport an ordinary trace witness in general Weierstrass
form to the exact finite population consumed by the elliptic branch. -/

noncomputable section
namespace BitEllipticInputTrace
open FastEllipticPublished EllipticTraceExceptions EllipticOrdinaryTarget
open FastEllipticModelFibres FastEllipticShortOrbits GuardedEllipticArithmetic
open WeierstrassCurve WeierstrassCurve.Affine

variable {K : Type*} [Field K] [Finite K]

private theorem equation_translate (W : WeierstrassCurve K) (r s t x y : K) :
    ((⟨1,r,s,t⟩ : VariableChange K) • W).toAffine.Equation x y ↔
      W.toAffine.Equation (x+r) (y+s*x+t) := by
  rw [equation_iff', equation_iff']
  simp only [WeierstrassCurve.toAffine, variableChange_def, inv_one, Units.val_one, one_pow, one_mul]
  constructor <;> intro h <;> linear_combination h

private def translateLocus (W : WeierstrassCurve K) (r s t : K) :
    AffineLocus ((⟨1,r,s,t⟩ : VariableChange K) • W) ≃ AffineLocus W where
  toFun v := ⟨(v.1.1+r,v.1.2+s*v.1.1+t),(equation_translate W r s t _ _).mp v.2⟩
  invFun v := by
    refine ⟨(v.1.1-r,v.1.2-s*(v.1.1-r)-t),(equation_translate W r s t _ _).mpr ?_⟩
    rw [sub_add_cancel, show v.1.2-s*(v.1.1-r)-t+s*(v.1.1-r)+t=v.1.2 by ring]
    exact v.2
  left_inv v := by
    apply Subtype.ext
    apply Prod.ext
    · change v.1.1+r-r=v.1.1
      ring
    · change v.1.2+s*v.1.1+t-s*(v.1.1+r-r)-t=v.1.2
      ring
  right_inv v := by
    apply Subtype.ext
    apply Prod.ext
    · change v.1.1-r+r=v.1.1
      ring
    · change v.1.2-s*(v.1.1-r)-t+s*(v.1.1-r)+t=v.1.2
      ring

theorem translate_order (W : WeierstrassCurve K) (regular : W.Δ ≠ 0) (r s t : K) :
    Nat.card ((⟨1,r,s,t⟩ : VariableChange K) • W).toAffine.Point = Nat.card W.toAffine.Point := by
  have translated : ((⟨1,r,s,t⟩ : VariableChange K) • W).Δ ≠ 0 := by
    rwa [variableChange_Δ, inv_one, Units.val_one, one_pow, one_mul]
  exact Nat.card_congr ((pointEquiv _ translated).trans
    ((Equiv.sumCongr (Equiv.refl Unit) (translateLocus W r s t)).trans (pointEquiv W regular).symm))

theorem model_of_weierstrass (p m : ℕ) [Fact p.Prime] (p3 : 3 < p)
    (W : WeierstrassCurve (ZMod p)) (regular : W.Δ ≠ 0)
    (cardinal : Nat.card W.toAffine.Point = m) : Nonempty (EllipticOrdinaryLocalMass.Curves p m) := by
  obtain ⟨two,three⟩ := shortCharacteristics p p3
  let s := -W.a₁/2
  let r := (s*W.a₁+s^2-W.a₂)/3
  let t := -(W.a₃+r*W.a₁)/2
  let C : WeierstrassCurve.VariableChange (ZMod p) := ⟨1,r,s,t⟩
  have se : W.a₁+2*s = 0 := by
    dsimp [s]
    field_simp [two]
    ring
  have re : W.a₂-s*W.a₁+3*r-s^2 = 0 := by
    dsimp only [r]
    field_simp [three]
    ring
  have te : W.a₃+r*W.a₁+2*t = 0 := by
    dsimp only [t]
    field_simp [two]
    ring
  let a := (C • W).a₄
  let b := (C • W).a₆
  have short : C • W = model a b := by
    ext
    · simp [variableChange_a₁,model,C,se]
    · simp [variableChange_a₂,model,C,re]
    · simp [variableChange_a₃,model,C,te]
    · rfl
    · rfl
  have reg : (model a b).Δ ≠ 0 := by
    rw [← short, variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) regular
  have ord : Nat.card (model a b).toAffine.Point = m := by
    rw [← short, translate_order W regular r s t, cardinal]
  exact ⟨classOf ⟨(a,b),reg,Finset.mem_singleton.mpr ord⟩⟩

/-- The ordinary clause of trace existence expressed in native arbitrary
Weierstrass form, with the trace in the usual Hasse interval. -/
def WeierstrassExistence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 < p → ∀ u : ℤ,
    |(u : ℝ)| ≤ 2 * Real.sqrt (p : ℝ) → ¬ (p : ℤ) ∣ u →
    ∃ W : WeierstrassCurve (ZMod p), W.Δ ≠ 0 ∧
      (Nat.card W.toAffine.Point : ℤ) = (p : ℤ) + 1 - u

theorem fromWeierstrass (source : WeierstrassExistence) : EllipticSeparableOrdinaryMass.TraceExistence := by
  intro p hp p3 m middle ordinary
  have castTrace : (trace p m : ℝ) = (p : ℝ) + 1 - m := by push_cast [trace]; rfl
  have centre : |(trace p m : ℝ)| < Real.sqrt (p : ℝ) := by
    rw [castTrace, abs_lt]
    exact ⟨by linarith only [middle.2],by linarith only [middle.1]⟩
  have hasse : |(trace p m : ℝ)| ≤ 2 * Real.sqrt (p : ℝ) := by
    linarith only [centre,Real.sqrt_nonneg (p : ℝ)]
  obtain ⟨W,regular,cardinal⟩ := source p p3 (trace p m) hasse ordinary
  apply model_of_weierstrass p m p3 W regular
  simp only [trace] at cardinal
  omega

end BitEllipticInputTrace

set_option linter.hashCommand false in
#print axioms BitEllipticInputTrace.model_of_weierstrass
set_option linter.hashCommand false in
#print axioms BitEllipticInputTrace.fromWeierstrass
