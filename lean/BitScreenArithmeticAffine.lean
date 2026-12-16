module

public import BitScreenArithmeticEuclid

@[expose] public section

/-! Astra 6.2. Guarded affine elliptic arithmetic at the actual modulus. -/
namespace BitScreenArithmetic
open GuardedCantorArithmetic GuardedEllipticArithmetic
set_option maxHeartbeats 260000
set_option maxRecDepth 2200

/-- Each Euclidean node pays for its signed coefficient updates.
The fixed charge in an affine branch covers its scalar operations and
dispatch. Calling the inverse is conditional on a unit guard. -/
def addMeter {n : ℕ} (A : ZMod n) : RawPoint (ZMod n)→RawPoint (ZMod n)→Result (RawPoint (ZMod n))×ℕ
  | .infinity,Q => (.ok Q,1)
  | P,.infinity => (.ok P,1)
  | .affine x₁ y₁,.affine x₂ y₂ =>
    let dx := x₁-x₂
    let first := guardMeter dx
    match first.1 with
    | .factor d => (.factor d,32+first.2)
    | .unit =>
      let inv := inverseMeter dx
      (.ok (fromSlope x₁ y₁ x₂ ((y₁-y₂)*inv.1)),32+first.2+inv.2)
    | .zero =>
      let dy := y₁+y₂
      let second := guardMeter dy
      match second.1 with
      | .factor d => (.factor d,32+first.2+second.2)
      | .zero => (.ok .infinity,32+first.2+second.2)
      | .unit =>
        let inv := inverseMeter dy
        (.ok (fromSlope x₁ y₁ x₂ ((3*x₁^2+A)*inv.1)),32+first.2+second.2+inv.2)

theorem add_value {n : ℕ} (pos : 0<n) (A : ZMod n) (P Q : RawPoint (ZMod n)) :
    (addMeter A P Q).1=GuardedEllipticArithmetic.add A P Q := by
  cases P with
  | infinity => rfl
  | affine x₁ y₁ =>
    cases Q with
    | infinity => rfl
    | affine x₂ y₂ =>
      simp only [addMeter,GuardedEllipticArithmetic.add,guard_value]
      cases GenusTwoCompositeDraw.test (x₁-x₂) with
      | factor d => rfl
      | unit => simp only [inverse_value pos]
      | zero =>
        cases GenusTwoCompositeDraw.test (y₁+y₂) <;> simp only [inverse_value pos]

theorem add_count {n : ℕ} (pos : 0<n) (A : ZMod n) (P Q : RawPoint (ZMod n)) :
    (addMeter A P Q).2≤6*n.size+41 := by
  cases P with
  | infinity => simp only [addMeter]; omega
  | affine x₁ y₁ =>
    cases Q with
    | infinity => simp only [addMeter]; omega
    | affine x₂ y₂ =>
      have g₁ := guard_count pos (x₁-x₂)
      have g₂ := guard_count pos (y₁+y₂)
      have i₁ := inverse_count pos (x₁-x₂)
      have i₂ := inverse_count pos (y₁+y₂)
      simp only [addMeter]
      cases (guardMeter (x₁-x₂)).1 with
      | zero => cases (guardMeter (y₁+y₂)).1 <;> dsimp only <;> omega
      | unit => dsimp only; omega
      | factor d => dsimp only; omega

end BitScreenArithmetic
