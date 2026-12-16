module

public import GuardedCantorArithmetic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

@[expose] public section

/-! Astra 6.2. The checked affine steps of the elliptic recognizer,
specialized to the actual short Weierstrass groups at prime factors. -/

namespace GuardedEllipticArithmetic
open GenusTwoCompositeDraw GuardedCantorArithmetic WeierstrassCurve.Affine

inductive RawPoint (R : Type*) where
  | infinity
  | affine (x y : R)

def RawPoint.map (f : R → S) : RawPoint R → RawPoint S
  | .infinity => .infinity
  | .affine x y => .affine (f x) (f y)

def RawPoint.isInfinity : RawPoint R → Bool
  | .infinity => true
  | .affine _ _ => false

def model [Zero R] (A B : R) : WeierstrassCurve R := ⟨0,0,0,A,B⟩

def coordinates {R : Type*} [CommRing R] {W : WeierstrassCurve.Affine R} :
    W.Point → RawPoint R
  | .zero => .infinity
  | .some (x := x) (y := y) _ => .affine x y

theorem infinity_iff {R : Type*} [CommRing R] {W : WeierstrassCurve.Affine R}
    (P : W.Point) : (coordinates P).isInfinity = true ↔ P = 0 := by
  cases P <;> simp [coordinates, RawPoint.isInfinity, ← Point.zero_def]

theorem mapInfinity (f : R → S) (P : RawPoint R) :
    (P.map f).isInfinity = P.isInfinity := by cases P <;> rfl

def fromSlope [CommRing R] (x₁ y₁ x₂ slope : R) : RawPoint R :=
  let x₃ := slope^2-x₁-x₂
  .affine x₃ (slope*(x₁-x₃)-y₁)

def add {n : ℕ} (A : ZMod n) : RawPoint (ZMod n) → RawPoint (ZMod n) →
    Result (RawPoint (ZMod n))
  | .infinity, Q => .ok Q
  | P, .infinity => .ok P
  | .affine x₁ y₁, .affine x₂ y₂ =>
    match test (x₁-x₂) with
    | .factor d => .factor d
    | .unit => .ok (fromSlope x₁ y₁ x₂ ((y₁-y₂)*(x₁-x₂)⁻¹))
    | .zero =>
      match test (y₁+y₂) with
      | .factor d => .factor d
      | .zero => .ok .infinity
      | .unit => .ok (fromSlope x₁ y₁ x₂ ((3*x₁^2+A)*(y₁+y₂)⁻¹))

private theorem mapInv {n p : ℕ} [NeZero n] [Fact p.Prime] (hp : p∣n)
    {x : ZMod n} (unit : IsUnit x) : red hp x⁻¹=(red hp x)⁻¹ := by
  apply (ZMod.inv_eq_of_mul_eq_one p _ _ _).symm
  rw [←map_mul, ZMod.mul_inv_of_unit _ unit, map_one]

private theorem mapSlope {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x₁ y₁ x₂ slope : R) :
    (fromSlope x₁ y₁ x₂ slope).map f = fromSlope (f x₁) (f y₁) (f x₂) (f slope) := by
  simp [fromSlope, RawPoint.map]

private theorem shortNeg {R : Type*} [CommRing R] (A B x y : R) :
    (model A B).toAffine.negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY, model, WeierstrassCurve.toAffine]

private theorem shortCoordinates {R : Type*} [CommRing R] (A B x₁ y₁ x₂ slope : R)
    (h : (model A B).toAffine.Nonsingular
      ((model A B).toAffine.addX x₁ x₂ slope)
      ((model A B).toAffine.addY x₁ x₂ y₁ slope)) :
    coordinates (.some _ _ h) = fromSlope x₁ y₁ x₂ slope := by
  simp only [coordinates, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
    WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX, model,
    WeierstrassCurve.toAffine, zero_mul, add_zero, sub_zero, fromSlope]
  congr 1
  ring

private theorem secant {n p : ℕ} [NeZero n] [Fact p.Prime] (hp : p∣n)
    (A B x₁ y₁ x₂ y₂ : ZMod n)
    (H₁ : (model (red hp A) (red hp B)).toAffine.Nonsingular (red hp x₁) (red hp y₁))
    (H₂ : (model (red hp A) (red hp B)).toAffine.Nonsingular (red hp x₂) (red hp y₂))
    (unit : IsUnit (x₁-x₂)) :
    (fromSlope x₁ y₁ x₂ ((y₁-y₂)*(x₁-x₂)⁻¹)).map (red hp) =
      coordinates (Point.some _ _ H₁ + Point.some _ _ H₂) := by
  have hx : red hp x₁ ≠ red hp x₂ := by
    apply sub_ne_zero.mp
    rw [←map_sub]
    exact (unit.map (red hp)).ne_zero
  rw [Point.add_of_X_ne hx, shortCoordinates, slope_of_X_ne hx, mapSlope,
    map_mul, mapInv hp unit, map_sub, map_sub, div_eq_mul_inv]

private theorem vertical {n p : ℕ} [NeZero n] [Fact p.Prime] (hp : p∣n)
    (A B x₁ y₁ x₂ y₂ : ZMod n)
    (H₁ : (model (red hp A) (red hp B)).toAffine.Nonsingular (red hp x₁) (red hp y₁))
    (H₂ : (model (red hp A) (red hp B)).toAffine.Nonsingular (red hp x₂) (red hp y₂))
    (hx : x₁-x₂=0) (hy : y₁+y₂=0) :
    (.infinity : RawPoint (ZMod p)) = coordinates (Point.some _ _ H₁ + Point.some _ _ H₂) := by
  have ex := congrArg (red hp) (sub_eq_zero.mp hx)
  have ey : red hp y₁ = (model (red hp A) (red hp B)).toAffine.negY (red hp x₂) (red hp y₂) := by
    rw [shortNeg, eq_neg_iff_add_eq_zero, ←map_add, hy, map_zero]
  rw [Point.add_of_Y_eq ex ey] <;> rfl

private theorem tangent {n p : ℕ} [NeZero n] [Fact p.Prime] (hp : p∣n)
    (A B x₁ y₁ x₂ y₂ : ZMod n)
    (H₁ : (model (red hp A) (red hp B)).toAffine.Nonsingular (red hp x₁) (red hp y₁))
    (H₂ : (model (red hp A) (red hp B)).toAffine.Nonsingular (red hp x₂) (red hp y₂))
    (hx : x₁-x₂=0) (unit : IsUnit (y₁+y₂)) :
    (fromSlope x₁ y₁ x₂ ((3*x₁^2+A)*(y₁+y₂)⁻¹)).map (red hp) =
      coordinates (Point.some _ _ H₁ + Point.some _ _ H₂) := by
  have ex := congrArg (red hp) (sub_eq_zero.mp hx)
  have ey : red hp y₁ ≠ (model (red hp A) (red hp B)).toAffine.negY (red hp x₂) (red hp y₂) := by
    rw [shortNeg, ne_eq, eq_neg_iff_add_eq_zero, ←map_add]
    exact (unit.map (red hp)).ne_zero
  have yEq := Y_eq_of_Y_ne H₁.left H₂.left ex ey
  rw [Point.add_of_Y_ne ey, shortCoordinates, slope_of_Y_ne ex ey, mapSlope,
    map_mul, mapInv hp unit, map_add, map_add, map_mul, map_ofNat, map_pow, shortNeg]
  simp [model, WeierstrassCurve.toAffine, div_eq_mul_inv, sub_neg_eq_add, yEq]

/-- At any good prime factor the original affine program either finds a
proper divisor of its actual modulus or implements the field group law. -/
theorem addSound {n p : ℕ} [NeZero n] [Fact p.Prime] (hp : p∣n)
    (A B : ZMod n) (P Q : RawPoint (ZMod n))
    (Pp Qp : (model (red hp A) (red hp B)).toAffine.Point)
    (hp₁ : P.map (red hp)=coordinates Pp) (hp₂ : Q.map (red hp)=coordinates Qp) :
    sound n (fun Z => Z.map (red hp)=coordinates (Pp+Qp)) (add A P Q) := by
  cases P with
  | infinity =>
    cases Pp with
    | zero =>
      change Q.map (red hp) = coordinates (0 + Qp)
      simpa only [zero_add] using hp₂
    | some _ => cases hp₁
  | affine x₁ y₁ =>
    cases Q with
    | infinity =>
      cases Qp with
      | zero =>
        change (RawPoint.affine x₁ y₁).map (red hp)=coordinates (Pp+0)
        simpa only [add_zero] using hp₁
      | some _ => cases hp₂
    | affine x₂ y₂ =>
      cases Pp with
      | zero => cases hp₁
      | @some xx₁ yy₁ H₁ =>
        cases Qp with
        | zero => cases hp₂
        | @some xx₂ yy₂ H₂ =>
          cases hp₁
          cases hp₂
          simp only [add]
          generalize e : test (x₁-x₂)=out
          have hs := testSound (x₁-x₂)
          rw [e] at hs
          cases out with
          | factor d => exact hs
          | unit => exact secant hp A B x₁ y₁ x₂ y₂ H₁ H₂ hs
          | zero =>
            generalize ey : test (y₁+y₂)=out
            have ht := testSound (y₁+y₂)
            rw [ey] at ht
            cases out with
            | factor d => exact ht
            | zero => exact vertical hp A B x₁ y₁ x₂ y₂ H₁ H₂ hs ht
            | unit => exact tangent hp A B x₁ y₁ x₂ y₂ H₁ H₂ hs ht

end GuardedEllipticArithmetic
