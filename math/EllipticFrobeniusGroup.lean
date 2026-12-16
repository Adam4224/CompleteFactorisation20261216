module

public import EllipticAffineFrobeniusPoints
public import EllipticFrobeniusGenericPoint
public import Mathlib.Algebra.CharP.Algebra

@[expose] public section

/-! Astra 6.2. The native group morphism 1−Frobenius has exactly the
prime-field point set as kernel over any extension field. -/
noncomputable section
namespace EllipticFrobeniusGroup
open Polynomial GuardedEllipticArithmetic FastEllipticModelFibres
open WeierstrassCurve.Affine EllipticAffineFrobeniusPoints
open scoped Classical WeierstrassCurve.Affine
set_option maxHeartbeats 9000000
set_option maxRecDepth 11000

variable {p : ℕ} [Fact p.Prime] (K : Type*) [Field K] [Algebra (ZMod p) K]

def power : K→ₐ[ZMod p]K := by
  letI : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  exact ⟨frobenius K p,fun c=>by
      change ((algebraMap (ZMod p) K) c)^p=(algebraMap (ZMod p) K) c
      rw [←map_pow,ZMod.pow_card]⟩

abbrev baseChanged (a b : ZMod p) := (model a b).baseChange K

lemma baseChangedModel (a b : ZMod p) :
    baseChanged K a b = model (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b) := by
  simp [baseChanged,model,WeierstrassCurve.baseChange,WeierstrassCurve.map]

/-- The actual group action of the p-power coefficient map. -/
def frob (a b : ZMod p) : (baseChanged K a b).toAffine.Point →+ (baseChanged K a b).toAffine.Point :=
  Point.map (R:=ZMod p) (S:=ZMod p) (F:=K) (K:=K) (W' := (model a b).toAffine) (power K)

@[simp] lemma frobCoordinates (a b : ZMod p) (P : (baseChanged K a b).toAffine.Point) :
    coordinates (frob K a b P) = (coordinates P).map (fun x : K=>x^p) := by
  cases P <;> rfl

/-- Identity minus Frobenius as an actual additive group homomorphism. -/
def difference (a b : ZMod p) :
    (baseChanged K a b).toAffine.Point →+ (baseChanged K a b).toAffine.Point :=
  AddMonoidHom.id _ - frob K a b

private lemma fixed_iff (a b : ZMod p) (P : (baseChanged K a b).toAffine.Point) :
    difference K a b P=0 ↔ frob K a b P=P := by
  change P-frob K a b P=0 ↔ _
  rw [sub_eq_zero,eq_comm]

lemma diff_zero (a b : ZMod p) : difference K a b 0=0 := map_zero _

lemma diff_affine (a b : ZMod p) (x y : K)
    (h : (baseChanged K a b).toAffine.Nonsingular x y) :
    difference K a b (Point.some x y h)=0 ↔ x^p=x ∧ y^p=y := by
  rw [fixed_iff]
  change Point.some _ _ _ = Point.some x y h ↔ _
  simp only [Point.some.injEq,power] <;> rfl

lemma smooth_ext (a b : ZMod p) (s : (model a b).Δ≠0) : (baseChanged K a b).Δ≠0 := by
  change ((model a b).map (algebraMap (ZMod p) K)).Δ≠0
  rw [WeierstrassCurve.map_Δ]
  exact fun h=>s ((algebraMap (ZMod p) K).injective (h.trans (map_zero _).symm))

lemma affineEq (a b : ZMod p) (x y : K) :
    (baseChanged K a b).toAffine.Equation x y ↔ y^2=x^3+algebraMap (ZMod p) K a*x+algebraMap (ZMod p) K b := by
  rw [baseChangedModel, equation_iff]
  simp only [model, WeierstrassCurve.toAffine, zero_mul, add_zero, zero_add]

/-- The kernel has a single point at infinity plus the fixed affine locus,
and hence is finite even when the extension field is infinite. -/
def literal (a b : ZMod p) (s : (model a b).Δ≠0) :
    {P : (baseChanged K a b).toAffine.Point // difference K a b P=0} ≃
      Unit⊕AffineFixed (algebraMap (ZMod p) K) a b where
  toFun v := by
    obtain ⟨P,h⟩:=v
    cases P with
    | zero => exact Sum.inl ()
    | @some x y nonsing =>
      have ev := (diff_affine K a b x y nonsing).mp h
      exact Sum.inr ⟨(x,y),(affineEq K a b x y).mp nonsing.1,ev⟩
  invFun v := by
    cases v with
    | inl _ => exact ⟨0,diff_zero K a b⟩
    | inr V =>
      let x := V.1.1
      let y := V.1.2
      have eq : (baseChanged K a b).toAffine.Equation x y := (affineEq K a b x y).mpr V.2.1
      let n := ((baseChanged K a b).toAffine.equation_iff_nonsingular_of_Δ_ne_zero
        (smooth_ext K a b s)).mp eq
      exact ⟨Point.some x y n,(diff_affine K a b x y n).mpr V.2.2⟩
  left_inv := by rintro ⟨(_ | _),_⟩ <;> rfl
  right_inv := by rintro (_ | _) <;> rfl

/-- Exact count for the kernel of the group difference on arbitrary extensions. -/
theorem kernelCard (a b : ZMod p) (s : (model a b).Δ≠0) :
    Nat.card {P : (baseChanged K a b).toAffine.Point // difference K a b P=0} =
      Nat.card (model a b).toAffine.Point :=
  Nat.card_congr ((literal K a b s).trans (points (algebraMap (ZMod p) K) a b s).symm)

end EllipticFrobeniusGroup
set_option linter.hashCommand false in
#print axioms EllipticFrobeniusGroup.kernelCard
