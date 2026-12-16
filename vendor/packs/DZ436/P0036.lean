-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0013
public import Mathlib.Algebra.CharP.Lemmas
public import DZ436.P0026
public import DZ436.P0034
public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import DZ436.P0032
public import DZ436.P0030
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.Norm.Basic

@[expose] public section

-- Begin source: ValuedFieldTheory.LocalField.DiscreteValuationField.PrincipalUnits.TeichmullerLift
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

namespace LocalFieldTheory

open ValuationTheory
open ValuationTheory.DiscreteValuationField.ResidueField

/-!
# Teichmuller lifts

Constructs multiplicative Teichmuller representatives, and in equal characteristic the
coefficient-field section of the residue map.
-/

noncomputable section

open scoped BigOperators

universe u v

namespace DiscreteValuationField
namespace CompleteDVF

variable {K : Type u} [Field K]

namespace higherPrincipalUnitGroup

variable (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K)

/-- The Teichmuller representative lift from the finite residue field to the
valuation ring: `0` lifts to `0`, and nonzero residue classes lift through the
root-of-unity splitting of `κˣ`. -/
noncomputable def residueTeichmullerLift [Finite F.residueField] :
    F.residueField → F.valuationSubring :=
  fun y =>
    letI := Classical.decEq F.residueField
    if hy : y = 0 then
      0
    else
      (((higherPrincipalUnitGroup.residueRootsOfUnityEquivResidueFieldUnits F).symm
          (Units.mk0 y hy) :
        higherPrincipalUnitGroup.residueRootsOfUnityGroup F) :
        F.valuationSubringˣ)

/-- Establishes the identity `higherPrincipalUnitGroup.residueTeichmullerLift F 0 = 0`. -/
@[simp] theorem residueTeichmullerLift_zero [Finite F.residueField] :
    higherPrincipalUnitGroup.residueTeichmullerLift F 0 = 0 := by
  simp [higherPrincipalUnitGroup.residueTeichmullerLift]

/-- Establishes the identity `higherPrincipalUnitGroup.residueTeichmullerLift F 1 = 1`. -/
@[simp] theorem residueTeichmullerLift_one [Finite F.residueField] :
    higherPrincipalUnitGroup.residueTeichmullerLift F 1 = 1 := by
  let e :=
    higherPrincipalUnitGroup.residueRootsOfUnityEquivResidueFieldUnits F
  have hone : (1 : F.residueField) ≠ 0 := one_ne_zero
  have hroot :
      e.symm (Units.mk0 (1 : F.residueField) hone) = 1 := by
    apply e.injective
    simp [e]
  have hunit :
      ((e.symm (Units.mk0 (1 : F.residueField) hone) :
          higherPrincipalUnitGroup.residueRootsOfUnityGroup F) :
          F.valuationSubringˣ) = 1 := by
    simp
  simp [higherPrincipalUnitGroup.residueTeichmullerLift, hone]

/-- The Teichmuller lift reduces to the residue class it lifts. -/
theorem residueMap_residueTeichmullerLift [Finite F.residueField]
    (y : F.residueField) :
    F.residueMap (higherPrincipalUnitGroup.residueTeichmullerLift F y) = y := by
  classical
  by_cases hy : y = 0
  · simp [higherPrincipalUnitGroup.residueTeichmullerLift, hy]
  · let e :=
      higherPrincipalUnitGroup.residueRootsOfUnityEquivResidueFieldUnits F
    have hroot :
        higherPrincipalUnitGroup.residueUnitHom F
            (((e.symm (Units.mk0 y hy) :
              higherPrincipalUnitGroup.residueRootsOfUnityGroup F) :
              F.valuationSubringˣ)) =
          Units.mk0 y hy := by
      change e (e.symm (Units.mk0 y hy)) = Units.mk0 y hy
      simp
    have hval :=
      congrArg (fun u : F.residueFieldˣ => (u : F.residueField)) hroot
    simpa [higherPrincipalUnitGroup.residueTeichmullerLift, hy, e,
      higherPrincipalUnitGroup.residueUnitHom] using hval

/-- The Teichmuller lift is multiplicative. -/
theorem residueTeichmullerLift_mul [Finite F.residueField]
    (x y : F.residueField) :
    higherPrincipalUnitGroup.residueTeichmullerLift F (x * y) =
      higherPrincipalUnitGroup.residueTeichmullerLift F x *
        higherPrincipalUnitGroup.residueTeichmullerLift F y := by
  classical
  by_cases hx : x = 0
  · simp [higherPrincipalUnitGroup.residueTeichmullerLift, hx]
  by_cases hy : y = 0
  · simp [higherPrincipalUnitGroup.residueTeichmullerLift, hy]
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  let e :=
    higherPrincipalUnitGroup.residueRootsOfUnityEquivResidueFieldUnits F
  have hroot :
      e.symm (Units.mk0 (x * y) hxy) =
        e.symm (Units.mk0 x hx) * e.symm (Units.mk0 y hy) := by
    apply e.injective
    apply Units.ext
    simp [e]
  have hunit :
      ((e.symm (Units.mk0 (x * y) hxy) :
          higherPrincipalUnitGroup.residueRootsOfUnityGroup F) :
          F.valuationSubringˣ) =
        ((e.symm (Units.mk0 x hx) :
            higherPrincipalUnitGroup.residueRootsOfUnityGroup F) :
            F.valuationSubringˣ) *
          ((e.symm (Units.mk0 y hy) :
            higherPrincipalUnitGroup.residueRootsOfUnityGroup F) :
            F.valuationSubringˣ) := by
    simp
  simp [higherPrincipalUnitGroup.residueTeichmullerLift, hx, hy, hxy]

/-- Every Teichmuller representative is a root of `T^q - T`, where
`q = #κ`. -/
theorem residueTeichmullerLift_pow_card [Finite F.residueField]
    (y : F.residueField) :
    higherPrincipalUnitGroup.residueTeichmullerLift F y ^
        Nat.card F.residueField =
      higherPrincipalUnitGroup.residueTeichmullerLift F y := by
  classical
  let := Fintype.ofFinite F.residueField
  have hcard_pos : 0 < Nat.card F.residueField := by
    simpa [Nat.card_eq_fintype_card] using
      (Fintype.card_pos : 0 < Fintype.card F.residueField)
  by_cases hy : y = 0
  · simp [higherPrincipalUnitGroup.residueTeichmullerLift, hy]
  · let u : higherPrincipalUnitGroup.residueRootsOfUnityGroup F :=
      (higherPrincipalUnitGroup.residueRootsOfUnityEquivResidueFieldUnits F).symm
        (Units.mk0 y hy)
    have hpowUnits :
        (u : F.valuationSubringˣ) ^
            (Nat.card F.residueField - 1) = 1 :=
      u.property
    have hpowRing :
        ((u : F.valuationSubringˣ) : F.valuationSubring) ^
            (Nat.card F.residueField - 1) = 1 := by
      simpa using
        congrArg (fun z : F.valuationSubringˣ => (z : F.valuationSubring))
          hpowUnits
    have hpow :
        ((u : F.valuationSubringˣ) : F.valuationSubring) ^
            Nat.card F.residueField =
          ((u : F.valuationSubringˣ) : F.valuationSubring) := by
      calc
        ((u : F.valuationSubringˣ) : F.valuationSubring) ^
            Nat.card F.residueField =
            ((u : F.valuationSubringˣ) : F.valuationSubring) ^
              ((Nat.card F.residueField - 1) + 1) := by
              rw [Nat.sub_one_add_one_eq_of_pos hcard_pos]
        _ =
            ((u : F.valuationSubringˣ) : F.valuationSubring) ^
              (Nat.card F.residueField - 1) *
            ((u : F.valuationSubringˣ) : F.valuationSubring) := by
              rw [pow_succ]
        _ = ((u : F.valuationSubringˣ) : F.valuationSubring) := by
              rw [hpowRing, one_mul]
    simpa [higherPrincipalUnitGroup.residueTeichmullerLift, hy, u] using hpow

/--
Every residue Teichmüller lift is a root of the polynomial `X^q - X`, where `q` is the
residue-field cardinality.
-/
theorem residueTeichmullerLift_isRoot_X_pow_card_sub_X
    [Finite F.residueField] (y : F.residueField) :
    (Polynomial.X ^ Nat.card F.residueField - Polynomial.X :
        Polynomial F.valuationSubring).IsRoot
      (higherPrincipalUnitGroup.residueTeichmullerLift F y) := by
  rw [Polynomial.IsRoot.def]
  simp [Polynomial.eval_sub,
    higherPrincipalUnitGroup.residueTeichmullerLift_pow_card]

/-- In equal characteristic, `T^q - T` has unit derivative at every
Teichmuller representative. -/
theorem residueTeichmullerRootPolynomial_derivative_eval_isUnit_of_charP
    [Finite F.residueField] (p : ℕ) [Fact p.Prime]
    [CharP F.valuationSubring p] {n : ℕ+}
    (hcard : Nat.card F.residueField = p ^ (n : ℕ))
    (y : F.residueField) :
    IsUnit
      (((Polynomial.X ^ Nat.card F.residueField - Polynomial.X :
          Polynomial F.valuationSubring).derivative).eval
        (higherPrincipalUnitGroup.residueTeichmullerLift F y)) := by
  have hp_dvd_card : p ∣ Nat.card F.residueField := by
    rw [hcard]
    exact dvd_pow_self p n.ne_zero
  have hcard_cast :
      ((Nat.card F.residueField : ℕ) : F.valuationSubring) = 0 :=
    (CharP.cast_eq_zero_iff F.valuationSubring p
      (Nat.card F.residueField)).2 hp_dvd_card
  have hderiv :
      ((Polynomial.X ^ Nat.card F.residueField - Polynomial.X :
          Polynomial F.valuationSubring).derivative).eval
        (higherPrincipalUnitGroup.residueTeichmullerLift F y) = -1 := by
    simp [Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_X, hcard_cast]
  rw [hderiv]
  exact isUnit_neg_one

/-- In equal characteristic, the Teichmuller lift from the finite residue field
to the valuation ring is additive. -/
theorem residueTeichmullerLift_add_of_charP [Finite F.residueField]
    (p : ℕ) [Fact p.Prime] [CharP F.valuationSubring p] {n : ℕ+}
    (hcard : Nat.card F.residueField = p ^ (n : ℕ))
    (x y : F.residueField) :
    higherPrincipalUnitGroup.residueTeichmullerLift F (x + y) =
      higherPrincipalUnitGroup.residueTeichmullerLift F x +
        higherPrincipalUnitGroup.residueTeichmullerLift F y := by
  let f : Polynomial F.valuationSubring :=
    Polynomial.X ^ Nat.card F.residueField - Polynomial.X
  let a : F.valuationSubring :=
    higherPrincipalUnitGroup.residueTeichmullerLift F (x + y)
  let b : F.valuationSubring :=
    higherPrincipalUnitGroup.residueTeichmullerLift F x +
      higherPrincipalUnitGroup.residueTeichmullerLift F y
  have ha : f.IsRoot a := by
    simpa [f, a] using
      higherPrincipalUnitGroup.residueTeichmullerLift_isRoot_X_pow_card_sub_X
        (F := F) (x + y)
  have hb : f.IsRoot b := by
    rw [Polynomial.IsRoot.def]
    have hxpow :=
      higherPrincipalUnitGroup.residueTeichmullerLift_pow_card (F := F) x
    have hypow :=
      higherPrincipalUnitGroup.residueTeichmullerLift_pow_card (F := F) y
    have hfresh :
        b ^ (p ^ (n : ℕ)) =
          higherPrincipalUnitGroup.residueTeichmullerLift F x ^
              (p ^ (n : ℕ)) +
            higherPrincipalUnitGroup.residueTeichmullerLift F y ^
              (p ^ (n : ℕ)) := by
      simpa [b] using
        add_pow_char_pow
          (higherPrincipalUnitGroup.residueTeichmullerLift F x)
          (higherPrincipalUnitGroup.residueTeichmullerLift F y)
          p (n : ℕ)
    have hxpow' :
        higherPrincipalUnitGroup.residueTeichmullerLift F x ^
            (p ^ (n : ℕ)) =
          higherPrincipalUnitGroup.residueTeichmullerLift F x := by
      simpa [hcard] using hxpow
    have hypow' :
        higherPrincipalUnitGroup.residueTeichmullerLift F y ^
            (p ^ (n : ℕ)) =
          higherPrincipalUnitGroup.residueTeichmullerLift F y := by
      simpa [hcard] using hypow
    have hbpow : b ^ Nat.card F.residueField = b := by
      rw [hcard, hfresh]
      rw [hxpow', hypow']
    simp [f, b, Polynomial.eval_sub, hbpow]
  have hres : F.residueMap b = F.residueMap a := by
    simp [a, b, map_add,
      higherPrincipalUnitGroup.residueMap_residueTeichmullerLift]
  have hderiv : IsUnit (f.derivative.eval a) := by
    simpa [f, a] using
      higherPrincipalUnitGroup.residueTeichmullerRootPolynomial_derivative_eval_isUnit_of_charP
        (F := F) p hcard (x + y)
  have hba : b = a :=
    F.toHenselianDVF.eq_of_isRoot_of_isRoot_of_residue_eq_of_derivative_isUnit
      (f := f) ha hb hres hderiv
  simpa [a, b] using hba.symm

/-- In equal characteristic, the Teichmuller lift is a ring homomorphic
coefficient-field section of the residue map. -/
noncomputable def residueTeichmullerRingHomOfCharP
    [Finite F.residueField] (p : ℕ) [Fact p.Prime]
    [CharP F.valuationSubring p] {n : ℕ+}
    (hcard : Nat.card F.residueField = p ^ (n : ℕ)) :
    F.residueField →+* F.valuationSubring where
  toFun := higherPrincipalUnitGroup.residueTeichmullerLift F
  map_zero' := by
    exact higherPrincipalUnitGroup.residueTeichmullerLift_zero (F := F)
  map_one' := by
    exact higherPrincipalUnitGroup.residueTeichmullerLift_one (F := F)
  map_mul' := fun x y =>
    higherPrincipalUnitGroup.residueTeichmullerLift_mul (F := F) x y
  map_add' := fun x y =>
    higherPrincipalUnitGroup.residueTeichmullerLift_add_of_charP
      (F := F) p hcard x y

/--
The defining evaluation formula for `residueTeichmullerRingHomOfCharP` is
`higherPrincipalUnitGroup.residueTeichmullerRingHomOfCharP (F := F) p hcard x =
higherPrincipalUnitGroup.residueTeichmullerLift F x`.
-/
@[simp] theorem residueTeichmullerRingHomOfCharP_apply
    [Finite F.residueField] (p : ℕ) [Fact p.Prime]
    [CharP F.valuationSubring p] {n : ℕ+}
    (hcard : Nat.card F.residueField = p ^ (n : ℕ))
    (x : F.residueField) :
    higherPrincipalUnitGroup.residueTeichmullerRingHomOfCharP
        (F := F) p hcard x =
      higherPrincipalUnitGroup.residueTeichmullerLift F x :=
  rfl

/--
Establishes the identity `F.residueMap.comp
(higherPrincipalUnitGroup.residueTeichmullerRingHomOfCharP (F := F) p hcard) = RingHom.id
F.residueField`.
-/
theorem residueMap_comp_residueTeichmullerRingHomOfCharP
    [Finite F.residueField] (p : ℕ) [Fact p.Prime]
    [CharP F.valuationSubring p] {n : ℕ+}
    (hcard : Nat.card F.residueField = p ^ (n : ℕ)) :
    F.residueMap.comp
        (higherPrincipalUnitGroup.residueTeichmullerRingHomOfCharP
          (F := F) p hcard) =
      RingHom.id F.residueField := by
  ext x
  exact higherPrincipalUnitGroup.residueMap_residueTeichmullerLift
    (F := F) x

/-- The corresponding coefficient-field embedding into the fraction field. -/
noncomputable def residueTeichmullerFieldHomOfCharP
    [Finite F.residueField] (p : ℕ) [Fact p.Prime]
    [CharP F.valuationSubring p] {n : ℕ+}
    (hcard : Nat.card F.residueField = p ^ (n : ℕ)) :
    F.residueField →+* K :=
  F.valuation.valuationSubring.subtype.comp
    (higherPrincipalUnitGroup.residueTeichmullerRingHomOfCharP
      (F := F) p hcard)

/--
The defining evaluation formula for `residueTeichmullerFieldHomOfCharP` is
`higherPrincipalUnitGroup.residueTeichmullerFieldHomOfCharP (F := F) p hcard x =
(higherPrincipalUnitGroup.residueTeichmullerLift F x : K)`.
-/
@[simp] theorem residueTeichmullerFieldHomOfCharP_apply
    [Finite F.residueField] (p : ℕ) [Fact p.Prime]
    [CharP F.valuationSubring p] {n : ℕ+}
    (hcard : Nat.card F.residueField = p ^ (n : ℕ))
    (x : F.residueField) :
    higherPrincipalUnitGroup.residueTeichmullerFieldHomOfCharP
        (F := F) p hcard x =
      (higherPrincipalUnitGroup.residueTeichmullerLift F x : K) :=
  rfl
end higherPrincipalUnitGroup

end CompleteDVF
end DiscreteValuationField

end

end LocalFieldTheory

end

-- Begin source: ValuedFieldTheory.LocalField.DiscreteValuationField.PrincipalUnits.TeichmullerDecomposition
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

namespace LocalFieldTheory

open ValuationTheory
open ValuationTheory.DiscreteValuationField.ResidueField

/-!
# Teichmuller and principal-unit decompositions

Decomposes valuation-ring units and field units into residue roots, first principal units,
and a uniformizer factor.
-/

noncomputable section

open scoped BigOperators

universe u v

namespace DiscreteValuationField
namespace CompleteDVF

variable {K : Type u} [Field K]

namespace higherPrincipalUnitGroup

variable (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K)

/-- Multiplication of a Teichmuller representative and a first principal unit,
as a homomorphism into the full valuation-ring unit group. -/
def residueRootsTimesPrincipalUnitMulHom
    [Finite F.residueField] :
    higherPrincipalUnitGroup.residueRootsOfUnityGroup F ×
        higherPrincipalUnitGroup F 1 →*
      F.valuationSubringˣ where
  toFun z := (z.1 : F.valuationSubringˣ) * (z.2 : F.valuationSubringˣ)
  map_one' := by
    simp
  map_mul' := by
    intro x y
    simp [mul_left_comm, mul_comm]

/--
The specified map is surjective: `Function.Surjective
(higherPrincipalUnitGroup.residueRootsTimesPrincipalUnitMulHom F)`.
-/
theorem residueRootsTimesPrincipalUnitMulHom_surjective
    [Finite F.residueField] :
    Function.Surjective
      (higherPrincipalUnitGroup.residueRootsTimesPrincipalUnitMulHom F) := by
  intro u
  rcases higherPrincipalUnitGroup.residueRootsOfUnityResidueHom_surjective
      (F := F) (higherPrincipalUnitGroup.residueUnitHom F u) with
    ⟨zeta, hzeta⟩
  have hzeta' :
      higherPrincipalUnitGroup.residueUnitHom F
          (zeta : F.valuationSubringˣ) =
        higherPrincipalUnitGroup.residueUnitHom F u := by
    simpa [higherPrincipalUnitGroup.residueRootsOfUnityResidueHom] using hzeta
  let p : F.valuationSubringˣ := (zeta : F.valuationSubringˣ)⁻¹ * u
  have hp : p ∈ higherPrincipalUnitGroup F 1 := by
    rw [← higherPrincipalUnitGroup.residueUnitHom_eq_one_iff F p]
    dsimp [p]
    rw [map_mul, map_inv, hzeta']
    simp
  refine ⟨(zeta, ⟨p, hp⟩), ?_⟩
  change (zeta : F.valuationSubringˣ) * p = u
  dsimp [p]
  simp

/--
The specified map is injective: `Function.Injective
(higherPrincipalUnitGroup.residueRootsTimesPrincipalUnitMulHom F)`.
-/
theorem residueRootsTimesPrincipalUnitMulHom_injective
    [Finite F.residueField] :
    Function.Injective
      (higherPrincipalUnitGroup.residueRootsTimesPrincipalUnitMulHom F) := by
  intro x y hxy
  have hxprincipal :
      higherPrincipalUnitGroup.residueUnitHom F
          (x.2 : F.valuationSubringˣ) = 1 :=
    (higherPrincipalUnitGroup.residueUnitHom_eq_one_iff
      F (x.2 : F.valuationSubringˣ)).2 x.2.property
  have hyprincipal :
      higherPrincipalUnitGroup.residueUnitHom F
          (y.2 : F.valuationSubringˣ) = 1 :=
    (higherPrincipalUnitGroup.residueUnitHom_eq_one_iff
      F (y.2 : F.valuationSubringˣ)).2 y.2.property
  have hmul :
      (x.1 : F.valuationSubringˣ) * (x.2 : F.valuationSubringˣ) =
        (y.1 : F.valuationSubringˣ) * (y.2 : F.valuationSubringˣ) := by
    simpa [higherPrincipalUnitGroup.residueRootsTimesPrincipalUnitMulHom]
      using hxy
  have hresroot :
      higherPrincipalUnitGroup.residueRootsOfUnityResidueHom F x.1 =
        higherPrincipalUnitGroup.residueRootsOfUnityResidueHom F y.1 := by
    have hres :=
      congrArg (higherPrincipalUnitGroup.residueUnitHom F) hmul
    simpa [higherPrincipalUnitGroup.residueRootsOfUnityResidueHom,
      map_mul, hxprincipal, hyprincipal] using hres
  have hroot :
      x.1 = y.1 :=
    higherPrincipalUnitGroup.residueRootsOfUnityResidueHom_injective
      (F := F) hresroot
  apply Prod.ext
  · exact hroot
  · apply Subtype.ext
    calc
      (x.2 : F.valuationSubringˣ) =
          (x.1 : F.valuationSubringˣ)⁻¹ *
            ((x.1 : F.valuationSubringˣ) *
              (x.2 : F.valuationSubringˣ)) := by
        simp
      _ = (x.1 : F.valuationSubringˣ)⁻¹ *
            ((y.1 : F.valuationSubringˣ) *
              (y.2 : F.valuationSubringˣ)) := by
        rw [hmul]
      _ = (y.1 : F.valuationSubringˣ)⁻¹ *
            ((y.1 : F.valuationSubringˣ) *
              (y.2 : F.valuationSubringˣ)) := by
        rw [hroot]
      _ = (y.2 : F.valuationSubringˣ) := by
        simp

/--
The specified map is bijective: `Function.Bijective
(higherPrincipalUnitGroup.residueRootsTimesPrincipalUnitMulHom F)`.
-/
theorem residueRootsTimesPrincipalUnitMulHom_bijective
    [Finite F.residueField] :
    Function.Bijective
      (higherPrincipalUnitGroup.residueRootsTimesPrincipalUnitMulHom F) :=
  ⟨higherPrincipalUnitGroup.residueRootsTimesPrincipalUnitMulHom_injective F,
    higherPrincipalUnitGroup.residueRootsTimesPrincipalUnitMulHom_surjective F⟩

/-- Unit-level form of the multiplicative unit decomposition:
`O^*` is the product of the lifted `(q - 1)`-roots of unity and `U^1`. -/
noncomputable def valuationSubringUnitsEquivRootsTimesPrincipalUnits
    [Finite F.residueField] :
    higherPrincipalUnitGroup.residueRootsOfUnityGroup F ×
        higherPrincipalUnitGroup F 1 ≃*
      F.valuationSubringˣ :=
  MulEquiv.ofBijective
    (higherPrincipalUnitGroup.residueRootsTimesPrincipalUnitMulHom F)
    (higherPrincipalUnitGroup.residueRootsTimesPrincipalUnitMulHom_bijective F)

/--
The defining evaluation formula for `valuationSubringUnitsEquivRootsTimesPrincipalUnits` is
`higherPrincipalUnitGroup.valuationSubringUnitsEquivRootsTimesPrincipalUnits F z = (z.1 :
F.valuationSubringˣ) * (z.2 : F.valuationSubringˣ)`.
-/
@[simp] theorem valuationSubringUnitsEquivRootsTimesPrincipalUnits_apply
    [Finite F.residueField]
    (z :
      higherPrincipalUnitGroup.residueRootsOfUnityGroup F ×
        higherPrincipalUnitGroup F 1) :
    higherPrincipalUnitGroup.valuationSubringUnitsEquivRootsTimesPrincipalUnits
        F z =
      (z.1 : F.valuationSubringˣ) * (z.2 : F.valuationSubringˣ) :=
  rfl

/-- The natural inclusion of valuation-ring units into field units, kept local
to the principal-unit API to state the field-unit form of the multiplicative unit decomposition. -/
def valuationSubringUnitFieldUnitHom :
    F.valuationSubringˣ →* Kˣ :=
  Units.map F.valuation.valuationSubring.subtype.toMonoidHom

/--
The defining evaluation formula for `coe_valuationSubringUnitFieldUnitHom` is
`((higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F u : Kˣ) : K) = (u :
F.valuationSubring)`.
-/
@[simp] theorem coe_valuationSubringUnitFieldUnitHom_apply
    (u : F.valuationSubringˣ) :
    ((higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F u : Kˣ) :
        K) =
      (u : F.valuationSubring) :=
  rfl

/--
The specified map is injective: `Function.Injective
(higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F)`.
-/
theorem valuationSubringUnitFieldUnitHom_injective :
    Function.Injective
      (higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F) :=
  by
    change Function.Injective
      (Units.map F.valuation.valuationSubring.subtype.toMonoidHom)
    exact
      Units.map_injective
        F.valuation.valuationSubring.subtype_injective

/-- If the zero-valuation subgroup of a field-unit valuation is the usual
unit group of the valuation subring, then it is exactly the image of
valuation-ring units under `valuationSubringUnitFieldUnitHom`. -/
theorem mem_zeroSubgroup_iff_exists_valuationSubringUnitFieldUnitHom_eq
    (V : MultiplicativeIntegerValuation Kˣ)
    (hzero : V.zeroSubgroup = F.valuation.valuationSubring.unitGroup)
    (y : Kˣ) :
    y ∈ V.zeroSubgroup ↔
      ∃ u : F.valuationSubringˣ,
        higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F u = y := by
  rw [hzero]
  constructor
  · intro hy
    let a : F.valuation.valuationSubring.unitGroup := ⟨y, hy⟩
    refine ⟨F.valuation.valuationSubring.unitGroupMulEquiv a, ?_⟩
    apply Units.ext
    simp [higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom, a]
  · rintro ⟨u, hu⟩
    rw [← hu]
    simp [higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom]

/-- Field-unit representative form of the multiplicative unit decomposition.

Given an existing unit-uniformizer decomposition for a normalized
integer-valued valuation whose zero subgroup is exactly the image of `O^*`,
every field unit is a product of a Teichmuller root, a first principal unit,
and a power of the chosen uniformizer. -/
theorem exists_roots_principalUnit_uniformizer_zpow
    [Finite F.residueField]
    (V : MultiplicativeIntegerValuation Kˣ)
    (hzero :
      ∀ y : Kˣ, y ∈ V.zeroSubgroup ↔
        ∃ u : F.valuationSubringˣ,
          higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F u = y)
    {ϖ : Kˣ} (hϖ : V.IsUniformizer ϖ) (x : Kˣ) :
    ∃ ζ : higherPrincipalUnitGroup.residueRootsOfUnityGroup F,
    ∃ p : higherPrincipalUnitGroup F 1,
    ∃ n : ℤ,
      x =
        higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
            (ζ : F.valuationSubringˣ) *
          higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
            (p : F.valuationSubringˣ) *
          ϖ ^ n := by
  rcases V.exists_zeroSubgroup_mul_uniformizer_zpow hϖ x with
    ⟨u, hu, n, hx⟩
  rcases (hzero u).1 hu with ⟨a, ha⟩
  rcases
      higherPrincipalUnitGroup.residueRootsTimesPrincipalUnitMulHom_surjective
        (F := F) a with
    ⟨zp, hzp⟩
  have hunit :
      (zp.1 : F.valuationSubringˣ) * (zp.2 : F.valuationSubringˣ) = a := by
    simpa [higherPrincipalUnitGroup.residueRootsTimesPrincipalUnitMulHom]
      using hzp
  refine ⟨zp.1, zp.2, n, ?_⟩
  calc
    x = u * ϖ ^ n := hx
    _ =
        higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F a *
          ϖ ^ n := by
      rw [ha]
    _ =
        higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
            ((zp.1 : F.valuationSubringˣ) *
              (zp.2 : F.valuationSubringˣ)) *
          ϖ ^ n := by
      rw [hunit]
    _ =
        higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
            (zp.1 : F.valuationSubringˣ) *
          higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
            (zp.2 : F.valuationSubringˣ) *
          ϖ ^ n := by
      rw [map_mul]

/-- Field-unit form with the standard subgroup equality hypothesis
`V.zeroSubgroup = O^*`. -/
theorem exists_roots_principalUnit_uniformizer_zpow_of_zeroSubgroup_eq_unitGroup
    [Finite F.residueField]
    (V : MultiplicativeIntegerValuation Kˣ)
    (hzero : V.zeroSubgroup = F.valuation.valuationSubring.unitGroup)
    {ϖ : Kˣ} (hϖ : V.IsUniformizer ϖ) (x : Kˣ) :
    ∃ ζ : higherPrincipalUnitGroup.residueRootsOfUnityGroup F,
    ∃ p : higherPrincipalUnitGroup F 1,
    ∃ n : ℤ,
      x =
        higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
            (ζ : F.valuationSubringˣ) *
          higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
            (p : F.valuationSubringˣ) *
          ϖ ^ n :=
  higherPrincipalUnitGroup.exists_roots_principalUnit_uniformizer_zpow
    (F := F) V
    (fun y =>
      higherPrincipalUnitGroup.mem_zeroSubgroup_iff_exists_valuationSubringUnitFieldUnitHom_eq
          (F := F) V hzero y)
    hϖ x

/-- Uniqueness of the field-unit form of the multiplicative unit decomposition:
with a fixed uniformizer, the Teichmuller representative, the first principal
unit, and the exponent are all uniquely determined. -/
theorem roots_principalUnit_uniformizer_zpow_eq_iff
    [Finite F.residueField]
    (V : MultiplicativeIntegerValuation Kˣ)
    (hzero :
      ∀ y : Kˣ, y ∈ V.zeroSubgroup ↔
        ∃ u : F.valuationSubringˣ,
          higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F u = y)
    {ϖ : Kˣ} (hϖ : V.IsUniformizer ϖ)
    (ζ η : higherPrincipalUnitGroup.residueRootsOfUnityGroup F)
    (p q : higherPrincipalUnitGroup F 1) (m n : ℤ) :
    higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
          (ζ : F.valuationSubringˣ) *
        higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
          (p : F.valuationSubringˣ) *
        ϖ ^ m =
      higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
          (η : F.valuationSubringˣ) *
        higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
          (q : F.valuationSubringˣ) *
        ϖ ^ n ↔
      ζ = η ∧ p = q ∧ m = n := by
  have hleft :
      higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
            (ζ : F.valuationSubringˣ) *
          higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
            (p : F.valuationSubringˣ) ∈
        V.zeroSubgroup :=
    (hzero _).2
      ⟨(ζ : F.valuationSubringˣ) * (p : F.valuationSubringˣ), by
        rw [map_mul]⟩
  have hright :
      higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
            (η : F.valuationSubringˣ) *
          higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
            (q : F.valuationSubringˣ) ∈
        V.zeroSubgroup :=
    (hzero _).2
      ⟨(η : F.valuationSubringˣ) * (q : F.valuationSubringˣ), by
        rw [map_mul]⟩
  constructor
  · intro h
    have hnormal :=
      (V.unit_uniformizer_normal_form_eq_iff hϖ hleft hright).1 h
    rcases hnormal with ⟨hunit, hmn⟩
    have hvaluationUnit :
        (ζ : F.valuationSubringˣ) * (p : F.valuationSubringˣ) =
          (η : F.valuationSubringˣ) * (q : F.valuationSubringˣ) :=
      higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom_injective
        (F := F)
        (by
          simpa [map_mul] using hunit)
    have hpair :
        (ζ, p) = (η, q) :=
      higherPrincipalUnitGroup.residueRootsTimesPrincipalUnitMulHom_injective
        (F := F)
        (by
          simpa [higherPrincipalUnitGroup.residueRootsTimesPrincipalUnitMulHom]
            using hvaluationUnit)
    cases hpair
    exact ⟨rfl, rfl, hmn⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- Uniqueness form under the standard subgroup equality hypothesis
`V.zeroSubgroup = O^*`. -/
theorem roots_principalUnit_uniformizer_zpow_eq_iff_of_zeroSubgroup_eq_unitGroup
    [Finite F.residueField]
    (V : MultiplicativeIntegerValuation Kˣ)
    (hzero : V.zeroSubgroup = F.valuation.valuationSubring.unitGroup)
    {ϖ : Kˣ} (hϖ : V.IsUniformizer ϖ)
    (ζ η : higherPrincipalUnitGroup.residueRootsOfUnityGroup F)
    (p q : higherPrincipalUnitGroup F 1) (m n : ℤ) :
    higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
          (ζ : F.valuationSubringˣ) *
        higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
          (p : F.valuationSubringˣ) *
        ϖ ^ m =
      higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
          (η : F.valuationSubringˣ) *
        higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
          (q : F.valuationSubringˣ) *
        ϖ ^ n ↔
      ζ = η ∧ p = q ∧ m = n :=
  higherPrincipalUnitGroup.roots_principalUnit_uniformizer_zpow_eq_iff
    (F := F) V
    (fun y =>
      higherPrincipalUnitGroup.mem_zeroSubgroup_iff_exists_valuationSubringUnitFieldUnitHom_eq
        (F := F) V hzero y)
    hϖ ζ η p q m n

/-- The three factors in the multiplicative field-unit decomposition: Teichmuller roots,
first principal units, and an integral power of a fixed uniformizer. -/
abbrev fieldUnitDecompositionFactors [Finite F.residueField] :
    Type u :=
  (higherPrincipalUnitGroup.residueRootsOfUnityGroup F ×
      higherPrincipalUnitGroup F 1) × Multiplicative ℤ

/--
Multiplication map from the three the multiplicative unit decomposition factors to field units.
-/
noncomputable def rootsPrincipalUnitUniformizerMulHom
    [Finite F.residueField] (ϖ : Kˣ) :
    higherPrincipalUnitGroup.fieldUnitDecompositionFactors F →* Kˣ where
  toFun z :=
    higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
        (z.1.1 : F.valuationSubringˣ) *
      higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
        (z.1.2 : F.valuationSubringˣ) *
      ϖ ^ Multiplicative.toAdd z.2
  map_one' := by
    simp
  map_mul' := by
    intro x y
    simp [higherPrincipalUnitGroup.fieldUnitDecompositionFactors,
      mul_assoc, mul_left_comm, mul_comm, zpow_add]

/--
The defining evaluation formula for `rootsPrincipalUnitUniformizerMulHom` is
`higherPrincipalUnitGroup.rootsPrincipalUnitUniformizerMulHom F ϖ z =
higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F (z.1.1 : F.valuationSubringˣ) *
higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F (z.1.2 : F.valuationSubringˣ) * ϖ ^
Multiplicative.toAdd z.2`.
-/
@[simp] theorem rootsPrincipalUnitUniformizerMulHom_apply
    [Finite F.residueField] (ϖ : Kˣ)
    (z : higherPrincipalUnitGroup.fieldUnitDecompositionFactors F) :
    higherPrincipalUnitGroup.rootsPrincipalUnitUniformizerMulHom F ϖ z =
      higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
          (z.1.1 : F.valuationSubringˣ) *
        higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
          (z.1.2 : F.valuationSubringˣ) *
        ϖ ^ Multiplicative.toAdd z.2 :=
  rfl

/--
The specified map is surjective: `Function.Surjective
(higherPrincipalUnitGroup.rootsPrincipalUnitUniformizerMulHom F ϖ)`.
-/
theorem rootsPrincipalUnitUniformizerMulHom_surjective
    [Finite F.residueField]
    (V : MultiplicativeIntegerValuation Kˣ)
    (hzero :
      ∀ y : Kˣ, y ∈ V.zeroSubgroup ↔
        ∃ u : F.valuationSubringˣ,
          higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F u = y)
    {ϖ : Kˣ} (hϖ : V.IsUniformizer ϖ) :
    Function.Surjective
      (higherPrincipalUnitGroup.rootsPrincipalUnitUniformizerMulHom F ϖ) := by
  intro x
  rcases
      higherPrincipalUnitGroup.exists_roots_principalUnit_uniformizer_zpow
        (F := F) V hzero hϖ x with
    ⟨ζ, p, n, hx⟩
  refine ⟨((ζ, p), Multiplicative.ofAdd n), ?_⟩
  exact hx.symm

/--
The specified map is injective: `Function.Injective
(higherPrincipalUnitGroup.rootsPrincipalUnitUniformizerMulHom F ϖ)`.
-/
theorem rootsPrincipalUnitUniformizerMulHom_injective
    [Finite F.residueField]
    (V : MultiplicativeIntegerValuation Kˣ)
    (hzero :
      ∀ y : Kˣ, y ∈ V.zeroSubgroup ↔
        ∃ u : F.valuationSubringˣ,
          higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F u = y)
    {ϖ : Kˣ} (hϖ : V.IsUniformizer ϖ) :
    Function.Injective
      (higherPrincipalUnitGroup.rootsPrincipalUnitUniformizerMulHom F ϖ) := by
  rintro ⟨⟨ζ, p⟩, m⟩ ⟨⟨η, q⟩, n⟩ h
  have hmul :
      higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
            (ζ : F.valuationSubringˣ) *
          higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
            (p : F.valuationSubringˣ) *
          ϖ ^ Multiplicative.toAdd m =
        higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
            (η : F.valuationSubringˣ) *
          higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
            (q : F.valuationSubringˣ) *
          ϖ ^ Multiplicative.toAdd n := by
    exact h
  have hdecomp :=
    (higherPrincipalUnitGroup.roots_principalUnit_uniformizer_zpow_eq_iff
      (F := F) V hzero hϖ ζ η p q
        (Multiplicative.toAdd m) (Multiplicative.toAdd n)).1 hmul
  rcases hdecomp with ⟨hζη, hpq, hmn⟩
  have hmn' : m = n :=
    Multiplicative.toAdd.injective hmn
  simp [hζη, hpq, hmn']

/--
The specified map is bijective: `Function.Bijective
(higherPrincipalUnitGroup.rootsPrincipalUnitUniformizerMulHom F ϖ)`.
-/
theorem rootsPrincipalUnitUniformizerMulHom_bijective
    [Finite F.residueField]
    (V : MultiplicativeIntegerValuation Kˣ)
    (hzero :
      ∀ y : Kˣ, y ∈ V.zeroSubgroup ↔
        ∃ u : F.valuationSubringˣ,
          higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F u = y)
    {ϖ : Kˣ} (hϖ : V.IsUniformizer ϖ) :
    Function.Bijective
      (higherPrincipalUnitGroup.rootsPrincipalUnitUniformizerMulHom F ϖ) :=
  ⟨higherPrincipalUnitGroup.rootsPrincipalUnitUniformizerMulHom_injective
      (F := F) V hzero hϖ,
    higherPrincipalUnitGroup.rootsPrincipalUnitUniformizerMulHom_surjective
      (F := F) V hzero hϖ⟩

/-- Group-isomorphism form of the multiplicative unit decomposition: after fixing
a uniformizer, `Kˣ` is the product of the lifted residue roots of unity, the
first principal units, and the infinite cyclic uniformizer factor. -/
noncomputable def fieldUnitsEquivRootsPrincipalUnitsUniformizer
    [Finite F.residueField]
    (V : MultiplicativeIntegerValuation Kˣ)
    (hzero :
      ∀ y : Kˣ, y ∈ V.zeroSubgroup ↔
        ∃ u : F.valuationSubringˣ,
          higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F u = y)
    {ϖ : Kˣ} (hϖ : V.IsUniformizer ϖ) :
    higherPrincipalUnitGroup.fieldUnitDecompositionFactors F ≃* Kˣ :=
  MulEquiv.ofBijective
    (higherPrincipalUnitGroup.rootsPrincipalUnitUniformizerMulHom F ϖ)
    (higherPrincipalUnitGroup.rootsPrincipalUnitUniformizerMulHom_bijective
      (F := F) V hzero hϖ)

/--
The defining evaluation formula for `fieldUnitsEquivRootsPrincipalUnitsUniformizer` is
`higherPrincipalUnitGroup.fieldUnitsEquivRootsPrincipalUnitsUniformizer (F := F) V hzero hϖ z =
higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F (z.1.1 : F.valuationSubringˣ) *
higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F (z.1.2 : F.valuationSubringˣ) * ϖ ^
Multiplicative.toAdd z.2`.
-/
@[simp] theorem fieldUnitsEquivRootsPrincipalUnitsUniformizer_apply
    [Finite F.residueField]
    (V : MultiplicativeIntegerValuation Kˣ)
    (hzero :
      ∀ y : Kˣ, y ∈ V.zeroSubgroup ↔
        ∃ u : F.valuationSubringˣ,
          higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F u = y)
    {ϖ : Kˣ} (hϖ : V.IsUniformizer ϖ)
    (z : higherPrincipalUnitGroup.fieldUnitDecompositionFactors F) :
    higherPrincipalUnitGroup.fieldUnitsEquivRootsPrincipalUnitsUniformizer
        (F := F) V hzero hϖ z =
      higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
          (z.1.1 : F.valuationSubringˣ) *
        higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
          (z.1.2 : F.valuationSubringˣ) *
        ϖ ^ Multiplicative.toAdd z.2 :=
  rfl

/-- Group-isomorphism form under the standard subgroup equality hypothesis
`V.zeroSubgroup = O^*`. -/
noncomputable def fieldUnitsEquivRootsPrincipalUnitsUniformizer_of_zeroSubgroup_eq_unitGroup
    [Finite F.residueField]
    (V : MultiplicativeIntegerValuation Kˣ)
    (hzero : V.zeroSubgroup = F.valuation.valuationSubring.unitGroup)
    {ϖ : Kˣ} (hϖ : V.IsUniformizer ϖ) :
    higherPrincipalUnitGroup.fieldUnitDecompositionFactors F ≃* Kˣ :=
  higherPrincipalUnitGroup.fieldUnitsEquivRootsPrincipalUnitsUniformizer
    (F := F) V
    (fun y =>
      higherPrincipalUnitGroup.mem_zeroSubgroup_iff_exists_valuationSubringUnitFieldUnitHom_eq
        (F := F) V hzero y)
    hϖ
end higherPrincipalUnitGroup

end CompleteDVF
end DiscreteValuationField

end

end LocalFieldTheory

end

-- Begin source: ValuedFieldTheory.LocalField.NonarchimedeanLocalField.ValuationExactSequence
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false
/-!
# The valuation exact sequence

Builds the normalized valuation map `Kˣ → ℤ` and proves exactness of the
sequence from valuation-ring units through field units to `ℤ`.
-/

namespace LocalFieldTheory

noncomputable section

universe u

namespace IsNonarchimedeanLocalField

open scoped ValuativeRel WithZero

/-- The multiplicative normalized valuation on field units. -/
noncomputable def valuationUnitsMulHom
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : Kˣ →* Multiplicative Int :=
  (@WithZero.unitsWithZeroEquiv (Multiplicative Int) _).toMonoidHom.comp
    ((Units.map (_root_.IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).toMonoidHom).comp
      (Units.map (ValuativeRel.valuation K).toMonoidWithZeroHom.toMonoidHom))

/-- The actual normalized valuation map on field units, bundled as an additive hom. -/
noncomputable def valuationMap (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] : Additive Kˣ →+ Int :=
  MonoidHom.toAdditive (valuationUnitsMulHom K)

/-- Defines `valuationShortComplex`. -/
def valuationShortComplex (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] : Additive Kˣ →+ Int :=
  valuationMap K

/-- The additive valuation map evaluates a field unit by applying the normalized integer valuation.
The additive valuation map evaluates a field unit by applying the normalized integer valuation. -/
@[simp]
theorem valuationMap_apply (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x : Additive Kˣ) :
    valuationMap K x = v K x :=
  rfl

/-- Every integer is the valuation of some field unit. -/
theorem valuationMap_surjective (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    Function.Surjective (valuationMap K) :=
  v_surjective K

/-- A chosen normalized uniformizer maps to one under the additive valuation map. -/
theorem valuationMap_uniformiser (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    ∃ ϖ : Kˣ, valuationMap K (Additive.ofMul ϖ) = 1 :=
  v_uniformiser K

/-- A valuation-theoretic uniformizer, regarded as a unit of the ambient
field.  The nonzero proof is supplied by the actual uniformizer property. -/
noncomputable def uniformizerFieldUnit
    (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (π : 𝒪[K])
    (hπ : (ValuativeRel.valuation K).IsUniformizer (π : K)) :
    Kˣ :=
  Units.mk0 (π : K) hπ.ne_zero

/-- Coercing the field unit attached to a valuation-theoretic uniformizer
recovers the original field element. -/
@[simp]
theorem uniformizerFieldUnit_coe
    (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (π : 𝒪[K])
    (hπ : (ValuativeRel.valuation K).IsUniformizer (π : K)) :
    (uniformizerFieldUnit K π hπ : K) = (π : K) :=
  rfl

/-- A valuation-theoretic uniformizer has normalized additive value `-1`
in the inverse-standard convention used by the concrete local Artin map. -/
theorem valuationMap_uniformizerFieldUnit
    (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (π : 𝒪[K])
    (hπ : (ValuativeRel.valuation K).IsUniformizer (π : K)) :
    valuationMap K
        (Additive.ofMul (uniformizerFieldUnit K π hπ)) =
      -1 := by
  have hπIrreducible : Irreducible π :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).2
      (Valuation.IsUniformizer.is_generator
        (v := ValuativeRel.valuation K) hπ)
  simpa [valuationMap_apply] using
    (v_integerRingIrreducibleFieldUnit K π hπIrreducible
      (uniformizerFieldUnit K π hπ) rfl)


/-- The additive valuation map sends the zero element of the additive unit group to zero. -/
@[simp]
theorem valuationMap_zero (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    valuationMap K (0 : Additive Kˣ) = 0 :=
  map_zero (valuationMap K)

/-- The additive valuation map sends addition of additive field units to addition of integers. -/
theorem valuationMap_add (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x y : Additive Kˣ) :
    valuationMap K (x + y) = valuationMap K x + valuationMap K y :=
  map_add (valuationMap K) x y

/-- The additive valuation map sends additive negation to integer negation. -/
theorem valuationMap_neg (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x : Additive Kˣ) :
    valuationMap K (-x) = -valuationMap K x :=
  map_neg (valuationMap K) x

/-- The additive valuation map sends subtraction to subtraction of valuations. -/
theorem valuationMap_sub (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x y : Additive Kˣ) :
    valuationMap K (x - y) = valuationMap K x - valuationMap K y :=
  map_sub (valuationMap K) x y

/-- The additive valuation map commutes with integral scalar multiplication. -/
theorem valuationMap_zsmul (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (n : Int) (x : Additive Kˣ) :
    valuationMap K (n • x) = n • valuationMap K x :=
  map_zsmul (valuationMap K) n x

/-- An additive field unit maps to zero exactly when its normalized valuation is zero. -/
theorem valuationMap_eq_zero_iff_v_eq_zero (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x : Additive Kˣ) :
    valuationMap K x = 0 ↔ v K x = 0 := by
  rw [valuationMap_apply]

/-- The kernel of the additive valuation map consists precisely of units of normalized valuation
zero. -/
theorem valuationMap_mem_ker_iff (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x : Additive Kˣ) :
    x ∈ AddMonoidHom.ker (valuationMap K) ↔ v K x = 0 := by
  rw [AddMonoidHom.mem_ker, valuationMap_apply]

/-- The multiplicative identity, viewed additively, has valuation zero. -/
@[simp]
theorem valuationMap_ofMul_one (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    valuationMap K (Additive.ofMul (1 : Kˣ)) = 0 := by
  change valuationMap K (0 : Additive Kˣ) = 0
  exact valuationMap_zero K

/-- The valuation of a product of field units is the sum of their valuations. -/
theorem valuationMap_ofMul_mul (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x y : Kˣ) :
    valuationMap K (Additive.ofMul (x * y)) =
      valuationMap K (Additive.ofMul x) + valuationMap K (Additive.ofMul y) := by
  change v K (Additive.ofMul (x * y)) =
    v K (Additive.ofMul x) + v K (Additive.ofMul y)
  exact v_mul K x y

/-- The valuation of an inverse field unit is the negative of its valuation. -/
theorem valuationMap_ofMul_inv (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x : Kˣ) :
    valuationMap K (Additive.ofMul x⁻¹) =
      -valuationMap K (Additive.ofMul x) := by
  change v K (Additive.ofMul x⁻¹) = -v K (Additive.ofMul x)
  exact v_inv K x

/-- A field unit with additive valuation zero has multiplicative valuation one. -/
theorem valuation_eq_one_of_valuationMap_eq_zero (K : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {x : Kˣ} (hx : valuationMap K (Additive.ofMul x) = 0) :
    ValuativeRel.valuation K (x : K) = 1 := by
  rw [valuationMap_apply] at hx
  dsimp [v] at hx
  have hunzero :
      WithZero.unzero
        (x := (_root_.IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K) (ValuativeRel.valuation K (x : K)))
        (by simp) = (1 : Multiplicative Int) := by
    have h := congrArg Multiplicative.ofAdd hx
    simpa using h
  apply (_root_.IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).injective
  have hcoe :
      ((WithZero.unzero
        (x := (_root_.IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K) (ValuativeRel.valuation K (x : K)))
        (by simp) : Multiplicative Int) : WithZero (Multiplicative Int)) =
        (1 : WithZero (Multiplicative Int)) := by
    simpa using congrArg
      (fun y : Multiplicative Int => (y : WithZero (Multiplicative Int))) hunzero
  rw [WithZero.coe_unzero] at hcoe
  simpa using hcoe

/-- The valuation of a quotient of field units is the difference of their valuations. -/
theorem valuationMap_ofMul_div (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x y : Kˣ) :
    valuationMap K (Additive.ofMul (x / y)) =
      valuationMap K (Additive.ofMul x) - valuationMap K (Additive.ofMul y) := by
  change v K (Additive.ofMul (x / y)) = v K (Additive.ofMul x) - v K (Additive.ofMul y)
  exact v_div K x y

/-- The valuation of an integral power is the exponent times the original valuation. -/
theorem valuationMap_ofMul_zpow (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x : Kˣ) (n : Int) :
    valuationMap K (Additive.ofMul (x ^ n)) =
      n * valuationMap K (Additive.ofMul x) := by
  change v K (Additive.ofMul (x ^ n)) = n * v K (Additive.ofMul x)
  exact v_zpow K x n

/-- The valuation of a natural power is the power times the original valuation. -/
theorem valuationMap_ofMul_pow (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x : Kˣ) (n : Nat) :
    valuationMap K (Additive.ofMul (x ^ n)) =
      (n : Int) * valuationMap K (Additive.ofMul x) := by
  change v K (Additive.ofMul (x ^ n)) = (n : Int) * v K (Additive.ofMul x)
  exact v_pow K x n

/-- A field unit has additive valuation zero exactly when its multiplicative valuation is one. -/
theorem valuationMap_ofMul_eq_zero_iff (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x : Kˣ) :
    valuationMap K (Additive.ofMul x) = 0 ↔ v K (Additive.ofMul x) = 0 :=
  valuationMap_eq_zero_iff_v_eq_zero K (Additive.ofMul x)

/-- Defines `additiveIntegerUnitsToFieldUnits`. -/
def additiveIntegerUnitsToFieldUnits (K : Type u) [Field K] [ValuativeRel K] :
    Additive 𝒪[K]ˣ →+ Additive Kˣ :=
  MonoidHom.toAdditive (integerUnitsToFieldUnits K)

/-- The additive inclusion of valuation-ring units agrees with the underlying multiplicative
inclusion. -/
@[simp]
theorem additiveIntegerUnitsToFieldUnits_apply (K : Type u) [Field K] [ValuativeRel K]
    (u : 𝒪[K]ˣ) :
    additiveIntegerUnitsToFieldUnits K (Additive.ofMul u) =
      Additive.ofMul (integerUnitsToFieldUnits K u) :=
  rfl

/-- Defines `integerUnitOfValuationMapZero`. -/
def integerUnitOfValuationMapZero (K : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (x : Kˣ) (hx : valuationMap K (Additive.ofMul x) = 0) : 𝒪[K]ˣ where
  val := ⟨(x : K), by
    rw [valuation_integer_membership]
    have hv := valuation_eq_one_of_valuationMap_eq_zero K hx
    simp [hv]⟩
  inv := ⟨(x⁻¹ : K), by
    rw [valuation_integer_membership]
    have hv := valuation_eq_one_of_valuationMap_eq_zero K hx
    simp [hv]⟩
  val_inv := by
    ext
    simp
  inv_val := by
    ext
    simp

/-- The valuation-ring unit reconstructed from a field unit of valuation zero maps back to that
field unit. -/
@[simp]
theorem integerUnitOfValuationMapZero_spec (K : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (x : Kˣ) (hx : valuationMap K (Additive.ofMul x) = 0) :
    integerUnitsToFieldUnits K (integerUnitOfValuationMapZero K x hx) = x := by
  ext
  rfl

/-- A field unit comes from a valuation-ring unit exactly when its additive valuation is zero. -/
theorem integerUnitsToFieldUnits_mem_range_iff_valuationMap_eq_zero (K : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (x : Kˣ) :
    x ∈ MonoidHom.range (integerUnitsToFieldUnits K) ↔
      valuationMap K (Additive.ofMul x) = 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    rw [valuationMap_apply]
    exact v_integerUnitsToFieldUnits K u
  · intro hx
    exact ⟨integerUnitOfValuationMapZero K x hx,
      integerUnitOfValuationMapZero_spec K x hx⟩

/-- A valuation-integer unit is an `n`-th power among integer units exactly
when it is an `n`-th power among field units. -/
theorem mem_powMonoidHom_range_integerUnits_iff (K : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (n : ℕ+) (x : 𝒪[K]ˣ) :
    x ∈ (powMonoidHom (n : ℕ) : 𝒪[K]ˣ →* 𝒪[K]ˣ).range ↔
      integerUnitsToFieldUnits K x ∈
        (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range := by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ :=
      (MonoidHom.mem_range
        (G := 𝒪[K]ˣ)).mp hx
    rw [powMonoidHom_apply] at hy
    apply
      (MonoidHom.mem_range
        (G := Kˣ)).mpr
    refine ⟨integerUnitsToFieldUnits K y, ?_⟩
    rw [powMonoidHom_apply, ← map_pow, hy]
  · intro hx
    obtain ⟨y, hy⟩ :=
      (MonoidHom.mem_range
        (G := Kˣ)).mp hx
    rw [powMonoidHom_apply] at hy
    have hyValPow :
        valuationMap K (Additive.ofMul (y ^ (n : ℕ))) = 0 := by
      rw [hy, valuationMap_apply]
      exact v_integerUnitsToFieldUnits K x
    rw [valuationMap_ofMul_pow] at hyValPow
    have hyVal :
        valuationMap K (Additive.ofMul y) = 0 :=
      (mul_eq_zero.mp hyValPow).resolve_left
        (Int.ofNat_ne_zero.mpr n.ne_zero)
    let z : 𝒪[K]ˣ :=
      integerUnitOfValuationMapZero K y hyVal
    apply
      (MonoidHom.mem_range
        (G := 𝒪[K]ˣ)).mpr
    refine ⟨z, ?_⟩
    apply integerUnitsToFieldUnits_injective K
    rw [powMonoidHom_apply, map_pow,
      integerUnitOfValuationMapZero_spec, hy]

/-- The image of valuation-ring units inside field units is exactly the kernel of the additive
valuation map. -/
theorem additiveIntegerUnitsToFieldUnits_range_eq_ker_valuationMap (K : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    AddMonoidHom.range (additiveIntegerUnitsToFieldUnits K) =
      AddMonoidHom.ker (valuationMap K) := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    change valuationMap K
      (Additive.ofMul (integerUnitsToFieldUnits K (Additive.toMul u))) = 0
    rw [valuationMap_apply]
    exact v_integerUnitsToFieldUnits K (Additive.toMul u)
  · intro hx
    rw [AddMonoidHom.mem_ker] at hx
    refine ⟨Additive.ofMul
      (integerUnitOfValuationMapZero K (Additive.toMul x) ?_), ?_⟩
    · simpa using hx
    · simp [additiveIntegerUnitsToFieldUnits]

/-- Additive quotient form of the local valuation sequence: `Kˣ / 𝒪[K]ˣ ≃ ℤ`. -/
noncomputable def fieldUnitsModIntegerUnitsAddEquivInt (K : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    Additive Kˣ ⧸ AddMonoidHom.range (additiveIntegerUnitsToFieldUnits K) ≃+ Int :=
  (QuotientAddGroup.quotientAddEquivOfEq
    (additiveIntegerUnitsToFieldUnits_range_eq_ker_valuationMap K)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective
      (valuationMap K) (valuationMap_surjective K))

/-- The quotient of field units by valuation-ring units sends the class of a unit to its integer
valuation. -/
@[simp]
theorem fieldUnitsModIntegerUnitsAddEquivInt_mk (K : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (x : Additive Kˣ) :
    fieldUnitsModIntegerUnitsAddEquivInt K (QuotientAddGroup.mk x) =
      valuationMap K x := by
  simp only [fieldUnitsModIntegerUnitsAddEquivInt, AddEquiv.trans_apply,
    QuotientAddGroup.quotientAddEquivOfEq_mk]
  rw [QuotientAddGroup.quotientKerEquivOfSurjective,
    QuotientAddGroup.quotientKerEquivOfRightInverse_apply,
    QuotientAddGroup.kerLift_mk]

/-- A field-unit quotient class maps to zero exactly when its representative is a valuation-ring
unit. -/
theorem fieldUnitsModIntegerUnitsAddEquivInt_mk_eq_zero_iff (K : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (x : Additive Kˣ) :
    fieldUnitsModIntegerUnitsAddEquivInt K (QuotientAddGroup.mk x) = 0 ↔
      valuationMap K x = 0 := by
  rw [fieldUnitsModIntegerUnitsAddEquivInt_mk]

/-- Two field units define the same class modulo valuation-ring units exactly when they have equal
valuation. -/
theorem fieldUnitsModIntegerUnitsAddEquivInt_mk_eq_mk_iff (K : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (x y : Additive Kˣ) :
    (QuotientAddGroup.mk x :
        Additive Kˣ ⧸ AddMonoidHom.range (additiveIntegerUnitsToFieldUnits K)) =
      QuotientAddGroup.mk y ↔ valuationMap K x = valuationMap K y := by
  constructor
  · intro h
    simpa [fieldUnitsModIntegerUnitsAddEquivInt_mk] using
      congrArg (fieldUnitsModIntegerUnitsAddEquivInt K) h
  · intro h
    apply (fieldUnitsModIntegerUnitsAddEquivInt K).injective
    simpa [fieldUnitsModIntegerUnitsAddEquivInt_mk] using h

/-- The difference of two quotient classes vanishes exactly when the representatives have equal
valuation. -/
theorem fieldUnitsModIntegerUnitsAddEquivInt_mk_sub_eq_zero_iff (K : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (x y : Additive Kˣ) :
    fieldUnitsModIntegerUnitsAddEquivInt K (QuotientAddGroup.mk (x - y)) = 0 ↔
      valuationMap K x = valuationMap K y := by
  rw [fieldUnitsModIntegerUnitsAddEquivInt_mk, map_sub, sub_eq_zero]

/-- The quotient of a field unit by the corresponding power of a uniformizer has
normalized valuation zero. -/
theorem uniformizerUnitFactorValuationZero (K : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (ϖ x : Kˣ) (hϖ : valuationMap K (Additive.ofMul ϖ) = 1) :
    valuationMap K
      (Additive.ofMul (x / ϖ ^ valuationMap K (Additive.ofMul x))) = 0 := by
  rw [valuationMap_ofMul_div, valuationMap_ofMul_zpow, hϖ, mul_one, sub_self]

/-- The integer-unit factor in the standard decomposition `x = u * ϖ ^ v(x)`. -/
noncomputable def uniformizerUnitFactor (K : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (ϖ : Kˣ) (hϖ : valuationMap K (Additive.ofMul ϖ) = 1)
    (x : Kˣ) : 𝒪[K]ˣ :=
  integerUnitOfValuationMapZero K
    (x / ϖ ^ valuationMap K (Additive.ofMul x))
    (uniformizerUnitFactorValuationZero K ϖ x hϖ)

/-- Removing the uniformizer power prescribed by a field unit's valuation leaves a valuation-ring
unit. -/
@[simp]
theorem integerUnitsToFieldUnits_uniformizerUnitFactor (K : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (ϖ : Kˣ) (hϖ : valuationMap K (Additive.ofMul ϖ) = 1) (x : Kˣ) :
    integerUnitsToFieldUnits K (uniformizerUnitFactor K ϖ hϖ x) =
      x / ϖ ^ valuationMap K (Additive.ofMul x) :=
  integerUnitOfValuationMapZero_spec K
    (x / ϖ ^ valuationMap K (Additive.ofMul x))
    (uniformizerUnitFactorValuationZero K ϖ x hϖ)

/-- Standard local-field unit/uniformizer decomposition in multiplicative form. -/
theorem uniformizerUnitFactor_mul_uniformizer_zpow (K : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (ϖ : Kˣ) (hϖ : valuationMap K (Additive.ofMul ϖ) = 1) (x : Kˣ) :
    integerUnitsToFieldUnits K (uniformizerUnitFactor K ϖ hϖ x) *
        ϖ ^ valuationMap K (Additive.ofMul x) = x := by
  rw [integerUnitsToFieldUnits_uniformizerUnitFactor]
  simp [div_eq_mul_inv, mul_assoc]

/-- Existence form of the standard decomposition `Kˣ = O_Kˣ · ⟨ϖ⟩`. -/
theorem exists_integerUnit_mul_uniformizer_zpow (K : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (ϖ : Kˣ) (hϖ : valuationMap K (Additive.ofMul ϖ) = 1) (x : Kˣ) :
    ∃ u : 𝒪[K]ˣ,
      integerUnitsToFieldUnits K u *
        ϖ ^ valuationMap K (Additive.ofMul x) = x :=
  ⟨uniformizerUnitFactor K ϖ hϖ x,
    uniformizerUnitFactor_mul_uniformizer_zpow K ϖ hϖ x⟩

/-- The chosen preimage operation for the valuation map has the requested integer valuation. -/
theorem valuationMap_surjective_apply (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (n : Int) :
    ∃ x : Additive Kˣ, valuationMap K x = n :=
  valuationMap_surjective K n

/-- Defines `chosenValuationMapSection`. -/
noncomputable def chosenValuationMapSection (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] : Int → Additive Kˣ :=
  fun n => Classical.choose (valuationMap_surjective_apply K n)

/-- The chosen section of the additive valuation map is a right inverse. -/
@[simp]
theorem chosenValuationMapSection_spec (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (n : Int) :
    valuationMap K (chosenValuationMapSection K n) = n :=
  Classical.choose_spec (valuationMap_surjective_apply K n)

end IsNonarchimedeanLocalField

end
end LocalFieldTheory

end

-- Begin source: ValuedFieldTheory.LocalField.NonarchimedeanLocalField.UniformizerPrincipalQuotient
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

open scoped ValuativeRel

/-!
# Quotients by a uniformizer and principal units

For a nonarchimedean local field, quotienting the field-unit group by the
standard subgroup generated by a normalized uniformizer and `U^n` is
canonically equivalent to quotienting the integer-unit group by `U^n`.
-/

namespace LocalFieldTheory

open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

private theorem integerUnitsToFieldUnits_injective
    (L : Type*) [Field L] [ValuativeRel L] :
    Function.Injective (integerUnitsToFieldUnits L) := by
  intro x y hxy
  ext
  exact congrArg (fun z : Lˣ => (z : L)) hxy

/-- The unit factor associated with a normalized uniformizer sends one to
the trivial integer unit. -/
theorem uniformizerUnitFactor_one
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (pi : Kˣ)
    (hpi : LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul pi) = 1) :
    LocalFieldTheory.IsNonarchimedeanLocalField.uniformizerUnitFactor K pi hpi 1 = 1 := by
  apply integerUnitsToFieldUnits_injective K
  rw [LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits_uniformizerUnitFactor]
  rw [LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_ofMul_one]
  simp

/-- The unit factor associated with a normalized uniformizer is
multiplicative. -/
theorem uniformizerUnitFactor_mul
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (pi : Kˣ)
    (hpi : LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul pi) = 1)
    (x y : Kˣ) :
    LocalFieldTheory.IsNonarchimedeanLocalField.uniformizerUnitFactor K pi hpi (x * y) =
      LocalFieldTheory.IsNonarchimedeanLocalField.uniformizerUnitFactor K pi hpi x *
        LocalFieldTheory.IsNonarchimedeanLocalField.uniformizerUnitFactor K pi hpi y := by
  apply integerUnitsToFieldUnits_injective K
  rw [map_mul]
  simp only [LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits_uniformizerUnitFactor]
  rw [LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_ofMul_mul, zpow_add]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ac_rfl

/-- Extracting the unit factor of an embedded integer unit recovers the
original integer unit. -/
theorem uniformizerUnitFactor_integerUnit
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (pi : Kˣ)
    (hpi : LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul pi) = 1)
    (u : 𝒪[K]ˣ) :
    LocalFieldTheory.IsNonarchimedeanLocalField.uniformizerUnitFactor K pi hpi
        (integerUnitsToFieldUnits K u) = u := by
  apply integerUnitsToFieldUnits_injective K
  rw [LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits_uniformizerUnitFactor]
  have hv : LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K
      (Additive.ofMul (integerUnitsToFieldUnits K u)) = 0 := by
    rw [LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap_apply]
    exact v_integerUnitsToFieldUnits K u
  rw [hv]
  simp

/-- Extract the unit factor and reduce it modulo the `n`-th principal-unit
subgroup. -/
noncomputable def fieldUnitsToIntegerUnitsPrincipalQuotientHom
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (pi : Kˣ)
    (hpi : LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul pi) = 1)
    (n : ℕ) : Kˣ →* IntegerUnitsPrincipalQuot K n where
  toFun x := integerUnitsPrincipalQuotMk K n
    (LocalFieldTheory.IsNonarchimedeanLocalField.uniformizerUnitFactor K pi hpi x)
  map_one' := by rw [uniformizerUnitFactor_one]; exact map_one _
  map_mul' x y := by
    rw [uniformizerUnitFactor_mul]
    exact map_mul _ _ _

/-- Reduction of normalized unit factors modulo principal units is
surjective. -/
theorem fieldUnitsToIntegerUnitsPrincipalQuotientHom_surjective
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (pi : Kˣ)
    (hpi : LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul pi) = 1)
    (n : ℕ) :
    Function.Surjective (fieldUnitsToIntegerUnitsPrincipalQuotientHom K pi hpi n) := by
  intro q
  obtain ⟨u, rfl⟩ := integerUnitsPrincipalQuotMk_surjective K n q
  refine ⟨integerUnitsToFieldUnits K u, ?_⟩
  change integerUnitsPrincipalQuotMk K n
      (LocalFieldTheory.IsNonarchimedeanLocalField.uniformizerUnitFactor K pi hpi
        (integerUnitsToFieldUnits K u)) = integerUnitsPrincipalQuotMk K n u
  rw [uniformizerUnitFactor_integerUnit]

/-- The kernel is generated by the normalized uniformizer together with the
`n`-th field principal-unit subgroup. -/
theorem fieldUnitsToIntegerUnitsPrincipalQuotientHom_ker
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (pi : Kˣ)
    (hpi : LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul pi) = 1)
    (n : ℕ) :
    MonoidHom.ker (fieldUnitsToIntegerUnitsPrincipalQuotientHom K pi hpi n) =
      uniformizerPrincipalSubgroup K pi 1 n := by
  apply le_antisymm
  · intro x hx
    have hfactor : LocalFieldTheory.IsNonarchimedeanLocalField.uniformizerUnitFactor K pi hpi x ∈
        principalUnits K n := by
      rw [← integerUnitsPrincipalQuotMk_ker K n]
      exact hx
    rw [← LocalFieldTheory.IsNonarchimedeanLocalField.uniformizerUnitFactor_mul_uniformizer_zpow
      K pi hpi x]
    apply (uniformizerPrincipalSubgroup K pi 1 n).mul_mem
    · exact (show fieldPrincipalUnits K n ≤
          uniformizerPrincipalSubgroup K pi 1 n from le_sup_right)
        ⟨IsNonarchimedeanLocalField.uniformizerUnitFactor K pi hpi x,
          hfactor, rfl⟩
    · exact (show Subgroup.zpowers (pi ^ 1) ≤
          uniformizerPrincipalSubgroup K pi 1 n from le_sup_left)
        (by
          rw [pow_one]
          exact (Subgroup.zpowers pi).zpow_mem
            (Subgroup.mem_zpowers pi)
            (LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul x)))
  · apply sup_le
    · rw [Subgroup.zpowers_le]
      change fieldUnitsToIntegerUnitsPrincipalQuotientHom K pi hpi n (pi ^ 1) = 1
      rw [pow_one]
      change integerUnitsPrincipalQuotMk K n
        (LocalFieldTheory.IsNonarchimedeanLocalField.uniformizerUnitFactor K pi hpi pi) = 1
      have hfactor : LocalFieldTheory.IsNonarchimedeanLocalField.uniformizerUnitFactor K pi hpi pi = 1 := by
        apply integerUnitsToFieldUnits_injective K
        rw [LocalFieldTheory.IsNonarchimedeanLocalField.integerUnitsToFieldUnits_uniformizerUnitFactor,
          hpi]
        simp
      rw [hfactor]
      exact map_one _
    · rintro x ⟨u, hu, rfl⟩
      change integerUnitsPrincipalQuotMk K n
        (LocalFieldTheory.IsNonarchimedeanLocalField.uniformizerUnitFactor K pi hpi
          (integerUnitsToFieldUnits K u)) = 1
      rw [uniformizerUnitFactor_integerUnit]
      exact (QuotientGroup.eq_one_iff u).2 hu

/-- Quotienting field units by a normalized uniformizer and `U^n` is
canonically equivalent to quotienting integer units by `U^n`. -/
noncomputable def uniformizerPrincipalQuotientEquivIntegerUnitsPrincipalQuotient
    (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (pi : Kˣ)
    (hpi : LocalFieldTheory.IsNonarchimedeanLocalField.valuationMap K (Additive.ofMul pi) = 1)
    (n : ℕ) :
    Kˣ ⧸ uniformizerPrincipalSubgroup K pi 1 n ≃*
      IntegerUnitsPrincipalQuot K n :=
  (QuotientGroup.quotientMulEquivOfEq
    (fieldUnitsToIntegerUnitsPrincipalQuotientHom_ker K pi hpi n).symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective
        (fieldUnitsToIntegerUnitsPrincipalQuotientHom K pi hpi n)
        (fieldUnitsToIntegerUnitsPrincipalQuotientHom_surjective K pi hpi n))

end LocalFieldTheory

end

-- Begin source: ValuedFieldTheory.LocalField.NonarchimedeanLocalField.MultiplicativeDecomposition
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# Topological decomposition of a local multiplicative group

This file packages the normalized valuation and the unit factor in the standard
decomposition of `Kˣ` as continuous homomorphisms. After fixing a
noncanonical uniformizer internally, the resulting parameter-free map lets
downstream separation arguments avoid carrying a uniformizer parameter.
-/

noncomputable section

universe u

namespace LocalFieldTheory.IsNonarchimedeanLocalField

open scoped ValuativeRel WithZero

/-- Equality under the normalized valuation is equality under the field valuation. -/
theorem valuationUnitsMulHom_eq_iff_valuation_eq
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (x y : Kˣ) :
    valuationUnitsMulHom K x = valuationUnitsMulHom K y ↔
      ValuativeRel.valuation K (x : K) = ValuativeRel.valuation K (y : K) := by
  constructor
  · intro h
    apply (_root_.IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).injective
    have h' := congrArg
      (fun z : Multiplicative Int => (z : WithZero (Multiplicative Int))) h
    simpa [valuationUnitsMulHom] using h'
  · intro h
    simp [valuationUnitsMulHom, h]

/-- The normalized valuation on `Kˣ`, viewed multiplicatively, is continuous. -/
theorem valuationUnitsMulHom_continuous
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : Continuous (valuationUnitsMulHom K) := by
  apply IsLocallyConstant.continuous
  apply IsLocallyConstant.iff_isOpen_fiber_apply.mpr
  intro x
  have hset :
      (valuationUnitsMulHom K) ⁻¹' {valuationUnitsMulHom K x} =
        {y : Kˣ | ValuativeRel.valuation K (y : K) =
          ValuativeRel.valuation K (x : K)} := by
    ext y
    exact valuationUnitsMulHom_eq_iff_valuation_eq K y x
  rw [hset]
  have hopen :=
    (Valuation.isOpen_sphere (v := ValuativeRel.valuation K)
      (r := (ValuativeRel.valuation K).restrict (x : K)) (by simp)).preimage
      Units.continuous_val
  simpa only [Set.preimage_ofPred_eq, Valuation.restrict_inj] using hopen

/-- The normalized valuation as a continuous multiplicative homomorphism. -/
def valuationUnitsContinuousMonoidHom
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : Kˣ →ₜ* Multiplicative Int where
  toMonoidHom := valuationUnitsMulHom K
  continuous_toFun := valuationUnitsMulHom_continuous K

/-- The unit factor of one is one. -/
@[simp]
theorem uniformizerUnitFactor_one
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (ϖ : Kˣ) (hϖ : valuationMap K (Additive.ofMul ϖ) = 1) :
    uniformizerUnitFactor K ϖ hϖ 1 = 1 := by
  apply integerUnitsToFieldUnits_injective K
  rw [integerUnitsToFieldUnits_uniformizerUnitFactor]
  rw [valuationMap_ofMul_one]
  simp

/-- The unit factor respects multiplication. -/
theorem uniformizerUnitFactor_mul
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (ϖ : Kˣ) (hϖ : valuationMap K (Additive.ofMul ϖ) = 1)
    (x y : Kˣ) :
    uniformizerUnitFactor K ϖ hϖ (x * y) =
      uniformizerUnitFactor K ϖ hϖ x * uniformizerUnitFactor K ϖ hϖ y := by
  apply integerUnitsToFieldUnits_injective K
  rw [map_mul]
  simp only [integerUnitsToFieldUnits_uniformizerUnitFactor]
  rw [valuationMap_ofMul_mul, zpow_add]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ac_rfl

/-- The unit factor in the uniformizer decomposition as a homomorphism. -/
def uniformizerUnitFactorMonoidHom
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (ϖ : Kˣ) (hϖ : valuationMap K (Additive.ofMul ϖ) = 1) :
    Kˣ →* 𝒪[K]ˣ where
  toFun := uniformizerUnitFactor K ϖ hϖ
  map_one' := uniformizerUnitFactor_one K ϖ hϖ
  map_mul' := uniformizerUnitFactor_mul K ϖ hϖ

/-- The unit factor in the uniformizer decomposition is continuous. -/
theorem uniformizerUnitFactor_continuous
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (ϖ : Kˣ) (hϖ : valuationMap K (Additive.ofMul ϖ) = 1) :
    Continuous (uniformizerUnitFactor K ϖ hϖ) := by
  have hpow : Continuous
      (fun n : Multiplicative Int => ϖ ^ Multiplicative.toAdd n) :=
    continuous_of_discreteTopology
  have hexponent : Continuous
      (fun x : Kˣ => ϖ ^ valuationMap K (Additive.ofMul x)) := by
    change Continuous
      (fun x : Kˣ => ϖ ^ Multiplicative.toAdd (valuationUnitsMulHom K x))
    exact hpow.comp (valuationUnitsMulHom_continuous K)
  have hquotient : Continuous
      (fun x : Kˣ => x / ϖ ^ valuationMap K (Additive.ofMul x)) :=
    by
      apply (continuous_id.mul hexponent.inv).congr
      intro x
      change x * (ϖ ^ valuationMap K (Additive.ofMul x))⁻¹ =
        x / ϖ ^ valuationMap K (Additive.ofMul x)
      rw [div_eq_mul_inv]
  change Continuous (uniformizerUnitFactorMonoidHom K ϖ hϖ)
  apply Continuous.of_coeHom_comp
  rw [Topology.IsEmbedding.subtypeVal.continuous_iff]
  have hval := Units.continuous_val.comp hquotient
  convert hval using 1
  funext x
  exact (integerUnitsToFieldUnits_apply K
    (uniformizerUnitFactor K ϖ hϖ x)).symm.trans
      (congrArg Units.val
        (integerUnitsToFieldUnits_uniformizerUnitFactor K ϖ hϖ x))

/-- The unit factor in the uniformizer decomposition as a continuous homomorphism. -/
def uniformizerUnitFactorContinuousMonoidHom
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (ϖ : Kˣ) (hϖ : valuationMap K (Additive.ofMul ϖ) = 1) :
    Kˣ →ₜ* 𝒪[K]ˣ where
  toMonoidHom := uniformizerUnitFactorMonoidHom K ϖ hϖ
  continuous_toFun := uniformizerUnitFactor_continuous K ϖ hϖ

/-- The fixed noncanonical uniformizer used by the parameter-free unit map. -/
def chosenLocalUniformizer
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : Kˣ :=
  Classical.choose (valuationMap_uniformiser K)

/-- The chosen local uniformizer has normalized valuation one. -/
@[simp]
theorem chosenLocalUniformizer_spec
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    valuationMap K (Additive.ofMul (chosenLocalUniformizer K)) = 1 :=
  Classical.choose_spec (valuationMap_uniformiser K)

/-- A parameter-free continuous projection from `Kˣ` to its unit factor. -/
def localUnitFactorContinuousMonoidHom
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : Kˣ →ₜ* 𝒪[K]ˣ :=
  uniformizerUnitFactorContinuousMonoidHom K (chosenLocalUniformizer K)
    (chosenLocalUniformizer_spec K)

end LocalFieldTheory.IsNonarchimedeanLocalField

end

end

-- Begin source: ValuedFieldTheory.LocalField.DiscreteValuationField.PrincipalUnits.ResidueQuotient
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

namespace LocalFieldTheory

open ValuationTheory
open ValuationTheory.DiscreteValuationField.ResidueField

/-!
# The first principal-unit quotient

Identifies valuation-ring units modulo first principal units with residue-field units and
records compatibility with valuation-preserving automorphisms.
-/

noncomputable section

open scoped BigOperators

universe u v

namespace DiscreteValuationField
namespace CompleteDVF

variable {K : Type u} [Field K]

namespace higherPrincipalUnitGroup

variable (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K)

/-- The kernel of the residue map on valuation-ring units is the first
principal-unit subgroup. -/
theorem residueUnitHom_ker_eq :
    (higherPrincipalUnitGroup.residueUnitHom F).ker =
      higherPrincipalUnitGroup F 1 := by
  ext u
  rw [MonoidHom.mem_ker, higherPrincipalUnitGroup.residueUnitHom_eq_one_iff]

/-- The first-isomorphism form of the residue map on valuation-ring units:
`O_K^* / U_K^1` is the unit group of the residue field. -/
noncomputable def unitsModOneEquivResidueFieldUnits :
    F.valuationSubringˣ ⧸ higherPrincipalUnitGroup F 1 ≃* F.residueFieldˣ :=
  QuotientGroup.liftEquiv
    (higherPrincipalUnitGroup F 1)
    (by
      simpa [higherPrincipalUnitGroup.residueUnitHom] using
        (IsLocalRing.surjective_units_map_of_local_ringHom
          F.residueMap F.residue_surjective
          (inferInstanceAs (IsLocalHom F.residueMap))))
    (higherPrincipalUnitGroup.residueUnitHom_ker_eq F).symm

/--
Establishes the identity `higherPrincipalUnitGroup.unitsModOneEquivResidueFieldUnits F
(QuotientGroup.mk' (higherPrincipalUnitGroup F 1) u) = higherPrincipalUnitGroup.residueUnitHom F
u`.
-/
@[simp] theorem unitsModOneEquivResidueFieldUnits_mk
    (u : F.valuationSubringˣ) :
    higherPrincipalUnitGroup.unitsModOneEquivResidueFieldUnits F
        (QuotientGroup.mk' (higherPrincipalUnitGroup F 1) u) =
      higherPrincipalUnitGroup.residueUnitHom F u := by
  rfl

/-- Compatibility of the induced action on `O^*/U^1` with the induced action
on residue-field units. -/
theorem unitsModOneEquivResidueFieldUnits_unitsModPrincipalUnitEquivOfPreserves_one
    (e : K ≃+* K)
    (hmem :
      ∀ x : K,
        x ∈ F.valuation.valuationSubring ↔
          e x ∈ F.valuation.valuationSubring)
    (q : F.valuationSubringˣ ⧸ higherPrincipalUnitGroup F 1) :
    higherPrincipalUnitGroup.unitsModOneEquivResidueFieldUnits F
        (higherPrincipalUnitGroup.unitsModPrincipalUnitEquivOfPreserves
          F e hmem 1 q) =
      Units.map
        (valuationSubringResidueFieldEquivOfPreserves F e hmem).toMonoidHom
        (higherPrincipalUnitGroup.unitsModOneEquivResidueFieldUnits F q) := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective
    (higherPrincipalUnitGroup F 1) q
  rw [higherPrincipalUnitGroup.unitsModPrincipalUnitEquivOfPreserves_mk,
    higherPrincipalUnitGroup.unitsModOneEquivResidueFieldUnits_mk,
    higherPrincipalUnitGroup.unitsModOneEquivResidueFieldUnits_mk,
    residueUnitHom_valuationSubringUnitEquivOfPreserves]
end higherPrincipalUnitGroup

end CompleteDVF
end DiscreteValuationField

end

end LocalFieldTheory

end

-- Begin source: ValuedFieldTheory.LocalField.NonarchimedeanLocalField.NormQuotient
section












/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/









set_option autoImplicit false
/-!
# Quotients by local norm subgroups

Constructs `Kˣ/N(Lˣ)`, its universal maps and comparison equivalences, and
relates its finite cardinality to the index of the norm subgroup.
-/

namespace LocalFieldTheory

noncomputable section

universe u v

/-- The norm subgroup N_{L/K}(Lˣ) ≤ Kˣ. -/
def localNormSubgroup (K L : Type u) [Field K] [Field L] [Algebra K L] : Subgroup Kˣ :=
  (normUnits K L).range

/-- Units modulo field norms. -/
def NormQuotient (K L : Type u) [Field K] [Field L] [Algebra K L] : Type u :=
  Kˣ ⧸ localNormSubgroup K L

/-- Field units modulo the local norm subgroup form a commutative group. -/
instance normQuotientCommGroup (K L : Type u) [Field K] [Field L] [Algebra K L] :
    CommGroup (NormQuotient K L) := by
  change CommGroup (Kˣ ⧸ localNormSubgroup K L)
  infer_instance

/-- The explicit boundary to the concrete quotient implementation.  Clients
that need quotient-level constructions should use this equivalence instead of
unfolding `NormQuotient`. -/
def normQuotientConcreteEquiv
    (K L : Type u) [Field K] [Field L] [Algebra K L] :
    NormQuotient K L ≃* Kˣ ⧸ localNormSubgroup K L := by
  change (Kˣ ⧸ localNormSubgroup K L) ≃* Kˣ ⧸ localNormSubgroup K L
  exact MulEquiv.refl _

/-- Defines `normClass`. -/
def normClass (K L : Type u) [Field K] [Field L] [Algebra K L] :
    Kˣ →* NormQuotient K L := by
  change Kˣ →* Kˣ ⧸ localNormSubgroup K L
  let N := localNormSubgroup K L
  exact QuotientGroup.mk' N

/-- The concrete quotient equivalence sends a norm class to the quotient class of its
representative. -/
@[simp]
theorem normQuotientConcreteEquiv_normClass
    (K L : Type u) [Field K] [Field L] [Algebra K L] (x : Kˣ) :
    normQuotientConcreteEquiv K L (normClass K L x) =
      QuotientGroup.mk x := by
  rfl

/-- Define a homomorphism out of a norm quotient from a homomorphism on
`Kˣ` that kills every local norm. -/
def normQuotientLift {K L : Type u} {M : Type v} [Field K] [Field L] [Algebra K L]
    [Group M] (f : Kˣ →* M) (h : localNormSubgroup K L ≤ f.ker) :
    NormQuotient K L →* M := by
  change (Kˣ ⧸ localNormSubgroup K L) →* M
  let N := localNormSubgroup K L
  exact QuotientGroup.lift N f h

/-- A homomorphism descended through the norm quotient agrees with the original homomorphism on
representatives. -/
@[simp]
theorem normQuotientLift_normClass {K L : Type u} {M : Type v} [Field K] [Field L]
    [Algebra K L] [Group M] (f : Kˣ →* M)
    (h : localNormSubgroup K L ≤ f.ker) (x : Kˣ) :
    normQuotientLift f h (normClass K L x) = f x := by
  rfl

/-- A map obtained by descending a surjective homomorphism through the norm
quotient is still surjective. -/
theorem normQuotientLift_surjective {K L : Type u} {M : Type v} [Field K] [Field L]
    [Algebra K L] [Group M] (f : Kˣ →* M)
    (h : localNormSubgroup K L ≤ f.ker) (hf : Function.Surjective f) :
    Function.Surjective (normQuotientLift f h) := by
  intro y
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨normClass K L x, normQuotientLift_normClass f h x⟩

/-- Identify a norm quotient with any concrete quotient once its defining
subgroup has been identified.  This is the sole public boundary for such
representation changes. -/
def normQuotientEquivOfSubgroupEq
    (K L : Type u) [Field K] [Field L] [Algebra K L]
    (N : Subgroup Kˣ) (h : localNormSubgroup K L = N) :
    NormQuotient K L ≃* Kˣ ⧸ N := by
  change (Kˣ ⧸ localNormSubgroup K L) ≃* (Kˣ ⧸ N)
  exact QuotientGroup.quotientMulEquivOfEq h

/-- After identifying the norm subgroup with another subgroup, a norm class maps to the
corresponding quotient class. -/
@[simp]
theorem normQuotientEquivOfSubgroupEq_normClass
    (K L : Type u) [Field K] [Field L] [Algebra K L]
    (N : Subgroup Kˣ) (h : localNormSubgroup K L = N) (x : Kˣ) :
    normQuotientEquivOfSubgroupEq K L N h (normClass K L x) =
      QuotientGroup.mk x := by
  change QuotientGroup.quotientMulEquivOfEq h (QuotientGroup.mk x) =
    QuotientGroup.mk x
  exact QuotientGroup.quotientMulEquivOfEq_mk h x

/-- Identify two norm quotients when their defining norm subgroups agree. -/
def normQuotientEquivOfNormSubgroupEq
    (K L M : Type u) [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M]
    (h : localNormSubgroup K L = localNormSubgroup K M) :
    NormQuotient K L ≃* NormQuotient K M := by
  change (Kˣ ⧸ localNormSubgroup K L) ≃* (Kˣ ⧸ localNormSubgroup K M)
  exact QuotientGroup.quotientMulEquivOfEq h

/-- An equality of norm subgroups identifies norm classes represented by the same base-field unit.
An equality of norm subgroups identifies norm classes represented by the same base-field unit. -/
@[simp]
theorem normQuotientEquivOfNormSubgroupEq_normClass
    (K L M : Type u) [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M]
    (h : localNormSubgroup K L = localNormSubgroup K M) (x : Kˣ) :
    normQuotientEquivOfNormSubgroupEq K L M h (normClass K L x) =
      normClass K M x := by
  change QuotientGroup.quotientMulEquivOfEq h (QuotientGroup.mk x) =
    QuotientGroup.mk x
  exact QuotientGroup.quotientMulEquivOfEq_mk h x

/-- First isomorphism theorem with an opaque norm quotient as its source. -/
def normQuotientEquivOfSurjective
    {K L : Type u} {M : Type v} [Field K] [Field L] [Algebra K L]
    [Group M] (f : Kˣ →* M) (hf : Function.Surjective f)
    (hker : f.ker = localNormSubgroup K L) : NormQuotient K L ≃* M := by
  change (Kˣ ⧸ localNormSubgroup K L) ≃* M
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hf)

/-- The first-isomorphism equivalence sends a norm class to the image of its representative. -/
@[simp]
theorem normQuotientEquivOfSurjective_normClass
    {K L : Type u} {M : Type v} [Field K] [Field L] [Algebra K L]
    [Group M] (f : Kˣ →* M) (hf : Function.Surjective f)
    (hker : f.ker = localNormSubgroup K L) (x : Kˣ) :
    normQuotientEquivOfSurjective f hf hker (normClass K L x) = f x := by
  change
    ((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective f hf))
        (QuotientGroup.mk x) = f x
  rw [MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk]
  rfl

/-- Eliminate a norm-quotient class through the canonical quotient map,
without exposing the quotient representation to clients. -/
protected theorem NormQuotient.inductionOn {K L : Type u} [Field K] [Field L]
    [Algebra K L] {motive : NormQuotient K L → Prop}
    (q : NormQuotient K L)
    (h : ∀ x : Kˣ, motive (normClass K L x)) : motive q := by
  change motive (show Kˣ ⧸ localNormSubgroup K L from q)
  refine QuotientGroup.induction_on q ?_
  intro x
  exact h x

/-- The quotient class of any extension-unit norm is the identity norm class. -/
theorem mk_normUnits_eq_one (K L : Type u) [Field K] [Field L] [Algebra K L] (x : Lˣ) :
    normClass K L (normUnits K L x) = 1 := by
  exact (QuotientGroup.eq_one_iff (normUnits K L x)).2 ⟨x, rfl⟩

/-- A base-field unit has trivial norm class exactly when it lies in the local norm subgroup. -/
theorem normClass_eq_one_iff (K L : Type u) [Field K] [Field L]
    [Algebra K L] (x : Kˣ) :
    normClass K L x = 1 ↔ ∃ y : Lˣ, normUnits K L y = x := by
  rw [← MonoidHom.mem_range]
  exact QuotientGroup.eq_one_iff x

/-- Two units have the same norm class exactly when their quotient is a local norm. -/
theorem normClass_eq_iff_div_mem (K L : Type u) [Field K] [Field L]
    [Algebra K L] (x y : Kˣ) :
    normClass K L x = normClass K L y ↔
      x / y ∈ localNormSubgroup K L :=
  by
    let N := localNormSubgroup K L
    exact QuotientGroup.eq_iff_div_mem (N := N)

/-- The kernel of the norm-class homomorphism is the local norm subgroup. -/
theorem normClass_ker (K L : Type u) [Field K] [Field L] [Algebra K L] :
    MonoidHom.ker (normClass K L) = localNormSubgroup K L :=
  by
    let N := localNormSubgroup K L
    exact QuotientGroup.ker_mk' (N := N)

/-- Membership in the kernel of the norm-class map is equivalent to membership in the local norm
subgroup. -/
theorem normClass_mem_ker_iff (K L : Type u) [Field K] [Field L]
    [Algebra K L] (x : Kˣ) :
    x ∈ MonoidHom.ker (normClass K L) ↔ x ∈ localNormSubgroup K L := by
  rw [normClass_ker K L]

/-- A norm class is one exactly when its representative is a local norm. -/
theorem normClass_eq_one_iff_mem (K L : Type u) [Field K] [Field L]
    [Algebra K L] (x : Kˣ) :
    normClass K L x = 1 ↔ x ∈ localNormSubgroup K L := by
  rw [← normClass_mem_ker_iff K L x]
  rfl

/-- The map of norm quotients induced by inclusion of their norm subgroups. -/
def normQuotientMapOfLE
    (K L M : Type u) [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M]
    (h : localNormSubgroup K L ≤ localNormSubgroup K M) :
    NormQuotient K L →* NormQuotient K M :=
  normQuotientLift (normClass K M) fun x hx =>
    (normClass_eq_one_iff_mem K M x).2 (h hx)

/-- The quotient map induced by inclusion of norm subgroups preserves representatives. -/
@[simp]
theorem normQuotientMapOfLE_normClass
    (K L M : Type u) [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M]
    (h : localNormSubgroup K L ≤ localNormSubgroup K M) (x : Kˣ) :
    normQuotientMapOfLE K L M h (normClass K L x) = normClass K M x := by
  exact normQuotientLift_normClass (normClass K M) _ x

/-- Over the identity extension, the unit norm fixes every base-field unit. -/
theorem normUnits_self_apply (K : Type u) [Field K] (x : Kˣ) :
    normUnits K K x = x := by
  ext
  simp [normUnits]

/-- For the identity extension, every base-field unit is a norm. -/
theorem localNormSubgroup_self (K : Type u) [Field K] :
    localNormSubgroup K K = ⊤ := by
  ext x
  constructor
  · intro _
    exact Subgroup.mem_top x
  · intro _
    exact ⟨x, normUnits_self_apply K x⟩

/-- Every norm class for the identity extension is the identity. -/
theorem normQuotient_self_eq_one (K : Type u) [Field K] (x : NormQuotient K K) :
    x = 1 := by
  refine NormQuotient.inductionOn (motive := fun q => q = 1) x ?_
  intro a
  exact (normClass_eq_one_iff_mem K K a).2 (by
    rw [localNormSubgroup_self K]
    exact Subgroup.mem_top a)

/-- The norm quotient of a field over itself is a subsingleton. -/
instance normQuotient_self_subsingleton (K : Type u) [Field K] :
    Subsingleton (NormQuotient K K) where
  allEq x y := by
    rw [normQuotient_self_eq_one K x, normQuotient_self_eq_one K y]

/-- A representative from the local norm subgroup has trivial norm class. -/
theorem normClass_eq_one_of_mem (K L : Type u) [Field K] [Field L]
    [Algebra K L] {x : Kˣ} (hx : x ∈ localNormSubgroup K L) :
    normClass K L x = 1 :=
  (normClass_eq_one_iff_mem K L x).2 hx

/-- An integral power of a unit norm has trivial norm class. -/
theorem normClass_normUnits_zpow_eq_one
    (K L : Type u) [Field K] [Field L] [Algebra K L] (x : Lˣ) (n : Int) :
    normClass K L ((normUnits K L x) ^ n) = 1 := by
  rw [map_zpow, mk_normUnits_eq_one, one_zpow]

/-- Two norm classes agree exactly when their representatives differ by a unit norm. -/
theorem normClass_eq_iff_exists_norm_div (K L : Type u)
    [Field K] [Field L] [Algebra K L] (x y : Kˣ) :
    normClass K L x = normClass K L y ↔
      ∃ z : Lˣ, x / y = normUnits K L z := by
  rw [normClass_eq_iff_div_mem K L x y]
  change x / y ∈ (normUnits K L).range ↔ _
  rw [MonoidHom.mem_range]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, hz.symm⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, hz.symm⟩

/-- Multiplying a representative on the left by a unit norm leaves its norm class unchanged. -/
theorem normClass_normUnits_mul (K L : Type u)
    [Field K] [Field L] [Algebra K L] (z : Lˣ) (x : Kˣ) :
    normClass K L (normUnits K L z * x) = normClass K L x := by
  rw [map_mul, mk_normUnits_eq_one]
  exact one_mul (normClass K L x)

/-- Multiplying a representative on the right by a unit norm leaves its norm class unchanged. -/
theorem normClass_mul_normUnits (K L : Type u)
    [Field K] [Field L] [Algebra K L] (x : Kˣ) (z : Lˣ) :
    normClass K L (x * normUnits K L z) = normClass K L x := by
  rw [map_mul, mk_normUnits_eq_one]
  exact mul_one (normClass K L x)

/-- Left multiplication by an integral power of a unit norm leaves a norm class unchanged. -/
theorem normClass_normUnits_zpow_mul (K L : Type u)
    [Field K] [Field L] [Algebra K L] (z : Lˣ) (n : Int) (x : Kˣ) :
    normClass K L ((normUnits K L z) ^ n * x) =
      normClass K L x := by
  rw [map_mul, normClass_normUnits_zpow_eq_one K L z n]
  exact one_mul (normClass K L x)

/-- Right multiplication by an integral power of a unit norm leaves a norm class unchanged. -/
theorem normClass_mul_normUnits_zpow (K L : Type u)
    [Field K] [Field L] [Algebra K L] (x : Kˣ) (z : Lˣ) (n : Int) :
    normClass K L (x * (normUnits K L z) ^ n) =
      normClass K L x := by
  rw [map_mul, normClass_normUnits_zpow_eq_one K L z n]
  exact mul_one (normClass K L x)

/-! ### Surjectivity and equality refinements for norm quotients -/

/-- A representative obtained by multiplying another by a unit norm defines the same norm class. -/
theorem normClass_eq_of_eq_normUnits_mul (K L : Type u)
    [Field K] [Field L] [Algebra K L] {x y : Kˣ} (z : Lˣ)
    (h : x = normUnits K L z * y) :
    normClass K L x = normClass K L y := by
  rw [h, normClass_normUnits_mul]

/-- Two norm classes agree exactly when one representative times the other's inverse is a local
norm. -/
theorem normClass_eq_iff_mul_inv_mem (K L : Type u)
    [Field K] [Field L] [Algebra K L] (x y : Kˣ) :
    normClass K L x = normClass K L y ↔
      x * y⁻¹ ∈ localNormSubgroup K L := by
  simpa [div_eq_mul_inv] using normClass_eq_iff_div_mem K L x y

/-- Two norm classes agree exactly when a unit norm converts the second representative to the first
on the left. -/
theorem normClass_eq_iff_exists_norm_mul_left (K L : Type u)
    [Field K] [Field L] [Algebra K L] (x y : Kˣ) :
    normClass K L x = normClass K L y ↔
      ∃ z : Lˣ, x = normUnits K L z * y := by
  constructor
  · intro hxy
    rcases (normClass_eq_iff_exists_norm_div K L x y).1 hxy with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [← hz]
    exact (div_mul_cancel x y).symm
  · rintro ⟨z, hz⟩
    exact normClass_eq_of_eq_normUnits_mul K L z hz

/-- Two norm classes agree exactly when a unit norm converts the second representative to the first
on the right. -/
theorem normClass_eq_iff_exists_norm_mul_right (K L : Type u)
    [Field K] [Field L] [Algebra K L] (x y : Kˣ) :
    normClass K L x = normClass K L y ↔
      ∃ z : Lˣ, x = y * normUnits K L z := by
  constructor
  · intro hxy
    rcases (normClass_eq_iff_exists_norm_mul_left K L x y).1 hxy with ⟨z, hz⟩
    exact ⟨z, by simpa [mul_comm] using hz⟩
  · rintro ⟨z, hz⟩
    rw [hz]
    exact normClass_mul_normUnits K L y z

/-- If the unit norm is surjective, all base-field units have the same norm class. -/
theorem normClass_eq_all_of_normUnits_surjective (K L : Type u)
    [Field K] [Field L] [Algebra K L]
    (h : Function.Surjective (normUnits K L)) (x y : Kˣ) :
    normClass K L x = normClass K L y := by
  apply (normClass_eq_iff_div_mem K L x y).2
  exact MonoidHom.mem_range.mpr (h (x / y))

/-- If every base-field unit is a local norm, all norm classes coincide. -/
theorem normClass_eq_of_localNormSubgroup_eq_top (K L : Type u)
    [Field K] [Field L] [Algebra K L] (h : localNormSubgroup K L = ⊤) (x y : Kˣ) :
    normClass K L x = normClass K L y :=
  (normClass_eq_iff_div_mem K L x y).2 (by
    rw [h]
    exact Subgroup.mem_top (x / y))

end
end LocalFieldTheory

end
