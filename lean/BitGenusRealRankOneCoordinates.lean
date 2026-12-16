module

public import BitGenusRealRankOneRegulator
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.GroupTheory.Index

@[expose] public section

/-! Astra 6.2. The exponent of a fundamental unit computes the index
of a cyclic rank-one unit subgroup with trivial torsion intersection. -/
noncomputable section
namespace BitGenusRealRankOneCoordinates

open NumberField NumberField.Units LPPActualClassNumber BitGenusRealRankOneRegulator
open Module (Basis)
open scoped BigOperators
set_option maxHeartbeats 11000000
set_option maxRecDepth 15000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

variable (K : Type*) [Field K] [NumberField K]
local notation "U" => (𝓞 K)ˣ

local instance : Module ℤ (Additive (U ⧸ torsion K)) :=
  AddCommGroup.toIntModule (Additive (U ⧸ torsion K))

def exponentEquiv (rankOne : Units.rank K=1) : (U ⧸ torsion K) ≃* Multiplicative ℤ := by
  letI : Unique (Fin (Units.rank K)) := (finCongr rankOne).unique
  let e : Additive (U ⧸ torsion K) ≃+ ℤ := ((basisModTorsion K).repr.trans
    (Finsupp.LinearEquiv.finsuppUnique ℤ ℤ (Fin (Units.rank K)))).toAddEquiv
  exact ⟨e.toEquiv, e.map_add⟩

variable (rankOne : Units.rank K=1)

def coordinate (rankOne : Units.rank K=1) : U→*Multiplicative ℤ := by
  letI : Group (U ⧸ torsion K) := QuotientGroup.Quotient.group (torsion K)
  let e : (U ⧸ torsion K) ≃* Multiplicative ℤ := exponentEquiv K rankOne
  let f : (U ⧸ torsion K) →* Multiplicative ℤ := MulEquiv.toMonoidHom e
  exact MonoidHom.comp f (QuotientGroup.mk' (torsion K))

theorem coordinate_surjective : Function.Surjective (coordinate K rankOne) :=
  (exponentEquiv K rankOne).surjective.comp (QuotientGroup.mk'_surjective _)

theorem coordinate_kernel : (coordinate K rankOne).ker = torsion K := by
  ext u
  change (exponentEquiv K rankOne) (QuotientGroup.mk' (torsion K) u)=1 ↔ _
  rw [←map_one (exponentEquiv K rankOne), (exponentEquiv K rankOne).injective.eq_iff]
  exact QuotientGroup.eq_one_iff u

theorem coordinate_generator : coordinate K rankOne (generator K rankOne)=Multiplicative.ofAdd 1 := by
  letI : Unique (Fin (Units.rank K)) := (finCongr rankOne).unique
  apply Multiplicative.toAdd.injective
  change ((basisModTorsion K).repr
      (Additive.ofMul ((Units.fundSystem K (indexOfRankOne K rankOne)):U ⧸ torsion K))) default=1
  rw [Units.fundSystem_mk]
  rw [Basis.repr_self,
    show (default : Fin (Units.rank K))=indexOfRankOne K rankOne from Subsingleton.elim _ _,
    Finsupp.single_eq_same]

theorem coordinate_decompose (ζ : torsion K) (n : ℤ) :
    coordinate K rankOne ((ζ:U)*(generator K rankOne)^n)=Multiplicative.ofAdd n := by
  have ht : (ζ:U)∈(coordinate K rankOne).ker := (coordinate_kernel K rankOne).symm ▸ ζ.property
  rw [map_mul,map_zpow,(show coordinate K rankOne (ζ:U)=1 from ht),one_mul,coordinate_generator]
  change Multiplicative.ofAdd (n • (1:ℤ))=Multiplicative.ofAdd n
  simp

private theorem integer_cycle_index (n : ℤ) :
    (Subgroup.zpowers (Multiplicative.ofAdd n)).index=n.natAbs := by
  change Nat.card (ℤ ⧸ AddSubgroup.zmultiples n)=n.natAbs
  rw [Nat.card_congr (Int.quotientZMultiplesEquivZMod n).toEquiv]
  cases n.natAbs with
  | zero => exact Nat.card_eq_zero_of_infinite
  | succ j => rw [Nat.card_eq_fintype_card,ZMod.card]

theorem cycle_index (v : U) (n : ℤ) (read : coordinate K rankOne v=Multiplicative.ofAdd n)
    (torsion_free : Subgroup.zpowers v ⊓ torsion K=⊥) :
    (Subgroup.zpowers v).index=Nat.card (torsion K)*n.natAbs := by
  let H := Subgroup.zpowers v
  let T := torsion K
  let f := coordinate K rankOne
  have range : f.range=⊤ := f.range_eq_top_of_surjective (coordinate_surjective K rankOne)
  have map : H.map f=Subgroup.zpowers (Multiplicative.ofAdd n) := by
    ext u
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨z,rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      rw [map_zpow,read]
      exact Subgroup.zpow_mem_zpowers _ _
    · intro hu
      obtain ⟨z,rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
      exact ⟨v^z,Subgroup.zpow_mem_zpowers _ _,by rw [map_zpow,read]⟩
  have im : (H⊔T).index=n.natAbs := by
    have e := Subgroup.index_map H f
    rw [coordinate_kernel K rankOne,range,Subgroup.index_top,mul_one,map,integer_cycle_index] at e
    exact e.symm
  have step : H.relIndex (H⊔T)=Nat.card T := by
    rw [Subgroup.relIndex_sup_left,←Subgroup.inf_relIndex_right H T,torsion_free]
    simp only [Subgroup.relIndex_bot_left]
  exact (Subgroup.relIndex_mul_index (show H≤H⊔T from le_sup_left)).symm.trans (by rw [step,im])

end BitGenusRealRankOneCoordinates

set_option linter.hashCommand false in
#print axioms BitGenusRealRankOneCoordinates.cycle_index
