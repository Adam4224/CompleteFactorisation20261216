module

public import LPPActualIdealClassGroups

@[expose] public section

/-! Astra 6.2. The narrow class number of the actual quadratic trace order
differs from its ordinary class number by the signs of field elements modulo
the signs already realized by units of the order. -/
noncomputable section
namespace BitGenusInputNarrowClasses
open LPPActualIdealClassGroups LPPQuadraticOrder LPPTraceField LPPCMMajorOrder
open LPPWeilFieldModel LPPIntegralTrace
open scoped Pointwise
set_option autoImplicit false

variable (a b : ℤ) [Fact (Irreducible (TracePolynomial a b))]
local notation "K" => TraceOrder a b
local notation "O" => RealOrder a b
local notation "f" => realPrincipalHom a b

abbrev ordinaryClasses := RealIdeals a b ⧸ (f).range
abbrev fieldUnitsOfOrder : Oˣ →* Kˣ := Units.map (realMap a b).toMonoidHom

theorem principal_kernel : (f).ker = (fieldUnitsOfOrder a b).range := by
  letI := realScalars a b
  ext u
  constructor
  · intro hu
    have principal : f u=1 := hu
    have lift (v : Kˣ) (h : f v=1) : ∃ r : O,realMap a b r=(v:K) := by
      have eq := congrArg Units.val h
      change Submodule.span O {(v:K)}=1 at eq
      have mem : (v:K) ∈ Submodule.span O {(v:K)} := Submodule.subset_span (Set.mem_singleton _)
      rw [eq] at mem
      exact Submodule.mem_one.mp mem
    obtain ⟨x,hx⟩ := lift u principal
    obtain ⟨y,hy⟩ := lift u⁻¹ (by rw [map_inv,principal,inv_one])
    have xy : x*y=1 := (realMap_inj a b) (by rw [map_mul,map_one,hx,hy,Units.mul_inv])
    exact ⟨Units.mkOfMulEqOne x y xy,Units.ext hx⟩
  · rintro ⟨v,rfl⟩
    change f (fieldUnitsOfOrder a b v)=1
    apply Units.ext
    change Submodule.span O {realMap a b (v:O)}=1
    apply le_antisymm
    · apply Submodule.span_le.mpr
      exact Set.singleton_subset_iff.mpr (Submodule.mem_one.mpr ⟨(v:O),rfl⟩)
    · apply Submodule.one_le.mpr
      apply Submodule.mem_span_singleton.mpr
      refine ⟨(↑v⁻¹:O),?_⟩
      change realMap a b (↑v⁻¹:O)*realMap a b (v:O)=1
      rw [←map_mul,Units.inv_mul,map_one]

theorem narrow_class_number :
    Nat.card (NarrowPicard a b) =
      ((totallyPositive a b) ⊔ (fieldUnitsOfOrder a b).range).index * Nat.card (ordinaryClasses a b) := by
  change ((f).comp (totallyPositive a b).subtype).range.index = _ * (f).range.index
  rw [←MonoidHom.map_range,Subgroup.subtype_range,Subgroup.index_map,principal_kernel]

end BitGenusInputNarrowClasses
set_option linter.hashCommand false in
#print axioms BitGenusInputNarrowClasses.narrow_class_number
