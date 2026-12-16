module

public import LPPConductorPicardKernel

@[expose] public section

/-! Astra 6.2. The relative maximal-order unit index in Dedekind's
formula is the index of the preimage of the residue-order units. -/
noncomputable section
namespace BitGenusInputConductorUnits

open NumberField LPPActualPicard LPPActualConductor LPPIntegralClass
open LPPWeilBox LPPWeilFieldModel LPPQuarticRealSubfield LPPTraceField
open LPPConductorPicardLattice LPPConductorPicardKernel
open scoped Polynomial
set_option maxHeartbeats 8000000
set_option maxRecDepth 15000
set_option synthInstance.maxHeartbeats 1400000
set_option synthInstance.maxSize 255
set_option autoImplicit false

variable {p : ℕ} {a b : ℤ}
  [Fact (Irreducible (Quartic p a b))] [Fact (Irreducible (TracePolynomial a b))]
variable (R : Regular p a b)

local notation "F" => QuarticField p a b
local notation "O" => 𝓞 F
local notation "Q" => ConductorAlgebra R

def orderUnits : (Order p a b)ˣ →* Oˣ := Units.map (liftOrder R).toMonoidHom

private theorem liftOrder_injective : Function.Injective (liftOrder R) := by
  intro u v h
  apply includeInjective (p:ℤ) a b
  exact (toCM_order R u).symm.trans ((congrArg (toCM R) h).trans (toCM_order R v))

theorem preimage_orderReduction : ((orderReduction R).range.comap (maximalReduction R)) =
    (orderUnits R).range := by
  apply Subgroup.ext
  intro x
  constructor
  · rintro ⟨d,dx⟩
    have fin : proj R (x:O) ∈ fullResidues R := by
      have e := congrArg Units.val dx
      change ((d:↥(fullResidues R)):Q) = proj R (x:O) at e
      exact e ▸ (d:↥(fullResidues R)).property
    have invFin : proj R (↑x⁻¹:O) ∈ fullResidues R := by
      have e := congrArg (fun y : Qˣ => (↑y⁻¹:Q)) dx
      change ((↑d⁻¹:↥(fullResidues R)):Q)=proj R (↑x⁻¹:O) at e
      exact e ▸ (↑d⁻¹:↥(fullResidues R)).property
    obtain ⟨u,hu⟩ := (mem_fullResidues_iff R _).mp fin
    obtain ⟨v,hv⟩ := (mem_fullResidues_iff R _).mp invFin
    change liftOrder R u=(x:O) at hu
    change liftOrder R v=(↑x⁻¹:O) at hv
    have inv : u*v=1 := liftOrder_injective R (by rw [map_mul,hu,hv,x.mul_inv,map_one])
    let w := Units.mkOfMulEqOne u v inv
    exact ⟨w,Units.ext hu⟩
  · rintro ⟨u,rfl⟩
    let h : Order p a b→+*↥(fullResidues R) :=
      (proj R).comp (liftOrder R) |>.codRestrict (fullResidues R) (fun z =>
        (mem_fullResidues_iff R _).mpr (liftOrder_mem R z))
    exact ⟨Units.map h.toMonoidHom u,Units.ext rfl⟩

theorem subgroup_cardinality :
    Nat.card ((maximalReduction R).range ⊔ (orderReduction R).range : Subgroup Qˣ) =
      Nat.card (fullResidues R)ˣ * (orderUnits R).range.index := by
  let T := (orderReduction R).range
  let S := (maximalReduction R).range ⊔ T
  have injective : Function.Injective (orderReduction R) := by
    intro u v h
    apply Units.ext
    exact Subtype.val_injective (congrArg Units.val h)
  have first : Nat.card (T.subgroupOf S)=Nat.card (fullResidues R)ˣ := by
    have e := (Subgroup.subgroupOfEquivOfLe (H := T) (K := S) le_sup_right).toEquiv
    have to_range : (fullResidues R)ˣ ≃ T := Equiv.ofInjective _ injective
    exact Nat.card_congr (e.trans to_range.symm)
  have index : T.relIndex S=(orderUnits R).range.index := by
    rw [Subgroup.relIndex_sup_right,←Subgroup.index_comap,preimage_orderReduction]
  have h := (T.subgroupOf S).card_mul_index
  change Nat.card (T.subgroupOf S)*T.relIndex S=Nat.card S at h
  rw [first,index] at h
  exact h.symm

end BitGenusInputConductorUnits

set_option linter.hashCommand false in
#print axioms BitGenusInputConductorUnits.subgroup_cardinality
