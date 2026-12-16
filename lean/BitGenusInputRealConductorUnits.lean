module

public import BitGenusInputRealConductor
public import LPPConductorPicardLattice

@[expose] public section

/-! Astra 6.2. The real quadratic denominator in Dedekind's class-number
formula is the residue-order unit count times the maximal unit index. -/
noncomputable section
namespace BitGenusInputRealConductorUnits

open NumberField LPPActualPicard LPPActualConductor LPPWeilBox LPPWeilFieldModel
open LPPCMCoefficients LPPCMMajorOrder LPPTraceField LPPQuarticRealSubfield
open LPPQuadraticOrder LPPIntegralTrace LPPOrderIndex LPPConductorPicardLattice
open BitGenusInputRealConductor
open scoped Polynomial
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 1500000
set_option synthInstance.maxSize 255
set_option autoImplicit false

variable {p : ℕ} {a b : ℤ}
  [Fact (Irreducible (Quartic p a b))] [Fact (Irreducible (TracePolynomial a b))]
variable (R : Regular p a b)

local notation "K" => TraceOrder a b
local notation "L" => QuarticField p a b
local notation "Oplus" => 𝓞 K
local notation "O" => 𝓞 L
local notation "Q" => ConductorAlgebra R

def traceLift (a b : ℤ) [Fact (Irreducible (TracePolynomial a b))] :
    RealOrder a b→+*𝓞 (TraceOrder a b) :=
  (intoIntegers (basis a b) (LPPCMMajorOrder.realMap a b)).toRingHom

theorem mem_realResidues_iff (x : Oplus) : realProjection R x ∈ realResidues R ↔
    x ∈ (traceLift a b).range := by
  constructor
  · intro hx
    have pq : realProjection R x∈fullResidues R := by
      have h : realProjection R x ∈ realIntegers R ⊓ fullResidues R :=
        (intersect_after R).symm ▸ hx
      exact h.2
    have h : integerEmbed R x∈realIntegerOrder R ⊓ fullOrder R :=
      ⟨⟨x,rfl⟩,(mem_fullResidues_iff R _).mp pq⟩
    rw [intersect_before] at h
    obtain ⟨r,hr⟩ := h
    have eq : integerEmbed R (traceLift a b r)=integerEmbed R x := hr
    refine ⟨r,?_⟩
    apply RingOfIntegers.ext
    apply (traceEmbed R.large R.box R.regular).injective
    exact congrArg (algebraMap O L) eq
  · rintro ⟨r,rfl⟩
    rw [realResidues_eq_range]
    exact ⟨r,rfl⟩

def realMaximalReduction : Oplusˣ→*Qˣ := Units.map (realProjection R).toMonoidHom

def realOrderReduction : (realResidues R)ˣ→*Qˣ := Units.map (realResidues R).subtype.toMonoidHom

def traceOrderUnits (a b : ℤ) [Fact (Irreducible (TracePolynomial a b))] :
    (RealOrder a b)ˣ→*(𝓞 (TraceOrder a b))ˣ :=
  Units.map (traceLift a b).toMonoidHom

theorem preimage_realOrderReduction : ((realOrderReduction R).range.comap (realMaximalReduction R)) =
    (traceOrderUnits a b).range := by
  apply Subgroup.ext
  intro x
  constructor
  · rintro ⟨d,dx⟩
    have fin : realProjection R (x:Oplus) ∈ realResidues R := by
      have e := congrArg Units.val dx
      change ((d:↥(realResidues R)):Q)=realProjection R (x:Oplus) at e
      exact e ▸ (d:↥(realResidues R)).property
    have invFin : realProjection R (↑x⁻¹:Oplus) ∈ realResidues R := by
      have e := congrArg (fun y : Qˣ => (↑y⁻¹:Q)) dx
      change ((↑d⁻¹:↥(realResidues R)):Q)=realProjection R (↑x⁻¹:Oplus) at e
      exact e ▸ (↑d⁻¹:↥(realResidues R)).property
    obtain ⟨u,hu⟩ := (mem_realResidues_iff R _).mp fin
    obtain ⟨v,hv⟩ := (mem_realResidues_iff R _).mp invFin
    have inv : u*v=1 := (show Function.Injective (traceLift a b) from realLinear_inj)
      (by rw [map_mul,hu,hv,x.mul_inv,map_one])
    exact ⟨Units.mkOfMulEqOne u v inv,Units.ext hu⟩
  · rintro ⟨u,rfl⟩
    let h : RealOrder a b→+*↥(realResidues R) :=
      ((realProjection R).comp (traceLift a b)).codRestrict (realResidues R) (fun z =>
        (mem_realResidues_iff R _).mpr ⟨z,rfl⟩)
    exact ⟨Units.map h.toMonoidHom u,Units.ext rfl⟩

private theorem subgroup_card {G U D : Type*} [CommGroup G] [Group U] [Group D]
    (top : U→*G) (bottom : D→*G) (inj : Function.Injective bottom) :
    Nat.card (top.range ⊔ bottom.range : Subgroup G) =
      Nat.card D * (bottom.range.comap top).index := by
  let T := bottom.range
  let S := top.range ⊔ T
  have e := (@Subgroup.subgroupOfEquivOfLe G _ T S le_sup_right).toEquiv
  have to_range : D ≃ T := Equiv.ofInjective _ inj
  have first : Nat.card (T.subgroupOf S)=Nat.card D := Nat.card_congr (e.trans to_range.symm)
  have index : T.relIndex S=(bottom.range.comap top).index := by
    rw [Subgroup.relIndex_sup_right,←Subgroup.index_comap]
  have h := (T.subgroupOf S).card_mul_index
  change Nat.card (T.subgroupOf S)*T.relIndex S=Nat.card S at h
  rw [first,index] at h
  exact h.symm

theorem subgroup_cardinality :
    Nat.card ((realMaximalReduction R).range ⊔ (realOrderReduction R).range : Subgroup Qˣ) =
      Nat.card (realResidues R)ˣ * (traceOrderUnits a b).range.index := by
  have inj : Function.Injective (realOrderReduction R) := by
    intro u v h
    apply Units.ext
    exact Subtype.val_injective (congrArg Units.val h)
  rw [←preimage_realOrderReduction R]
  exact subgroup_card _ _ inj

theorem traceUnit_index_pos (R : Regular p a b) : 0 < (traceOrderUnits a b).range.index := by
  letI : Finite (ConductorAlgebra R) := quotientFinite R
  let S := (realMaximalReduction R).range ⊔ (realOrderReduction R).range
  have positive : 0 < Nat.card S := Nat.card_pos_iff.mpr ⟨⟨⟨1,S.one_mem⟩⟩,inferInstance⟩
  have h : 0 < Nat.card ((realMaximalReduction R).range ⊔ (realOrderReduction R).range :
      Subgroup (ConductorAlgebra R)ˣ) :=
    positive
  rw [subgroup_cardinality] at h
  exact Nat.pos_of_mul_pos_left h

end BitGenusInputRealConductorUnits

set_option linter.hashCommand false in
#print axioms BitGenusInputRealConductorUnits.subgroup_cardinality
