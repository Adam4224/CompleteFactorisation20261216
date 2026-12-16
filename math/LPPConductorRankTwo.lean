module

public import LPPActualConductor
public import Mathlib.LinearAlgebra.Dimension.Localization

@[expose] public section

/-! Astra 6.2. The quotient by the embedded real maximal order is
torsion-free of rank two, so the actual finite conductor quotient
A/B has two additive generators as required in LPP II 5.8 and 6.4. -/
noncomputable section
namespace LPPConductorRankTwo
open LPPActualPicard LPPWeilBox LPPWeilFieldModel LPPQuarticRealSubfield
open LPPQuadraticOrder LPPTraceField LPPCMMajorOrder LPPCMCoefficients
open LPPActualConductor NumberField
open scoped BigOperators Polynomial
set_option maxHeartbeats 11000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 1500000
set_option synthInstance.maxSize 250

variable {p : ℕ} {a b : ℤ}
  [Fact (Irreducible (Quartic p a b))] [Fact (Irreducible (TracePolynomial a b))]
local notation "O" => (𝓞 (QuarticField p a b))
local notation "Oplus" => (𝓞 (TraceOrder a b))

def embedded (R : Regular p a b) : Submodule ℤ O :=
  LinearMap.range (integerEmbed R).toLinearMap

def image (R : Regular p a b) : Submodule ℤ (ConductorAlgebra R) :=
  AddSubgroup.toIntSubmodule (realIntegers R).toAddSubgroup

theorem integerEmbed_inj (R : Regular p a b) :
    Function.Injective (integerEmbed R) := by
  intro x y e
  apply RingOfIntegers.ext
  apply (traceEmbed R.large R.box R.regular).injective
  exact congrArg (algebraMap O (QuarticField p a b)) e

theorem saturated (R : Regular p a b) (n : ℤ) (nz : n≠0) (x : O)
    (h : n • x∈embedded R) : x∈embedded R := by
  obtain ⟨y,hy⟩ := h
  let g := traceEmbed R.large R.box R.regular
  let f := g.toRingHom.toIntAlgHom
  have e := congrArg (algebraMap O (QuarticField p a b)) hy
  change g (y:TraceOrder a b)=algebraMap O (QuarticField p a b) (n • x) at e
  rw [map_zsmul,zsmul_eq_mul] at e
  let z : TraceOrder a b := (n:TraceOrder a b)⁻¹*(y:TraceOrder a b)
  have ez : g z=(x:QuarticField p a b) := by
    dsimp only [z]
    rw [map_mul,map_inv₀,map_intCast,e,←mul_assoc,inv_mul_cancel₀ (Int.cast_ne_zero.mpr nz),one_mul]
  have hx : IsIntegral ℤ (f z) := ez.symm ▸ x.isIntegral_coe
  have hz : IsIntegral ℤ z := (isIntegral_algHom_iff f g.injective).mp hx
  refine ⟨⟨z,hz⟩,?_⟩
  exact RingOfIntegers.ext ez

instance quotientTorsionFree (R : Regular p a b) : NoZeroSMulDivisors ℤ (O ⧸ embedded R) where
  eq_zero_or_eq_zero_of_smul_eq_zero := by
    intro n y h
    classical
    by_cases e : n=0
    · exact Or.inl e
    right
    obtain ⟨x,rfl⟩ := Submodule.mkQ_surjective (embedded R) y
    apply (Submodule.Quotient.mk_eq_zero (embedded R)).mpr
    apply saturated R n e
    apply (Submodule.Quotient.mk_eq_zero (embedded R)).mp
    exact (map_smul (embedded R).mkQ n x).trans h

theorem quotientRank (R : Regular p a b) :
    Module.finrank ℤ (O ⧸ embedded R)=2 := by
  let M := embedded R
  let E := LinearEquiv.ofInjective (integerEmbed R).toLinearMap (integerEmbed_inj R)
  have hm : Module.finrank ℤ M=2 :=
    E.finrank_eq.symm.trans ((NumberField.RingOfIntegers.rank (TraceOrder a b)).trans (finrankTrace a b))
  have ho : Module.finrank ℤ O=4 :=
    (NumberField.RingOfIntegers.rank (QuarticField p a b)).trans (finrankQuartic p a b)
  letI : Module.Finite ℤ M := Module.Finite.of_surjective E.toLinearMap E.surjective
  have H := congrArg Cardinal.toNat (rank_quotient_add_rank_of_isDomain M)
  rw [Cardinal.toNat_add (Module.rank_lt_aleph0 ℤ (O ⧸ M)) (Module.rank_lt_aleph0 ℤ M)] at H
  change Module.finrank ℤ (O ⧸ M) + Module.finrank ℤ M =
    Module.finrank ℤ O at H
  rw [hm,ho] at H
  exact Nat.add_right_cancel (show Module.finrank ℤ (O ⧸ M)+2=2+2 from H)

def quotientBasis (R : Regular p a b) : Module.Basis (Fin 2) ℤ (O ⧸ embedded R) := by
  haveI := quotientTorsionFree R
  let B := Module.Free.chooseBasis ℤ (O ⧸ embedded R)
  let e := Fintype.equivFinOfCardEq
    ((Module.finrank_eq_card_basis B).symm.trans (quotientRank R))
  exact B.reindex e

def toFiniteQuotient (R : Regular p a b) :
    (O ⧸ embedded R) →ₗ[ℤ] (ConductorAlgebra R ⧸ image R) :=
  (embedded R).liftQ ((image R).mkQ.comp (proj R).toIntAlgHom.toLinearMap) (by
    rintro _ ⟨x,rfl⟩
    apply LinearMap.mem_ker.mpr
    apply (Submodule.Quotient.mk_eq_zero (image R)).mpr
    exact ⟨(integerEmbed R) x,⟨x,rfl⟩,rfl⟩)

theorem finiteQuotient_surj (R : Regular p a b) :
    Function.Surjective (toFiniteQuotient R) := by
  intro y
  obtain ⟨t,rfl⟩ := Submodule.mkQ_surjective (image R) y
  obtain ⟨z,rfl⟩ := LPPConductorActual.projection_surj (QuarticField p a b) (fullIndex R) t
  exact ⟨(embedded R).mkQ z,rfl⟩

theorem two_generators (R : Regular p a b) :
    ∃ v : Fin 2→(ConductorAlgebra R ⧸ image R),
      ∀ x,∃ c : Fin 2→ℤ,∑ j, c j • v j=x := by
  let B := quotientBasis R
  let f := toFiniteQuotient R
  refine ⟨fun i=>f (B i),?_⟩
  intro x
  obtain ⟨y,rfl⟩ := finiteQuotient_surj R x
  refine ⟨fun j=>B.repr y j,?_⟩
  simpa only [map_sum,map_zsmul] using congrArg f (B.sum_repr y)

end LPPConductorRankTwo

set_option linter.hashCommand false in
#print axioms LPPConductorRankTwo.two_generators
