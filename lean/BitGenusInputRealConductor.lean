module

public import LPPActualConductor

@[expose] public section

/-! Astra 6.2. The real residue ring in the relative conductor diagram
is the quotient of the quadratic maximal order by the physical conductor
integer. That ideal lies in the actual quadratic trace order. -/
noncomputable section
namespace BitGenusInputRealConductor

open NumberField LPPActualPicard LPPActualConductor LPPWeilBox LPPWeilFieldModel
open LPPCMCoefficients LPPCMMajorOrder LPPTraceField LPPQuarticRealSubfield
open LPPQuadraticOrder LPPIntegralTrace LPPOrderIndex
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

def realProjection : Oplus→+*ConductorAlgebra R := (proj R).comp (integerEmbed R).toRingHom

theorem realProjection_ker : RingHom.ker (realProjection R)=
    Ideal.span ({(fullIndex R:Oplus)}:Set Oplus) := by
  let n := fullIndex R
  let e := traceEmbed R.large R.box R.regular
  have kn : (n:K)≠0 := Nat.cast_ne_zero.mpr (fullIndex_pos R).ne'
  have ln : (n:L)≠0 := Nat.cast_ne_zero.mpr (fullIndex_pos R).ne'
  apply Ideal.ext
  intro x
  rw [RingHom.mem_ker]
  change Ideal.Quotient.mk (Ideal.span ({(n:O)}:Set O)) (integerEmbed R x)=0 ↔
    x∈Ideal.span ({(n:Oplus)}:Set Oplus)
  rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y,hy⟩
    let k := (x:K)/(n:K)
    have ek : e k=(y:L) := by
      change e ((x:K)/(n:K))=(y:L)
      rw [map_div₀,map_natCast]
      apply (div_eq_iff ln).mpr
      have h := congrArg (algebraMap O L) hy
      change e (x:K)=algebraMap O L ((n:O)*y) at h
      rw [map_mul,map_natCast] at h
      exact h.trans (mul_comm _ _)
    let eZ := e.toRingHom.toIntAlgHom
    have int : IsIntegral ℤ k := (isIntegral_algHom_iff eZ e.injective).mp
      (show IsIntegral ℤ (e k) from ek.symm ▸ y.isIntegral_coe)
    let w : Oplus := ⟨k,int⟩
    refine ⟨w,?_⟩
    apply RingOfIntegers.ext
    change (x:K)=algebraMap Oplus K ((n:Oplus)*w)
    rw [map_mul,map_natCast]
    change (x:K)=(n:K)*((x:K)/(n:K))
    rw [mul_comm,div_mul_cancel₀ _ kn]
  · rintro ⟨y,rfl⟩
    exact ⟨integerEmbed R y,by rw [map_mul,map_natCast]⟩

def realQuotientEquiv : LPPConductorActual.quotient K (fullIndex R) ≃+* realIntegers R := by
  have eq : realIntegers R=(realProjection R).range := RingHom.map_range _ _
  rw [eq]
  exact (Ideal.quotEquivOfEq (realProjection_ker R).symm).trans (realProjection R).quotientKerEquivRange

theorem realResidues_eq_range : realResidues R = ((realProjection R).comp
    (intoIntegers (basis a b) (realMap a b)).toRingHom).range := by
  unfold realResidues realOrder realProjection
  rw [RingHom.map_range, RingHom.comp_assoc]

theorem real_conductor_in_order {x : Oplus}
    (hx : x∈Ideal.span ({(fullIndex R:Oplus)}:Set Oplus)) :
    ∃ r : RealOrder a b, realLinear a b r=x := by
  have z : realProjection R x=0 := RingHom.mem_ker.mp
    ((realProjection_ker R).symm ▸ hx)
  have full : integerEmbed R x∈fullOrder R := conductorContained R (Ideal.Quotient.eq_zero_iff_mem.mp z)
  have intersection : integerEmbed R x∈realIntegerOrder R ⊓ fullOrder R := ⟨⟨x,rfl⟩,full⟩
  rw [intersect_before] at intersection
  obtain ⟨r,hr⟩ := intersection
  have same : integerEmbed R (realLinear a b r)=integerEmbed R x := hr
  refine ⟨r,?_⟩
  apply RingOfIntegers.ext
  apply (traceEmbed R.large R.box R.regular).injective
  exact congrArg (algebraMap O L) same

end BitGenusInputRealConductor

set_option linter.hashCommand false in
#print axioms BitGenusInputRealConductor.realQuotientEquiv
set_option linter.hashCommand false in
#print axioms BitGenusInputRealConductor.real_conductor_in_order
