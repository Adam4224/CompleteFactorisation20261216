module

public import BitGenusRealRankOneCoordinates
public import BitGenusRealMaximalNorm

@[expose] public section

/-! Astra 6.2. The rank-one maximal CM norm index, expressed directly
using the maximal real regulator and the maximal real roots of unity. -/
noncomputable section
namespace BitGenusRealMaximalNormIndex

open NumberField NumberField.InfinitePlace LPPActualPicard LPPWeilBox LPPWeilFieldModel
open NumberField.Units.dirichletUnitTheorem (w₀)
open LPPQuarticRealSubfield LPPTraceField LPPCMMajorOrder LPPActualClassNumber LPPDeligneTraceForm
open BitGenusRealCMPlaces BitGenusRealMaximalNorm BitGenusRealRankOneRegulator
open BitGenusRealRankOneCoordinates
open scoped Polynomial ComplexConjugate
set_option maxHeartbeats 11000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 1500000
set_option synthInstance.maxSize 255
set_option autoImplicit false

variable {p : ℕ} {a b : ℤ}
  [Fact (Irreducible (Quartic p a b))] [Fact (Irreducible (TracePolynomial a b))]
variable (R : Regular p a b)

local notation "F" => TraceOrder a b
local notation "L" => QuarticField p a b

def normGenerator : (𝓞 F)ˣ := maximalNorm R (generator L (quartic_rank R))

theorem generated_range : (maximalNorm R).range=Subgroup.zpowers (normGenerator R) := by
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨ζ,n,h⟩ := decompose L (quartic_rank R) u
    have ht : (ζ:(𝓞 L)ˣ)∈(maximalNorm R).ker := (kernel_torsion R).symm ▸ ζ.property
    rw [h,map_mul,map_zpow,(show maximalNorm R (ζ:(𝓞 L)ˣ)=1 from ht),one_mul]
    exact Subgroup.zpow_mem_zpowers _ _
  · intro h
    obtain ⟨n,rfl⟩ := Subgroup.mem_zpowers_iff.mp h
    exact ⟨(generator L (quartic_rank R))^n,map_zpow _ _ _⟩

theorem range_torsion_disjoint : (maximalNorm R).range ⊓ Units.torsion F=⊥ := by
  apply le_antisymm ?_ bot_le
  intro u hu
  obtain ⟨x,rfl⟩ := hu.1
  let w : InfinitePlace L := w₀
  have sq := norm_at_place R w x
  rw [(Units.mem_torsion F).mp hu.2 (restrictPlace R w)] at sq
  apply Subgroup.mem_bot.mpr
  apply Units.ext
  apply RingOfIntegers.ext
  apply (traceInclusion R).injective
  apply w.embedding.injective
  change w.embedding (traceInclusion R ((maximalNorm R x:𝓞 F):F)) = w.embedding (traceInclusion R 1)
  rw [maximalNorm_value,map_mul,map_one,map_one]
  have cj := embedConj R.large R.box R.regular w.embedding.toRatAlgHom ((x:𝓞 L):L)
  change w.embedding (cmConjugation R ((x:𝓞 L):L))=conj (w.embedding ((x:𝓞 L):L)) at cj
  rw [cj,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_embedding_eq,←sq]
  rfl

theorem maximal_index_regulator :
    ((maximalNorm R).range.index:ℝ)*regulator F=(Units.torsionOrder F:ℝ)*regulator L := by
  obtain ⟨ζ,n,eq⟩ := decompose F (trace_rank R) (normGenerator R)
  have cyc : (Subgroup.zpowers (normGenerator R) ⊓ Units.torsion F)=⊥ := by
    rw [←generated_range R,range_torsion_disjoint]
  have read : coordinate F (trace_rank R) (normGenerator R)=Multiplicative.ofAdd n := by
    rw [eq,coordinate_decompose]
  have idx := cycle_index F (trace_rank R) (normGenerator R) n read cyc
  let w : InfinitePlace L := w₀
  let v := restrictPlace R w
  have real : mult v=1 := by rw [mult,if_pos (trace_isReal R v)]
  have complex : mult w=2 := by rw [mult,if_neg (not_isReal_iff_isComplex.mpr (quartic_isComplex R w))]
  have log : |(mult v:ℝ)*Real.log (v (normGenerator R))|=(n.natAbs:ℝ)*regulator F := by
    refine (congrArg (fun u : (𝓞 F)ˣ => |(mult v:ℝ)*Real.log (v u)|) eq).trans ?_
    simpa only [NumberField.Units.coe_mul,NumberField.Units.coe_zpow] using
      (absolute_log_decompose F (trace_rank R) ζ n v)
  rw [real,Nat.cast_one,one_mul] at log
  have lg : Real.log (v (normGenerator R))=(mult w:ℝ)*Real.log (w (generator L (quartic_rank R))) := by
    obtain h := norm_at_place R w (generator L (quartic_rank R))
    change v (normGenerator R)=(w (generator L (quartic_rank R)))^2 at h
    rw [h,Real.log_pow,complex]
  rw [lg,←regulator_at L (quartic_rank R)] at log
  rw [generated_range R,idx,Nat.cast_mul,mul_assoc,←log]
  congr 1

end BitGenusRealMaximalNormIndex

set_option linter.hashCommand false in
#print axioms BitGenusRealMaximalNormIndex.maximal_index_regulator
