module

public import BitGenusRealMaximalNormIndex
public import BitGenusRealUnitIndexAlgebra
public import BitGenusNormOrderUnits
public import BitGenusInputConductorUnits
public import BitGenusInputRealConductorUnits

@[expose] public section

/-! Astra 6.2. The actual nonmaximal norm index divided by its roots of
unity equals the maximal regulator ratio with the two unit indices. -/
noncomputable section
namespace BitGenusRealNormComparison

open NumberField LPPActualPicard LPPWeilBox LPPWeilFieldModel LPPQuarticRealSubfield
open LPPTraceField LPPCMMajorOrder LPPCMCoefficients LPPIntegralTrace LPPIntegralClass
open LPPTraceDualLattice LPPPolarizedInvolution LPPDeligneTraceForm LPPIntegralAutomorphisms
open LPPPicardQuintics LPPActualClassNumber BitGenusNormOrderUnits
open BitGenusInputConductorUnits BitGenusInputRealConductorUnits BitGenusRealCMPlaces
open BitGenusRealMaximalNorm BitGenusRealMaximalNormIndex BitGenusRealRankOneRegulator
open scoped Polynomial
set_option maxHeartbeats 13000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 1600000
set_option synthInstance.maxSize 255
set_option autoImplicit false

variable {p : ℕ} {a b : ℤ}
  [Fact (Irreducible (Quartic p a b))] [Fact (Irreducible (TracePolynomial a b))]
variable (R : Regular p a b)

local notation "F" => TraceOrder a b
local notation "L" => QuarticField p a b
local notation "S" => Order p a b

theorem full_units_injective : Function.Injective (orderUnits R) := by
  intro u v e
  apply Units.ext
  apply fullMap_inj R
  exact congrArg (fun z : (𝓞 L)ˣ => ((z:𝓞 L):L)) e

theorem trace_units_injective : Function.Injective (traceOrderUnits a b) := by
  intro u v e
  apply Units.ext
  apply realMap_inj a b
  exact congrArg (fun z : (𝓞 F)ˣ => ((z:𝓞 F):F)) e

theorem norm_commutes (u : Sˣ) :
    maximalNorm R (orderUnits R u)=traceOrderUnits a b (realNorm R u) := by
  apply Units.ext
  apply RingOfIntegers.ext
  apply (traceInclusion R).injective
  change traceInclusion R ((maximalNorm R (orderUnits R u):𝓞 F):F) =
    traceInclusion R ((traceOrderUnits a b (realNorm R u):𝓞 F):F)
  rw [maximalNorm_value]
  change fullMap R (u:S)*cmConjugation R (fullMap R (u:S))=
    traceEmbed R.large R.box R.regular (realMap a b (realNorm R u:RealOrder a b))
  have conj : fullMap R (integralConj (p:ℤ) a b (u:S)) = cmConjugation R (fullMap R (u:S)) := by
    let e := quarticEquiv R.large R.box R.regular
    change e.symm (includeInt (p:ℤ) a b (integralConj (p:ℤ) a b (u:S))) =
      e.symm (conjugation (p:ℤ) a b (e (e.symm (includeInt (p:ℤ) a b (u:S)))))
    rw [e.apply_symm_apply,conjugationInt]
  rw [←conj,←map_mul,←real_commutes,realNorm_spec]

theorem real_norm_range : (orderUnits R).range.map (maximalNorm R)=
    (realNorm R).range.map (traceOrderUnits a b) := by
  rw [MonoidHom.map_range,MonoidHom.map_range]
  exact congrArg MonoidHom.range (MonoidHom.ext (norm_commutes R))

theorem root_card : Nat.card ((orderUnits R).range ⊓ (maximalNorm R).ker : Subgroup (𝓞 L)ˣ) =
    rootCount p a b := by
  rw [kernel_torsion R]
  let T := (orderUnits R).range ⊓ Units.torsion L
  have order_iff (u : Sˣ) : orderUnits R u∈Units.torsion L ↔ ∃ n : ℕ,0<n ∧ u^n=1 := by
    rw [Units.torsion,CommGroup.mem_torsion,isOfFinOrder_iff_pow_eq_one]
    constructor
    · rintro ⟨n,hn,h⟩
      exact ⟨n,hn,full_units_injective R (by simpa only [map_pow,map_one] using h)⟩
    · rintro ⟨n,hn,h⟩
      exact ⟨n,hn,by rw [←map_pow,h,map_one]⟩
  let f : RootUnit p a b→T := fun u => ⟨orderUnits R u.1,⟨⟨_,rfl⟩,(order_iff u.1).mpr u.2⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · intro u v h
      exact Subtype.ext (full_units_injective R (congrArg Subtype.val h))
    · rintro ⟨x,hx⟩
      obtain ⟨u,hu⟩ := hx.1
      refine ⟨⟨u,(order_iff u).mp (hu.symm ▸ hx.2)⟩,Subtype.ext hu⟩
  exact (Nat.card_congr (Equiv.ofBijective f bij)).symm

theorem exact_indices :
    (realNorm R).range.index * (traceOrderUnits a b).range.index * (Units.torsionOrder L:ℕ) =
      (maximalNorm R).range.index * (orderUnits R).range.index * rootCount p a b := by
  let f := traceOrderUnits a b
  let H := (realNorm R).range
  have inside : (orderUnits R).range.map (maximalNorm R)≤f.range := by
    rw [real_norm_range R]
    exact Subgroup.map_le_range _ _
  have rel : (H.map f).relIndex f.range=H.index := by
    have h := Subgroup.index_comap (H.map f) f
    rw [Subgroup.comap_map_eq_self_of_injective (trace_units_injective (a:=a) (b:=b))] at h
    exact h.symm
  have e := BitGenusRealUnitIndexAlgebra.norm_index (maximalNorm R) (orderUnits R).range f.range inside
  rw [real_norm_range R, rel, root_card R, kernel_torsion R] at e
  simpa only [H, f, Units.torsionOrder] using e

theorem comparison :
    (regulator L/regulator F)*((Units.torsionOrder F:ℝ)/(Units.torsionOrder L:ℝ))*
      (((orderUnits R).range.index:ℝ)/(traceOrderUnits a b).range.index) =
        ((realNorm R).range.index:ℝ)/rootCount p a b := by
  let i : ℝ := (orderUnits R).range.index
  let j : ℝ := (traceOrderUnits a b).range.index
  let w : ℝ := Units.torsionOrder L
  let s : ℝ := Units.torsionOrder F
  let v : ℝ := rootCount p a b
  let n : ℝ := (realNorm R).range.index
  let m : ℝ := (maximalNorm R).range.index
  have idx : n*j*w=m*i*v := by
    simpa only [Nat.cast_mul] using congrArg (fun q : ℕ => (q:ℝ)) (exact_indices R)
  have norm : m*regulator F=s*regulator L := maximal_index_regulator R
  have fp : 0<regulator F := regulator_pos F (trace_rank R)
  have jp : 0<j := Nat.cast_pos.mpr (traceUnit_index_pos R)
  have wp : 0<w := Nat.cast_pos.mpr (Units.torsionOrder_pos L)
  have vp : 0<v := by
    letI := LPPIntegralAutomorphisms.finiteRootUnits R.large R.box R.regular
    letI : Nonempty (LPPIntegralAutomorphisms.RootUnit p a b) :=
      ⟨⟨1, ⟨1, by decide, one_pow _⟩⟩⟩
    exact Nat.cast_pos.mpr Nat.card_pos
  change (regulator L/regulator F)*(s/w)*(i/j)=n/v
  rw [div_mul_div_comm,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero fp.ne' wp.ne') jp.ne') vp.ne').mpr
  calc
    regulator L*s*i*v=(s*regulator L)*(i*v) := by ring
    _ = regulator F*(m*i*v) := by rw [←norm]; ring
    _ = n*(regulator F*w*j) := by rw [←idx]; ring

end BitGenusRealNormComparison

set_option linter.hashCommand false in
#print axioms BitGenusRealNormComparison.comparison
