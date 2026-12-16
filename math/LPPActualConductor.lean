module

public import LPPCMCoefficients
public import LPPConductorActual

@[expose] public section

/-! Astra 6.2. The literal finite conductor diagram of LPP II §6.4:
the quotient uses the true quartic index, and the two indicated
image subrings intersect in the image of the true trace order. -/
noncomputable section
namespace LPPActualConductor
open LPPActualPicard LPPWeilBox LPPWeilFieldModel LPPQuarticRealSubfield
open LPPIntegralTrace LPPQuadraticOrder LPPTraceField LPPIntegralDiscriminant
open LPPCMMajorOrder LPPCMCoefficients LPPOrderIndex LPPConductorActual NumberField
open scoped Polynomial
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 1700000
set_option synthInstance.maxSize 250

variable {p : ℕ} {a b : ℤ}
  [Fact (Irreducible (Quartic p a b))] [Fact (Irreducible (TracePolynomial a b))]

abbrev L (p : ℕ) (a b : ℤ) := QuarticField p a b
abbrev K (a b : ℤ) := TraceOrder a b
local notation "O" => (𝓞 (L p a b))
local notation "Oplus" => (𝓞 (K a b))

def fullOrder (R : Regular p a b) : Subring O :=
  (intoIntegers (fullBasis (p:ℤ) a b) (fullMap R)).toRingHom.range

def realIntegerOrder (R : Regular p a b) : Subring O := (integerEmbed R).toRingHom.range

def realOrder (R : Regular p a b) : Subring O :=
  ((integerEmbed R).toRingHom.comp (intoIntegers (basis a b) (realMap a b)).toRingHom).range

theorem intersect_before (R : Regular p a b) :
    realIntegerOrder R ⊓ fullOrder R = realOrder R := by
  ext x
  constructor
  · rintro ⟨⟨v,hv⟩,⟨w,hw⟩⟩
    let u := coordinate (gen a b) (zMap a b p) w 0
    let t := coordinate (gen a b) (zMap a b p) w 1
    have h₀ : coefficientMap R (v,0)=x := by
      apply RingOfIntegers.ext
      rw [coefficient_apply]
      change traceEmbed R.large R.box R.regular (v:K a b)+
        traceEmbed R.large R.box R.regular (0:K a b)*pi p a b=(x:L p a b)
      rw [map_zero,zero_mul,add_zero]
      exact congrArg (algebraMap O (L p a b)) hv
    have h₁ : coefficientMap R (realLinear a b u,realLinear a b t)=x :=
      (affine R u t).trans ((congrArg (fullLinear R)
        (coordinateExpand (gen a b) (zMap a b p) w)).trans hw)
    have e := coefficient_inj R (h₁.trans h₀.symm)
    have eu := congrArg Prod.fst e
    refine ⟨u,?_⟩
    change (integerEmbed R) (realLinear a b u)=x
    rw [show realLinear a b u=v from eu]
    exact hv
  · rintro ⟨u,rfl⟩
    refine ⟨⟨realLinear a b u,rfl⟩,rMap (p:ℤ) a b u,?_⟩
    apply RingOfIntegers.ext
    exact real_commutes R u

abbrev ConductorAlgebra (R : Regular p a b) := quotient (L p a b) (fullIndex R)
abbrev proj (R : Regular p a b) : O→+*ConductorAlgebra R := projection (L p a b) (fullIndex R)

theorem conductorContained (R : Regular p a b) :
    (Ideal.span {(fullIndex R:O)} : Set O)⊆fullOrder R := by
  let M := lattice (fullBasis (p:ℤ) a b) (fullMap R)
  intro x hx
  obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp hx
  have eq : x=(fullIndex R) • y := by
    rw [hy,nsmul_eq_mul]
  have ann : M.mkQ ((fullIndex R) • y)=0 := by
    rw [map_nsmul]
    exact card_nsmul_eq_zero'
  have mem : (fullIndex R) • y∈M := (Submodule.Quotient.mk_eq_zero M).mp ann
  exact eq.symm ▸ mem

def realIntegers (R : Regular p a b) : Subring (ConductorAlgebra R) :=
  (realIntegerOrder R).map (proj R)

def fullResidues (R : Regular p a b) : Subring (ConductorAlgebra R) :=
  (fullOrder R).map (proj R)

def realResidues (R : Regular p a b) : Subring (ConductorAlgebra R) :=
  (realOrder R).map (proj R)

theorem intersect_after (R : Regular p a b) :
    realIntegers R ⊓ fullResidues R = realResidues R := by
  ext z
  constructor
  · rintro ⟨⟨x,hx,hxz⟩,⟨y,hy,hyz⟩⟩
    have e := hxz.trans hyz.symm
    have f : x-y∈Ideal.span {(fullIndex R:O)} := Ideal.Quotient.eq.mp e
    have sub := conductorContained R f
    have m : x∈fullOrder R := by
      simpa only [sub_add_cancel] using (fullOrder R).add_mem sub hy
    refine ⟨x,?_,hxz⟩
    rw [←intersect_before]
    exact ⟨hx,m⟩
  · rintro ⟨x,hx,rfl⟩
    rw [←intersect_before] at hx
    exact ⟨⟨x,hx.1,rfl⟩,⟨x,hx.2,rfl⟩⟩

theorem quotientFinite (R : Regular p a b) : Finite (ConductorAlgebra R) :=
  quotient_finite (L p a b) (fullIndex_pos R)

theorem crudeFraction (R : Regular p a b) :
    (price (fullIndex R))^6 ≤
      (LPPFiniteRingRank.fraction (ConductorAlgebra R)*LPPFiniteRingRank.fraction (realResidues R))/
      (LPPFiniteRingRank.fraction (realIntegers R)*LPPFiniteRingRank.fraction (fullResidues R)) := by
  letI := quotientFinite R
  let e₀ : RealOrder a b →+* O := (integerEmbed R).toRingHom.comp
    (intoIntegers (basis a b) (realMap a b)).toRingHom
  let f := (proj R).comp e₀
  have e : realResidues R=f.range := RingHom.map_range (proj R) e₀
  rw [e]
  exact actualRelativeCorrection (L p a b) (finrankQuartic p a b)
    (fullIndex_pos R) (realIntegers R) (fullResidues R) f

end LPPActualConductor

set_option linter.hashCommand false in
#print axioms LPPActualConductor.intersect_after
set_option linter.hashCommand false in
#print axioms LPPActualConductor.crudeFraction
