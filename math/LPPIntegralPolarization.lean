module

public import LPPInvertibleLattice
public import Mathlib.RingTheory.Localization.Module

@[expose] public section

/-! Astra 6.2. The oriented alternating trace form identifies the
actual polarized ideal with its full integral dual. -/
noncomputable section
namespace LPPIntegralPolarization
open Polynomial LPPWeilBox LPPWeilFieldModel LPPQuarticRealSubfield
open LPPTraceDualLattice LPPIntegralTrace LPPPolarizedTrace LPPPolarizedInvolution
open LPPDeligneTraceForm LPPInvertibleLattice
open scoped Polynomial nonZeroDivisors
set_option maxHeartbeats 6000000
set_option maxRecDepth 11000
set_option synthInstance.maxHeartbeats 900000

theorem rationalTraceRepresentation {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (r1 : ¬∃d : ℤ,d^2=deltaOne a b) (ψ : RationalOrder (p:ℤ) a b→ₗ[ℚ]ℚ) :
    ∃!c : RationalOrder (p:ℤ) a b,
      ∀s,Algebra.trace ℚ (RationalOrder (p:ℤ) a b) (c*s)=ψ s := by
  let K := QuarticField p a b
  let L := RationalOrder (p:ℤ) a b
  letI : Fact (Irreducible (Quartic p a b)) :=
    ⟨LPPWeilIrreducible.actual large box r1⟩
  letI : Field K := AdjoinRoot.instField
  letI := Module.Finite.of_basis (AdjoinRoot.powerBasis
    (LPPWeilRootPairing.monic p a b).ne_zero).basis
  let e : K≃ₐ[ℚ]L := quarticEquiv large box r1
  let D := (Algebra.traceForm ℚ K).toDual (traceForm_nondegenerate ℚ K)
  let f := ψ.comp e.toLinearEquiv.toLinearMap
  obtain ⟨z,hz⟩ := D.surjective f
  have applyTrace (t s : K) : Algebra.trace ℚ L (e t*e s)=D t s := by
    change Algebra.trace ℚ L (e t*e s)=Algebra.trace ℚ K (t*s)
    rw [←map_mul]
    exact Algebra.trace_eq_of_algEquiv e (t*s)
  have property : ∀s : L,Algebra.trace ℚ L (e z*s)=ψ s := by
    intro s
    obtain ⟨u,rfl⟩ := e.surjective s
    rw [applyTrace,hz]
    rfl
  refine ⟨e z,property,?_⟩
  intro q hq
  obtain ⟨t,rfl⟩ := e.surjective q
  congr 1
  apply D.injective
  ext s
  rw [←applyTrace,←applyTrace,hq,property]

def lambdaQ (p a b : ℤ) (beta : (RationalOrder p a b)ˣ) (t : RationalOrder p a b) :
    RationalOrder p a b→ₗ[ℚ]ℚ :=
  (Algebra.trace ℚ (RationalOrder p a b)).comp
    (LinearMap.mulLeft ℚ ((↑beta⁻¹ : RationalOrder p a b)*conjugation p a b t*etaInv p a b))

theorem lambdaQExact (p a b : ℤ) (beta : (RationalOrder p a b)ˣ) (t s : RationalOrder p a b) :
    lambdaQ p a b beta t s=lambdaTrace p a b beta t s := by
  unfold lambdaQ lambdaTrace paired tracePair
  change Algebra.trace ℚ (RationalOrder p a b) (((↑beta⁻¹ : RationalOrder p a b)*
    conjugation p a b t*etaInv p a b)*s)=_
  congr 1
  ring

theorem rationalPolarization {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (r1 : ¬∃d : ℤ,d^2=deltaOne a b) (beta : (RationalOrder (p:ℤ) a b)ˣ)
    (ψ : RationalOrder (p:ℤ) a b→ₗ[ℚ]ℚ) :
    ∃!t : RationalOrder (p:ℤ) a b, ∀s,lambdaTrace (p:ℤ) a b beta t s=ψ s := by
  let K := RationalOrder (p:ℤ) a b
  let bar := conjugation (p:ℤ) a b
  let η := includeInt (p:ℤ) a b (codifferentInverse (p:ℤ) a b)
  let ηi := etaInv (p:ℤ) a b
  have unit : η*ηi=1 := etaInverse _ _ _ (positiveDenominator large box).ne'
  let coefficient (t : K) := (↑beta⁻¹ : K)*bar t*ηi
  let restore (c : K) := bar ((beta:K)*η*c)
  have spec (t s : K) :
      lambdaTrace (p:ℤ) a b beta t s=Algebra.trace ℚ K (coefficient t*s) :=
    (lambdaQExact _ _ _ beta t s).symm
  have invLeft (t : K) : restore (coefficient t)=t := by
    have rule : (beta:K)*η*coefficient t=bar t := by
      calc
        _ = ((beta:K)*(↑beta⁻¹ : K))*(η*ηi)*bar t := by dsimp only [coefficient]; ring
        _ = _ := by rw [beta.mul_inv,unit,one_mul,one_mul]
    change bar ((beta:K)*η*coefficient t)=t
    rw [rule]
    exact conjugationInvolutive (p:ℤ) a b t
  have invRight (c : K) : coefficient (restore c)=c := by
    change (↑beta⁻¹ : K)*bar (bar ((beta:K)*η*c))*ηi=c
    have h := conjugationInvolutive (p:ℤ) a b ((beta:K)*η*c)
    change bar (bar ((beta:K)*η*c))=_ at h
    rw [h]
    calc
      _ = ((↑beta⁻¹ : K)*(beta:K))*(η*ηi)*c := by ring
      _ = _ := by rw [beta.inv_mul,unit,one_mul,one_mul]
  obtain ⟨c,hc,single⟩ := rationalTraceRepresentation large box r1 ψ
  refine ⟨restore c,?_,?_⟩
  · intro s
    rw [spec,invRight]
    exact hc s
  · intro t ht
    have ct : coefficient t=c :=
      single _ (fun s=>(spec t s).symm.trans (ht s))
    rw [←ct,invLeft]

theorem integralPolarization {p : ℕ} {a b : ℤ} (large : 8100≤p) (box : InBox p a b)
    (r1 : ¬∃d : ℤ,d^2=deltaOne a b)
    (I : Submodule (FullOrder (p:ℤ) a b) (RationalOrder (p:ℤ) a b))
    (beta : (RationalOrder (p:ℤ) a b)ˣ)
    (real : conjugation (p:ℤ) a b (beta:RationalOrder (p:ℤ) a b)=beta)
    (product : I*conjugateLattice (p:ℤ) a b I=
      Submodule.span (FullOrder (p:ℤ) a b) ({(beta:RationalOrder (p:ℤ) a b)}:Set _))
    (φ : I→ₗ[ℤ]ℤ) :
    ∃!t : I,∀s : I,lambdaTrace (p:ℤ) a b beta t s=(φ s:ℚ) := by
  let K := RationalOrder (p:ℤ) a b
  let f := inclusionZ p a b I
  let g := (Algebra.linearMap ℤ ℚ).comp φ
  haveI : IsLocalizedModule ℤ⁰ f := latticeLocalization large box r1 I beta product
  have hQ := isLocalizedModule_id ℤ⁰ ℚ ℚ
  have units : ∀x : ℤ⁰,IsUnit (algebraMap ℤ (Module.End ℤ ℚ) x) := hQ.map_units
  let gZ := IsLocalizedModule.lift ℤ⁰ f g units
  let ψ := gZ.extendScalarsOfIsLocalization ℤ⁰ ℚ
  have lift (s : I) : ψ (s:K)=(φ s:ℚ) := by
    change gZ (f s)=g s
    exact IsLocalizedModule.lift_apply ℤ⁰ f g units s
  obtain ⟨t,yes,unique⟩ := rationalPolarization large box r1 beta ψ
  have tI : t∈I := (orientedIdealDual large box I beta real product t).mp (by
    intro s hs
    exact ⟨φ ⟨s,hs⟩,(lift ⟨s,hs⟩).symm.trans (yes s).symm⟩)
  refine ⟨⟨t,tI⟩,fun s=>(yes s).trans (lift s),?_⟩
  intro u hu
  apply Subtype.ext
  apply unique u
  let form := lambdaQ (p:ℤ) a b beta (u:K)
  have comp : (form.restrictScalars ℤ).comp f=g := by
    ext s
    change form (s:K)=(φ s:ℚ)
    rw [lambdaQExact]
    exact hu s
  have hForm : form.restrictScalars ℤ=gZ :=
    (IsLocalizedModule.lift_unique ℤ⁰ f g units _ comp).symm
  intro s
  have e := DFunLike.congr_fun hForm s
  exact (lambdaQExact _ _ _ beta u s).symm.trans e

end LPPIntegralPolarization
#print axioms LPPIntegralPolarization.rationalTraceRepresentation
#print axioms LPPIntegralPolarization.rationalPolarization
#print axioms LPPIntegralPolarization.integralPolarization
