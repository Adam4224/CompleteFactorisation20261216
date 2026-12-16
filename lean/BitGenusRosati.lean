module

public import BitGenusTraceMinimum
public import Batteries.Tactic.OpenPrivate
import all LPPIntegralClass

@[expose] public section

/-! Homomorphisms of the actual lattices over finite extensions. Every
nonzero map is multiplication by a field element. Its Rosati adjoint is
integral and has the explicit conjugate multiplier below. -/
noncomputable section
namespace BitGenusRosati
open LPPActualPicard LPPIntegralClass LPPWeilFieldModel LPPQuarticRealSubfield
open LPPTraceDualLattice LPPDeligneFrobenius LPPWeilBox LPPNativeDeligne
open LPPIntegralTrace LPPIntegralNormUnits LPPPolarizedUniqueness
open LPPPolarizedTrace LPPPolarizedInvolution LPPDeligneTraceForm
open LPPInvertibleLattice BitGenusPowerIsometry
open private onIdeal from LPPIntegralClass
open scoped Classical nonZeroDivisors
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 10500
set_option synthInstance.maxHeartbeats 900000

variable {p : ℕ} {a b : ℤ} (R : Regular p a b) {I J : Pairs p a b}
abbrev Hom (I J : Pairs p a b) := I.1.ideal →ₗ[ℤ] J.1.ideal
abbrev frob (I : Pairs p a b) := frobeniusI p a b I.1.ideal
abbrev pol (R : Regular p a b) (I : Pairs p a b) :=
  LPPPrincipalLattice.principal R.large R.box R.regular I.1

def adjoint (f : Hom I J) : Hom J I :=
  (pol R I).symm.toLinearMap.comp (f.dualMap.comp (pol R J).toLinearMap)

theorem adjoint_spec (f : Hom I J) (x : J.1.ideal) (y : I.1.ideal) :
    pol R I (adjoint R f x) y = pol R J x (f y) := by
  change pol R I ((pol R I).symm (f.dualMap (pol R J x))) y = _
  rw [LinearEquiv.apply_symm_apply,LinearMap.dualMap_apply]

def Intertwines (f : Hom I J) (n : ℕ) : Prop :=
  ∀ x, f ((frob I ^ n) x) = (frob J ^ n) (f x)

include R in
theorem scalar [Fact p.Prime] (ord : ¬(p:ℤ)∣b) (reg : ¬∃d : ℤ,d^2=deltaTwo p a b)
    (f : Hom I J) (nz : f ≠ 0) {n : ℕ} (hn : 0 < n) (h : Intertwines f n) :
    ∃ c : (CM p a b)ˣ, ∀ x, (f x).val = (c : CM p a b) * x.val := by
  let i := inclusionZ p a b I.1.ideal
  let j := inclusionZ p a b J.1.ideal
  let : IsLocalizedModule ℤ⁰ i := latticeLocalization R.large R.box R.regular I.1.ideal I.1.beta I.1.product
  let : IsLocalizedModule ℤ⁰ j := latticeLocalization R.large R.box R.regular J.1.ideal J.1.beta J.1.product
  let E := (IsLocalizedModule.map ℤ⁰ i j f).extendScalarsOfIsLocalization ℤ⁰ ℚ
  have ef (x : I.1.ideal) : E x.val = (f x).val := IsLocalizedModule.map_apply ℤ⁰ i j f x
  let mult := LinearMap.mulLeft ℚ (rationalRoot p a b ^ n)
  have hm := generates R Fact.out ord reg hn E
    (onIdeal R.large R.box R.regular I.1 (E.comp mult) (mult.comp E) (by
      intro x
      change E (rationalRoot p a b ^ n * x.val) = rationalRoot p a b ^ n * E x.val
      rw [← coe_pow I.1 x,ef,ef,h x,coe_pow J.1]))
  have hs (x : I.1.ideal) : (f x).val = E 1 * x.val :=
    (ef x).symm.trans ((frobeniusCentralizer R.large R.box R.regular E hm x.val).trans (mul_comm _ _))
  let : Fact (Irreducible (Quartic p a b)) := ⟨LPPWeilIrreducible.actual R.large R.box R.regular⟩
  let e := quarticEquiv R.large R.box R.regular
  have ne : e.symm (E 1) ≠ 0 := by
    intro eq
    have he := e.symm.injective (eq.trans (map_zero e.symm).symm)
    apply nz
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rw [hs,he,zero_mul]
    rfl
  have u : IsUnit (E 1) := by
    simpa only [AlgEquiv.apply_symm_apply] using (isUnit_iff_ne_zero.mpr ne).map e
  exact ⟨u.unit,hs⟩

def dualScalar (I J : Pairs p a b) (c : (CM p a b)ˣ) : (CM p a b)ˣ :=
  Units.map (bar p a b).toRingHom.toMonoidHom c * I.1.beta * J.1.beta⁻¹

theorem trace_dual (I J : Pairs p a b) (c : (CM p a b)ˣ) (x y : CM p a b) :
    lambdaTrace (p:ℤ) a b I.1.beta (dualScalar I J c * x) y =
    lambdaTrace (p:ℤ) a b J.1.beta x (c * y) := by
  have inv : bar p a b (↑J.1.beta⁻¹ : CM p a b) = ↑J.1.beta⁻¹ := by
    have hh : Units.map (bar p a b).toRingHom.toMonoidHom J.1.beta = J.1.beta := Units.ext J.1.real
    exact congrArg Units.val ((map_inv (Units.map (bar p a b).toRingHom.toMonoidHom) J.1.beta).trans
      (congrArg Inv.inv hh))
  unfold lambdaTrace paired tracePair
  change Algebra.trace ℚ _ ((↑I.1.beta⁻¹ : CM p a b)*y*
    bar p a b (bar p a b c * I.1.beta * (↑J.1.beta⁻¹ : CM p a b) * x)*_) = _
  rw [map_mul (bar p a b),map_mul (bar p a b),map_mul (bar p a b),
    show bar p a b (bar p a b c) = (c:CM p a b) from conjugationInvolutive _ _ _ _,
    show bar p a b I.1.beta = I.1.beta from I.1.real,inv]
  congr 1
  change _ = (↑J.1.beta⁻¹ : CM p a b) * (c * y) * bar p a b x * _
  linear_combination (y * c * (↑J.1.beta⁻¹ : CM p a b) * bar p a b x * etaInv (p:ℤ) a b) *
    I.1.beta.inv_mul

theorem adjoint_scalar (f : Hom I J) (c : (CM p a b)ˣ)
    (h : ∀ x, (f x).val = (c : CM p a b) * x.val) (z : J.1.ideal) :
    (adjoint R f z).val = dualScalar I J c * z.val := by
  have e (x : I.1.ideal) :
      lambdaTrace (p:ℤ) a b I.1.beta (dualScalar I J c * z.val) x.val =
      (pol R J z (f x) : ℚ) := by
    rw [trace_dual,pol,LPPPrincipalLattice.principal_eq,h]
  have mem : (dualScalar I J c : CM p a b) * z.val ∈ I.1.ideal := by
    apply (orientedIdealDual R.large R.box I.1.ideal I.1.beta I.1.real I.1.product _).mp
    intro x hx
    exact ⟨_,(e ⟨x,hx⟩).symm⟩
  suffices eq : adjoint R f z = ⟨_,mem⟩ from congrArg Subtype.val eq
  apply (pol R I).injective
  apply LinearMap.ext
  intro x
  rw [adjoint_spec]
  apply Int.cast_injective (α := ℚ)
  exact (e x).symm.trans (LPPPrincipalLattice.principal_eq R.large R.box R.regular I.1 ⟨_,mem⟩ x).symm

end BitGenusRosati
set_option linter.hashCommand false in
#print axioms BitGenusRosati.scalar
set_option linter.hashCommand false in
#print axioms BitGenusRosati.adjoint_scalar
