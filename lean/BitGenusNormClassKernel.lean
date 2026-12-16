module

public import BitGenusNormLattice
public import BitGenusInputNarrowBound

@[expose] public section

/-! Astra 6.2. The kernel of the norm to the narrow trace-order class group
is the polarized principal-norm fibre on the actual quartic ideal classes. -/
noncomputable section
namespace BitGenusNormClassKernel
open LPPActualPicard LPPIntegralClass LPPWeilBox LPPWeilFieldModel
open LPPQuarticRealSubfield LPPTraceField LPPTraceDualLattice LPPIntegralTrace
open LPPActualIdealClassGroups LPPPicardNormKernel
open BitGenusNormExtension BitGenusNormExtendProducts BitGenusNormConjugation
open BitGenusNormFixedUnits BitGenusNormLattice
open scoped Pointwise
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 9000
variable {p : ℕ} {a b : ℤ}
  [Fact (Irreducible (Quartic p a b))] [Fact (Irreducible (TracePolynomial a b))]
variable (R : Regular p a b)
local notation "O" => RealOrder a b
local notation "k" => TraceOrder a b
local notation "K" => CM p a b
local instance : Algebra O k := realScalars a b
local notation "P" => MonoidHom.range (MonoidHom.comp (realPrincipalHom a b) (Subgroup.subtype (totallyPositive a b)))

instance narrowNormal : (P).Normal where
  conj_mem x hx y := by
    have e : y*x*y⁻¹=x := by rw [mul_comm y x,mul_assoc]; simp
    exact e.symm ▸ hx

instance narrowGroup : Group (NarrowPicard a b) :=
  @QuotientGroup.Quotient.group (RealIdeals a b) Units.instGroup P narrowNormal

theorem ideal_kernel (I : Ideals p a b) : norm R I ∈ P ↔ PrincipalNorm I := by
  constructor
  · rintro ⟨⟨u,hu⟩,eq⟩
    let β := Units.map (inclusion R).toMonoidHom u
    refine ⟨β,fixed R u,(positive_iff R u).mpr hu,?_⟩
    have val : (realPrincipalHom a b u:Submodule O k)=(norm R I:Submodule O k) :=
      congrArg Units.val eq
    change product (I:RSpace p a b)=principal (inclusion R (u:k))
    rw [←norm_spec R I,←val]
    exact extend_principal R (u:k)
  · rintro ⟨β,hβ,hp,hprod⟩
    obtain ⟨u,hu,huβ⟩ := positive_descent R β hβ hp
    refine ⟨⟨u,hu⟩,Units.ext ?_⟩
    apply BitGenusNormExtension.injective R
    change extend R (Submodule.span O {(u:k)})=extend R (norm R I:Submodule O k)
    rw [extend_principal,huβ,norm_spec]
    exact hprod.symm

def normClass : PicGroup p a b→*NarrowPicard a b :=
  QuotientGroup.lift (principalHom p a b).range ((QuotientGroup.mk' P).comp (norm R)) (by
    rintro _ ⟨c,rfl⟩
    apply (QuotientGroup.eq_one_iff (N:=P) _).mpr
    apply (ideal_kernel R _).mpr
    refine ⟨scalarNorm c,scalarNorm_real c,scalarNorm_pos R c,?_⟩
    have h := product_dilation c (1:RSpace p a b)
    change product (principal (c:K)*1)=principal _*product 1 at h
    change product (principal (c:K)) = principal (scalarNorm c : K)
    simpa only [mul_one,map_one] using h)

theorem kernel_exact (x : IdealClasses p a b) :
    normClass R (exactClass p a b x)=1 ↔ normPrincipal R x := by
  refine Quotient.inductionOn x ?_
  intro I
  change (QuotientGroup.mk' P) (norm R I)=1 ↔ PrincipalNorm I
  exact (QuotientGroup.eq_one_iff _).trans (ideal_kernel R I)

theorem count [Finite (BitGenusInputNarrowClasses.ordinaryClasses a b)] :
    Nat.card (PicGroup p a b)≤Nat.card (RelativeKernel R)*Nat.card (NarrowPicard a b) := by
  letI : Finite (NarrowPicard a b) := by
    apply Nat.finite_of_card_ne_zero
    rw [BitGenusInputRealSigns.narrow_via_signatures R]
    apply mul_ne_zero
    · unfold Subgroup.relIndex Subgroup.index
      exact Nat.card_pos.ne'
    · exact Nat.card_pos.ne'
  exact kernel_count R (normClass R) (kernel_exact R)
end BitGenusNormClassKernel
set_option linter.hashCommand false in
#print axioms BitGenusNormClassKernel.count
