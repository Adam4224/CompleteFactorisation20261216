module

public import LPPPicardNormKernel
public import LPPCMMajorOrder
public import Mathlib.GroupTheory.Index

@[expose] public section

/-! Astra 6.2. The actual unpolarized and narrow ideal class groups
used by the relative Picard sequence in LPP II Lemma 6.3. -/
noncomputable section
namespace LPPActualIdealClassGroups
open LPPActualPicard LPPPicardNormKernel LPPIntegralClass LPPPicardFibres
open LPPIntegralTrace LPPTraceField LPPCMMajorOrder
open scoped Polynomial Pointwise
set_option maxHeartbeats 8500000
set_option maxRecDepth 12500

section Quartic
variable {p : ℕ} {a b : ℤ}

def principalHom (p : ℕ) (a b : ℤ) : (CM p a b)ˣ →* Ideals p a b where
  toFun := principalIdeal
  map_one' := Units.ext principal_one
  map_mul' x y := Units.ext (principal_mul (x:CM p a b) (y:CM p a b)).symm

abbrev PicGroup (p : ℕ) (a b : ℤ) := Ideals p a b ⧸ (principalHom p a b).range

instance principalNormal (p : ℕ) (a b : ℤ) : (principalHom p a b).range.Normal where
  conj_mem x hx y := by
    have e : y*x*y⁻¹=x := by
      rw [mul_comm y x,mul_assoc]
      simp
    exact e.symm ▸ hx

instance picGroup (p : ℕ) (a b : ℤ) : Group (PicGroup p a b) :=
  @QuotientGroup.Quotient.group (Ideals p a b) Units.instGroup (principalHom p a b).range (principalNormal p a b)

theorem rel (I J : Ideals p a b) :
    (QuotientGroup.leftRel (principalHom p a b).range).r I J ↔ Equivalent I J := by
  rw [QuotientGroup.leftRel_apply]
  constructor
  · rintro ⟨u,e⟩
    have eq : J=(principalHom p a b) u*I := by
      rw [e,mul_comm I⁻¹ J,mul_assoc]
      simp
    exact ⟨u,congrArg Units.val eq⟩
  · rintro ⟨u,eq⟩
    have E : (principalHom p a b) u*I=J := Units.ext eq.symm
    refine ⟨u,?_⟩
    rw [←E,mul_comm ((principalHom p a b) u) I,←mul_assoc]
    simp

def exactClass (p : ℕ) (a b : ℤ) : IdealClasses p a b ≃ PicGroup p a b :=
  Quotient.congrRight (fun I J=> (rel I J).symm)

theorem classRep (I : Ideals p a b) :
    exactClass p a b (Quotient.mk (idealClassesSetoid p a b) I)=(I:PicGroup p a b) := rfl

variable {H : Type*} [Group H]

/-- Once the actual relative norm homomorphism has been constructed,
its strict principal fibre is the one already used by polarized ideal classes. -/
def kernelEquiv (R : Regular p a b) (norm : PicGroup p a b→*H)
    (exactKernel : ∀ x, norm (exactClass p a b x)=1 ↔ normPrincipal R x) :
    RelativeKernel R ≃ norm.ker where
  toFun x := ⟨exactClass p a b x.1, (exactKernel x.1).mpr x.2⟩
  invFun x := ⟨(exactClass p a b).symm x.1,(exactKernel _).mp (by
    rw [Equiv.apply_symm_apply]
    exact x.2)⟩
  left_inv x := Subtype.ext ((exactClass p a b).symm_apply_apply x.1)
  right_inv x := Subtype.ext ((exactClass p a b).apply_symm_apply x.1)

theorem kernel_count [Finite H] (R : Regular p a b) (norm : PicGroup p a b→*H)
    (exactKernel : ∀ x, norm (exactClass p a b x)=1 ↔ normPrincipal R x) :
    Nat.card (PicGroup p a b)≤Nat.card (RelativeKernel R)*Nat.card H := by
  have H := norm.ker.card_mul_index
  rw [Subgroup.index_ker,←Nat.card_congr (kernelEquiv R norm exactKernel)] at H
  rw [←H]
  exact Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)

end Quartic

section Narrow
variable {a b : ℤ} [Fact (Irreducible (TracePolynomial a b))]

def realScalars (a b : ℤ) : Algebra (RealOrder a b) (TraceOrder a b) :=
  (realMap a b).toAlgebra

def totallyPositive (a b : ℤ) [Fact (Irreducible (TracePolynomial a b))] : Subgroup (TraceOrder a b)ˣ where
  carrier := {u | ∀ f : TraceOrder a b→ₐ[ℚ]ℂ,0<(f (u:TraceOrder a b)).re ∧ (f (u:TraceOrder a b)).im=0}
  one_mem' := by intro f; simp
  mul_mem' {u v} hu hv := by
    intro f
    obtain ⟨huRe,huIm⟩ := hu f
    obtain ⟨hvRe,hvIm⟩ := hv f
    change 0<(f ((u:TraceOrder a b)*(v:TraceOrder a b))).re ∧
      (f ((u:TraceOrder a b)*(v:TraceOrder a b))).im=0
    simp only [map_mul,Complex.mul_re,Complex.mul_im,huIm,hvIm,mul_zero,zero_mul,add_zero,sub_zero]
    exact ⟨mul_pos huRe hvRe,trivial⟩
  inv_mem' {u} hu := by
    intro f
    obtain ⟨hr,hi⟩ := hu f
    change 0<(f (↑u⁻¹ : TraceOrder a b)).re ∧ (f (↑u⁻¹ : TraceOrder a b)).im=0
    rw [Units.val_inv_eq_inv_val]
    rw [map_inv₀,Complex.inv_re,Complex.inv_im,hi,neg_zero,zero_div]
    exact ⟨div_pos hr (Complex.normSq_pos.mpr (fun e=>hr.ne' (by rw [e]; rfl))),rfl⟩

abbrev RealIdeals (a b : ℤ) [Fact (Irreducible (TracePolynomial a b))] :=
  letI := realScalars a b
  (Submodule (RealOrder a b) (TraceOrder a b))ˣ

def realPrincipal (a b : ℤ) [Fact (Irreducible (TracePolynomial a b))] (u : (TraceOrder a b)ˣ) : RealIdeals a b := by
  letI := realScalars a b
  let S := Submodule (RealOrder a b) (TraceOrder a b)
  let P (x : TraceOrder a b) : S := Submodule.span (RealOrder a b) {x}
  refine Units.mkOfMulEqOne (P u) (P (↑u⁻¹)) ?_
  rw [show P u * P (↑u⁻¹)=P ((u:TraceOrder a b)*↑u⁻¹) by
    dsimp only [P]
    rw [Submodule.span_mul_span,Set.singleton_mul_singleton],
    u.mul_inv]
  exact Submodule.one_eq_span.symm

def realPrincipalHom (a b : ℤ) [Fact (Irreducible (TracePolynomial a b))] :
    (TraceOrder a b)ˣ →* RealIdeals a b where
  toFun := realPrincipal a b
  map_one' := by
    letI := realScalars a b
    exact Units.ext Submodule.one_eq_span.symm
  map_mul' x y := Units.ext (by
    letI := realScalars a b
    change Submodule.span (RealOrder a b) {(x:TraceOrder a b)*(y:TraceOrder a b)} =
      Submodule.span (RealOrder a b) {(x:TraceOrder a b)} * Submodule.span (RealOrder a b) {(y:TraceOrder a b)}
    rw [Submodule.span_mul_span,Set.singleton_mul_singleton])

abbrev NarrowPicard (a b : ℤ) [Fact (Irreducible (TracePolynomial a b))] :=
  RealIdeals a b ⧸ ((realPrincipalHom a b).comp (totallyPositive a b).subtype).range

end Narrow
end LPPActualIdealClassGroups

set_option linter.hashCommand false in
#print axioms LPPActualIdealClassGroups.exactClass
set_option linter.hashCommand false in
#print axioms LPPActualIdealClassGroups.kernel_count
