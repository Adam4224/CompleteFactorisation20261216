module

public import BitGenusNormFixedUnits
public import BitGenusInputRealSigns
public import LPPPicardNormKernel

@[expose] public section

/-! Astra 6.2. Transport the positive-unit fibre of the polarized
class group to the real trace order. -/
noncomputable section
namespace BitGenusNormOrderUnits
open LPPActualPicard LPPIntegralClass LPPWeilBox LPPWeilFieldModel
open LPPQuarticRealSubfield LPPTraceField LPPTraceDualLattice LPPIntegralTrace
open LPPActualIdealClassGroups LPPIntegralNormUnits LPPPicardUnits LPPPicardFibres
open LPPCMMajorOrder LPPPolarizedInvolution BitGenusInputNarrowClasses
open BitGenusNormExtension BitGenusNormFixedUnits
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000
variable {p : ℕ} {a b : ℤ}
  [Fact (Irreducible (Quartic p a b))] [Fact (Irreducible (TracePolynomial a b))]
variable (R : Regular p a b)
local notation "O" => RealOrder a b
local notation "S" => LPPIntegralClass.Order p a b
local notation "k" => TraceOrder a b
local notation "K" => CM p a b
local notation "m" => rMap (p:ℤ) a b
local notation "Upos" => Subgroup.comap (fieldUnitsOfOrder a b) (totallyPositive a b)

theorem real_injective (row : Regular p a b) : Function.Injective m := by
  intro x y h
  apply realMap_inj a b
  apply (traceEmbed row.large row.box row.regular).injective
  apply (quarticEquiv row.large row.box row.regular).injective
  change inclusion row (realMap a b x)=inclusion row (realMap a b y)
  rw [integral,integral,h]

def toPlus : Upos →* Plus R where
  toFun u := ⟨Units.map (m).toMonoidHom u.1,by
    constructor
    · apply Units.ext
      exact AlgHom.commutes (integralConj (p:ℤ) a b) (u.val:O)
    · change Positive (includeInt (p:ℤ) a b (m (u.val:O)))
      rw [←integral R]
      exact (positive_iff R (fieldUnitsOfOrder a b u.val)).mpr u.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' u v := Subtype.ext (map_mul _ _ _)

theorem plus_equiv_bijective : Function.Bijective (toPlus R) := by
  constructor
  · intro u v h
    apply Subtype.ext
    apply Units.ext
    exact real_injective R (congrArg (fun z : Plus R => (z.val:S)) h)
  · intro u
    have lift (w : Plus R) : ∃ z:O,m z=(w.val:S) :=
      (LPPFixedOrder.fixed _ _ _ _).mp (congrArg Units.val w.property.1)
    obtain ⟨x,hx⟩ := lift u
    obtain ⟨y,hy⟩ := lift u⁻¹
    have xy : x*y=1 := real_injective R (by rw [map_mul,hx,hy,map_one]; exact u.val.mul_inv)
    let v := Units.mkOfMulEqOne x y xy
    have hv : v∈Upos := by
      apply (positive_iff R (fieldUnitsOfOrder a b v)).mp
      change Positive (inclusion R (realMap a b x))
      rw [integral,hx]
      exact u.property.2
    exact ⟨⟨v,hv⟩,Subtype.ext (Units.ext hx)⟩

def positiveEquiv : Upos ≃* Plus R := MulEquiv.ofBijective _ (plus_equiv_bijective R)

def realNorm : Sˣ→*Oˣ :=
  (Upos).subtype.comp ((positiveEquiv R).symm.toMonoidHom.comp (LPPPicardUnits.normUnit R))

theorem realNorm_spec (u : Sˣ) : m (realNorm R u:O)=(u:S)*integralConj (p:ℤ) a b (u:S) :=
  congrArg (fun z : Plus R => (z.val:S)) ((positiveEquiv R).apply_symm_apply (LPPPicardUnits.normUnit R u))

def quotientEquiv : UnitQuotient R ≃ Plus R ⧸ (LPPPicardUnits.normUnit R).range :=
  Quotient.congrRight (by
    intro x y
    rw [QuotientGroup.leftRel_apply]
    constructor
    · rintro ⟨u,eq⟩
      exact ⟨u,by rw [←eq]; simp [mul_left_comm,mul_comm]⟩
    · rintro ⟨u,eq⟩
      exact ⟨u,by rw [eq]; simp [mul_left_comm,mul_comm]⟩)
end BitGenusNormOrderUnits
set_option linter.hashCommand false in
#print axioms BitGenusNormOrderUnits.realNorm_spec
