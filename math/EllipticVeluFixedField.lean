module

public import EllipticVeluFunctionField
public import EllipticShortTranslations
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public section

/-! Astra 6.2. Once the literal pulled coordinates are invariant under
kernel translations, their field is the complete invariant field.
The proof uses the exact native degree and the faithful point action. -/
noncomputable section
namespace EllipticVeluFixedField
open Polynomial GuardedEllipticArithmetic EllipticFrobeniusGroup
open EllipticVeluDescent EllipticVeluAbscissa EllipticVeluFunctionField
open EllipticFrobeniusDegree EllipticShortFunctionField
open scoped Classical WeierstrassCurve.Affine
set_option maxHeartbeats 11000000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 350000

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K] [IsAlgClosed K]
variable {a b : ZMod p} (G : AddSubgroup (Points K a b)) [Finite G]

abbrev A : K := coefficient a K
abbrev B : K := coefficient b K

theorem model_eq :
    baseChanged K a b=(model (coefficient a K) (coefficient b K)).baseChange K := by
  rw [baseChangedModel]
  change model (coefficient a K) (coefficient b K)=(model (coefficient a K) (coefficient b K)).map (RingHom.id K)
  rw [WeierstrassCurve.map_id]

def castPoints {L : Type*} [Field L] {W V : WeierstrassCurve L} (e : W=V) :
    W.toAffine.Point≃+V.toAffine.Point := by cases e; exact AddEquiv.refl _

theorem cast_coordinates {L : Type*} [Field L] {W V : WeierstrassCurve L} (e : W=V)
    (P : W.toAffine.Point) : coordinates (W:=V.toAffine) (castPoints e P)=coordinates (W:=W.toAffine) P := by cases e; rfl

def overShort : Points K a b≃+EllipticShortTranslations.basePoint (coefficient a K) (coefficient b K) :=
  castPoints (model_eq (K:=K) (a:=a) (b:=b))

theorem overShort_coordinates (P : Points K a b) : coordinates (overShort P)=coordinates P :=
  cast_coordinates (model_eq (K:=K) (a:=a) (b:=b)) P

variable (source : (model a b).Δ≠0)

include source in
theorem smooth : (model (coefficient a K) (coefficient b K)).Δ≠0 := by
  change (model (coefficient a K) (coefficient b K)).Δ≠0
  rw [←baseChangedModel K a b]
  intro h
  change ((model a b).map (algebraMap (ZMod p) K)).Δ=0 at h
  rw [WeierstrassCurve.map_Δ] at h
  exact source ((algebraMap (ZMod p) K).injective (h.trans (map_zero _).symm))

def action (q : G) : F₀ (a:=a) (b:=b) (K:=K)≃ₐ[K]F₀ (a:=a) (b:=b) (K:=K) :=
  EllipticShortTranslations.translationEquiv (coefficient a K) (coefficient b K) (smooth (K:=K) source) (overShort q.val)

private theorem action_injective : Function.Injective (action G source) := by
  intro q r h
  exact Subtype.ext (overShort.injective (EllipticShortTranslations.translationEquiv_injective _ _ _ h))

theorem action_zero (z : F₀ (a:=a) (b:=b) (K:=K)) : action G source 0 z=z := by
  change EllipticShortTranslations.translation _ _ (smooth (K:=K) source) (overShort (0:G).val) z=z
  rw [show (0:G).val=0 from rfl,map_zero,EllipticShortTranslations.translation_zero] <;> rfl

theorem action_add (q r : G) (z : F₀ (a:=a) (b:=b) (K:=K)) :
    action G source (q+r) z=action G source q (action G source r z) := by
  change EllipticShortTranslations.translation _ _ (smooth (K:=K) source) (overShort (q.val+r.val)) z=
    EllipticShortTranslations.translation _ _ (smooth (K:=K) source) (overShort q.val)
      (EllipticShortTranslations.translation _ _ (smooth (K:=K) source) (overShort r.val) z)
  rw [map_add,←EllipticShortTranslations.translation_add] <;> rfl

def translations : MulSemiringAction (Multiplicative G) (F₀ (a:=a) (b:=b) (K:=K)) where
  smul q z := action G source (Multiplicative.toAdd q) z
  one_smul := action_zero G source
  mul_smul := action_add G source
  smul_zero q := map_zero (action G source (Multiplicative.toAdd q))
  smul_add q := map_add (action G source (Multiplicative.toAdd q))
  smul_one q := map_one (action G source (Multiplicative.toAdd q))
  smul_mul q := map_mul (action G source (Multiplicative.toAdd q))

def FixesCoordinates : Prop :=
  ∀ q : G,action G source q (pulledX G)=pulledX G ∧ action G source q (pulledY G)=pulledY G

variable (two : (2:K)≠0)

private theorem fixes_pullback (invariant : FixesCoordinates G source) (q : G) (z : F₁ G) :
    action G source q (pullback G source two z)=pullback G source two z := by
  let f := (action G source q).toAlgHom.toRingHom.comp (pullback G source two)
  let g := pullback G source two
  have e : f=g := by
    apply EllipticShortFunctionField.ext_xy _ _
    · intro c
      change action G source q (pullback G source two (constantField (C₁ G) c))=
        pullback G source two (constantField (C₁ G) c)
      rw [pullback_constant]
      change action G source q (coordMap (coefficient a K) (coefficient b K) (algebraMap K (C₀ (a:=a) (b:=b) (K:=K)).CoordinateRing c))=_
      rw [←IsScalarTower.algebraMap_apply K (C₀ (a:=a) (b:=b) (K:=K)).CoordinateRing (F₀ (a:=a) (b:=b) (K:=K))]
      exact (action G source q).commutes c
    · change action G source q (pullback G source two (xField (C₁ G)))=pullback G source two (xField (C₁ G))
      rw [pullback_x]
      exact (invariant q).1
    · change action G source q (pullback G source two (yField (C₁ G)))=pullback G source two (yField (C₁ G))
      rw [pullback_y]
      exact (invariant q).2
  exact DFunLike.congr_fun e z

theorem invariant_field (invariant : FixesCoordinates G source) :
    letI := translations G source
    FixedPoints.subfield (Multiplicative G) (F₀ (a:=a) (b:=b) (K:=K))=(pullback G source two).fieldRange := by
  classical
  let F := F₀ (a:=a) (b:=b) (K:=K)
  let I := (pullback G source two).fieldRange
  let M := Multiplicative G
  letI : MulSemiringAction M F := translations G source
  letI : Finite M := inferInstanceAs (Finite G)
  letI : Fintype M := Fintype.ofFinite M
  letI : FaithfulSMul M F := ⟨fun h=>by
    apply action_injective G source
    exact AlgEquiv.ext h⟩
  let fixed := FixedPoints.subfield M F
  have imageFixed (x : I) : (x:F)∈fixed := by
    obtain ⟨z,hz⟩ := RingHom.mem_fieldRange.mp x.2
    change ∀ m : M,action G source (Multiplicative.toAdd m) (x:F)=(x:F)
    intro m
    rw [←hz]
    exact fixes_pullback G source two invariant _ _
  let L : IntermediateField I F :=
    fixed.toIntermediateField imageFixed
  have card : Fintype.card M=Nat.card G := by
    rw [←Nat.card_eq_fintype_card]
    exact Nat.card_congr (Multiplicative.toAdd : M ≃ G)
  have same : Module.finrank L F=Nat.card G :=
    (FixedPoints.finrank_eq_card M F).trans card
  have actual : Module.finrank I F=Nat.card G := EllipticVeluFunctionField.degree G source two
  have tower := Module.finrank_mul_finrank I L F
  rw [same,actual] at tower
  letI : Nonempty G := ⟨0⟩
  have count : Nat.card G≠0 := Nat.card_pos.ne'
  have one : Module.finrank I L=1 := by
    apply mul_right_cancel₀ count
    simpa only [one_mul] using tower
  have eq : L=⊥ := IntermediateField.finrank_eq_one_iff.mp one
  change fixed=I
  ext z
  change z∈L ↔ z∈I
  rw [eq,IntermediateField.mem_bot]
  constructor
  · rintro ⟨x,rfl⟩
    exact x.2
  · intro h
    exact ⟨⟨z,h⟩,rfl⟩

end EllipticVeluFixedField
set_option linter.hashCommand false in
#print axioms EllipticVeluFixedField.invariant_field
