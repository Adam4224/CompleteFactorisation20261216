module

public import LPPActualPicard

@[expose] public section

/-! Astra 6.2. The relative norm on units of the actual nonmaximal
quartic order and the positive real-unit action on Picard pairs. -/
noncomputable section
namespace LPPPicardUnits
open LPPActualPicard LPPIntegralClass LPPIntegralNormUnits
open LPPPolarizedInvolution LPPTraceDualLattice LPPWeilFieldModel
set_option maxHeartbeats 4000000
set_option maxRecDepth 11000

variable {p : ℕ} {a b : ℤ}

def conjUnit : (Order p a b)ˣ →* (Order p a b)ˣ :=
  Units.map (integralConj (p:ℤ) a b).toRingHom

theorem conjUnit_conjUnit (u : (Order p a b)ˣ) : conjUnit (conjUnit u)=u :=
  Units.ext (integralInvolutive (p:ℤ) a b u)

theorem lifted_conjUnit (u : (Order p a b)ˣ) :
    (liftUnit (conjUnit u):CM p a b)=bar p a b (liftUnit u:CM p a b) :=
  (conjugationInt (p:ℤ) a b u).symm

theorem posUnit_inverse {u : (CM p a b)ˣ} (h : Positive (u:CM p a b)) :
    Positive (↑u⁻¹:CM p a b) := by
  intro f
  let g := Units.map f.toMonoidHom u
  have inv : f (↑u⁻¹:CM p a b)=(f (u:CM p a b))⁻¹ := by
    change (↑g⁻¹:ℂ)=(↑g:ℂ)⁻¹
    exact Units.val_inv_eq_inv_val g
  rw [inv,Complex.inv_re]
  exact div_pos (h f) (Complex.normSq_pos.mpr (image_nonzero f u))

def positiveUnits (p : ℕ) (a b : ℤ) (R : Regular p a b) : Subgroup (Order p a b)ˣ where
  carrier := {x | conjUnit x=x ∧ Positive (liftUnit x:CM p a b)}
  one_mem' := ⟨map_one _,fun f=>by simp [liftUnit]⟩
  mul_mem' := by
    intro u v hu hv
    change conjUnit u=u ∧ Positive (liftUnit u:CM p a b) at hu
    change conjUnit v=v ∧ Positive (liftUnit v:CM p a b) at hv
    change conjUnit (u*v)=u*v ∧ Positive (liftUnit (u*v):CM p a b)
    refine ⟨by rw [map_mul,hu.1,hv.1],?_⟩
    rw [show (liftUnit (u*v):CM p a b)=(liftUnit u:CM p a b)*(liftUnit v:CM p a b) from map_mul _ _ _]
    apply positive_product R _ _ hu.2 hv.2
    · rw [←lifted_conjUnit,hu.1]
    · rw [←lifted_conjUnit,hv.1]
  inv_mem' := by
    intro u h
    change conjUnit u=u ∧ Positive (liftUnit u:CM p a b) at h
    change conjUnit u⁻¹=u⁻¹ ∧ Positive (liftUnit u⁻¹:CM p a b)
    exact ⟨by rw [map_inv,h.1],posUnit_inverse h.2⟩

abbrev Plus (R : Regular p a b) := positiveUnits p a b R

def normUnit (R : Regular p a b) : (Order p a b)ˣ →* Plus R where
  toFun u := by
    refine ⟨u*conjUnit u,?_⟩
    change conjUnit (u*conjUnit u)=u*conjUnit u ∧ Positive (liftUnit (u*conjUnit u):CM p a b)
    constructor
    · rw [map_mul,conjUnit_conjUnit,mul_comm]
    · have e : (liftUnit (u*conjUnit u):CM p a b)=scalarNorm (liftUnit u) := by
        change includeInt (p:ℤ) a b ((u:Order p a b)*(conjUnit u:Order p a b))=_
        rw [map_mul]
        change (liftUnit u:CM p a b)*(liftUnit (conjUnit u):CM p a b)=_
        rw [lifted_conjUnit]
        rfl
      exact e ▸ scalarNorm_pos R (liftUnit u)
  map_one' := by ext; simp
  map_mul' u v := by
    apply Subtype.ext
    change (u*v)*conjUnit (u*v)=(u*conjUnit u)*(v*conjUnit v)
    rw [map_mul]
    ac_rfl

theorem normUnit_value (R : Regular p a b) (u : (Order p a b)ˣ) :
    (liftUnit (normUnit R u : (Order p a b)ˣ):CM p a b)=scalarNorm (liftUnit u) := by
  change includeInt (p:ℤ) a b ((u:Order p a b)*(conjUnit u:Order p a b))=_
  rw [map_mul]
  change (liftUnit u:CM p a b)*(liftUnit (conjUnit u):CM p a b)=_
  rw [lifted_conjUnit]
  rfl

theorem principal_twist (u : (Order p a b)ˣ) (x : CM p a b) :
    principal ((liftUnit u:CM p a b)*x)=principal x := by
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact Submodule.mem_span_singleton.mpr ⟨(u:Order p a b),
      by change _ • x=_; rw [Algebra.smul_def]; rfl⟩
  · intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    apply Submodule.mem_span_singleton.mpr
    refine ⟨(↑u⁻¹:Order p a b),?_⟩
    rw [Algebra.smul_def]
    change (↑(liftUnit u)⁻¹:CM p a b)*((liftUnit u:CM p a b)*x)=x
    rw [←mul_assoc,(liftUnit u).inv_mul,one_mul]

def twist (R : Regular p a b) (u : Plus R) (I : Pairs p a b) : Pairs p a b := by
  let k := liftUnit (u:(Order p a b)ˣ)
  have h : conjUnit (u:(Order p a b)ˣ)=u ∧ Positive (k:CM p a b) := u.2
  have hr : bar p a b (k:CM p a b)=k := by rw [←lifted_conjUnit,h.1]
  refine ⟨⟨I.1.ideal,k*I.1.beta,?_,?_⟩,?_⟩
  · change bar p a b ((k:CM p a b)*(I.1.beta:CM p a b))=_
    rw [map_mul,hr,I.1.real]
    rfl
  · change I.1.ideal * conjugateLattice (p:ℤ) a b I.1.ideal =
      principal ((k:CM p a b)*(I.1.beta:CM p a b))
    rw [principal_twist,I.1.product]
    rfl
  · exact positive_product R hr I.1.real h.2 I.2

theorem twist_ideal (R : Regular p a b) (u : Plus R) (I : Pairs p a b) :
    (twist R u I).1.ideal=I.1.ideal := rfl

theorem twist_beta (R : Regular p a b) (u : Plus R) (I : Pairs p a b) :
    ((twist R u I).1.beta:CM p a b)=(liftUnit (u:(Order p a b)ˣ):CM p a b)*(I.1.beta:CM p a b) := rfl

theorem complex_real_mul (R : Regular p a b) (f : CM p a b →ₐ[ℚ]ℂ)
    (x y : CM p a b) (yr : bar p a b y=y) : (f (x*y)).re=(f x).re*(f y).re := by
  rw [map_mul,Complex.mul_re,real_image R yr f,mul_zero,sub_zero]

theorem alignSameIdeal (R : Regular p a b) (I J : Pairs p a b)
    (same : J.1.ideal=I.1.ideal) : ∃ u : Plus R,twist R u I=J := by
  have eq : principal (I.1.beta:CM p a b)=principal (J.1.beta:CM p a b) := by
    change Submodule.span (Order p a b) {(I.1.beta:CM p a b)}=
      Submodule.span (Order p a b) {(J.1.beta:CM p a b)}
    rw [←I.1.product,←J.1.product,same]
  have memJ : (J.1.beta:CM p a b)∈principal (I.1.beta:CM p a b) := by
    rw [eq]
    exact Submodule.subset_span (Set.mem_singleton _)
  have memI : (I.1.beta:CM p a b)∈principal (J.1.beta:CM p a b) := by
    rw [←eq]
    exact Submodule.subset_span (Set.mem_singleton _)
  obtain ⟨u,ue⟩ := Submodule.mem_span_singleton.mp memJ
  obtain ⟨v,ve⟩ := Submodule.mem_span_singleton.mp memI
  change u • (I.1.beta:CM p a b)=(J.1.beta:CM p a b) at ue
  change v • (J.1.beta:CM p a b)=(I.1.beta:CM p a b) at ve
  rw [Algebra.smul_def] at ue ve
  have mul : u*v=1 := by
    apply includeInjective (p:ℤ) a b
    change (includeInt (p:ℤ) a b) (u*v)=(includeInt (p:ℤ) a b) 1
    let x := (I.1.beta:CM p a b)
    apply ((I.1.beta).isUnit.mul_right_cancel)
    rw [map_mul,map_one,one_mul,mul_comm (includeInt (p:ℤ) a b u),mul_assoc]
    change (algebraMap (Order p a b) (CM p a b) v)*
      (algebraMap (Order p a b) (CM p a b) u*x)=x
    rw [ue,ve]
  let r : (Order p a b)ˣ := Units.mkOfMulEqOne u v mul
  have ec : (liftUnit r:CM p a b)*(I.1.beta:CM p a b)=(J.1.beta:CM p a b) := ue
  have hr : conjUnit r=r := by
    apply liftUnit_injective (p:=p) (a:=a) (b:=b)
    apply Units.ext
    rw [lifted_conjUnit]
    apply I.1.beta.isUnit.mul_right_cancel
    have e := congrArg (bar p a b) ec
    rw [map_mul,I.1.real,J.1.real,←ec] at e
    exact e
  have hp : Positive (liftUnit r:CM p a b) := by
    intro f
    have nn := J.2 f
    rw [←ec,complex_real_mul R f _ _ I.1.real] at nn
    exact pos_of_mul_pos_left nn (I.2 f).le
  refine ⟨⟨r,hr,hp⟩,?_⟩
  apply Subtype.ext
  cases I with
  | mk I ip =>
    cases J with
    | mk J jp =>
      cases I with
      | mk il ib ir ipr =>
        cases J with
        | mk jl jb jr jpr =>
          dsimp only at *
          subst jl
          have eb : liftUnit r*ib=jb := Units.ext ec
          subst jb
          rfl

end LPPPicardUnits

set_option linter.hashCommand false in
#print axioms LPPPicardUnits.alignSameIdeal
