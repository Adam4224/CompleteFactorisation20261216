module

public import LPPPicardUnits

@[expose] public section

/-! Astra 6.2. Exact fibres of the forgetful map from polarized Picard
classes to the represented ideal classes. Each fibre is the quotient
of totally positive real order units by relative norms of order units. -/
noncomputable section
namespace LPPPicardFibres
open LPPActualPicard LPPPicardUnits LPPIntegralClass LPPIntegralNormUnits
open LPPPolarizedInvolution LPPWeilFieldModel
set_option maxHeartbeats 4200000
set_option maxRecDepth 11000

variable {p : ℕ} {a b : ℤ}

def unitRel (R : Regular p a b) (u v : Plus R) : Prop :=
  ∃ c : (Order p a b)ˣ, normUnit R c*u=v

def unitSetoid (R : Regular p a b) : Setoid (Plus R) where
  r := unitRel R
  iseqv := by
    constructor
    · intro u
      exact ⟨1,by rw [map_one,one_mul]⟩
    · rintro u v ⟨c,e⟩
      refine ⟨c⁻¹,?_⟩
      rw [←e,←mul_assoc,←map_mul]
      simp
    · rintro u v w ⟨c,ec⟩ ⟨d,ed⟩
      exact ⟨d*c,by rw [map_mul,mul_assoc,ec,ed]⟩

abbrev UnitQuotient (R : Regular p a b) := Quotient (unitSetoid R)

theorem liftOfDilationIdentity (I : Pairs p a b) (c : (CM p a b)ˣ)
    (he : dilation c I.1.ideal=I.1.ideal) : ∃u : (Order p a b)ˣ,liftUnit u=c := by
  have forward (x : CM p a b) (hx : x∈I.1.ideal) : (c:CM p a b)*x∈I.1.ideal :=
    he ▸ (dilation_mem c I.1.ideal _).mpr ⟨x,hx,rfl⟩
  have backward (y : CM p a b) (hy : y∈I.1.ideal) : (↑c⁻¹:CM p a b)*y∈I.1.ideal := by
    obtain ⟨x,hx,hxy⟩ := (dilation_mem c I.1.ideal _).mp (he.symm ▸ hy)
    rw [←hxy,←mul_assoc,c.inv_mul,one_mul]
    exact hx
  obtain ⟨r,hr⟩ := coefficientInOrder I.1 c forward
  obtain ⟨s,hs⟩ := coefficientInOrder I.1 (↑c⁻¹:CM p a b) backward
  have mul : r*s=1 := by
    apply includeInjective (p:ℤ) a b
    rw [map_mul,hr,hs,c.mul_inv,map_one]
  exact ⟨Units.mkOfMulEqOne r s mul,Units.ext hr⟩

theorem dilation_liftUnit (u : (Order p a b)ˣ) (I : RSpace p a b) :
    dilation (liftUnit u) I=I := by
  ext y
  rw [dilation_mem]
  constructor
  · rintro ⟨x,hx,rfl⟩
    change (algebraMap (Order p a b) (CM p a b) (u:Order p a b))*x∈I
    rw [←Algebra.smul_def]
    exact I.smul_mem _ hx
  · intro hy
    let c := liftUnit u
    refine ⟨(↑c⁻¹:CM p a b)*y,?_,?_⟩
    · change (algebraMap (Order p a b) (CM p a b) (↑u⁻¹:Order p a b))*y∈I
      rw [←Algebra.smul_def]
      exact I.smul_mem _ hy
    · change (c:CM p a b)*((↑c⁻¹:CM p a b)*y)=y
      rw [←mul_assoc,c.mul_inv,one_mul]

theorem twist_scaled_iff (R : Regular p a b) (I : Pairs p a b) (u v : Plus R) :
    Scaled (twist R u I).1 (twist R v I).1 ↔ unitRel R u v := by
  constructor
  · rintro ⟨c,h,e⟩
    have fixed : dilation c I.1.ideal=I.1.ideal := by
      ext y
      exact (dilation_mem c _ _).trans (h _).symm
    obtain ⟨r,rEq⟩ := liftOfDilationIdentity I c fixed
    refine ⟨r,?_⟩
    apply Subtype.ext
    apply liftUnit_injective
    apply Units.ext
    apply I.1.beta.isUnit.mul_right_cancel
    rw [twist_beta,twist_beta] at e
    change (liftUnit ((normUnit R r:(Order p a b)ˣ)*(u:(Order p a b)ˣ)):CM p a b)*
      (I.1.beta:CM p a b)=(liftUnit (v:(Order p a b)ˣ):CM p a b)*(I.1.beta:CM p a b)
    have m : (liftUnit ((normUnit R r:(Order p a b)ˣ)*(u:(Order p a b)ˣ)):CM p a b)=
        (liftUnit (normUnit R r:(Order p a b)ˣ):CM p a b)*(liftUnit (u:(Order p a b)ˣ):CM p a b) :=
      map_mul _ _ _
    rw [m,normUnit_value,rEq,mul_assoc]
    exact e
  · rintro ⟨r,h⟩
    refine ⟨liftUnit r,?_,?_⟩
    · intro y
      change y∈I.1.ideal ↔ _
      rw [←dilation_liftUnit r I.1.ideal]
      exact dilation_mem _ _ _
    · rw [twist_beta,twist_beta,←mul_assoc]
      change (scalarNorm (liftUnit r):CM p a b)*(liftUnit (u:(Order p a b)ˣ):CM p a b)*
        (I.1.beta:CM p a b)=(liftUnit (v:(Order p a b)ˣ):CM p a b)*(I.1.beta:CM p a b)
      rw [←normUnit_value R]
      have e := congrArg (fun x : Plus R => (liftUnit (x:(Order p a b)ˣ):CM p a b)) h
      change (liftUnit ((normUnit R r:(Order p a b)ˣ)*(u:(Order p a b)ˣ)):CM p a b)=
        (liftUnit (v:(Order p a b)ˣ):CM p a b) at e
      have m : (liftUnit ((normUnit R r:(Order p a b)ˣ)*(u:(Order p a b)ˣ)):CM p a b)=
          (liftUnit (normUnit R r:(Order p a b)ˣ):CM p a b)*(liftUnit (u:(Order p a b)ˣ):CM p a b) :=
        map_mul _ _ _
      rw [m] at e
      rw [e]

abbrev Fibre (R : Regular p a b) (c : NormPrincipalClasses p a b) :=
  {I : PicStar R // forget R I=c}

def classOf (I : Pairs p a b) : NormPrincipalClasses p a b := Quotient.mk _ I

def twistFibreRep (R : Regular p a b) (I : Pairs p a b) (u : Plus R) :
    Fibre R (classOf I) :=
  ⟨Quotient.mk _ (twist R u I),
    @Quotient.sound _ (idealSetoid p a b) _ _ ⟨1,(dilation_one _).symm⟩⟩

def twistFibre (R : Regular p a b) (I : Pairs p a b) : UnitQuotient R → Fibre R (classOf I) :=
  Quotient.lift (twistFibreRep R I) fun u v h =>
    Subtype.ext (@Quotient.sound _ (pairSetoid R) _ _ ((twist_scaled_iff R I u v).mpr h))

theorem twistFibre_injective (R : Regular p a b) (I : Pairs p a b) :
    Function.Injective (twistFibre R I) := by
  intro u v
  refine Quotient.inductionOn₂ u v ?_
  intro u v e
  have ep : Quotient.mk (pairSetoid R) (twist R u I)=Quotient.mk (pairSetoid R) (twist R v I) :=
    congrArg Subtype.val e
  exact @Quotient.sound _ (unitSetoid R) _ _
    ((twist_scaled_iff R I u v).mp (@Quotient.exact _ (pairSetoid R) _ _ ep))

theorem twistFibre_surjective (R : Regular p a b) (I : Pairs p a b) :
    Function.Surjective (twistFibre R I) := by
  rintro ⟨q,eq⟩
  induction q using Quotient.inductionOn with
  | _ J =>
    have e : Quotient.mk (idealSetoid p a b) J=Quotient.mk (idealSetoid p a b) I := eq
    obtain ⟨c,h⟩ := @Quotient.exact _ (idealSetoid p a b) _ _ e
    let J' := dilate R c J
    have same : J'.1.ideal=I.1.ideal := h.symm
    obtain ⟨u,hu⟩ := alignSameIdeal R I J' same
    refine ⟨Quotient.mk _ u,Subtype.ext ?_⟩
    change Quotient.mk (pairSetoid R) (twist R u I)=Quotient.mk (pairSetoid R) J
    rw [hu]
    exact (@Quotient.sound _ (pairSetoid R) _ _ (dilate_scaled R c J)).symm

def fibreAtRepresentative (R : Regular p a b) (I : Pairs p a b) :
    UnitQuotient R ≃ Fibre R (classOf I) :=
  Equiv.ofBijective _ ⟨twistFibre_injective R I,twistFibre_surjective R I⟩

def fibreEquiv (R : Regular p a b) (c : NormPrincipalClasses p a b) :
    Fibre R c ≃ UnitQuotient R := by
  apply Classical.choice
  refine Quotient.inductionOn c ?_
  intro I
  exact ⟨(fibreAtRepresentative R I).symm⟩

def totalEquiv (R : Regular p a b) :
    PicStar R ≃ NormPrincipalClasses p a b × UnitQuotient R := by
  let partition : PicStar R ≃ Σ c, Fibre R c :=
    ⟨fun x=>⟨forget R x,⟨x,rfl⟩⟩,fun c=>c.2.1,fun _=>rfl,
      by rintro ⟨c,⟨x,h⟩⟩; subst c; rfl⟩
  exact partition.trans ((Equiv.sigmaCongrRight (fibreEquiv R)).trans (Equiv.sigmaEquivProd _ _))

theorem exact_cardinality (R : Regular p a b) [Finite (NormPrincipalClasses p a b)]
    [Finite (UnitQuotient R)] :
    Finite (PicStar R) ∧
    Nat.card (PicStar R)=Nat.card (NormPrincipalClasses p a b)*Nat.card (UnitQuotient R) := by
  classical
  letI : Fintype (NormPrincipalClasses p a b) := Fintype.ofFinite _
  letI : Fintype (UnitQuotient R) := Fintype.ofFinite _
  letI : Fintype (PicStar R) := Fintype.ofEquiv _ (totalEquiv R).symm
  exact ⟨inferInstance,by
    simp only [Nat.card_eq_fintype_card,←Fintype.card_prod]
    exact Fintype.card_congr (totalEquiv R)⟩

end LPPPicardFibres

set_option linter.hashCommand false in
#print axioms LPPPicardFibres.exact_cardinality
