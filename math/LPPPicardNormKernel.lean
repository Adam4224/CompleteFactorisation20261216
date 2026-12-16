module

public import LPPPicardFibres

@[expose] public section

/-! Astra 6.2. Identify the base of the polarized Picard fibration
with precisely the classes of invertible fractional lattices whose
relative product has a totally positive principal generator. -/
noncomputable section
namespace LPPPicardNormKernel
open LPPActualPicard LPPPicardFibres LPPIntegralClass
open LPPPolarizedInvolution
set_option maxHeartbeats 4000000
set_option maxRecDepth 11000

variable {p : ℕ} {a b : ℤ}

abbrev Ideals (p : ℕ) (a b : ℤ) := (RSpace p a b)ˣ

theorem principal_one : principal (1:CM p a b)=(1:RSpace p a b) := Submodule.one_eq_span.symm

def principalIdeal (c : (CM p a b)ˣ) : Ideals p a b :=
  Units.mkOfMulEqOne (principal (c:CM p a b)) (principal (↑c⁻¹:CM p a b))
    (by rw [principal_mul,c.mul_inv,principal_one])

def underlyingIdeal (I : Pairs p a b) : Ideals p a b := by
  let S := I.1.ideal
  let T := conjugateLattice (p:ℤ) a b S
  have h : S*T=(principalIdeal I.1.beta:RSpace p a b) := I.1.product
  exact (isUnit_of_mul_isUnit_left (h.symm ▸ (principalIdeal I.1.beta).isUnit)).unit

theorem underlyingIdeal_val (I : Pairs p a b) :
    (underlyingIdeal I:RSpace p a b)=I.1.ideal := IsUnit.unit_spec _

def Equivalent (A B : Ideals p a b) : Prop :=
  ∃ c : (CM p a b)ˣ,(B:RSpace p a b)=dilation c (A:RSpace p a b)

def idealClassesSetoid (p : ℕ) (a b : ℤ) : Setoid (Ideals p a b) where
  r := Equivalent
  iseqv := by
    constructor
    · intro I
      exact ⟨1,(dilation_one _).symm⟩
    · rintro I J ⟨c,e⟩
      refine ⟨c⁻¹,?_⟩
      have cancel : c⁻¹*c=1 := by simp
      rw [e,dilation_comp,cancel,dilation_one]
    · rintro I J K ⟨c,e⟩ ⟨d,f⟩
      exact ⟨d*c,by rw [f,e,dilation_comp]⟩

abbrev IdealClasses (p : ℕ) (a b : ℤ) := Quotient (idealClassesSetoid p a b)

def PrincipalNorm (S : Ideals p a b) : Prop :=
  ∃ β : (CM p a b)ˣ, bar p a b (β:CM p a b)=β ∧ Positive (β:CM p a b) ∧
    (S:RSpace p a b)*conjugateLattice (p:ℤ) a b (S:RSpace p a b)=principal (β:CM p a b)

def pairOf {S : Ideals p a b} (h : PrincipalNorm S) : Pairs p a b :=
  ⟨⟨(S:RSpace p a b),h.choose,h.choose_spec.1,h.choose_spec.2.2⟩,h.choose_spec.2.1⟩

theorem pairOf_ideal {S : Ideals p a b} (h : PrincipalNorm S) :
    (pairOf h).1.ideal=(S:RSpace p a b) := rfl

theorem principal_norm_pair (I : Pairs p a b) : PrincipalNorm (underlyingIdeal I) := by
  unfold PrincipalNorm
  have h := I.1.product
  rw [underlyingIdeal_val]
  exact ⟨I.1.beta,I.1.real,I.2,h⟩

theorem principal_norm_transport (R : Regular p a b) {S T : Ideals p a b}
    (h : Equivalent S T) (hp : PrincipalNorm S) : PrincipalNorm T := by
  obtain ⟨c,he⟩ := h
  let J := dilate R c (pairOf hp)
  have same : (T:RSpace p a b)=J.1.ideal := he
  refine ⟨J.1.beta,J.1.real,J.2,?_⟩
  rw [same]
  exact J.1.product

def normPrincipal (R : Regular p a b) : IdealClasses p a b → Prop :=
  Quotient.lift PrincipalNorm fun _ _ h=>propext
    ⟨principal_norm_transport R h,
      principal_norm_transport R ((idealClassesSetoid p a b).iseqv.symm h)⟩

abbrev RelativeKernel (R : Regular p a b) := {C : IdealClasses p a b // normPrincipal R C}

def toKernelRep (R : Regular p a b) (I : Pairs p a b) : RelativeKernel R :=
  ⟨Quotient.mk _ (underlyingIdeal I),principal_norm_pair I⟩

def toKernel (R : Regular p a b) : NormPrincipalClasses p a b → RelativeKernel R :=
  Quotient.lift (toKernelRep R) fun I J h => by
    apply Subtype.ext
    apply Quotient.sound
    obtain ⟨c,e⟩ := h
    change Equivalent (underlyingIdeal I) (underlyingIdeal J)
    refine ⟨c,?_⟩
    rw [underlyingIdeal_val,underlyingIdeal_val]
    exact e

theorem toKernel_injective (R : Regular p a b) : Function.Injective (toKernel R) := by
  intro I J
  refine Quotient.inductionOn₂ I J ?_
  intro I J e
  have eq : Quotient.mk (idealClassesSetoid p a b) (underlyingIdeal I)=
      Quotient.mk (idealClassesSetoid p a b) (underlyingIdeal J) := congrArg Subtype.val e
  obtain ⟨c,ec⟩ := @Quotient.exact _ (idealClassesSetoid p a b) _ _ eq
  apply Quotient.sound
  change Underlying I J
  refine ⟨c,?_⟩
  rwa [underlyingIdeal_val,underlyingIdeal_val] at ec

theorem toKernel_surjective (R : Regular p a b) : Function.Surjective (toKernel R) := by
  rintro ⟨C,h⟩
  induction C using Quotient.inductionOn with
  | _ S =>
    change PrincipalNorm S at h
    let I := pairOf h
    refine ⟨Quotient.mk _ I,Subtype.ext ?_⟩
    change Quotient.mk (idealClassesSetoid p a b) (underlyingIdeal I)=Quotient.mk (idealClassesSetoid p a b) S
    have eq : underlyingIdeal I=S := Units.ext (underlyingIdeal_val I)
    rw [eq]

def relativeKernelEquiv (R : Regular p a b) :
    NormPrincipalClasses p a b ≃ RelativeKernel R :=
  Equiv.ofBijective _ ⟨toKernel_injective R,toKernel_surjective R⟩

def fullPicture (R : Regular p a b) :
    PicStar R ≃ RelativeKernel R × UnitQuotient R :=
  (totalEquiv R).trans (Equiv.prodCongr (relativeKernelEquiv R) (Equiv.refl _))

end LPPPicardNormKernel

set_option linter.hashCommand false in
#print axioms LPPPicardNormKernel.relativeKernelEquiv
set_option linter.hashCommand false in
#print axioms LPPPicardNormKernel.fullPicture
