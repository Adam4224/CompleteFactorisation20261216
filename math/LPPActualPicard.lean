module

public import LPPPrincipalLattice
public import LPPIntegralAutomorphisms

@[expose] public section

/-! Astra 6.2. The Picard pairs in LPP II §6 are actual invertible
lattices and totally positive generators in the explicit quartic
order. Their scalar relation is the established polarized isometry
relation on the same integral Frobenius modules. -/
noncomputable section
namespace LPPActualPicard
open LPPIntegralClass LPPWeilBox LPPWeilFieldModel LPPTraceDualLattice
open LPPPolarizedInvolution LPPDeligneTraceForm LPPPrincipalLattice
open scoped Polynomial ComplexConjugate Pointwise
set_option maxHeartbeats 4000000
set_option maxRecDepth 11000

variable {p : ℕ} {a b : ℤ}

structure Regular (p : ℕ) (a b : ℤ) : Prop where
  large : 8100≤p
  box : InBox p a b
  regular : ¬∃ d : ℤ,d^2=deltaOne a b

abbrev bar (p : ℕ) (a b : ℤ) := conjugation (p:ℤ) a b
abbrev RSpace (p : ℕ) (a b : ℤ) := Submodule (Order p a b) (CM p a b)

def Positive (x : CM p a b) : Prop :=
  ∀ f : CM p a b →ₐ[ℚ] ℂ, 0<(f x).re

abbrev Pairs (p : ℕ) (a b : ℤ) := {I : Lattice p a b // Positive (I.beta:CM p a b)}

theorem embedding_conjugate (R : Regular p a b) (f : CM p a b→ₐ[ℚ]ℂ) (x : CM p a b) :
    f (bar p a b x)=conj (f x) := by
  let e := quarticEquiv R.large R.box R.regular
  let g := f.comp e.toAlgHom
  have h := embedConj R.large R.box R.regular g (e.symm x)
  change f (e (e.symm (bar p a b (e (e.symm x)))))=conj (f (e (e.symm x))) at h
  simpa only [AlgEquiv.apply_symm_apply] using h

theorem real_image (R : Regular p a b) {x : CM p a b} (hx : bar p a b x=x)
    (f : CM p a b →ₐ[ℚ]ℂ) : (f x).im=0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [←embedding_conjugate R f x,hx]

theorem image_nonzero (f : CM p a b →ₐ[ℚ] ℂ) (x : (CM p a b)ˣ) :
    f (x:CM p a b)≠0 := (Units.map f.toMonoidHom x).ne_zero

theorem positive_product (R : Regular p a b) {x y : CM p a b}
    (hx : bar p a b x=x) (hy : bar p a b y=y) (px : Positive x) (py : Positive y) :
    Positive (x*y) := by
  intro f
  rw [map_mul,Complex.mul_re,real_image R hx f,real_image R hy f,zero_mul,sub_zero]
  exact mul_pos (px f) (py f)

def scalarNorm (c : (CM p a b)ˣ) : (CM p a b)ˣ := c*Units.map (bar p a b).toRingHom c

theorem scalarNorm_real (c : (CM p a b)ˣ) :
    bar p a b (↑(scalarNorm c):CM p a b)=scalarNorm c := by
  change bar p a b ((c:CM p a b)*bar p a b c)=(c:CM p a b)*bar p a b c
  rw [map_mul,conjugationInvolutive,mul_comm]

theorem scalarNorm_pos (R : Regular p a b) (c : (CM p a b)ˣ) :
    Positive (↑(scalarNorm c):CM p a b) := by
  intro f
  change 0<(f ((c:CM p a b)*bar p a b c)).re
  rw [map_mul,embedding_conjugate R]
  have h := Complex.normSq_pos.mpr (image_nonzero f c)
  simpa only [Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.normSq_apply,mul_neg,sub_neg_eq_add] using h

def principal (x : CM p a b) : RSpace p a b := Submodule.span (Order p a b) {x}

def dilation (c : (CM p a b)ˣ) (I : RSpace p a b) : RSpace p a b := principal c*I

theorem dilation_mem (c : (CM p a b)ˣ) (I : RSpace p a b) (y : CM p a b) :
    y∈dilation c I ↔ ∃ x∈I,(c:CM p a b)*x=y :=
  Submodule.mem_span_singleton_mul

theorem dilation_conjugate (c : (CM p a b)ˣ) (I : RSpace p a b) :
    conjugateLattice (p:ℤ) a b (dilation c I)=
      dilation (Units.map (bar p a b).toRingHom c) (conjugateLattice (p:ℤ) a b I) := by
  ext y
  rw [memConjugate,dilation_mem,dilation_mem]
  have inv (x : CM p a b) : bar p a b (bar p a b x)=x := conjugationInvolutive (p:ℤ) a b x
  constructor
  · rintro ⟨x,hx,e⟩
    refine ⟨bar p a b x,?_,?_⟩
    · rw [memConjugate,conjugationInvolutive]
      exact hx
    · change bar p a b (c:CM p a b)*bar p a b x=y
      have e' := congrArg (bar p a b) e
      change bar p a b ((c:CM p a b)*x)=bar p a b (bar p a b y) at e'
      simpa only [map_mul,inv] using e'
  · rintro ⟨x,hx,e⟩
    refine ⟨bar p a b x,(memConjugate _ _ _ _ _).mp hx,?_⟩
    change bar p a b (c:CM p a b)*x=y at e
    have e' := congrArg (bar p a b) e
    change bar p a b (bar p a b (c:CM p a b)*x)=bar p a b y at e'
    simpa only [map_mul,inv] using e'

theorem principal_mul (x y : CM p a b) : principal x*principal y=principal (x*y) := by
  simp [principal,Submodule.span_mul_span]

def dilate (R : Regular p a b) (c : (CM p a b)ˣ) (I : Pairs p a b) :
    Pairs p a b := by
  let rho := scalarNorm c
  refine ⟨⟨dilation c I.1.ideal,rho*I.1.beta,?_,?_⟩,?_⟩
  · change bar p a b ((rho:CM p a b)*(I.1.beta:CM p a b))=(rho:CM p a b)*(I.1.beta:CM p a b)
    rw [map_mul,scalarNorm_real,I.1.real]
  · rw [dilation_conjugate,dilation,dilation]
    change (principal (c:CM p a b)*I.1.ideal)*
      (principal (bar p a b c)*conjugateLattice (p:ℤ) a b I.1.ideal)=_
    calc
      _ = (principal (c:CM p a b)*principal (bar p a b c))*
          (I.1.ideal*conjugateLattice (p:ℤ) a b I.1.ideal) := by ac_rfl
      _ = _ := by rw [I.1.product,principal_mul]; exact principal_mul _ _
  · exact positive_product R (scalarNorm_real c) I.1.real (scalarNorm_pos R c) I.2

theorem dilate_scaled (R : Regular p a b) (c : (CM p a b)ˣ) (I : Pairs p a b) :
    Scaled I.1 (dilate R c I).1 := ⟨c,dilation_mem c I.1.ideal,rfl⟩

def Underlying (I J : Pairs p a b) : Prop :=
  ∃ c: (CM p a b)ˣ, J.1.ideal=dilation c I.1.ideal

theorem underlying_refl (I : Pairs p a b) : Underlying I I := by
  refine ⟨1,?_⟩
  ext y
  rw [dilation_mem]
  simp

theorem dilation_comp (c e : (CM p a b)ˣ) (I : RSpace p a b) :
    dilation c (dilation e I)=dilation (c*e) I := by
  unfold dilation
  rw [←mul_assoc,principal_mul,Units.val_mul]

theorem dilation_one (I : RSpace p a b) : dilation 1 I=I := by
  ext y
  rw [dilation_mem]
  simp

theorem underlying_symm {I J : Pairs p a b} (h : Underlying I J) : Underlying J I := by
  obtain ⟨c,he⟩ := h
  refine ⟨c⁻¹,?_⟩
  have e : c⁻¹*c=1 := by simp
  rw [he,dilation_comp,e,dilation_one]

theorem underlying_trans {I J K : Pairs p a b} (h : Underlying I J) (i : Underlying J K) :
    Underlying I K := by
  obtain ⟨c,he⟩ := h
  obtain ⟨e,ee⟩ := i
  exact ⟨e*c,by rw [ee,he,dilation_comp]⟩

theorem scaled_underlying {I J : Pairs p a b} (h : Scaled I.1 J.1) : Underlying I J := by
  obtain ⟨c,h,_⟩ := h
  refine ⟨c,?_⟩
  ext y
  exact (h y).trans (dilation_mem _ _ _).symm

theorem scaled_refl (I : Pairs p a b) : Scaled I.1 I.1 := by
  refine ⟨1,?_ ,by simp⟩
  intro y
  simp

theorem scaled_symm (R : Regular p a b) {I J : Pairs p a b} (h:Scaled I.1 J.1) : Scaled J.1 I.1 := by
  have e := (isometry_iff_scale R.large R.box R.regular I.1 J.1).mpr h
  apply (isometry_iff_scale R.large R.box R.regular J.1 I.1).mp
  obtain ⟨e,ef,ep⟩ := e
  refine ⟨e.symm,?_,?_⟩
  · intro x
    apply e.injective
    rw [LinearEquiv.apply_symm_apply,ef,LinearEquiv.apply_symm_apply]
  · intro x y
    simpa only [LinearEquiv.apply_symm_apply] using (ep (e.symm x) (e.symm y)).symm

theorem scaled_trans (R : Regular p a b) {I J K : Pairs p a b}
    (h:Scaled I.1 J.1) (i:Scaled J.1 K.1) : Scaled I.1 K.1 := by
  obtain ⟨e,ef,ep⟩ := (isometry_iff_scale R.large R.box R.regular I.1 J.1).mpr h
  obtain ⟨f,ff,fp⟩ := (isometry_iff_scale R.large R.box R.regular J.1 K.1).mpr i
  apply (isometry_iff_scale R.large R.box R.regular I.1 K.1).mp
  refine ⟨e.trans f,?_,?_⟩
  · intro x
    simp only [LinearEquiv.trans_apply,ef,ff]
  · intro x y
    simp only [LinearEquiv.trans_apply,fp,ep]

def pairSetoid (R : Regular p a b) : Setoid (Pairs p a b) where
  r I J := Scaled I.1 J.1
  iseqv := ⟨scaled_refl,scaled_symm R,scaled_trans R⟩

def idealSetoid (p : ℕ) (a b : ℤ) : Setoid (Pairs p a b) where
  r := Underlying
  iseqv := ⟨underlying_refl,underlying_symm,underlying_trans⟩

abbrev PicStar (R : Regular p a b) := Quotient (pairSetoid R)
abbrev NormPrincipalClasses (p : ℕ) (a b : ℤ) := Quotient (idealSetoid p a b)

def forget (R : Regular p a b) : PicStar R → NormPrincipalClasses p a b :=
  Quotient.lift (fun I=>Quotient.mk (idealSetoid p a b) I)
    (fun _ _ h=>@Quotient.sound _ (idealSetoid p a b) _ _ (scaled_underlying h))

theorem forget_surjective (R : Regular p a b) : Function.Surjective (forget R) := by
  intro c
  refine Quotient.inductionOn c ?_
  intro I
  exact ⟨Quotient.mk _ I,rfl⟩

theorem actual_isomorphic (R : Regular p a b) (I J : Pairs p a b) :
    Quotient.mk (pairSetoid R) I=Quotient.mk (pairSetoid R) J ↔ IntegralIso I.1 J.1 :=
  (@Quotient.eq' _ (pairSetoid R) I J).trans
    (isometry_iff_scale R.large R.box R.regular I.1 J.1).symm

end LPPActualPicard

set_option linter.hashCommand false in
#print axioms LPPActualPicard.actual_isomorphic
set_option linter.hashCommand false in
#print axioms LPPActualPicard.forget_surjective
