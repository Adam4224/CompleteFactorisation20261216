module

public import LPPIntegralPolarization
public import LPPDeligneFrobenius

@[expose] public section

/-! Astra 6.2. Integral Frobenius and pairing isometries of the actual
polarized ideal lattices are exactly the Picard scaling relation. -/
noncomputable section
namespace LPPIntegralClass
open Polynomial LPPWeilBox LPPWeilFieldModel LPPTraceDualLattice LPPIntegralFrobenius
open LPPPolarizedInvolution LPPPolarizedUniqueness LPPDeligneTraceForm LPPDeligneFrobenius
open LPPIntegralPolarization LPPInvertibleLattice LPPIntegralTrace
open scoped Polynomial nonZeroDivisors
set_option maxHeartbeats 4000000
set_option maxRecDepth 11000

abbrev Order (p : ℕ) (a b : ℤ) := FullOrder (p:ℤ) a b
abbrev CM (p : ℕ) (a b : ℤ) := RationalOrder (p:ℤ) a b

/-- The ideal data of the Picard relation, with positivity left as a separate
restriction on the real generator. -/
structure Lattice (p : ℕ) (a b : ℤ) where
  ideal : Submodule (Order p a b) (CM p a b)
  beta : (CM p a b)ˣ
  real : conjugation (p:ℤ) a b (beta:CM p a b)=beta
  product : ideal*conjugateLattice (p:ℤ) a b ideal =
    Submodule.span (Order p a b) ({(beta:CM p a b)} : Set (CM p a b))

variable {p : ℕ} {a b : ℤ}

def IntegralIso (I J : Lattice p a b) : Prop :=
  ∃ e : I.ideal≃ₗ[ℤ]J.ideal,
    (∀ x, e (frobeniusI p a b I.ideal x)=frobeniusI p a b J.ideal (e x)) ∧
    (∀ x y : I.ideal,lambdaTrace (p:ℤ) a b J.beta (e x:CM p a b) (e y:CM p a b)=
      lambdaTrace (p:ℤ) a b I.beta (x:CM p a b) (y:CM p a b))

def Scaled (I J : Lattice p a b) : Prop :=
  ∃ c : (CM p a b)ˣ,
    (∀ y : CM p a b,y∈J.ideal ↔ ∃ x∈I.ideal,(c:CM p a b)*x=y) ∧
    (c:CM p a b)*conjugation (p:ℤ) a b (c:CM p a b)*(I.beta:CM p a b)=J.beta

private theorem onIdeal {V : Type*} [AddCommGroup V] [Module ℚ V]
    (large : 8100≤p) (box : InBox p a b) (r1 : ¬∃d : ℤ,d^2=deltaOne a b)
    (I : Lattice p a b) (f g : CM p a b→ₗ[ℚ]V)
    (eq : ∀ x : I.ideal, f (x:CM p a b)=g (x:CM p a b)) :
    ∀ x,f x=g x := by
  let i := inclusionZ p a b I.ideal
  haveI : IsLocalizedModule ℤ⁰ i := latticeLocalization large box r1 I.ideal I.beta I.product
  intro z
  obtain ⟨⟨x,s⟩,e⟩ := IsLocalizedModule.surj ℤ⁰ i z
  have h : (s:ℤ) • z=(x:CM p a b) := e
  let q : ℚ := ((s:ℤ):ℚ)
  have q0 : q≠0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero s.2)
  have sm : q • z=(x:CM p a b) := by
    change ((s:ℤ):ℚ) • z=_
    exact (algebraMap_smul ℚ (s:ℤ) z).trans h
  apply smul_right_injective V q0
  change q • f z = q • g z
  calc
    q • f z = f (q • z) := (f.map_smul q z).symm
    _ = g (q • z) := by rw [sm,eq x]
    _ = q • g z := g.map_smul q z

private theorem extension (large : 8100≤p) (box : InBox p a b)
    (r1 : ¬∃d : ℤ,d^2=deltaOne a b) (I J : Lattice p a b)
    (e : I.ideal≃ₗ[ℤ]J.ideal) :
    ∃ E : CM p a b→ₗ[ℚ]CM p a b,∀ x : I.ideal,E (x:CM p a b)=(e x:CM p a b) := by
  let i := inclusionZ p a b I.ideal
  let j := inclusionZ p a b J.ideal
  haveI : IsLocalizedModule ℤ⁰ i := latticeLocalization large box r1 I.ideal I.beta I.product
  have idFL := isLocalizedModule_id ℤ⁰ (CM p a b) ℚ
  have units : ∀ s : ℤ⁰,IsUnit (algebraMap ℤ (Module.End ℤ (CM p a b)) s) := idFL.map_units
  let E := IsLocalizedModule.lift ℤ⁰ i (j.comp e.toLinearMap) units
  refine ⟨E.extendScalarsOfIsLocalization ℤ⁰ ℚ,?_⟩
  intro x
  change E (i x)=(j.comp e.toLinearMap) x
  exact IsLocalizedModule.lift_apply ℤ⁰ i (j.comp e.toLinearMap) units x

private theorem coeF (I : Lattice p a b) (x : I.ideal) :
    (frobeniusI p a b I.ideal x : CM p a b)=rationalRoot p a b*(x:CM p a b) := by
  change (unitRoot (p:ℤ) a b) • (x:CM p a b) = _
  rw [Algebra.smul_def]
  rfl

private theorem skewLambda (I : Lattice p a b) (x y : CM p a b) :
    lambdaTrace (p:ℤ) a b I.beta x y= -lambdaTrace (p:ℤ) a b I.beta y x := by
  exact skew (p:ℤ) a b I.beta I.real y x

theorem scaleActionOfIsometry (large : 8100≤p) (box : InBox p a b)
    (r1 : ¬∃d : ℤ,d^2=deltaOne a b) (I J : Lattice p a b)
    (e : I.ideal≃ₗ[ℤ]J.ideal)
    (commute : ∀ x,e (frobeniusI p a b I.ideal x)=frobeniusI p a b J.ideal (e x))
    (isom : ∀ x y : I.ideal,lambdaTrace (p:ℤ) a b J.beta (e x:CM p a b) (e y:CM p a b)=
      lambdaTrace (p:ℤ) a b I.beta (x:CM p a b) (y:CM p a b)) :
    ∃ c : (CM p a b)ˣ,
      (∀x : I.ideal,(e x:CM p a b)=(c:CM p a b)*(x:CM p a b)) ∧
      (∀ y : CM p a b,y∈J.ideal ↔ ∃ x∈I.ideal,(c:CM p a b)*x=y) ∧
      (c:CM p a b)*conjugation (p:ℤ) a b (c:CM p a b)*(I.beta:CM p a b)=J.beta := by
  obtain ⟨E,Eeq⟩ := extension large box r1 I J e
  let left : CM p a b→ₗ[ℚ]CM p a b := LinearMap.mulLeft ℚ (rationalRoot p a b)
  have hmul : ∀ z,E (rationalRoot p a b*z)=rationalRoot p a b*E z :=
    onIdeal large box r1 I (E.comp left) (left.comp E) (by
      intro x
      change E (rationalRoot p a b*(x:CM p a b))=rationalRoot p a b*E (x:CM p a b)
      rw [←coeF I x, Eeq, Eeq, commute, coeF J])
  let c := E 1
  have emul (x : CM p a b) : E x=c*x :=
    (frobeniusCentralizer large box r1 E hmul x).trans (mul_comm _ _)
  have oneSide (t : I.ideal) (s : CM p a b) :
      lambdaTrace (p:ℤ) a b J.beta (E (t:CM p a b)) (E s)=
        lambdaTrace (p:ℤ) a b I.beta (t:CM p a b) s := by
    have eq := onIdeal large box r1 I
      ((lambdaQ (p:ℤ) a b J.beta (E (t:CM p a b))).comp E)
      (lambdaQ (p:ℤ) a b I.beta (t:CM p a b)) (by
        intro x
        rw [LinearMap.comp_apply,lambdaQExact,lambdaQExact,Eeq,Eeq]
        exact isom t x) s
    rwa [LinearMap.comp_apply,lambdaQExact,lambdaQExact] at eq
  have twoSide (t s : CM p a b) :
      lambdaTrace (p:ℤ) a b J.beta (E t) (E s)=
        lambdaTrace (p:ℤ) a b I.beta t s := by
    have eq := onIdeal large box r1 I
      ((lambdaQ (p:ℤ) a b J.beta (E t)).comp E)
      (lambdaQ (p:ℤ) a b I.beta t) (by
        intro x
        rw [LinearMap.comp_apply,lambdaQExact,lambdaQExact,
          skewLambda J (E t) (E (x:CM p a b)),
          skewLambda I t (x:CM p a b),oneSide x t]) s
    rwa [LinearMap.comp_apply,lambdaQExact,lambdaQExact] at eq
  have scale : c*conjugation (p:ℤ) a b c*(I.beta:CM p a b)=J.beta :=
    (isometryScaling large box r1 I.beta J.beta c).mp (by
      intro x y
      simpa only [lambdaTrace,emul] using twoSide y x)
  have inv : c*(conjugation (p:ℤ) a b c*(I.beta:CM p a b)*(↑(J.beta⁻¹):CM p a b))=1 := by
    rw [←mul_assoc c, ←mul_assoc c, scale, J.beta.mul_inv]
  let u := Units.mkOfMulEqOne _ _ inv
  refine ⟨u,fun x=>(Eeq x).symm.trans (emul x),?_,scale⟩
  intro y
  constructor
  · intro hy
    obtain ⟨x,xe⟩ := e.surjective ⟨y,hy⟩
    have ev : (e x:CM p a b)=y := congrArg Subtype.val xe
    exact ⟨x,x.2,(emul x).symm.trans ((Eeq x).trans ev)⟩
  · rintro ⟨x,hx,rfl⟩
    change c*x∈J.ideal
    rw [←emul, Eeq ⟨x,hx⟩]
    exact (e ⟨x,hx⟩).2

theorem scaleOfIsometry (large : 8100≤p) (box : InBox p a b) (r1 : ¬∃d : ℤ,d^2=deltaOne a b)
    (I J : Lattice p a b) (h : IntegralIso I J) : Scaled I J := by
  obtain ⟨e,commute,isom⟩ := h
  obtain ⟨c,_,carry,scale⟩ := scaleActionOfIsometry large box r1 I J e commute isom
  exact ⟨c,carry,scale⟩

theorem scaleActionUnique (large : 8100≤p) (box : InBox p a b) (r1 : ¬∃d : ℤ,d^2=deltaOne a b)
    (I : Lattice p a b) {c d : CM p a b}
    (h : ∀ x : I.ideal,c*(x:CM p a b)=d*(x:CM p a b)) : c=d := by
  have e := onIdeal large box r1 I (LinearMap.mulLeft ℚ c) (LinearMap.mulLeft ℚ d) h 1
  change c*1=d*1 at e
  simpa only [mul_one] using e

#print axioms scaleActionOfIsometry
#print axioms scaleActionUnique
#print axioms scaleOfIsometry



def equivOfScale (I J : Lattice p a b) (c : (CM p a b)ˣ)
    (hI : ∀ y : CM p a b,y∈J.ideal ↔ ∃ x∈I.ideal,(c:CM p a b)*x=y) :
    I.ideal≃ₗ[ℤ]J.ideal := by
  let k : I.ideal →ₗ[ℤ] J.ideal :=
    { toFun := fun x => ⟨(c:CM p a b)*x,(hI _).mpr ⟨x,x.2,rfl⟩⟩
      map_add' := fun x y => Subtype.ext (mul_add _ _ _)
      map_smul' := fun t x => Subtype.ext (mul_smul_comm _ _ _) }
  have inj : Function.Injective k := by
    intro x y eq
    apply Subtype.ext
    have prod : (c:CM p a b)*(x:CM p a b)=(c:CM p a b)*(y:CM p a b) :=
      congrArg Subtype.val eq
    have prod' := congrArg ((↑c⁻¹:CM p a b) * ·) prod
    simpa only [←mul_assoc,c.inv_mul,one_mul] using prod'
  have surj : Function.Surjective k := by
    intro y
    obtain ⟨x,hx,hxy⟩ := (hI y).mp y.2
    exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩
  exact LinearEquiv.ofBijective k ⟨inj,surj⟩

theorem equivOfScale_value (I J : Lattice p a b) (c : (CM p a b)ˣ)
    (hI : ∀ y : CM p a b,y∈J.ideal ↔ ∃ x∈I.ideal,(c:CM p a b)*x=y) (x : I.ideal) :
    (equivOfScale I J c hI x:CM p a b)=(c:CM p a b)*(x:CM p a b) := rfl

theorem scaledCommutes (I J : Lattice p a b) (c : (CM p a b)ˣ)
    (hI : ∀ y : CM p a b,y∈J.ideal ↔ ∃ x∈I.ideal,(c:CM p a b)*x=y)
    (x : I.ideal) :
    equivOfScale I J c hI (frobeniusI p a b I.ideal x) =
      frobeniusI p a b J.ideal (equivOfScale I J c hI x) := by
  apply Subtype.ext
  rw [equivOfScale_value,coeF I,coeF J,equivOfScale_value]
  ring

theorem scaledPairing (large : 8100≤p) (box : InBox p a b) (r1 : ¬∃d : ℤ,d^2=deltaOne a b)
    (I J : Lattice p a b) (c : (CM p a b)ˣ)
    (hI : ∀ y : CM p a b,y∈J.ideal ↔ ∃ x∈I.ideal,(c:CM p a b)*x=y)
    (scale : (c:CM p a b)*conjugation (p:ℤ) a b (c:CM p a b)*(I.beta:CM p a b)=J.beta)
    (x y : I.ideal) :
    lambdaTrace (p:ℤ) a b J.beta (equivOfScale I J c hI x:CM p a b) (equivOfScale I J c hI y:CM p a b)=
      lambdaTrace (p:ℤ) a b I.beta (x:CM p a b) (y:CM p a b) := by
  rw [equivOfScale_value,equivOfScale_value]
  exact ((isometryScaling large box r1 I.beta J.beta (c:CM p a b)).mpr scale) y x

theorem isometryOfScale (large : 8100≤p) (box : InBox p a b) (r1 : ¬∃d : ℤ,d^2=deltaOne a b)
    (I J : Lattice p a b) (h : Scaled I J) : IntegralIso I J := by
  obtain ⟨c,hI,scale⟩ := h
  exact ⟨equivOfScale I J c hI,scaledCommutes I J c hI,
    scaledPairing large box r1 I J c hI scale⟩

theorem isometry_iff_scale (large : 8100≤p) (box : InBox p a b) (r1 : ¬∃d : ℤ,d^2=deltaOne a b)
    (I J : Lattice p a b) : IntegralIso I J ↔ Scaled I J :=
  ⟨scaleOfIsometry large box r1 I J,isometryOfScale large box r1 I J⟩

#print axioms isometryOfScale
#print axioms isometry_iff_scale
end LPPIntegralClass
