module

public import EllipticPrimitiveOrdinaryMass
import all EllipticPrimitiveOrdinaryMass

@[expose] public section

/-! Astra 6.2. The literal rational short-coordinate unit changes are
additive equivalences on the geometric points. The proof follows the
vertical, tangent, and secant branches of the native affine group law. -/
noncomputable section
namespace EllipticShortPointScaling
open GuardedEllipticArithmetic WeierstrassCurve.Affine
open FastEllipticShortOrbits EllipticQuotientAutomorphisms
open scoped Classical WeierstrassCurve.Affine FastEllipticShortOrbits
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000

variable {K : Type*} [Field K]

abbrev W (a b : K) := (model a b).toAffine

theorem shortEquation (a b x y : K) :
    (W a b).Equation x y ↔ y^2 = x^3 + a*x + b := by
  rw [equation_iff]
  simp only [W, model, WeierstrassCurve.toAffine, zero_mul, add_zero, zero_add]

def scaleCoords (u : Kˣ) : RawPoint K → RawPoint K
  | .infinity => .infinity
  | .affine x y => .affine ((u:K)^2*x) ((u:K)^3*y)

lemma coordinatesInjective {W : WeierstrassCurve.Affine K} :
    Function.Injective (coordinates (W:=W)) := by
  intro P Q h
  cases P <;> cases Q
  · rfl
  · cases h
  · cases h
  · simp only [Point.some.injEq]
    simpa only [coordinates,RawPoint.affine.injEq] using h

private lemma negShort (a b x y : K) : (W a b).negY x y= -y := by simp [W,model,negY]

private lemma xCondition (u : Kˣ) (x₁ x₂ : K) :
    (u:K)^2*x₁=(u:K)^2*x₂ ↔ x₁=x₂ :=
  ⟨mul_left_cancel₀ (pow_ne_zero _ u.ne_zero),fun e=>congrArg _ e⟩

private lemma yCondition (u : Kˣ) (a b a' b' x₂ y₁ y₂ : K) :
    (u:K)^3*y₁=(W a' b').negY ((u:K)^2*x₂) ((u:K)^3*y₂) ↔ y₁=(W a b).negY x₂ y₂ := by
  rw [negShort,negShort,←mul_neg]
  exact ⟨mul_left_cancel₀ (pow_ne_zero _ u.ne_zero),fun e=>congrArg _ e⟩

private lemma division (u : Kˣ) (n : ℕ) (X Y : K) :
    ((u:K)^(n+1)*X)/((u:K)^n*Y)=(u:K)*(X/Y) := by
  by_cases eq : Y=0
  · rw [eq,mul_zero,div_zero,div_zero,mul_zero]
  · rw [pow_succ,mul_assoc,mul_comm (u:K) X,←mul_assoc]
    field_simp [u.ne_zero,eq] <;> ring

private lemma slope (u : Kˣ) {a b a' b' : K} (ha : a'=(u:K)^4*a)
    (x₁ x₂ y₁ y₂ : K) :
    (W a' b').slope ((u:K)^2*x₁) ((u:K)^2*x₂) ((u:K)^3*y₁) ((u:K)^3*y₂)=
      (u:K)*(W a b).slope x₁ x₂ y₁ y₂ := by
  by_cases xeq : x₁=x₂
  · have xe := (xCondition u _ _).mpr xeq
    by_cases yeq : y₁=(W a b).negY x₂ y₂
    · have ye := (yCondition u a b a' b' x₂ y₁ y₂).mpr yeq
      rw [slope_of_Y_eq xe ye,slope_of_Y_eq xeq yeq,mul_zero]
    · have ye := fun e=>yeq ((yCondition u a b a' b' x₂ y₁ y₂).mp e)
      rw [slope_of_Y_ne xe ye,slope_of_Y_ne xeq yeq,negShort,negShort]
      change (3*((u:K)^2*x₁)^2+2*0*((u:K)^2*x₁)+a'-0*((u:K)^3*y₁))/
          ((u:K)^3*y₁-(-((u:K)^3*y₁)))=
        (u:K)*((3*x₁^2+2*0*x₁+a-0*y₁)/(y₁-(-y₁)))
      rw [ha]
      simp only [mul_zero,zero_mul,add_zero,sub_zero]
      rw [show (3:K)*((u:K)^2*x₁)^2+(u:K)^4*a=(u:K)^4*(3*x₁^2+a) by ring,
        show (u:K)^3*y₁-(-((u:K)^3*y₁))=(u:K)^3*(y₁-(-y₁)) by ring]
      exact division u 3 _ _
  · have xe := fun e=>xeq ((xCondition u _ _).mp e)
    rw [slope_of_X_ne xe,slope_of_X_ne xeq,←mul_sub,←mul_sub]
    exact division u 2 _ _

private lemma shortAddX (a b x₁ x₂ s : K) : (W a b).addX x₁ x₂ s=s^2-x₁-x₂ := by
  simp [W,model,addX]

private lemma shortAddY (a b x₁ x₂ y₁ s : K) : (W a b).addY x₁ x₂ y₁ s=
    -(s*((W a b).addX x₁ x₂ s-x₁)+y₁) := by
  rw [WeierstrassCurve.Affine.addY,negShort,negAddY]

private lemma scaledAddCoordinates (u : Kˣ) {a b a' b' : K} (ha : a'=(u:K)^4*a)
    (x₁ x₂ y₁ y₂ : K) :
    let slope' := (W a' b').slope ((u:K)^2*x₁) ((u:K)^2*x₂) ((u:K)^3*y₁) ((u:K)^3*y₂)
    let slope₀ := (W a b).slope x₁ x₂ y₁ y₂
    (W a' b').addX ((u:K)^2*x₁) ((u:K)^2*x₂) slope'=
      (u:K)^2*(W a b).addX x₁ x₂ slope₀ ∧
    (W a' b').addY ((u:K)^2*x₁) ((u:K)^2*x₂) ((u:K)^3*y₁) slope'=
      (u:K)^3*(W a b).addY x₁ x₂ y₁ slope₀ := by
  dsimp only
  rw [slope u ha,shortAddY,shortAddY]
  simp only [shortAddX]
  constructor <;> ring

def scalePoint (u : Kˣ) {a b a' b' : K} (ha : a'=(u:K)^4*a) (hb : b'=(u:K)^6*b)
    (smooth : (model a' b').Δ≠0) : (W a b).Point→(W a' b').Point
  | .zero => 0
  | .some x y h =>
    Point.some ((u:K)^2*x) ((u:K)^3*y)
      (((W a' b').equation_iff_nonsingular_of_Δ_ne_zero smooth).mp (by
      apply (shortEquation a' b' _ _).mpr
      have e := (shortEquation a b x y).mp h.1
      rw [ha,hb]
      calc
        _ = (u:K)^6*y^2 := by ring
        _ = _ := by rw [e]; ring))

theorem scalePointCoords (u : Kˣ) {a b a' b' : K} (ha : a'=(u:K)^4*a) (hb : b'=(u:K)^6*b)
    (smooth : (model a' b').Δ≠0) (P : (W a b).Point) :
    coordinates (scalePoint u ha hb smooth P)=scaleCoords u (coordinates P) := by
  cases P <;> rfl

theorem scalePointAdd (u : Kˣ) {a b a' b' : K} (ha : a'=(u:K)^4*a) (hb : b'=(u:K)^6*b)
    (smooth : (model a' b').Δ≠0) (P Q : (W a b).Point) :
    scalePoint u ha hb smooth (P+Q)=scalePoint u ha hb smooth P+scalePoint u ha hb smooth Q := by
  cases P <;> cases Q
  · rw [←Point.zero_def,zero_add] <;> rfl
  · rw [←Point.zero_def,zero_add] <;> rfl
  · rw [←Point.zero_def,add_zero] <;> rfl
  · rename_i x₁ y₁ h₁ x₂ y₂ h₂
    have hmain := scaledAddCoordinates u (b:=b) (b':=b') ha x₁ x₂ y₁ y₂
    change scalePoint u ha hb smooth (Point.some x₁ y₁ h₁+Point.some x₂ y₂ h₂)=
      Point.some _ _ _+Point.some _ _ _
    by_cases xeq : x₁=x₂
    · have xe := (xCondition u _ _).mpr xeq
      by_cases yeq : y₁=(W a b).negY x₂ y₂
      · have ye := (yCondition u a b a' b' x₂ y₁ y₂).mpr yeq
        rw [Point.add_of_Y_eq xeq yeq,Point.add_of_Y_eq xe ye]
        rfl
      · have ye := fun e=>yeq ((yCondition u a b a' b' x₂ y₁ y₂).mp e)
        rw [Point.add_of_Y_ne yeq,Point.add_of_Y_ne ye]
        apply coordinatesInjective
        rw [scalePointCoords]
        exact congrArg₂ RawPoint.affine hmain.1.symm hmain.2.symm
    · have xe := fun e=>xeq ((xCondition u _ _).mp e)
      rw [Point.add_of_X_ne xeq,Point.add_of_X_ne xe]
      apply coordinatesInjective
      rw [scalePointCoords]
      exact congrArg₂ RawPoint.affine hmain.1.symm hmain.2.symm

lemma reverseCoefficient (u : Kˣ) (n : ℕ) {a a' : K} (ha : a'=(u:K)^n*a) :
    a=((u⁻¹:Kˣ):K)^n*a' := by
  rw [ha,←mul_assoc,←mul_pow,←Units.val_mul,inv_mul_cancel,Units.val_one,one_pow,one_mul]

theorem inverseRaw (u : Kˣ) (P : RawPoint K) : scaleCoords u⁻¹ (scaleCoords u P)=P := by
  cases P
  · rfl
  · simp only [scaleCoords,RawPoint.affine.injEq]
    constructor <;> rw [←mul_assoc,←mul_pow,←Units.val_mul,inv_mul_cancel,Units.val_one,one_pow,one_mul]

def additiveEquiv (u : Kˣ) {a b a' b' : K} (ha : a'=(u:K)^4*a) (hb : b'=(u:K)^6*b)
    (smooth : (model a b).Δ≠0) (smooth' : (model a' b').Δ≠0) :
    (W a b).Point ≃+ (W a' b').Point where
  toFun := scalePoint u ha hb smooth'
  invFun := scalePoint u⁻¹ (reverseCoefficient u 4 ha) (reverseCoefficient u 6 hb) smooth
  left_inv P := by
    apply coordinatesInjective
    rw [scalePointCoords,scalePointCoords,inverseRaw]
  right_inv P := by
    apply coordinatesInjective
    rw [scalePointCoords,scalePointCoords]
    simpa only [inv_inv] using inverseRaw u⁻¹ (coordinates P)
  map_add' := scalePointAdd u ha hb smooth'

theorem additiveCoordinates (u : Kˣ) {a b a' b' : K} (ha : a'=(u:K)^4*a) (hb : b'=(u:K)^6*b)
    (smooth : (model a b).Δ≠0) (smooth' : (model a' b').Δ≠0) (P : (W a b).Point) :
    coordinates (additiveEquiv u ha hb smooth smooth' P)=scaleCoords u (coordinates P) :=
  scalePointCoords u ha hb smooth' P

def sameCurve {W₁ W₂ : WeierstrassCurve K} (h : W₁=W₂) :
    W₁.toAffine.Point ≃+ W₂.toAffine.Point := by
  subst W₂
  exact AddEquiv.refl _

private theorem sameCurve_coords {W₁ W₂ : WeierstrassCurve K} (h : W₁=W₂)
    (P : W₁.toAffine.Point) : coordinates (sameCurve h P)=coordinates P := by
  cases h
  rfl

private theorem sameCurve_symm_coords {W₁ W₂ : WeierstrassCurve K} (h : W₁=W₂)
    (P : W₂.toAffine.Point) : coordinates ((sameCurve h).symm P)=coordinates P := by
  cases h
  rfl

open EllipticOrdinaryLocalMass (Curves Forms)
open EllipticQuotientTorsion (Points Quotients)
open EllipticOrdinaryDualClearing (FrobeniusDual)
open EllipticPrimitiveOrdinaryMass (QuotientDual CompositeTrace ScaledTraces)
open EllipticFrobeniusGroup (smooth_ext)

def liftedUnit {p : ℕ} [Fact p.Prime] (u : (ZMod p)ˣ) : (Closure p)ˣ :=
  Units.map (algebraMap (ZMod p) (Closure p)) u

private theorem liftedUnit_coe {p : ℕ} [Fact p.Prime] (u : (ZMod p)ˣ) :
    (liftedUnit u : Closure p) = algebraMap (ZMod p) (Closure p) u :=
  rfl

lemma fixedCoefficients {p m : ℕ} [Fact p.Prime] (c : Curves p m) (u : Auto c) :
    let A := algebraMap (ZMod p) (Closure p) (representative c).1.1
    let B := algebraMap (ZMod p) (Closure p) (representative c).1.2
    A=((liftedUnit u.1:Closure p)^4)*A ∧ B=((liftedUnit u.1:Closure p)^6)*B := by
  have fixed : scale u.1 (representative c).1=(representative c).1 := congrArg Subtype.val u.2
  have ha := (congrArg Prod.fst fixed).symm
  have hb := (congrArg Prod.snd fixed).symm
  constructor
  · simpa only [scale,map_mul,map_pow,liftedUnit_coe] using
      congrArg (algebraMap (ZMod p) (Closure p)) ha
  · simpa only [scale,map_mul,map_pow,liftedUnit_coe] using
      congrArg (algebraMap (ZMod p) (Closure p)) hb

lemma smoothActual {p m : ℕ} [Fact p.Prime] (c : Curves p m) :
    (model (algebraMap (ZMod p) (Closure p) (representative c).1.1)
      (algebraMap (ZMod p) (Closure p) (representative c).1.2)).Δ≠0 := by
  rw [←EllipticFrobeniusGroup.baseChangedModel]
  exact smooth_ext (Closure p) _ _ (representative c).2.1

def actual {p m : ℕ} [Fact p.Prime] (c : Curves p m) (u : Auto c) : Points c ≃+ Points c :=
  let e := sameCurve (EllipticFrobeniusGroup.baseChangedModel (Closure p)
    (representative c).1.1 (representative c).1.2)
  e.trans ((additiveEquiv (liftedUnit u.1) (fixedCoefficients c u).1 (fixedCoefficients c u).2
    (smoothActual c) (smoothActual c)).trans e.symm)

theorem actualCoordinates {p m : ℕ} [Fact p.Prime] (c : Curves p m) (u : Auto c) (P : Points c) :
    coordinates (actual c u P)=scaleRaw u.1 (coordinates P) := by
  unfold actual
  rw [AddEquiv.trans_apply,AddEquiv.trans_apply,sameCurve_symm_coords,additiveCoordinates,sameCurve_coords]
  cases coordinates P <;> rfl

/-- Only the two trace equations remain at a literal short stabilizer. -/
def canonicalScaled {p m : ℕ} [Fact p.Prime] {Q : Quotients p m} (F : FrobeniusDual Q)
    {q : Forms p m} (A : QuotientDual Q q) (u : Auto (Q.realised q))
    (T : CompositeTrace F A A (actual (Q.realised q) u)) : ScaledTraces F A u :=
  ⟨actual (Q.realised q) u,actualCoordinates (Q.realised q) u,T⟩

def scaleWitness {p m : ℕ} [Fact p.Prime] (c : Curves p m) (ab : Fibre c) :
    {u : (ZMod p)ˣ // scale u (representative c).1=ab.1.1} := by
  apply Classical.choice
  obtain ⟨u,hu⟩ := MulAction.mem_orbit_iff.mp (fibreOrbit c ab).2
  have e : u • representative c=ab.1 := hu
  exact ⟨⟨u,congrArg Subtype.val e⟩⟩

lemma liftCoefficients {p m : ℕ} [Fact p.Prime] (c : Curves p m) (ab : Fibre c) :
    let k := algebraMap (ZMod p) (Closure p)
    let u := liftedUnit (scaleWitness c ab).1
    k ab.1.1.1=(u:Closure p)^4*k (representative c).1.1 ∧
    k ab.1.1.2=(u:Closure p)^6*k (representative c).1.2 := by
  have e := (scaleWitness c ab).2
  have ha := (congrArg Prod.fst e).symm
  have hb := (congrArg Prod.snd e).symm
  constructor
  · simpa only [scale,map_mul,map_pow,liftedUnit_coe] using
      congrArg (algebraMap (ZMod p) (Closure p)) ha
  · simpa only [scale,map_mul,map_pow,liftedUnit_coe] using
      congrArg (algebraMap (ZMod p) (Closure p)) hb

lemma smoothFibre {p m : ℕ} [Fact p.Prime] {c : Curves p m} (ab : Fibre c) :
    (model (algebraMap (ZMod p) (Closure p) ab.1.1.1)
      (algebraMap (ZMod p) (Closure p) ab.1.1.2)).Δ≠0 := by
  rw [←EllipticFrobeniusGroup.baseChangedModel]
  exact smooth_ext (Closure p) _ _ ab.1.2.1

def fromRepresentative {p m : ℕ} [Fact p.Prime] (c : Curves p m) (ab : Fibre c) :
    Points c ≃+ (EllipticFrobeniusGroup.baseChanged (Closure p) ab.1.1.1 ab.1.1.2).toAffine.Point :=
  let e := sameCurve (EllipticFrobeniusGroup.baseChangedModel (Closure p)
    (representative c).1.1 (representative c).1.2)
  let e' := sameCurve (EllipticFrobeniusGroup.baseChangedModel (Closure p) ab.1.1.1 ab.1.1.2)
  e.trans ((additiveEquiv (liftedUnit (scaleWitness c ab).1)
    (liftCoefficients c ab).1 (liftCoefficients c ab).2 (smoothActual c) (smoothFibre ab)).trans e'.symm)

theorem fromRepresentative_coordinates {p m : ℕ} [Fact p.Prime] (c : Curves p m) (ab : Fibre c)
    (P : Points c) :
    coordinates (fromRepresentative c ab P)=scaleRaw (scaleWitness c ab).1 (coordinates P) := by
  unfold fromRepresentative
  rw [AddEquiv.trans_apply,AddEquiv.trans_apply,sameCurve_symm_coords,additiveCoordinates,sameCurve_coords]
  cases coordinates P <;> rfl

open private powerScaleCommutes from EllipticPrimitiveOrdinaryMass

theorem fromRepresentative_frob {p m : ℕ} [Fact p.Prime] (c : Curves p m) (ab : Fibre c)
    (P : Points c) :
    fromRepresentative c ab (EllipticQuotientTorsion.baseFrobenius c P)=
      EllipticFrobeniusGroup.frob (Closure p) ab.1.1.1 ab.1.1.2 (fromRepresentative c ab P) := by
  apply coordinatesInjective
  rw [fromRepresentative_coordinates,show coordinates (EllipticQuotientTorsion.baseFrobenius c P)=
      (coordinates P).map (fun z=>z^p) from EllipticFrobeniusGroup.frobCoordinates _ _ _ _,
    EllipticFrobeniusGroup.frobCoordinates,fromRepresentative_coordinates,powerScaleCommutes]

end EllipticShortPointScaling
set_option linter.hashCommand false in
#print axioms EllipticShortPointScaling.additiveEquiv
set_option linter.hashCommand false in
#print axioms EllipticShortPointScaling.canonicalScaled
set_option linter.hashCommand false in
#print axioms EllipticShortPointScaling.fromRepresentative_frob
