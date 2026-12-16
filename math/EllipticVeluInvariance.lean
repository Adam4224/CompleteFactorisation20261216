module

public import EllipticVeluFixedField
public import EllipticVeluScalarExtension
import all EllipticShortTranslations
import all EllipticVeluFunctionField

@[expose] public section

/-! Astra 6.2. Translation invariance of the two actual pulled Vélu
coordinates follows by applying the same finite sum at the native
generic point. The extended kernel is the actual image of the old one. -/
noncomputable section
namespace EllipticVeluInvariance
open Polynomial GuardedEllipticArithmetic EllipticFrobeniusGroup
open EllipticVeluDescent EllipticVeluAbscissa EllipticVeluPolynomial EllipticVeluFunctionField
open EllipticVeluSmoothCriterion (wronskian)
open EllipticFrobeniusDegree EllipticCoordinateIsomorphism EllipticShortFunctionField
open WeierstrassCurve.Affine
open EllipticVeluFixedField (overShort overShort_coordinates castPoints cast_coordinates action FixesCoordinates)
open EllipticVeluFixedField (smooth)
open EllipticVeluFixedField (action_add)
open private act_coordinates from EllipticShortTranslations
open EllipticShortTranslations (act)
open private gx_not_constant from EllipticShortTranslations
open private x_shape from EllipticVeluFunctionField
open EllipticVeluFunctionField (srcPoly)
open scoped Classical Polynomial BigOperators WeierstrassCurve.Affine
set_option maxHeartbeats 12500000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 350000

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K] [IsAlgClosed K]
variable {a b : ZMod p} (G : AddSubgroup (Points K a b)) [Finite G]
local instance kernelFintype : Fintype G := Fintype.ofFinite G

local instance (priority := 2000) fractionDecidableEq (R : Type*) [CommRing R] :
    DecidableEq (FractionRing R) := Classical.decEq _

abbrev T := F₀ (a:=a) (b:=b) (K:=K)
private abbrev A : K := coefficient a K
private abbrev B : K := coefficient b K

local instance lowAlgebra : Algebra (ZMod p) (T (a:=a) (b:=b) (K:=K)) :=
  ((algebraMap K (T (a:=a) (b:=b) (K:=K))).comp (algebraMap (ZMod p) K)).toAlgebra

abbrev incl : K→ₐ[ZMod p]T (a:=a) (b:=b) (K:=K) :=
  ⟨algebraMap K _, fun _ => rfl⟩

theorem cast_target :
    (model (coefficient a K) (coefficient b K)).baseChange (T (a:=a) (b:=b) (K:=K))=baseChanged (T (a:=a) (b:=b) (K:=K)) a b := by
  rw [baseChangedModel]
  simp only [WeierstrassCurve.baseChange,WeierstrassCurve.map,model,map_zero]
  rfl

private theorem coordinates_inj {L : Type*} [Field L] {W : WeierstrassCurve.Affine L} :
    Function.Injective (fun P : W.Point=>coordinates P) := by
  intro P Q e
  cases P <;> cases Q
  · rfl
  · cases e
  · cases e
  · simp only [Point.some.injEq]
    simpa only [coordinates,RawPoint.affine.injEq] using e

private theorem lift_agrees (P : Points K a b) :
    castPoints cast_target (EllipticShortTranslations.lift (coefficient a K) (coefficient b K) (overShort P))=
      EllipticVeluScalarExtension.pointMap (a:=a) (b:=b) incl P := by
  apply coordinates_inj
  change coordinates (castPoints cast_target
    (EllipticShortTranslations.lift (coefficient a K) (coefficient b K) (overShort P)))=
      coordinates (EllipticVeluScalarExtension.pointMap (a:=a) (b:=b) incl P)
  rw [cast_coordinates,EllipticVeluScalarExtension.coordinates_map]
  have lift_shape (Q : EllipticShortTranslations.basePoint (coefficient a K) (coefficient b K)) :
      coordinates (EllipticShortTranslations.lift _ _ Q)=(coordinates Q).map (algebraMap K (T (a:=a) (b:=b) (K:=K))) := by
    cases Q <;> rfl
  rw [lift_shape,overShort_coordinates]
  rfl

private abbrev gx := xField (C₀ (a:=a) (b:=b) (K:=K))
private abbrev gy := yField (C₀ (a:=a) (b:=b) (K:=K))

private theorem generic_eval (P : K[X]) :
    (P.map (algebraMap K (T (a:=a) (b:=b) (K:=K)))).eval (gx (a:=a) (b:=b))=srcPoly (a:=a) (b:=b) P := by
  rw [←eval₂_eq_eval_map]
  refine Polynomial.induction_on' P (fun P Q hp hq=>?_) (fun n c=>?_)
  · rw [eval₂_add,map_add,hp,hq]
  · rw [←C_mul_X_pow_eq_monomial,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X,map_mul,map_pow]
    change algebraMap K (T (a:=a) (b:=b) (K:=K)) c*gx ^ n =
      coordMap _ _ (base (C₀ (a:=a) (b:=b)) (C c))*
        (coordMap _ _ (base (C₀ (a:=a) (b:=b)) X))^n
    rw [const_base,←x_base,←IsScalarTower.algebraMap_apply]

variable (source : (model a b).Δ≠0) (two : (2:K)≠0)

def generic : Points (T (a:=a) (b:=b) (K:=K)) a b :=
  castPoints cast_target (EllipticShortTranslations.generic (coefficient a K) (coefficient b K) (smooth (K:=K) source))

private theorem generic_coordinates :
    coordinates (generic (K:=K) source)=RawPoint.affine (gx (a:=a) (b:=b)) (gy (a:=a) (b:=b)) := by
  rw [generic,cast_coordinates]
  rfl

private theorem generic_nonzero : generic (K:=K) source≠0 := by
  intro z
  have e := generic_coordinates (K:=K) source
  rw [z] at e
  cases e

private abbrev H := EllipticVeluScalarExtension.extended G (incl (K:=K) (a:=a) (b:=b))

private theorem generic_off : pointX (generic (K:=K) source)∉abscissas (H G) := by
  rw [pointX,generic_coordinates,EllipticVeluScalarExtension.abscissas_map]
  intro h
  obtain ⟨u,_,e⟩ := Finset.mem_image.mp h
  exact gx_not_constant (coefficient a K) (coefficient b K) u e.symm

private theorem two_extended (two : (2:K)≠0) : (2:T (a:=a) (b:=b) (K:=K))≠0 := by
  exact fun h=>two ((algebraMap K (T (a:=a) (b:=b) (K:=K))).injective (by simpa only [map_ofNat,map_zero] using h))

private theorem generic_raw_x (two : (2:K)≠0) : xCoord (raw (H G) (generic (K:=K) source))=pulledX G := by
  rw [raw_x (H G) (generic_nonzero source) (generic_off G source) (two_extended two),
    EllipticVeluScalarExtension.num_map,EllipticVeluScalarExtension.den_map,pointX,generic_coordinates]
  change ((num G).map (algebraMap K (T (a:=a) (b:=b) (K:=K)))).eval gx/
    ((den G).map (algebraMap K (T (a:=a) (b:=b) (K:=K)))).eval gx=pulledX G
  rw [generic_eval,generic_eval,x_shape]

private theorem generic_raw_y (two : (2:K)≠0) : yCoord (raw (H G) (generic (K:=K) source))=pulledY G := by
  rw [raw_y (H G) (generic_nonzero source) (generic_off G source) (two_extended two),
    EllipticVeluScalarExtension.wronskian_map,EllipticVeluScalarExtension.den_map,pointX,pointY,generic_coordinates]
  change gy*(((wronskian (num G) (den G)).map (algebraMap K (T (a:=a) (b:=b) (K:=K)))).eval gx/
    (((den G).map (algebraMap K (T (a:=a) (b:=b) (K:=K)))).eval gx)^2)=pulledY G
  rw [generic_eval,generic_eval]
  rfl

private def scalarAction (q : G) : T (a:=a) (b:=b) (K:=K)→ₐ[ZMod p]T (a:=a) (b:=b) (K:=K) :=
  ⟨(action G source q).toAlgHom.toRingHom, fun z => (action G source q).commutes (algebraMap (ZMod p) K z)⟩

private abbrev move (q : G) : Points (T (a:=a) (b:=b) (K:=K)) a b→+Points (T (a:=a) (b:=b) (K:=K)) a b :=
  EllipticVeluScalarExtension.pointMap (scalarAction G source q)

private theorem move_lift (q : G) (r : Points K a b) :
    move G source q (EllipticVeluScalarExtension.pointMap incl r)=EllipticVeluScalarExtension.pointMap incl r := by
  apply coordinates_inj
  dsimp only
  simp only [move, EllipticVeluScalarExtension.coordinates_map]
  cases coordinates r with
  | infinity => rfl
  | affine x y =>
    exact congrArg₂ RawPoint.affine ((action G source q).commutes x) ((action G source q).commutes y)

private theorem move_generic (q : G) :
    move G source q (generic (K:=K) source)=
      generic (K:=K) source+EllipticVeluScalarExtension.pointMap incl q.val := by
  apply coordinates_inj
  change coordinates (move G source q (generic (K:=K) source))=
    coordinates (generic (K:=K) source+EllipticVeluScalarExtension.pointMap incl q.val)
  rw [EllipticVeluScalarExtension.coordinates_map,←lift_agrees q.val]
  unfold generic
  rw [←map_add,cast_coordinates,cast_coordinates]
  have h := congrArg coordinates (EllipticShortTranslations.translation_generic (coefficient a K) (coefficient b K)
    (smooth (K:=K) source) (overShort q.val))
  rw [act_coordinates] at h
  unfold EllipticShortTranslations.translated at h
  have sameAction :
      (fun z : T (a:=a) (b:=b) (K:=K) => scalarAction G source q z) =
        (fun z : T (a:=a) (b:=b) (K:=K) =>
          EllipticShortTranslations.translation (coefficient a K) (coefficient b K)
            (smooth (K:=K) source) (overShort q.val) z) := rfl
  change RawPoint.map (fun z => scalarAction G source q z) _ = _
  rw [sameAction]
  convert h using 2 <;> congr 5 <;> apply Subsingleton.elim

private theorem move_kernel (q : G) (r : H G) : move G source q r.val=r.val := by
  obtain ⟨w,_,eq⟩ := AddSubgroup.mem_map.mp r.property
  rw [←eq,move_lift]

private theorem move_sum (q : G) (read : RawPoint (T (a:=a) (b:=b) (K:=K))→T (a:=a) (b:=b) (K:=K))
    (compatible : ∀ R,read (R.map (scalarAction G source q))=scalarAction G source q (read R)) :
    translationSum (H G) read (move G source q (generic (K:=K) source))=
      scalarAction G source q (translationSum (H G) read (generic (K:=K) source)) := by
  unfold translationSum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro r _
  calc
    _ = read (coordinates (move G source q (generic (K:=K) source+r.val)))-
        read (coordinates (move G source q r.val)) := by rw [map_add,move_kernel]
    _ = _ := by
      rw [EllipticVeluScalarExtension.coordinates_map,EllipticVeluScalarExtension.coordinates_map,
        compatible,compatible,map_sub]

private theorem move_raw (q : G) :
    raw (H G) (move G source q (generic (K:=K) source))=
      (raw (H G) (generic (K:=K) source)).map (scalarAction G source q) := by
  have original := not_kernel (H G) (generic_nonzero source) (generic_off G source)
  have moved : move G source q (generic (K:=K) source)∉H G := by
    rw [move_generic]
    intro bad
    have e : EllipticVeluScalarExtension.pointMap incl q.val∈H G :=
      AddSubgroup.mem_map.mpr ⟨q.val,q.property,rfl⟩
    exact original (by simpa only [add_sub_cancel_right] using (H G).sub_mem bad e)
  rw [raw,if_neg moved,raw,if_neg original,RawPoint.map,RawPoint.affine.injEq]
  constructor
  · apply move_sum
    intro R
    cases R <;> simp only [RawPoint.map,xCoord,map_zero]
  · apply move_sum
    intro R
    cases R <;> simp only [RawPoint.map,yCoord,map_zero]

theorem fixesCoordinates (two : (2:K)≠0) : FixesCoordinates G source := by
  intro q
  let P := generic (K:=K) source
  let Q := EllipticVeluScalarExtension.subgroupMap G (incl (K:=K) (a:=a) (b:=b)) q
  have e : move G source q P=P+Q.val := move_generic G source q
  have stable : raw (H G) (move G source q P)=raw (H G) P := by
    rw [e]
    exact rawCoset (H G) P Q
  have coord : (raw (H G) P).map (scalarAction G source q)=raw (H G) P :=
    (move_raw G source q).symm.trans stable
  have x (R : RawPoint (T (a:=a) (b:=b) (K:=K))) :
      xCoord (R.map (scalarAction G source q))=action G source q (xCoord R) := by
    cases R with
    | infinity => exact (map_zero (action G source q)).symm
    | affine => rfl
  have y (R : RawPoint (T (a:=a) (b:=b) (K:=K))) :
      yCoord (R.map (scalarAction G source q))=action G source q (yCoord R) := by
    cases R with
    | infinity => exact (map_zero (action G source q)).symm
    | affine => rfl
  have hx := (x (raw (H G) P)).symm.trans (congrArg xCoord coord)
  have hy := (y (raw (H G) P)).symm.trans (congrArg yCoord coord)
  rw [generic_raw_x G source two] at hx
  rw [generic_raw_y G source two] at hy
  exact ⟨hx,hy⟩

theorem invariant_field :
    letI := EllipticVeluFixedField.translations G source
    FixedPoints.subfield (Multiplicative G) (T (a:=a) (b:=b) (K:=K))=(pullback G source two).fieldRange :=
  EllipticVeluFixedField.invariant_field G source two (fixesCoordinates G source two)

/-- The product of a function over the actual point translations is the
pullback of a unique target function. In particular this applies to a
source chord line. -/
theorem norm_descends (s : T (a:=a) (b:=b) (K:=K)) :
    ∃! z : F₁ G,pullback G source two z=∏ q : G,action G source q s := by
  letI := EllipticVeluFixedField.translations G source
  let t := ∏ q : G,action G source q s
  have invariant : t∈FixedPoints.subfield (Multiplicative G) (T (a:=a) (b:=b) (K:=K)) := by
    change ∀ q : Multiplicative G,action G source (Multiplicative.toAdd q) t=t
    intro q
    dsimp only [t]
    rw [map_prod]
    simp only [←action_add]
    exact Equiv.prod_comp (Equiv.addLeft (Multiplicative.toAdd q)) (fun r=>action G source r s)
  rw [invariant_field G source two] at invariant
  obtain ⟨z,eq⟩ := RingHom.mem_fieldRange.mp invariant
  exact ⟨z,eq,fun w hw=>(pullback G source two).injective (hw.trans eq.symm)⟩

end EllipticVeluInvariance
set_option linter.hashCommand false in
#print axioms EllipticVeluInvariance.generic_raw_x
set_option linter.hashCommand false in
#print axioms EllipticVeluInvariance.generic_raw_y
set_option linter.hashCommand false in
#print axioms EllipticVeluInvariance.invariant_field
set_option linter.hashCommand false in
#print axioms EllipticVeluInvariance.norm_descends
