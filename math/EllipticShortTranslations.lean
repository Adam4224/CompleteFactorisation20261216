module

public import EllipticShortFunctionField
public import EllipticVeluDescent

@[expose] public section

/-! Astra 6.2. Literal point translations act faithfully on the short
curve function field. A translate of the generic point is still
transcendental, so the coordinate pullback and its inverse are native. -/
noncomputable section
namespace EllipticShortTranslations
open Polynomial WeierstrassCurve.Affine
open GuardedEllipticArithmetic
open EllipticFrobeniusDegree EllipticCoordinateIsomorphism EllipticShortFunctionField
open EllipticVeluDescent (xCoord yCoord)
open scoped Classical Polynomial WeierstrassCurve.Affine
set_option maxHeartbeats 13000000
set_option maxRecDepth 18000

variable {K : Type*} [Field K] [IsAlgClosed K] (A B : K)

abbrev basePoint := ((model A B).baseChange K).toAffine.Point
abbrev fieldPoint := ((model A B).baseChange (F A B)).toAffine.Point

theorem baseModel {L : Type*} [Field L] [Algebra K L] :
    (model A B).baseChange L=model (algebraMap K L A) (algebraMap K L B) := by
  simp [model,WeierstrassCurve.baseChange,WeierstrassCurve.map]

theorem shortEquation {L : Type*} [Field L] (a b x y : L) :
    (model a b).toAffine.Equation x y ↔ y^2 = x^3 + a*x + b := by
  rw [equation_iff]
  simp only [model, WeierstrassCurve.toAffine, zero_mul, add_zero, zero_add]

theorem smooth_base {L : Type*} [Field L] [Algebra K L] (source : (model A B).Δ≠0) :
    ((model A B).baseChange L).Δ≠0 := by
  change ((model A B).map (algebraMap K L)).Δ≠0
  rw [WeierstrassCurve.map_Δ]
  exact fun h=>source ((algebraMap K L).injective (h.trans (map_zero _).symm))

abbrev gx : F A B := xField (W A B)
abbrev gy : F A B := yField (W A B)

private theorem gx_not_constant (c : K) : gx A B≠algebraMap K (F A B) c := by
  intro e
  have xe : embed A B (RatFunc.X:RatFunc K)=gx A B := by
    rw [show (RatFunc.X:RatFunc K)=algebraMap K[X] (RatFunc K) X from rfl,embed_polynomial]
    change coordMap A B (base (W A B) X)=coordMap A B (EllipticAffinePoleShape.x (W A B))
    rw [x_base]
  have ce : embed A B (RatFunc.C c)=algebraMap K (F A B) c := by
    rw [show RatFunc.C c=algebraMap K[X] (RatFunc K) (C c) from rfl,embed_polynomial]
    change coordMap A B (base (W A B) (C c))=_
    rw [const_base,IsScalarTower.algebraMap_apply K (W A B).CoordinateRing (F A B)]
  have z := congrArg RatFunc.intDegree ((embed A B).injective (xe.trans (e.trans ce.symm)))
  rw [RatFunc.intDegree_X,RatFunc.intDegree_C] at z
  omega

def generic (source : (model A B).Δ≠0) : fieldPoint A B := by
  have e := congrArg (coordMap A B) (equation A B)
  simp only [map_pow,map_add,map_mul,←IsScalarTower.algebraMap_apply] at e
  have root : ((model A B).baseChange (F A B)).toAffine.Equation (gx A B) (gy A B) := by
    rw [baseModel]
    exact (shortEquation _ _ _ _).mpr e
  have smooth : ((model A B).baseChange (F A B)).Δ ≠ 0 := smooth_base A B source
  exact Point.some _ _ ((equation_iff_nonsingular_of_Δ_ne_zero smooth).mp root)

def lift : basePoint A B→+fieldPoint A B :=
  Point.map (W':=(model A B).toAffine) (Algebra.ofId K (F A B))

private theorem generic_not_lift (source : (model A B).Δ≠0) (q : basePoint A B) :
    generic A B source≠lift A B q := by
  intro e
  cases q with
  | zero =>
    change Point.some _ _ _=Point.zero at e
    cases e
  | @some u v good =>
    have hx := congrArg (fun P : fieldPoint A B=>xCoord (coordinates P)) e
    exact gx_not_constant A B u hx

def translated (source : (model A B).Δ≠0) (q : basePoint A B) : fieldPoint A B :=
  generic A B source+lift A B q

private theorem translated_nonzero (source : (model A B).Δ≠0) (q : basePoint A B) :
    translated A B source q≠0 := by
  intro z
  exact generic_not_lift A B source (-q) ((eq_neg_of_add_eq_zero_left z).trans (map_neg _ _).symm)

private theorem translated_not_lift (source : (model A B).Δ≠0) (q r : basePoint A B) :
    translated A B source q≠lift A B r := by
  intro z
  change generic A B source+lift A B q=lift A B r at z
  apply generic_not_lift A B source (r-q)
  rw [map_sub,eq_sub_iff_add_eq]
  exact z

def translatedX (source : (model A B).Δ≠0) (q : basePoint A B) : F A B :=
  xCoord (coordinates (translated A B source q))

def translatedY (source : (model A B).Δ≠0) (q : basePoint A B) : F A B :=
  yCoord (coordinates (translated A B source q))

theorem translatedEquation (source : (model A B).Δ≠0) (q : basePoint A B) :
    (translatedY A B source q)^2=(translatedX A B source q)^3+
      algebraMap K (F A B) A*translatedX A B source q+algebraMap K (F A B) B := by
  have h := translated_nonzero A B source q
  unfold translatedX translatedY
  cases e : translated A B source q with
  | zero => exact (h e).elim
  | @some u v good =>
    have root := good.1
    rw [baseModel] at root
    exact (shortEquation _ _ _ _).mp root

theorem translatedX_not_constant (source : (model A B).Δ≠0) (q : basePoint A B) (u : K) :
    translatedX A B source q≠algebraMap K (F A B) u := by
  intro x
  let y := translatedY A B source q
  let c := u^3+A*u+B
  have rel := translatedEquation A B source q
  rw [x] at rel
  have eq : y^2=algebraMap K (F A B) c := by
    simpa only [c,map_add,map_mul,map_pow] using rel
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0<2)
  have sq : y^2=(algebraMap K (F A B) v)^2 := by rw [eq,←map_pow,hv]
  have elem : ∃ w : K,y=algebraMap K (F A B) w ∧ w^2=c := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h|h
    · exact ⟨v,h,hv⟩
    · exact ⟨-v,by rwa [map_neg],by rwa [neg_sq]⟩
  obtain ⟨w,y_eq,c_eq⟩ := elem
  have root : ((model A B).baseChange K).toAffine.Equation u w := by
    rw [baseModel]
    apply (shortEquation _ _ _ _).mpr
    simpa using c_eq
  have smooth : ((model A B).baseChange K).Δ ≠ 0 := smooth_base A B source
  let good := (equation_iff_nonsingular_of_Δ_ne_zero smooth).mp root
  let r : basePoint A B := Point.some u w good
  apply translated_not_lift A B source q r
  have h := translated_nonzero A B source q
  cases e : translated A B source q with
  | zero => exact (h e).elim
  | @some x' y' p =>
    change Point.some x' y' p=Point.map (W':=(model A B).toAffine)
      (Algebra.ofId K (F A B)) r
    rw [show r=Point.some u w good from rfl,Point.map_some,Point.some.injEq]
    have xx : x'=algebraMap K (F A B) u := by
      change xCoord (coordinates (translated A B source q))=algebraMap K (F A B) u at x
      rwa [e] at x
    have yy : y'=algebraMap K (F A B) w := by
      change yCoord (coordinates (translated A B source q))=algebraMap K (F A B) w at y_eq
      rwa [e] at y_eq
    exact ⟨xx,yy⟩

theorem translatedEval_injective (source : (model A B).Δ≠0) (q : basePoint A B) :
    Function.Injective (eval₂RingHom (algebraMap K (F A B)) (translatedX A B source q)) := by
  let ev := eval₂RingHom (algebraMap K (F A B)) (translatedX A B source q)
  suffices zero : ∀ P : K[X],ev P=0 → P=0 by
    intro P Q h
    exact sub_eq_zero.mp (zero (P-Q) (by rw [map_sub,h,sub_self]))
  intro P h
  by_contra nonzero
  rw [(IsAlgClosed.splits P).eq_prod_roots,map_mul,map_multiset_prod,Multiset.map_map] at h
  have evC (c : K) : ev (C c)=algebraMap K (F A B) c := eval₂_C _ _
  have evX : ev X=translatedX A B source q := eval₂_X _ _
  have lc : ev (C P.leadingCoeff)≠0 := by
    rw [evC]
    exact fun z=>(leadingCoeff_ne_zero.mpr nonzero)
      ((algebraMap K (F A B)).injective (z.trans (map_zero _).symm))
  have roots : (0:F A B)∉P.roots.map (ev ∘ (fun c=>X-C c)) := by
    intro z
    obtain ⟨c,_,ec⟩ := Multiset.mem_map.mp z
    simp only [Function.comp_apply,map_sub,evC,evX] at ec
    exact translatedX_not_constant A B source q c (sub_eq_zero.mp ec)
  exact (mul_ne_zero lc (Multiset.prod_ne_zero roots)) h

def translation (source : (model A B).Δ≠0) (q : basePoint A B) : F A B→ₐ[K]F A B where
  toRingHom := pointPullback A B (algebraMap K (F A B))
    (translatedX A B source q) (translatedY A B source q) (translatedEval_injective A B source q)
    (translatedEquation A B source q)
  commutes' c := pointPullback_constant A B (algebraMap K (F A B))
    (translatedX A B source q) (translatedY A B source q) (translatedEval_injective A B source q)
    (translatedEquation A B source q) c

def act (f : F A B→ₐ[K]F A B) : fieldPoint A B→+fieldPoint A B :=
  Point.map (W':=(model A B).toAffine) f

private theorem coordinates_injective : Function.Injective (fun P : fieldPoint A B=>coordinates P) := by
  intro P Q e
  cases P <;> cases Q
  · rfl
  · cases e
  · cases e
  · simp only [Point.some.injEq]
    simpa only [coordinates,RawPoint.affine.injEq] using e

private theorem act_coordinates (f : F A B→ₐ[K]F A B) (P : fieldPoint A B) :
    coordinates (act A B f P)=(coordinates P).map f := by
  cases P <;> rfl

private theorem act_lift (f : F A B→ₐ[K]F A B) (q : basePoint A B) :
    act A B f (lift A B q)=lift A B q :=
  Point.map_baseChange (W':=(model A B).toAffine) f q

theorem translation_generic (source : (model A B).Δ≠0) (q : basePoint A B) :
    act A B (translation A B source q) (generic A B source)=translated A B source q := by
  apply coordinates_injective A B
  change coordinates (act A B (translation A B source q) (generic A B source))=
    coordinates (translated A B source q)
  rw [act_coordinates,show coordinates (generic A B source)=RawPoint.affine (gx A B) (gy A B) from rfl]
  have ex : translation A B source q (gx A B)=translatedX A B source q :=
    pointPullback_x A B (algebraMap K (F A B)) _ _ (translatedEval_injective A B source q) (translatedEquation A B source q)
  have ey : translation A B source q (gy A B)=translatedY A B source q :=
    pointPullback_y A B (algebraMap K (F A B)) _ _ (translatedEval_injective A B source q) (translatedEquation A B source q)
  change RawPoint.affine (translation A B source q (gx A B)) (translation A B source q (gy A B))=_
  rw [ex,ey]
  unfold translatedX translatedY
  cases e : translated A B source q with
  | zero => exact ((translated_nonzero A B source q) e).elim
  | some => rfl

private theorem algHom_of_generic_eq (source : (model A B).Δ≠0) {f g : F A B→ₐ[K]F A B}
    (same : act A B f (generic A B source)=act A B g (generic A B source)) : f=g := by
  have ex := congrArg (fun P : fieldPoint A B=>xCoord (coordinates P)) same
  have ey := congrArg (fun P : fieldPoint A B=>yCoord (coordinates P)) same
  rw [act_coordinates,act_coordinates] at ex ey
  change f (gx A B)=g (gx A B) at ex
  change f (gy A B)=g (gy A B) at ey
  have const (c : K) : f (constantField (W A B) c)=g (constantField (W A B) c) := by
    change f (coordMap A B (algebraMap K (W A B).CoordinateRing c))=
      g (coordMap A B (algebraMap K (W A B).CoordinateRing c))
    rw [←IsScalarTower.algebraMap_apply K (W A B).CoordinateRing (F A B),f.commutes,g.commutes]
  have eq := EllipticShortFunctionField.ext_xy (A:=A) (B:=B)
    (f:=f.toRingHom) (g:=g.toRingHom) const ex ey
  apply AlgHom.ext
  intro z
  exact DFunLike.congr_fun eq z

theorem translation_zero (source : (model A B).Δ≠0) :
    translation A B source 0=AlgHom.id K (F A B) := by
  apply algHom_of_generic_eq A B source
  rw [translation_generic,translated,map_zero,add_zero]
  cases generic A B source <;> rfl

theorem translation_add (source : (model A B).Δ≠0) (q r : basePoint A B) :
    (translation A B source q).comp (translation A B source r)=translation A B source (q+r) := by
  apply algHom_of_generic_eq A B source
  change Point.map (W':=(model A B).toAffine)
    ((translation A B source q).comp (translation A B source r)) (generic A B source)=_
  rw [←Point.map_map,show Point.map (W':=(model A B).toAffine)
    (translation A B source r) (generic A B source)=
    translated A B source r from translation_generic A B source r,translation_generic]
  change act A B (translation A B source q) (translated A B source r)=translated A B source (q+r)
  rw [show translated A B source r=generic A B source+lift A B r from rfl,map_add,translation_generic,act_lift]
  simp only [translated,map_add,add_assoc]

def translationEquiv (source : (model A B).Δ≠0) (q : basePoint A B) : F A B≃ₐ[K]F A B :=
  AlgEquiv.ofAlgHom (translation A B source q) (translation A B source (-q))
    (by rw [translation_add,add_neg_cancel,translation_zero])
    (by rw [translation_add,neg_add_cancel,translation_zero])

theorem translationEquiv_injective (source : (model A B).Δ≠0) :
    Function.Injective (translationEquiv A B source) := by
  intro q r e
  have eq := congrArg (fun f : F A B≃ₐ[K]F A B=>act A B f.toAlgHom (generic A B source)) e
  change act A B (translation A B source q) (generic A B source)=
    act A B (translation A B source r) (generic A B source) at eq
  rw [translation_generic,translation_generic,translated,translated] at eq
  exact (Point.map_injective (W':=(model A B).toAffine) (Algebra.ofId K (F A B))) (add_left_cancel eq)

end EllipticShortTranslations
set_option linter.hashCommand false in
#print axioms EllipticShortTranslations.translation
set_option linter.hashCommand false in
#print axioms EllipticShortTranslations.translationEquiv_injective
