module

public import BitEllipticGenericDegree
public import Batteries.Tactic.OpenPrivate
import all EllipticShortTranslations
import all EllipticVeluInvariance

@[expose] public section

/-! Astra 6.2. A constant value of the Frobenius polynomial at the
generic point forces its zero action on all ordinary curve points.
Translation of the actual function field gives the readback without
choosing a specialization for a denominator. -/
noncomputable section
namespace BitEllipticFrobeniusReadback
open GuardedEllipticArithmetic EllipticFrobeniusGroup EllipticVeluAbscissa EllipticVeluDescent
open EllipticShortFunctionField EllipticVeluFixedField BitEllipticGenericDegree
open EllipticVeluFixedField (smooth)
open EllipticVeluInvariance (generic cast_target incl)
open private lift_agrees coordinates_inj from EllipticVeluInvariance
open private act_coordinates from EllipticShortTranslations
open scoped Classical WeierstrassCurve.Affine
set_option maxHeartbeats 10000000
set_option maxRecDepth 17500

variable {p : ℕ} [Fact p.Prime] {a b : ZMod p}

/-- The candidate Frobenius characteristic polynomial acting on an
actual coefficient-field point group. -/
def actual (L : Type*) [Field L] [Algebra (ZMod p) L] (t : ℤ) : Points L a b→+Points L a b :=
  let pi := frob L a b
  pi.comp pi-t • pi+(p:ℤ) • AddMonoidHom.id _

private theorem maps_actual {L M : Type*} [Field L] [Field M] [Algebra (ZMod p) L] [Algebra (ZMod p) M]
    (f : L→ₐ[ZMod p]M) (t : ℤ) (P : Points L a b) :
    EllipticVeluScalarExtension.pointMap f (actual L t P)=actual M t (EllipticVeluScalarExtension.pointMap f P) := by
  change EllipticVeluScalarExtension.pointMap f
    (frob L a b (frob L a b P)-t • frob L a b P+(p:ℤ) • P)=
      frob M a b (frob M a b (EllipticVeluScalarExtension.pointMap f P))-
        t • frob M a b (EllipticVeluScalarExtension.pointMap f P)+
        (p:ℤ) • (EllipticVeluScalarExtension.pointMap f P)
  simp only [map_add,map_sub,map_zsmul,map_frobenius]

variable {K : Type*} [Field K] [Algebra (ZMod p) K] [IsAlgClosed K]
local notation "A" => coefficient a K
local notation "B" => coefficient b K
local notation "T" => F A B
local notation "includePoint" => (EllipticVeluScalarExtension.pointMap (incl (a:=a) (b:=b) (K:=K)))

attribute [local instance] EllipticVeluInvariance.lowAlgebra

local instance (priority := 2000) fractionDecidableEq (R : Type*) [CommRing R] :
    DecidableEq (FractionRing R) := Classical.decEq _

variable (source : (model a b).Δ≠0)

private def translation (Q : Points K a b) : T→ₐ[ZMod p]T :=
  let f := EllipticShortTranslations.translation A B (smooth (K:=K) source) (overShort Q)
  ⟨f.toRingHom,fun c=>f.commutes (coefficient c K)⟩

private theorem translated_generic (Q : Points K a b) :
    EllipticVeluScalarExtension.pointMap (translation source Q) (generic (K:=K) source)=
      generic (K:=K) source+includePoint Q := by
  apply coordinates_inj
  change coordinates (EllipticVeluScalarExtension.pointMap (translation source Q) (generic (K:=K) source))=
    coordinates (generic (K:=K) source+includePoint Q)
  rw [EllipticVeluScalarExtension.coordinates_map,←lift_agrees Q]
  unfold generic
  rw [←map_add,cast_coordinates,cast_coordinates]
  have h := congrArg coordinates (EllipticShortTranslations.translation_generic A B
    (smooth (K:=K) source) (overShort Q))
  rw [act_coordinates] at h
  unfold EllipticShortTranslations.translated at h
  have sameAction :
      (fun z : T => translation source Q z) =
        (fun z : T => EllipticShortTranslations.translation A B
          (smooth (K:=K) source) (overShort Q) z) := rfl
  change RawPoint.map (fun z => translation source Q z) _ = _
  rw [sameAction]
  convert h using 2 <;> congr 5 <;> apply Subsingleton.elim

private theorem translation_constants (Q R : Points K a b) :
    EllipticVeluScalarExtension.pointMap (translation source Q) (includePoint R)=includePoint R := by
  apply coordinates_inj
  simp only [EllipticVeluScalarExtension.coordinates_map]
  have constant (c : K) : translation source Q (algebraMap K T c)=algebraMap K T c :=
    (EllipticShortTranslations.translation A B (smooth (K:=K) source) (overShort Q)).commutes c
  cases coordinates R with
  | infinity => rfl
  | affine x y =>
    change RawPoint.affine (translation source Q (algebraMap K T x))
      (translation source Q (algebraMap K T y))=RawPoint.affine (algebraMap K T x) (algebraMap K T y)
    rw [constant,constant]

/-- If the Frobenius-polynomial value at the native generic point has
degree zero, the polynomial acts as zero on the actual point group. -/
theorem readback (two : (2:K)≠0) (t : ℤ)
    (zeroDegree : BitEllipticGenericDegree.degree two (frobenius (frobenius (generator source))-
      t • frobenius (generator source)+(p:ℤ) • generator source)=0) (Q : Points K a b) :
    actual K t Q=0 := by
  let g := generic (K:=K) source
  let z := frobenius (frobenius (generator (K:=K) source))-
    t • frobenius (generator source)+(p:ℤ) • generator source
  obtain ⟨R,constant⟩ := degree_zero_constant source two z zeroDegree
  change includePoint R=actual T t g at constant
  have translated := maps_actual (translation source Q) t g
  change EllipticVeluScalarExtension.pointMap (translation source Q) (actual T t (generic (K:=K) source))=
    actual T t (EllipticVeluScalarExtension.pointMap (translation source Q) (generic (K:=K) source)) at translated
  rw [translated_generic,map_add] at translated
  change EllipticVeluScalarExtension.pointMap (translation source Q) (actual T t g)=
    actual T t g+actual T t (includePoint Q) at translated
  rw [←constant,translation_constants] at translated
  have zero : actual T t (includePoint Q)=0 := by
    apply add_left_cancel (a:=includePoint R)
    rw [add_zero,←translated]
  apply pointMap_injective (incl (a:=a) (b:=b) (K:=K))
  rw [maps_actual,map_zero,zero]

end BitEllipticFrobeniusReadback

set_option linter.hashCommand false in
#print axioms BitEllipticFrobeniusReadback.readback
