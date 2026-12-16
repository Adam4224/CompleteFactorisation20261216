module

public import BitGenusThetaRealization
public import BitGenusThetaGauss
public import BitGenusThetaPrincipalParts
public import BitGenusRosatiBound
public import BitGenusThetaSmooth

@[expose] public section

/-! The surface criterion. Tangent lines on a geometric divisor descend
with that divisor. The period group, the Abel map, the double cover, the
equation, and polarized separation are all constructed in this file's
import closure. Existence of the surface data is a separate problem. -/
noncomputable section
namespace BitGenusTheta
open LPPActualPicard LPPWeilBox BitGenusPeriodic BitGenusGeometricMark BitGenusCurveDescent
open BitGenusWittCM BitGenusDelignePolarization BitGenusThetaSections BitGenusLatticeCurves
open BitGenusThetaSmooth BitGenusRosati
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 1000000

variable {p : ℕ} [Fact p.Prime] {a b : ℤ} {I : Pairs p a b}

/-- Data on a geometric support. The offset measures how far the support
is from being fixed. Translation identifies tangent directions. -/
structure Tangents (I : Pairs p a b) extends Gauss (A I) (Option (Closure p)) where
  offset : A I
  stableClass : ∀ x, F I x - offset ∈ S ↔ x ∈ S
  equivariant : ∀ x ∈ S, tangent (F I x - offset) =
    (tangent x).map (frobenius (Closure p) p)

namespace Tangents
variable (T : Tangents I) (R : Regular p a b) (ord : ¬(p:ℤ)∣b)

def geom : Geometric I := ⟨T.toGauss.divisor,T.offset,T.stableClass⟩

def shift : A I := (lang I R ord (n := 1) (by decide) (-T.offset)).choose

theorem shift_spec : F I (T.shift R ord) - T.shift R ord = -T.offset :=
  (lang I R ord (n := 1) (by decide) (-T.offset)).choose_spec

abbrev C := (T.geom.descend R ord).curve R ord

def line : Line p (Closure p) (T.C R ord) where
  q z := T.tangent (z.val - T.shift R ord)
  onto l := by
    obtain ⟨x,hx,he⟩ := T.toGauss.onto l
    refine ⟨⟨x + T.shift R ord,?_⟩,?_⟩
    · change x + T.shift R ord - T.shift R ord ∈ T.S
      rwa [add_sub_cancel_right]
    · change T.tangent (x + T.shift R ord - T.shift R ord) = l
      rw [add_sub_cancel_right,he]
  fibers u v := by
    let t := T.shift R ord
    change T.tangent (v.val - t) = T.tangent (u.val - t) ↔ _
    rw [T.toGauss.fibers (x := u.val - t) (y := v.val - t) u.property v.property]
    change _ ↔ v = u ∨ v = (T.geom.descend R ord).divisor.flip u
    rw [sub_left_inj,sub_eq_iff_eq_add]
    rw [show T.c - (u.val-t) + t = T.c + (t+t) - u.val by abel]
    refine or_congr Subtype.ext_iff.symm ⟨fun e => Subtype.ext e,fun e => ?_⟩
    exact congrArg (fun z : (T.C R ord).Point => z.val) e
  base z := by
    let t := T.shift R ord
    have eq : F I t - t = -T.offset := T.shift_spec R ord
    change T.tangent (F I z.val - t) = (T.tangent (z.val - t)).map _
    rw [← T.equivariant (z.val-t) z.property,map_sub,sub_eq_iff_eq_add.mp eq]
    congr 1
    abel

def branchDirections : Set (Option (Closure p)) :=
  {l | ∃ z ∈ T.S, T.c - z = z ∧ T.tangent z = l}

theorem branches : (T.line R ord).branches = T.branchDirections := by
  let t := T.shift R ord
  ext l
  constructor
  · rintro ⟨z,hz,h⟩
    have e : T.c + (t+t) - z.val = z.val := congrArg Subtype.val hz
    exact ⟨z.val - t,z.property,by
      calc
        _ = T.c + (t+t) - z.val - t := by abel
        _ = _ := by rw [e],h⟩
  · rintro ⟨x,hx,he,h⟩
    refine ⟨⟨x+t,?_⟩,Subtype.ext ?_,?_⟩
    · change x+t-t ∈ T.S
      rwa [add_sub_cancel_right]
    · change T.c + (t+t) - (x+t) = x+t
      rw [show T.c + (t+t) - (x+t) = T.c - x + t by abel,he]
    · change T.tangent (x+t-t) = l
      rwa [add_sub_cancel_right]

end Tangents

/-- The smooth-divisor arguments are only used after the dimension
and intersection argument has excluded every other component type. -/
structure Surface (R : Regular p a b) (ord : ¬(p:ℤ)∣b) (I : Pairs p a b) where
  components : Components p a b
  principal : components.square = 2
  support : components.SingleSmooth → Tangents I
  poles : ∀ h r, Nonempty (((support h).line R ord).LocalData r)

variable {R : Regular p a b} {ord : ¬(p:ℤ)∣b}

theorem Surface.smooth (S : Surface R ord I) (reg : ¬∃d : ℤ,d^2=deltaTwo p a b) :
    S.components.SingleSmooth := S.components.smooth R ord reg S.principal

def Surface.sections (S : Surface R ord I) (reg : ¬∃d : ℤ,d^2=deltaTwo p a b) :
    Sections R ord I where
  theta := (S.support (S.smooth reg)).geom
  line := (S.support (S.smooth reg)).line R ord
  spaces r := ⟨(Classical.choice (S.poles _ r)).functions (six R ord _)⟩

structure Surfaces (R : Regular p a b) (ord : ¬(p:ℤ)∣b) where
  surface : ∀ I : Pairs p a b, Surface R ord I
  lift : ∀ I J h k, Related ((surface I).support h).branchDirections
    ((surface J).support k).branchDirections → SmallMap R I J

def Surfaces.system (S : Surfaces R ord) (reg : ¬∃d : ℤ,d^2=deltaTwo p a b) :
    System R ord where
  sectionData I := (S.surface I).sections reg
  compare I J related := by
    change Related (((S.surface I).support _).line R ord).branches
      (((S.surface J).support _).line R ord).branches at related
    rw [Tangents.branches,Tangents.branches] at related
    exact BitGenusRosati.isometry R ord reg (S.lift I J _ _ related)

def SurfaceInput : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] [Fact (1<p)] (a b : ℤ) (R : Regular p a b),
    ∀ ord : ¬(p:ℤ)∣b, (¬∃d : ℤ,d^2=deltaTwo p a b) →
    ∀ D : Common R, (∀ I, Polarized D I) → Nonempty (Surfaces R ord)

theorem sections (source : SurfaceInput) : SectionInput := by
  intro p _ _ _ a b R ord reg D h
  obtain ⟨S⟩ := source p a b R ord reg D h
  exact ⟨S.system reg⟩

theorem from_surfaces (source : SurfaceInput) : JacobianInput :=
  jacobian_of_sections (sections source)

theorem realization_of_surfaces (source : SurfaceInput) : RealizationInput :=
  fromJacobian (from_surfaces source)

theorem orbit_of_surfaces (source : SurfaceInput) : BitGenusPlaneExceptions.OddOrbitInput :=
  orbit (sections source)

end BitGenusTheta
set_option linter.hashCommand false in
#print axioms BitGenusTheta.from_surfaces
set_option linter.hashCommand false in
#print axioms BitGenusTheta.realization_of_surfaces
set_option linter.hashCommand false in
#print axioms BitGenusTheta.orbit_of_surfaces
