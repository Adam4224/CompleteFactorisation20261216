module

public import LPPTracePointCounts

@[expose] public section

/-! Astra 6.2. Turn literal plane charts of the geometric Jacobian
correspondence into the raw-marked orbit realization. Choosing the
mark and checking the point-count order are already native. -/
noncomputable section
namespace LPPGeometryTransfer
open LPPActualPicard LPPIntegralClass LPPIntegralAutomorphisms
open LPPTracePointCounts LPPPicardQuintics LPPPrintedFibres LPPWeilBox
open CantorRawQuinticOrbit CantorRawQuinticMass CantorRawQuinticFibre
open CantorPointCountField
open scoped Polynomial
set_option maxHeartbeats 5000000
set_option maxRecDepth 11000

variable {K : Type*} [Field K] [Fintype K]

def stabilizerTransform (m : Move K) (f : K[X]) :
    Stabilizer (transform m f) ≃ Stabilizer f where
  toFun h := ⟨compose (compose m h.1) (reverse m),by
    rw [←transformCompose,←transformCompose,h.2,transformCompose,composeRight,transformIdentity]⟩
  invFun h := ⟨compose (compose (reverse m) h.1) m,by
    have back : transform (reverse m) (transform m f)=f := by
      rw [transformCompose,composeRight,transformIdentity]
    rw [←transformCompose,←transformCompose,back,h.2]⟩
  left_inv h := Subtype.ext (by simp only [composeAssoc,←composeAssoc (reverse m) m,composeLeft,
    identityLeft,composeRight,identityRight])
  right_inv h := Subtype.ext (by simp only [composeAssoc,←composeAssoc m (reverse m),composeRight,
    identityLeft,composeLeft,identityRight])

def transport {f g : K[X]} (h : g∈orbit f) : Stabilizer g ≃ Stabilizer f := by
  let m := (memOrbit.mp h).choose
  have e : transform m f=g := (memOrbit.mp h).choose_spec
  rw [←e]
  exact stabilizerTransform m f

variable {p : ℕ} [Fact p.Prime] [NeZero p] [Fact (1<p)] {a b : ℤ}

/-- The parts of the geometric source after the arithmetic module data:
plain projective chart with two trace identities, injectivity under
underlying isomorphism, and the actual marked automorphism injection. -/
structure PlaneGeometry (R : Regular p a b) where
  plane : PicStar R → (Base p)[X]
  good : ∀ x, Chart p (plane x) ∧ traceCounts a b (plane x)
  separates : ∀ (x y : PicStar R) g h,MarkedFrom (plane x) g → MarkedFrom (plane y) h →
    orbit g=orbit h → x=y
  marked_aut : ∀ (I : Pairs p a b) g,MarkedFrom (plane (Quotient.mk (pairSetoid R) I)) g →
    Stabilizer g ↪ Automorphism I.1

theorem oddPrime (large : 8100≤p) : Odd p :=
  (Fact.out : p.Prime).odd_of_ne_two (by omega)

theorem two_ne (large : 8100≤p) : (2:Base p)≠0 := by
  intro zero
  have h := (ZMod.natCast_eq_zero_iff 2 p).mp zero
  have small := Nat.le_of_dvd (by decide : 0<2) h
  omega

def fromPlane {R : Regular p a b} (G : PlaneGeometry R) (oddA : Odd a)
    (z : ℕ) (order : (weilPolynomial p a b).eval 1=z) : GeometricRealization R z := by
  let selected (c : PicStar R) := markedQuintic (oddPrime R.large) oddA (two_ne R.large)
    (G.good c).1 (G.good c).2
  let q (c : PicStar R) := (selected c).choose
  have certificate (c : PicStar R) :
      MarkedFrom (G.plane c) (q c) ∧ (q c).natDegree=5 ∧ Squarefree (q c) ∧
      GuardedCantorPopulation.orderOf (q c)=z := by
    obtain ⟨mark,deg,sq,c⟩ := (selected c).choose_spec
    exact ⟨mark,deg,sq,by exact_mod_cast c.trans order⟩
  let orbitChosen (c : PicStar R) : ↥(orbitClasses p z) :=
    ⟨orbit (q c),Finset.mem_image.mpr ⟨q c,memOrderFibre.mpr (certificate c).2,rfl⟩⟩
  let mk (I : Pairs p a b) := Quotient.mk (pairSetoid R) I
  refine ⟨fun I=>orbitChosen (mk I),?_ ,?_⟩
  · intro I J
    constructor
    · intro e
      have e' : orbit (q (mk I))=orbit (q (mk J)) := congrArg Subtype.val e
      exact (actual_isomorphic R I J).mp
        (G.separates (mk I) (mk J) _ _ (certificate _).1 (certificate _).1 e')
    · intro e
      exact congrArg orbitChosen ((actual_isomorphic R I J).mpr e)
  · intro I
    let c := orbitChosen (mk I)
    have mem : representative c∈orbit (q (mk I)) := by
      change representative c∈c.val
      rw [←representativeOrbit c]
      exact memOrbit.mpr ⟨identity,transformIdentity _⟩
    exact (transport mem).toEmbedding.trans (G.marked_aut I _ (certificate _).1)

def PlaneInput : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] [Fact (1<p)] (a b : ℤ)
    (R : Regular p a b) (_ : ¬(p:ℤ)∣b) (_ : ¬∃d : ℤ,d^2=deltaTwo p a b),
    Nonempty (PlaneGeometry R)

theorem geometricInput (G : PlaneInput) : GeometricInput := by
  intro p _ _ _ a b R odd ordinary regular z order
  obtain ⟨geo⟩ := G p a b R ordinary regular
  exact ⟨fromPlane geo odd z order⟩

theorem published_via_charts (H : OrderClassNumberInput) (G : PlaneInput) :
    GuardedCantorRecognition.PublishedFibres :=
  published (derive77 H) (geometricInput G)

end LPPGeometryTransfer

set_option linter.hashCommand false in
#print axioms LPPGeometryTransfer.published_via_charts
