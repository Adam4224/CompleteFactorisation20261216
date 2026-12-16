module

public import BitGenusPlaneExceptions

@[expose] public section

/-! Astra 6.2. Rational curve charts with their Frobenius counts and
separation of classes supply the odd orbit injection used in the fibre bound. -/
noncomputable section
namespace BitGenusPlaneRealization
open LPPActualPicard LPPIntegralClass LPPWeilBox LPPTracePointCounts LPPGeometryTransfer
open CantorPointCountField CantorPointCountFibres CantorRawQuinticMass CantorRawQuinticFibre
open BitGenusPlaneExceptions
open scoped Polynomial Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {p : ℕ} [Fact p.Prime] [NeZero p] [Fact (1<p)] {a b : ℤ}

structure Charts (R : Regular p a b) where
  curve : PicStar R → (Base p)[X]
  counts : ∀ c, Chart p (curve c) ∧ traceCounts a b (curve c)
  separates : ∀ x y g h, MarkedFrom (curve x) g → MarkedFrom (curve y) h → orbit g=orbit h → x=y

def RationalCharts : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] [Fact (1<p)] (a b : ℤ) (R : Regular p a b),
    ¬(p:ℤ)∣b → (¬∃d : ℤ,d^2=deltaTwo p a b) → Nonempty (Charts R)

theorem marked_first {f g : (Base p)[X]} (mark : MarkedFrom f g) :
    projectiveCountOne g=countOne f := by
  rcases mark with ⟨deg,rfl⟩ | ⟨deg,r,root,rfl⟩
  · simp only [countOne,if_pos deg]
  · rw [countOne,if_neg (show f.natDegree≠5 by omega)]
    exact (CantorSexticMark.primeCounts deg root).1

theorem oddOrbit (charts : RationalCharts) : OddOrbitInput := by
  intro p _ _ _ a b R ord reg z order
  obtain ⟨C⟩ := charts p a b R ord reg
  let marked (c : PicStar R) := markedQuintic (oddPrime R.large) R.box.2.2.1
    (two_ne R.large) (C.counts c).1 (C.counts c).2
  let q (c : PicStar R) := (marked c).choose
  have cert (c : PicStar R) : MarkedFrom (C.curve c) (q c) ∧ q c∈orderFibre p z := by
    obtain ⟨mark,deg,sq,eq⟩ := (marked c).choose_spec
    exact ⟨mark,memOrderFibre.mpr ⟨deg,sq,by exact_mod_cast eq.trans order⟩⟩
  let dest (c : PicStar R) : ↥(orbitClasses p z) :=
    ⟨orbit (q c),Finset.mem_image.mpr ⟨q c,(cert c).2,rfl⟩⟩
  have inj : Function.Injective dest :=
    fun x y h => C.separates x y _ _ (cert x).1 (cert y).1 (congrArg Subtype.val h)
  refine ⟨⟨dest,inj⟩,?_⟩
  intro c
  have rep : representative (dest c)∈orbit (q c) := by
    change representative (dest c)∈(dest c).val
    rw [←representativeOrbit]
    exact memOrbit.mpr ⟨CantorRawQuinticOrbit.identity,CantorRawQuinticOrbit.transformIdentity _⟩
  have count := (orbitPointCount rep).2.2.1
  change Odd (projectiveCountOne (representative (dest c)))
  rw [count,marked_first (cert c).1]
  exact odd_count (oddPrime R.large) R.box.2.2.1 (C.counts c).2.1

theorem ofPlane (source : PlaneInput) : RationalCharts := by
  intro p _ _ _ a b R ord reg
  obtain ⟨C⟩ := source p a b R ord reg
  exact ⟨⟨C.plane,C.good,C.separates⟩⟩
end BitGenusPlaneRealization
set_option linter.hashCommand false in
#print axioms BitGenusPlaneRealization.oddOrbit
