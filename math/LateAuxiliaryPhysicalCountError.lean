module

public import PhysicalLateAuxiliaryJointMoments
import all PhysicalLateAuxiliaryJointMoments

@[expose] public section

/-! Astra 6.2. The quadratic error behind the fixed late auxiliary
global moment, on the exact physical unmarked or marked word. -/
noncomputable section
namespace LateAuxiliaryPhysicalCountError
open Filter Finset Real FiniteExpectation OriginalFieldLaw FifthIncoming FifthIncomingPublic
open AuxiliaryPrintedScales LateAuxiliarySchedule LateAuxiliaryDensity LateAuxiliaryWindow
open LateAuxiliaryPrimeMoments LateAuxiliaryPhysicalLaw
open LateAuxiliaryProjectionReference (weightedReference)
open OriginalMainCalibration (Mode)
open LateAuxiliaryWeightedProjection (bias)
open scoped Classical Topology BigOperators
open private baseLe ownSquare from PhysicalLateAuxiliaryJointMoments
set_option maxHeartbeats 11400000
set_option maxRecDepth 26000

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {j : ℕ} (late : 12≤j)
    {R : Row} (row : R∈table j) (ω : ℝ) (ω0 : 0<ω) (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀S : Setup j N,S.row=R → S.p.Coprime S.q →
      Irreducible S.binary → S.binary.Monic → S.binary.natDegree=S.n+2 →
      ∀o : Mode (parentExp j S.row N) (exponent j S.row N) ω ω0,
      let T := S.data
      let m := PhysicalRootedLaw.count (raw T) (mark T) (fun _=>1)
      let d := weightedReference S.q S.p o.ask
      let X := fun z : PhysicalRootedLaw.Tape×ZMod S.q=>
        LateAuxiliaryPhysicalCountFit.count T S.p o.ask z.1.1.1 z.1.1.2 z.2 z.1.2
      0<d ∧ 0<m ∧ ∀mp : 0<m,
        let J := PhysicalRootedLaw.rooted (raw T) (mark T) mp
        J.mean (fun z=>(X z/d-bias (fieldHeight j N) z.1.1.1)^2)≤ε := by
  filter_upwards [LateAuxiliaryPrimePrices.actual late 1 zero_lt_one,
    LateAuxiliaryPhysicalPrimeMoments.setupRate rh late 1 (by norm_num),
    PhysicalLateAuxiliaryActual.marked rh grh late row ω ω0 ε ep,
    PhysicalLateAuxiliaryActual.own rh grh late row ω ω0 ε ep,
    requestCaps late row] with N room rate marked own caps
  intro S eq pq irr mon bd o T m d X
  subst R
  have basep : 0<baseCut j N := Nat.pow_pos (by decide)
  obtain ⟨large,_,_,top,_,_,_,_⟩ := room (baseCut j N) basep (baseLe late N)
  have rough : ∀l : ℕ,l.Prime → l≤baseCut j N → ¬l∣N :=
    fun l p small=>S.rough l p (small.trans top)
  have called := (caps S.q S.p S.qp S.ppos S.request).2.2
  have ptop := (room S.p S.ppos called).2.2.2.1
  have tag : N.Coprime S.p := (Nat.coprime_of_dvd (fun l pr dv=>
    S.rough l pr ((Nat.le_of_dvd S.ppos dv).trans ptop))).symm
  have positive : 0<m := (rate S).1
  rcases S.kind with one|⟨pr,lo⟩
  · have eqSquare := ownSquare S one o.ask
    have massOne : m=1 := (unmarkedCount T one (fun _=>1)).trans ((raw T).mean_const 1)
    have u : 0<d ∧ originalMean (fieldHeight j N) (fun Q a=>DyadicCoefficientDraw.tape (noise N) N.size (S.n+2)
        (fun xs=>(LateAuxiliaryPhysicalCountFit.count T S.p o.ask Q a 0 xs/d-bias (fieldHeight j N) Q)^2))≤ε := by
      dsimp only [T,d]
      cases S with
      | mk pos odd hrough n deg bin base row registered q kind p pp req env =>
        change q=1 at one
        subst q
        obtain ⟨dp,_tail,e⟩ := own n p deg pp tag req rough bin irr mon bd base large env o
        rw [AuxiliaryCleanTape.tapeEq large] at e
        exact ⟨dp,e⟩
    refine ⟨u.1,positive,?_⟩
    intro mp J
    rw [PhysicalRootedLaw.mean,show PhysicalRootedLaw.count (raw T) (mark T) (fun _=>1)=m from rfl,massOne,div_one]
    exact eqSquare.le.trans u.2
  · letI : Fact S.q.Prime := ⟨pr⟩
    obtain ⟨dp,_ml,_mu,_tail,e⟩ := marked S.n S.q S.p S.degree S.ppos pq tag lo S.request rough
      S.binary irr mon bd S.base large o
    have num := LateAuxiliaryPhysicalCountFit.maskedNumerator T S.p o.ask pr large
      (fun Q _ _ _ z=>(z/d-bias (fieldHeight j N) Q)^2)
    have den := LateAuxiliaryPhysicalCountFit.markedNumerator T pr large (fun _ _ _ _=>1)
    refine ⟨dp,positive,?_⟩
    intro mp J
    rw [PhysicalRootedLaw.mean,num,den]
    exact e

end LateAuxiliaryPhysicalCountError
#print axioms LateAuxiliaryPhysicalCountError.original
