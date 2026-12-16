module

public import LatePrivatePhysicalSearchCode
public import LatePrivateSourceList

@[expose] public section

/-! Astra 6.2. This is the late private source driver with the actual
internal finite machine as its continuation, on the original field tape. -/
noncomputable section
namespace LatePrivatePhysicalSearch
open Filter Finset FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M)
open FifthIncomingPublic (BaseFamily)
open MainPrivateGenusLimit (Rough)
open MainRoutedSchedule (route)
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)
open MainInternalDepthFirst (budgetScale)
open MainPrivateScreenReports (State launchable)
open MainParentChildIncidences (tapeForm)
open LateInternalRecursiveMachine (FamilyTape)
open LatePrivateSourceList (Tapes execute)
open LateInternalExecutedRecognition (internal)
open LateMainSourceFirstStep (Child address bound)
open LateMainSourceNativeSearch (bad)
open LateMainSourceSearch (NextPrice)
open CantorPointCountFibres
open FastEllipticTargetOnly (TargetTriples)
open PrivateWindowMinimum (represented)
open LatePrivateSourceCoverage (mask)
open KalaiClassLaw (Reduced)
open NativeLateMainJointLaw (Tape law accepted)
open OriginalFieldLaw FiniteExpectation
open scoped Topology Classical
set_option maxRecDepth 27000
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 4096

theorem completed {k : ℕ} (indexed : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : LPPPointCountFibres) {c : ℝ} (cp : 0<c) (models : TargetTriples c) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → Rough N →
    ∀(n : ℕ),n+2=mainDegree N →
    ∀{G : Polynomial (ZMod 2)},Irreducible G → G.Monic → G.natDegree=n+2 →
    ∀(base : BaseFamily N n (M N) G) (large : 64≤N.size) (env : 0<envSize (M N)) (z : Tape),
    z∈(law k N (M N) (n+2) large env).support → accepted (N:=N) base.form z →
    ∀(a : Reduced N), a∈represented (mask (k:=k) true large base.form (bad (k:=k) large base.form) z) →
    ∀s : State a.a,launchable N s → a.a≤N → ∀fieldBad : ℤ,
    budgetScale N*((univ : Finset (Addresses k N z.1.1 z.1.2 s.factors)).filter
      (fun ts=>(physicalRun k N n z.1.1 z.1.2 (base.form z.1.1 z.1.2) z.2 fieldBad s.factors ts).failedFlag=true)).card≤
    N.size*Fintype.card (Addresses k N z.1.1 z.1.2 s.factors) := by
  filter_upwards [LatePrivateSourceList.completed indexed rh grh lpp cp models,
    LateInternalAtPhysicalRoot.launchMarked indexed rh grh, LateInternalExecutedRecognition.gates indexed rh lpp cp models]
    with N loop price gate
  intro nz odd rough n deg G irr mon bd base large env z hz ac a ha s ready fit fieldBad
  have rz : z.1∈(PhysicalUnmarkedLaw.rational (M N) env).support := (mem_sigma.mp hz).1
  obtain ⟨hQ,hr⟩:=mem_product.mp rz
  have ⟨len,support⟩:=LateMainSourceWordSupport.joint large env hz
  let f:=base.form z.1.1 z.1.2
  let F:=tapeForm z.1.1 z.1.2 f z.2
  have unit : IsUnit (z.1.1:ZMod N) := (PhysicalFieldSetup.returned z.1.1 z.1.2 f z.2 F ac).qUnit
  letI : ∀i : Fin 5,Fintype (Coins k N z.1.1 z.1.2 i) := fun i=>inferInstance
  have next (i : Fin 5) : NextPrice (k:=k) (bad (k:=k) large base.form i) z.1.1 z.1.2 f z.2
      (descend k N n z.1.1 z.1.2 f z.2 fieldBad i) := by
    intro q t mark good
    have r := price rough n deg irr mon bd base large z.1.1 hQ z.1.2 hr unit z.2 len support
      (route i) (address q) t (bound q) mark good
      (internal k N n z.1.1 z.1.2 F) fieldBad () (gate deg base z.1.1 hQ z.1.2 hr z.2 support)
    exact r
  rw [runMatches]
  exact loop odd rough n deg irr mon bd base large z hQ hr len support true a ha s ready fit fieldBad
    (descend k N n z.1.1 z.1.2 f z.2 fieldBad) next

theorem fromWeightedClasses {k : ℕ} (indexed : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (lpp : LPPPointCountFibres) {cT cS : ℝ} (t0 : 0<cT) (s0 : 0<cS)
    (source : FastEllipticWeightedSource.WeightedClasses cT cS)
    (hasse : FastEllipticWeightedSource.HasseLower) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → Rough N →
    ∀(n : ℕ),n+2=mainDegree N →
    ∀{G : Polynomial (ZMod 2)},Irreducible G → G.Monic → G.natDegree=n+2 →
    ∀(base : BaseFamily N n (M N) G) (large : 64≤N.size) (env : 0<envSize (M N)) (z : Tape),
    z∈(law k N (M N) (n+2) large env).support → accepted (N:=N) base.form z →
    ∀(a : Reduced N), a∈represented (mask (k:=k) true large base.form (bad (k:=k) large base.form) z) →
    ∀s : State a.a,launchable N s → ∀fieldBad : ℤ,
    budgetScale N*((univ : Finset (Addresses k N z.1.1 z.1.2 s.factors)).filter
      (fun ts=>(physicalRun k N n z.1.1 z.1.2 (base.form z.1.1 z.1.2) z.2 fieldBad s.factors ts).failedFlag=true)).card≤
    N.size*Fintype.card (Addresses k N z.1.1 z.1.2 s.factors) :=
  by
    obtain ⟨cp,model⟩:=FastEllipticWeightedSource.published t0 s0 source hasse
    filter_upwards [completed indexed rh grh lpp cp model.target,eventually_ge_atTop (4:ℕ)] with N result four
    intro nz odd rough n deg G irr mon bd base large env z hs ac a ha st ready fieldBad
    have fits : a.a≤N := by
      have sq : a.a^2≤4*N := a.leading_square_bound
      by_contra! h
      nlinarith only [sq,Nat.mul_le_mul four (Nat.le_refl N),Nat.mul_self_lt_mul_self h]
    exact result odd rough n deg irr mon bd base large env z hs ac a ha st ready fits fieldBad

end LatePrivatePhysicalSearch
set_option linter.hashCommand false in
#print axioms LatePrivatePhysicalSearch.completed



set_option linter.hashCommand false in
#print axioms LatePrivatePhysicalSearch.fromWeightedClasses
