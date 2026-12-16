module

public import LatePrivateRepresentedSupply
public import NativeLateMainOwnRare

@[expose] public section

/-! Astra 6.2. Pay setup loss and retained-mask scarcity in their own
laws before the shared private class is drawn. -/
noncomputable section
namespace LatePrivateFieldAcquisition
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M)
open FifthIncomingPublic (BaseFamily)
open NativeLateMainRootTape (sigmaPos)
open NativeLateMainJointLaw (law accepted)
open NativeLateMainSchedule (sigma)
open LateAuxiliarySchedule (reserve)
open PrivateWindowMinimum (represented)
open MainPrivateGenusLimit (Rough)
open LatePrivateRepresentedSupply (descendants)
open FiniteExpectation OriginalFieldLaw
open scoped Classical BigOperators Topology
set_option maxRecDepth 19000
set_option maxHeartbeats 5300000

theorem acceptedGood {α : Type*} (P : Law α) (A bad : α→Prop) (ε δ : ℝ)
    (setup : 1-P.prob A≤ε) (scarce : (conditioned P A).prob bad≤δ) :
    1-(ε+δ)≤P.prob (fun z=>A z ∧ ¬bad z) := by
  let K:=conditioned P A
  have hit : P.prob A*K.prob bad=P.prob (fun z=>A z ∧ bad z) := by
    change P.prob A*(conditioned P A).mean (fun z=>if bad z then 1 else 0)=_
    rw [conditionalIntegral]
    apply P.congr
    intro z _
    by_cases a : A z <;> by_cases b : bad z <;> simp [keep,a,b]
  have one : P.prob A≤1 := (P.mono (g:=fun _=>1) (fun z _=>by split <;> norm_num)).trans_eq (P.mean_const 1)
  have nn : 0≤K.prob bad := K.mean_nonneg (fun _ _=>by split <;> norm_num)
  have lost : P.prob (fun z=>A z ∧ bad z)≤δ := by
    rw [←hit]
    exact (mul_le_of_le_one_left nn one).trans scarce
  have cut : P.prob (fun z=>A z ∧ ¬bad z)+P.prob (fun z=>A z ∧ bad z)=P.prob A := by
    unfold Law.prob
    rw [←P.mean_add]
    apply P.congr
    intro z _
    by_cases h : A z <;> by_cases b : bad z <;> simp [h,b]
  linarith only [setup,lost,cut]

theorem original {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(pos : 0<N),∀[NeZero N],Odd N → Rough N →
    ∀n,n+2=mainDegree N → ∀{b : Polynomial (ZMod 2)},Irreducible b → b.Monic → b.natDegree=n+2 →
    ∀(F : BaseFamily N n (M N) b) (large : 64≤N.size) (env : 0<envSize (M N)),
    let P:=law k N (M N) (n+2) large env
    let A:=accepted (N:=N) F.form
    let absent:=fun z=>MainPhysicalPrivateQuota.misses pos (KalaiOuterAcceptance.scale_covers N)
      (represented (LatePrivateSourceCoverage.mask true large F.form (descendants (k:=k) large F.form) z)) (reserve k/32)
    1-(3*exp (-H N)+(D N)^(-2*B N))≤P.prob (fun z=>A z ∧ ¬absent z) := by
  have small : 0<reserve k/32 := by unfold LateAuxiliarySchedule.reserve LateAuxiliarySchedule.epsilon;positivity
  filter_upwards [LatePrivateRepresentedSupply.physical late rh grh (reserve k/32) small,
    NativeLateMainUnmarkedGuard.original late rh 1 zero_lt_one] with N supply setup
  intro pos nz odd rough n dn b irr mon degree F large env P A absent
  apply acceptedGood P A absent
  · let C:=OriginalFiniteCoefficientLaw.vectors (sigma k N) N.size (sigmaPos k large)
      ((by decide : 0<64).trans_le large) (n+2)
    have eq : P.prob A=originalMean (M N)
        (fun Q r=>C.prob (PhysicalAcceptedMoments.accept (N:=N) Q r (F.form Q r))) :=
      PhysicalUnmarkedLaw.integrate C (M N) env
        (fun Q r xs=>if PhysicalAcceptedMoments.accept (N:=N) Q r (F.form Q r) xs then 1 else 0)
    rw [eq]
    simpa only [one_mul] using setup odd rough dn F (sigmaPos k large) ((by decide : 0<64).trans_le large)
  · exact (supply pos odd rough n dn irr mon degree F large env).2
end LatePrivateFieldAcquisition
set_option linter.hashCommand false in
#print axioms LatePrivateFieldAcquisition.original
