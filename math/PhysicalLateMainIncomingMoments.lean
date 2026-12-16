module

public import PhysicalLateMainComplete
public import NativeLateMainJointFits

@[expose] public section

/-! Astra 6.2. First and second moments and their ratio for the complete physical incoming count, before and after setup. -/
noncomputable section
namespace PhysicalLateMainIncomingMoments
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open MainRoutedSchedule (Bands)
open NativeLateMainSchedule NativeLateMainIncoming NativeLateMainJointLaw
open FifthIncomingNormalization (M)
open FifthIncomingPublic (BaseFamily)
open NativeLateMainProjection (scale)
open PhysicalLateMainObservation (observed)
open MainPrivateGenusLimit (Rough)
open PhysicalEarlyDeterministicMoments (Fits)
open OriginalFieldLaw
open scoped Classical Topology
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
local instance {k N : ℕ} (q : Incoming k N) : NeZero q.val := ⟨(incomingData q).1.ne_zero⟩

theorem all {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → Rough N → ∀i s,Bands N i s →
      ∀q : Incoming k N,q.val≤childCeiling k N i → ∀n,n+2=mainDegree N →
      ∀{B₂ : Polynomial (ZMod 2)},Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
      ∀(base : BaseFamily N n (M N) B₂) (large : 64≤N.size) (env : 0<envSize (M N)),
      let P:=law k N (M N) (n+2) large env
      let R:=PhysicalRootedLaw.mark (q:=q.val) base.form
      let A:=accepted (N:=N) base.form
      let mass:=PhysicalRootedLaw.count P R (fun _=>1)
      let c:=scale k N i s q.val
      let Z:=fun Q r (t : ZMod q.val) xs=>observed k N i s Q r t (base.form Q r) xs
      0<c ∧ 0<mass ∧ ∀mp : 0<mass,
        let J:=PhysicalRootedLaw.rooted P R mp
        Fits J (lift Z) c ε ∧ Fits (conditioned J (fun z=>A z.1)) (lift Z) c ε := by
  obtain ⟨κ,kp,adapter⟩:=NativeLateMainJointFits.both late rh ε ep
  filter_upwards [adapter,PhysicalLateMainComplete.original late rh grh κ kp] with N fits main
  intro nz odd rough i s band q qc n dn F irr mon bd base large env P R A mass c Z
  obtain ⟨cp,_,actual,_⟩:=main rough i s band q qc n dn irr mon bd base large
  obtain ⟨positive,finish⟩:=fits odd rough n dn q base large env
  exact ⟨cp,positive,fun mp=>finish mp Z c cp actual⟩
end PhysicalLateMainIncomingMoments
#print axioms PhysicalLateMainIncomingMoments.all
