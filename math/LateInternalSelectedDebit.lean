module

public import LateInternalDepths
public import LateInternalCountTail
public import PhysicalMomentSelection

@[expose] public section

/-! Astra 6.2. Debiting an arbitrary same-field event against the actual guarded recursive count. -/
noncomputable section
namespace LateInternalSelectedDebit
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M y)
open LateInternalProfile (eligible)
open LateInternalGeometry (cut)
open NativeLateMainSchedule NativeLateMainIncoming NativeLateMainRootTape NativeLateMainJointLaw
open LateInternalReferenceBudget (scale)
open LateInternalCountError (observed potential)
open LateInternalSiteProjection (sumAt)
open OriginalMainCalibration (Mode)
open FifthIncomingPublic (BaseFamily markedMean)
open NativeWeightedPooledCentre (primeBias)
open PhysicalEarlyDeterministicMoments (Fits)
open MainPrivateGenusLimit (Rough)
open OriginalFieldLaw
open scoped Classical Topology
set_option maxHeartbeats 5500000
set_option maxRecDepth 18000
local instance {k N : ℕ} (q : Incoming k N) : NeZero q.val:=⟨(incomingData q).1.ne_zero⟩

private theorem nonnegative {q n : ℕ} (k N e : ℕ) (o : PhysicalPointTest.Request (cut k N e))
    (f : FieldIncidences.Form (n+2)) (Q r : ℕ) (t : ZMod q) (xs : List (Option ℤ)) :
    0≤observed k N e o f Q r t xs := by
  unfold observed potential
  split
  · split
    · exact le_rfl
    · unfold LateInternalCountError.hits
      exact Finset.sum_nonneg (fun v _=>((PhysicalPointTest.test o).unit _).1)
  · exact le_rfl

theorem all {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀j : ℕ,
      let e:=levelBits k N (j+1)
      ∀[NeZero N],Odd N → Rough N →
      ∀q : Incoming k N,q.val≤2^e → ∀o : Mode e (cut k N e) ω ω0,
      ∀n,n+2=mainDegree N → ∀{B₂ : Polynomial (ZMod 2)},Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
      ∀(base : BaseFamily N n (M N) B₂) (large : 64≤N.size) (env : 0<envSize (M N)),
      let P:=law k N (M N) (n+2) large env
      let R:=PhysicalRootedLaw.mark (q:=q.val) base.form
      let A:=accepted (N:=N) base.form
      let mass:=PhysicalRootedLaw.count P R (fun _=>1)
      let c:=scale k N e q.val o.ask
      let Z:=fun Q r (t : ZMod q.val) xs=>observed k N e o.ask (base.form Q r) Q r t xs
      0<c ∧ 0<mass ∧ ∀mp : 0<mass,
        let J:=PhysicalRootedLaw.rooted P R mp
        let K:=conditioned J (fun z=>A z.1)
        let X:=lift Z
        let η:=8*LateInternalCountTail.charge*(D N)^(-7*B N)
        ∀(bad : Tape×ZMod q.val → Prop) (Y : Tape×ZMod q.val → ℝ),
          (∀z,Y z≤X z) →
          J.mean (keep bad Y)≤3*c*J.prob bad+sqrt η*(2*c) ∧
          K.mean (keep bad Y)≤3*c*K.prob bad+sqrt (2*η)*(2*c) := by
  filter_upwards [LateInternalDepths.all late,LateInternalCountMoments.both late rh grh ω (1/100) ω0 (by norm_num),
    LateInternalCountTail.both late rh grh ω ω0] with N levels moments tails
  intro j e nz odd rough q qc o n dn b irr mon bd base large env P R A mass c Z
  have eligible:=levels j
  obtain ⟨cp,mp,fit⟩:=moments e eligible odd rough q qc o n dn irr mon bd base large env
  obtain ⟨_,tail⟩:=tails e eligible odd rough q qc o n dn irr mon bd base large env
  refine ⟨cp,mp,?_⟩
  intro pos J K X η bad Y sub
  have x0 (z : Tape×ZMod q.val) : 0≤X z :=
    nonnegative k N e o.ask (base.form z.1.1.1 z.1.1.2) z.1.1.1 z.1.1.2 z.2 z.1.2
  exact ⟨PhysicalMomentSelection.debit J X Y bad cp (fit pos).1 (fun z _=>x0 z) (fun z _=>sub z) (tail pos).1,
    PhysicalMomentSelection.debit K X Y bad cp (fit pos).2 (fun z _=>x0 z) (fun z _=>sub z) (tail pos).2⟩

end LateInternalSelectedDebit
set_option linter.hashCommand false in
#print axioms LateInternalSelectedDebit.all
