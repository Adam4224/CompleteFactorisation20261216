module

public import PhysicalLateMainIncomingHalf
public import PhysicalMomentSelection

@[expose] public section

/-! Astra 6.2. Same-field selection against the physical complete source
octave count of the actual rounded late main schedule. -/
noncomputable section
namespace LateMainSourceSelection
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M)
open MainRoutedSchedule (Bands)
open NativeLateMainSchedule NativeLateMainIncoming NativeLateMainRootTape NativeLateMainJointLaw
open NativeLateMainProjection (scale)
open FifthIncomingPublic (BaseFamily markedMean)
open PhysicalLateMainObservation (observed potential)
open MainPrivateGenusLimit (Rough)
open OriginalFieldLaw FiniteExpectation
open scoped Classical Topology
set_option maxHeartbeats 6500000
set_option maxRecDepth 17500
local instance {k N : ℕ} (q : Incoming k N) : NeZero q.val := ⟨(incomingData q).1.ne_zero⟩

def charge : ℝ := 8*PhysicalLateMainPrices.tailPrice

theorem nonnegative {n q : ℕ} [NeZero q] (k N : ℕ) (i : Fin 5) (s Q r : ℕ) (t : ZMod q)
    (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) :
    0≤observed k N i s Q r t f xs := by
  unfold observed potential
  split
  · exact sum_nonneg (fun v _=>(sourcePointUnit f t v xs).1)
  · exact le_rfl

theorem both {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → Rough N →
      ∀i s,Bands N i s → ∀q : Incoming k N,q.val≤childCeiling k N i →
      ∀n,n+2=mainDegree N → ∀{B₂ : Polynomial (ZMod 2)},Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
      ∀(base : BaseFamily N n (M N) B₂) (large : 64≤N.size) (env : 0<envSize (M N)),
      let P:=law k N (M N) (n+2) large env
      let R:=PhysicalRootedLaw.mark (q:=q.val) base.form
      let A:=accepted (N:=N) base.form
      let mass:=PhysicalRootedLaw.count P R (fun _=>1)
      let c:=scale k N i s q.val
      let Z:=fun Q r (t : ZMod q.val) xs=>observed k N i s Q r t (base.form Q r) xs
      0<c ∧ 0<mass ∧ ∀mp : 0<mass,
        let J:=PhysicalRootedLaw.rooted P R mp
        let K:=conditioned J (fun z=>A z.1)
        let X:=lift Z
        let η:=charge*(D N)^(-7*B N)
        ∀(bad : Tape×ZMod q.val→Prop) (Y : Tape×ZMod q.val→ℝ),
          (∀z,Y z≤X z) →
          J.mean (keep bad Y)≤3*c*J.prob bad+sqrt η*(2*c) ∧
          K.mean (keep bad Y)≤3*c*K.prob bad+sqrt (2*η)*(2*c) := by
  filter_upwards [PhysicalLateMainIncomingMoments.all late rh grh (1/100) (by norm_num),
    PhysicalLateMainIncomingHalf.original late rh grh] with N moments tails
  intro nz odd rough i s band q qc n deg B₂ irr mon bd base large env P R A mass c Z
  obtain ⟨cp,positive,fit⟩:=moments odd rough i s band q qc n deg irr mon bd base large env
  obtain ⟨_,tail⟩:=tails odd rough i s band q qc n deg irr mon bd base large env
  refine ⟨cp,positive,?_⟩
  intro mp J K X η bad Y sub
  have nn (z : Tape×ZMod q.val) : 0≤X z :=
    nonnegative k N i s z.1.1.1 z.1.1.2 z.2 (base.form z.1.1.1 z.1.1.2) z.1.2
  exact ⟨PhysicalMomentSelection.debit J X Y bad cp (fit mp).1 (fun z _=>nn z) (fun z _=>sub z) (tail mp).1,
    PhysicalMomentSelection.debit K X Y bad cp (fit mp).2 (fun z _=>nn z) (fun z _=>sub z) (tail mp).2⟩

end LateMainSourceSelection
set_option linter.hashCommand false in
#print axioms LateMainSourceSelection.both
