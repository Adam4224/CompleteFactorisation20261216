module

public import NativeLateMainJointMoments
public import PhysicalEarlyDeterministicMoments
import all PhysicalEarlyDeterministicMoments

@[expose] public section

/-! Astra 6.2. A single raw centred L² estimate suffices for all printed
normalized count moments on both actual finite late main laws. -/
noncomputable section
namespace NativeLateMainJointFits

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open NativeLateMainIncoming NativeLateMainRootTape NativeLateMainJointLaw
open FifthIncomingNormalization (M)
open FifthIncomingPublic (BaseFamily markedMean)
open NativeWeightedPooledCentre (primeBias)
open PhysicalEarlyDeterministicMoments (Fits)
open PhysicalJointPrimeMoments (first second firstPos)
open MainPrivateGenusLimit (Rough)
open FiniteExpectation OriginalFieldLaw
open scoped Classical BigOperators Topology
open private assemble from PhysicalEarlyDeterministicMoments
set_option maxRecDepth 23000
set_option maxHeartbeats 8500000

local instance {k N : ℕ} (q : Incoming k N) : NeZero q.val := ⟨(incomingData q).1.ne_zero⟩

theorem both {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (ε : ℝ) (ep : 0<ε) :
    ∃κ : ℝ,0<κ ∧
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → Rough N →
      ∀n,n+2=mainDegree N → ∀q : Incoming k N,
      ∀{B₂ : Polynomial (ZMod 2)} (base : BaseFamily N n (M N) B₂)
        (large : 64≤N.size) (env : 0<envSize (M N)),
      let P := law k N (M N) (n+2) large env
      let R := PhysicalRootedLaw.mark (q:=q.val) base.form
      let A := accepted (N:=N) base.form
      let mass := PhysicalRootedLaw.count P R (fun _=>1)
      let ν := markedMean (originalSampler k N large) (M N) base.form (q:=q.val)
      0<mass ∧ ∀mp : 0<mass,
        let J := PhysicalRootedLaw.rooted P R mp
        let K := conditioned J (fun z=>A z.1)
        ∀X : ℕ→ℕ→ZMod q.val→List (Option ℤ)→ℝ,∀c : ℝ,0<c →
          ν (fun Q r t xs=>(X Q r t xs-c*primeBias (M N) Q)^2)/
            (ν (fun _ _ _ _=>1)*c^2)≤κ →
          Fits J (lift X) c ε ∧ Fits K (lift X) c ε := by
  obtain ⟨d,dp,rad⟩ := PhysicalPrimeMomentTransfer.ratioRadius first second ε firstPos ep
  let h := min 1 (min d ε/6)
  have hp : 0<h := lt_min zero_lt_one (div_pos (lt_min dp ep) (by norm_num))
  have hu : h≤1 := min_le_left _ _
  have hh : 6*h≤min d ε := by linarith only [(min_le_right 1 (min d ε/6) : h≤min d ε/6)]
  have cost := hh.trans (min_le_right d ε)
  have size := hh.trans (min_le_left d ε)
  have ratio (a b : ℝ) (ma : |a-first|≤6*h) (mb : |b-second|≤6*h) :=
    rad a b (ma.trans size) (mb.trans size)
  refine ⟨h^2/2,half_pos (sq_pos_of_pos hp),?_⟩
  filter_upwards [NativeLateMainJointMoments.both late rh h hp] with N facts
  intro nz odd rough n deg q B₂ base large env P R A mass ν
  obtain ⟨pos,moment⟩ := facts odd rough n deg q base large env
  refine ⟨pos,?_⟩
  intro mp J K X c cp e
  let b := fun z : Tape×ZMod q.val=>primeBias (M N) z.1.1.1
  let Y := lift X
  let F := fun Q r (t : ZMod q.val) xs=>(X Q r t xs-c*primeBias (M N) Q)^2
  obtain ⟨half,bounds,o,t,o',t'⟩ := moment mp
  have shape : (fun z: Tape×ZMod q.val=>(Y z/c-b z)^2)=(fun z=>(1/c^2)*lift F z) := by
    funext z
    dsimp only [Y,b,lift,F]
    field_simp [cp.ne']
  have actual : J.mean (fun z=>(Y z/c-b z)^2)=ν F/(ν (fun _ _ _ _=>1)*c^2) := by
    rw [shape,J.mean_scale]
    change 1/c^2*(PhysicalRootedLaw.rooted P R mp).mean (lift F)=_
    rw [PhysicalRootedLaw.mean,NativeLateMainJointLaw.original (k:=k) large env base.form F]
    have massEq : mass=ν (fun _ _ _ _=>1) :=
      NativeLateMainJointLaw.original (k:=k) (q:=q.val) large env base.form (fun _ _ _ _=>1)
    change 1/c^2*(ν F/mass)=_
    rw [massEq]
    ring
  have raw : J.mean (fun z=>(Y z/c-b z)^2)≤h^2/2 := actual.le.trans e
  have acc : K.mean (fun z=>(Y z/c-b z)^2)≤h^2 :=
    (PhysicalPrimeSetupTransfer.square J (fun z=>A z.1) (fun z=>Y z/c) b (h^2/2) half raw).trans_eq (by ring)
  have books (z) (hz : z∈K.support) : |b z|≤2 := bounds z (PhysicalPrimeSetupTransfer.supported J (fun z=>A z.1) hz)
  exact ⟨assemble J Y b c ε h cp hp hu cost ratio bounds o t
        (raw.trans (div_le_self (sq_nonneg _) (by norm_num))),
    assemble K Y b c ε h cp hp hu cost ratio books o' t' acc⟩

end NativeLateMainJointFits
