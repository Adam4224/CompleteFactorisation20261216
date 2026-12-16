module

public import LateInternalGuard
public import LateInternalCountError
public import LateInternalSiteStatistics
public import NativeLateMainJointFits

@[expose] public section

/-! Astra 6.2. Original and accepted joint moments of the executed, guarded count at every moving internal depth. -/
noncomputable section
namespace LateInternalCountMoments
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

private theorem pay {c m z p s b η ε : ℝ} (cp : 0<c) (m8 : (1:ℝ)/8≤m) (ep : 0<ε)
  (raw : z≤c^2*(2*p+2*s+4*b)) (p1 : p≤ε/256) (s1 : s≤ε/256)
  (b1 : b≤3*η) (e1 : η≤ε/256) : z/(m*c^2)≤ε:=by
  apply (div_le_iff₀ (mul_pos ((by norm_num : (0:ℝ)<1/8).trans_le m8) (sq_pos_of_pos cp))).mpr
  have h:=mul_le_mul_of_nonneg_right m8 ep.le
  have u:2*p+2*s+4*b≤ε*m:=by linarith only [p1,s1,b1,e1,h,ep,mul_comm m ε]
  exact raw.trans ((mul_le_mul_of_nonneg_left u (sq_nonneg _)).trans_eq (by ring))

theorem original {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (ω ε : ℝ) (ω0 : 0<ω) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀e,eligible k N e → Rough N →
      ∀q : Incoming k N,q.val≤2^e → ∀o : Mode e (cut k N e) ω ω0,
      ∀n,n+2=mainDegree N → ∀{B₂ : Polynomial (ZMod 2)},Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
      ∀(base : BaseFamily N n (M N) B₂) (large : 64≤N.size),
      let c:=scale k N e q.val o.ask
      let Z:=fun Q r (t : ZMod q.val) xs=>observed k N e o.ask (base.form Q r) Q r t xs
      let ν:=markedMean (originalSampler k N large) (M N) base.form (q:=q.val)
      let mass:=ν (fun _ _ _ _=>1)
      0<c ∧ (1:ℝ)/8≤mass ∧ ν (fun Q r t xs=>(Z Q r t xs-c*primeBias (M N) Q)^2)/(mass*c^2)≤ε:=by
  apply LateInternalProfile.uniform (LateInternalProfile.live late)
  intro e₀ fit
  have pp : 0<ε/256:=by positivity
  filter_upwards [LateInternalSiteStatistics.original late rh grh e₀ fit ω (ε/256) ω0 pp,
    LateInternalCountError.original late rh grh e₀ fit ω ω0,
    LateInternalCountError.decay.eventually (gt_mem_nhds pp),
    (PhysicalLateAuxiliaryErrors.decay 0).2.1.eventually (gt_mem_nhds pp),
    LateInternalGuard.cutoff,PhysicalLateMainAssembly.denominator late rh,
    FifthOwnRationalPopulation.fieldAndWidthTop.1.eventually_ge_atTop 32] with N site coeff small fee lim bad field
  intro rough q qc o n dn B₂ irr mon bd base large c Z ν mass
  let e:=e₀ N
  let X:=fun Q r (t : ZMod q.val) xs=>potential k N e o.ask (base.form Q r) Q r t xs
  let S:=fun Q r (t : ZMod q.val) (_ : List (Option ℤ))=>sumAt k N e Q r t o.ask
  have ⟨cp,m8,den,_⟩:=site q qc o n dn large base.form
  have co:=coeff n dn q qc o (fun p hp hy=>rough p hp (hy.trans lim)) irr mon bd base large
  have mix:=LateInternalGuard.square (N:=N) (originalSampler k N large) base.form c cp field X S
  have cc : ν (fun Q r t xs=>(X Q r t xs/c-S Q r t xs/c)^2)≤ε/256:=co.2.trans small.le
  exact ⟨cp,m8,pay cp m8 ep mix cc den (bad n dn q large base.form) fee.le⟩

theorem both {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (ω ε : ℝ) (ω0 : 0<ω) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀e,eligible k N e → ∀[NeZero N],Odd N → Rough N →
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
        Fits J (lift Z) c ε ∧ Fits (conditioned J (fun z=>A z.1)) (lift Z) c ε:=by
  obtain ⟨κ,kp,transfer⟩:=NativeLateMainJointFits.both late rh ε ep
  filter_upwards [transfer,original late rh grh ω κ ω0 kp] with N fits raw
  intro e ok nz odd rough q qc o n dn B₂ irr mon bd base large env P R A mass c Z
  obtain ⟨cp,_,price⟩:=raw e ok rough q qc o n dn irr mon bd base large
  obtain ⟨pos,law⟩:=fits odd rough n dn q base large env
  exact ⟨cp,pos,fun mp=>law mp Z c cp price⟩
end LateInternalCountMoments
#print axioms LateInternalCountMoments.original
#print axioms LateInternalCountMoments.both
