module

public import LateInternalCountMoments
public import LateInternalStrongTail
public import PhysicalDeterministicHalf

@[expose] public section

/-! Astra 6.2. Half-mean failure for both finite laws at every admissible internal depth of each late schedule. -/
noncomputable section
namespace LateInternalCountTail
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open FifthIncomingNormalization (M)
open LateInternalProfile (eligible)
open LateInternalGeometry (cut)
open NativeLateMainSchedule NativeLateMainIncoming NativeLateMainRootTape NativeLateMainJointLaw
open LateInternalReferenceBudget (scale)
open LateInternalCountError (observed potential)
open LateInternalSiteProjection (sumAt)
open OriginalMainCalibration (Mode)
open FifthIncomingPublic (BaseFamily markedMean)
open PhysicalLateCountArithmetic (exceeds)
open NativeWeightedPooledCentre (primeBias)
open MainPrivateGenusLimit (Rough)
open OriginalFieldLaw
open scoped Classical Topology
set_option maxHeartbeats 6500000
set_option maxRecDepth 18000
local instance {k N : ℕ} (q : Incoming k N) : NeZero q.val:=⟨(incomingData q).1.ne_zero⟩

def charge : ℝ:=LateInternalStrongTail.C+11

private theorem addPrice {T U V J C η : ℝ} (t : T≤U+V+J) (u : U≤(C+7)*η)
    (v : V≤η) (j : J≤3*η) : T≤(C+11)*η:=by linarith

theorem original {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀e,eligible k N e → Rough N →
      ∀q : Incoming k N,q.val≤2^e → ∀o : Mode e (cut k N e) ω ω0,
      ∀n,n+2=mainDegree N → ∀{B₂ : Polynomial (ZMod 2)},Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
      ∀(base : BaseFamily N n (M N) B₂) (large : 64≤N.size),
      let c:=scale k N e q.val o.ask
      let Z:=fun Q r (t : ZMod q.val) xs=>observed k N e o.ask (base.form Q r) Q r t xs
      let ν:=markedMean (originalSampler k N large) (M N) base.form (q:=q.val)
      let mass:=ν (fun _ _ _ _=>1)
      0<c ∧ (1:ℝ)/8≤mass ∧ ν (fun Q r t xs=>exceeds (c/20) (Z Q r t xs-c*primeBias (M N) Q))≤charge*(D N)^(-7*B N):=by
  apply LateInternalProfile.uniform (LateInternalProfile.live late)
  intro e₀ fit
  filter_upwards [LateInternalSiteStatistics.original late rh grh e₀ fit ω 1 ω0 zero_lt_one,
    LateInternalStrongTail.original late rh grh e₀ fit ω ω0,
    LateInternalGuard.cutoff,PhysicalLateMainAssembly.denominator late rh] with N center coeff lim bad
  intro rough q qc o n dn B₂ irr mon bd base large c Z ν mass
  let e:=e₀ N
  let X:=fun Q r (t : ZMod q.val) xs=>potential k N e o.ask (base.form Q r) Q r t xs
  let S:=fun Q r (t : ZMod q.val) (_ : List (Option ℤ))=>sumAt k N e Q r t o.ask
  obtain ⟨cp,m8,_,site⟩:=center q qc o n dn large base.form
  have co:=coeff n dn q qc o (fun p hp hy=>rough p hp (hy.trans lim)) irr mon bd base large
  have mix:=LateInternalGuard.tail (N:=N) (M:=M N) (originalSampler k N large) base.form c cp X S
  exact ⟨cp,m8,addPrice mix co.2.2 site (bad n dn q large base.form)⟩

theorem both {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀e,eligible k N e → ∀[NeZero N],Odd N → Rough N →
      ∀q : Incoming k N,q.val≤2^e → ∀o : Mode e (cut k N e) ω ω0,
      ∀n,n+2=mainDegree N → ∀{B₂ : Polynomial (ZMod 2)},Irreducible B₂ → B₂.Monic → B₂.natDegree=n+2 →
      ∀(base : BaseFamily N n (M N) B₂) (large : 64≤N.size) (env : 0<envSize (M N)),
      let P:=law k N (M N) (n+2) large env
      let R:=PhysicalRootedLaw.mark (q:=q.val) base.form
      let A:=accepted (N:=N) base.form
      let mass:=PhysicalRootedLaw.count P R (fun _=>1)
      let Z:=fun Q r (t : ZMod q.val) xs=>observed k N e o.ask (base.form Q r) Q r t xs
      let X:=lift Z
      0<mass ∧ ∀mp : 0<mass,
        let J:=PhysicalRootedLaw.rooted P R mp
        let K:=conditioned J (fun z=>A z.1)
        let fee:=8*charge*(D N)^(-7*B N)
        J.prob (fun z=>J.mean X/2< |X z-J.mean X|)≤fee ∧ K.prob (fun z=>K.mean X/2< |X z-K.mean X|)≤2*fee:=by
  filter_upwards [original late rh grh ω ω0,LateInternalCountMoments.both late rh grh ω (1/100) ω0 (by norm_num),
    massBounds late rh,FifthOwnRationalPopulation.fieldAndWidthTop.1.eventually_ge_atTop 2000,geometry] with N tail moments marks big geo
  intro e ok nz odd rough q qc o n dn B₂ irr mon bd base large env P R A mass Z X
  let c:=scale k N e q.val o.ask
  let b:=fun z : Tape×ZMod q.val=>primeBias (M N) z.1.1.1
  let T:=fun Q r (t : ZMod q.val) xs=>exceeds (c/20) (Z Q r t xs-c*primeBias (M N) Q)
  let ν:=markedMean (originalSampler k N large) (M N) base.form (q:=q.val)
  let m:=ν (fun _ _ _ _=>1)
  obtain ⟨cp,pos,fit⟩:=moments e ok odd rough q qc o n dn irr mon bd base large env
  obtain ⟨_,ml,raw⟩:=tail e ok rough q qc o n dn irr mon bd base large
  obtain ⟨_,saved,ret⟩:=marks odd rough n dn q base large env
  refine ⟨pos,?_⟩
  intro mp J K fee
  have good (z : Tape×ZMod q.val) (hz : z∈J.support) : 1≤b z ∧ b z≤134/100:=by
    have hQ : z.1.1.1∈fieldPrimes (M N):=(mem_product.mp (mem_sigma.mp (mem_product.mp hz).1).1).1
    dsimp only [b,primeBias]
    rw [Nat.totient_prime (fieldPrimeData hQ).1]
    exact PhysicalSourceRationalCentre.bounds big hQ
  have cn : 0≤charge:=by
    unfold charge LateInternalStrongTail.C
    have z : 0≤54+3*MainRoutedEarlyResidual.closePrice:=by norm_num [MainRoutedEarlyResidual.closePrice]
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) z) (by norm_num)
  have weight:=mul_nonneg cn (rpow_nonneg (zero_le_one.trans geo.1) (-7*B N))
  have rr : ν T/m≤fee:=by
    apply (div_le_iff₀ ((by norm_num : (0:ℝ)<1/8).trans_le ml)).mpr
    have p:=mul_le_mul_of_nonneg_left ml weight
    change ν T≤charge*(D N)^(-7*B N) at raw
    dsimp only [fee]
    linarith only [raw,p]
  have eq:=(normalized (k:=k) large env base.form T mp ((by norm_num : (0:ℝ)<1/16).trans_le saved)).1
  have use : J.mean (fun z=>exceeds (c/20) (X z-c*b z))≤fee:=eq.le.trans rr
  exact PhysicalDeterministicHalf.both J (fun z=>A z.1) X b cp (ret mp).1 (fit mp).1.1 (fit mp).2.1 good use
end LateInternalCountTail
#print axioms LateInternalCountTail.original
#print axioms LateInternalCountTail.both
