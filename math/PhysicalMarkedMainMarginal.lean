module

public import PhysicalRootedLaw
public import PhysicalMarkedPrimeUniform
public import PhysicalMarkedSourceRestriction
public import NativeMainIncomingUnifiedData

@[expose] public section

/-! Astra 6.2. Loss of normalized marked mass under the actual main-field setup and the accepted prime marginal on its same finite tape. -/
noncomputable section
namespace PhysicalMarkedMainMarginal
open Finset Filter Real FiniteExpectation OriginalFieldLaw IntegerInputScales FifthIncoming FifthWindowCase
open MainRoutedSchedule PhysicalAcceptedMoments FifthIncomingNormalization
open FifthIncomingAllPrimes (Incoming incomingData incomingRootGuard)
open FifthIncomingPublic (BaseFamily originalSampler markedMean)
open PhysicalJointPrimeMoments (first second)
open NativeWeightedPooledCentre (primeBias)
open scoped Classical Topology BigOperators
set_option maxRecDepth 21000
set_option maxHeartbeats 4900000

local instance {N : ℕ} (q : Incoming N) : NeZero q.val:=⟨(incomingData q).1.ne_zero⟩

abbrev Tape := PhysicalRootedLaw.Tape
def law (N M d : ℕ) (sp : 0<ShortScorePhysicalWidth.sigma N) (jp : 0<N.size) (mp : 0<envSize M) : Law Tape :=
  joint (PhysicalUnmarkedLaw.rational M mp) (fun _=>OriginalFiniteCoefficientLaw.vectors _ _ sp jp d)

def lift {S : Type*} (F : ℕ→ℕ→S→List (Option ℤ)→ℝ) (z : Tape×S) : ℝ :=
  F z.1.1.1 z.1.1.2 z.2 z.1.2

theorem measured {N n : ℕ} [NeZero N] (q : Incoming N) (dn : n+2=mainDegree N)
    (q2 : 2<q.val) (odd : Odd N) (rough : MainPrivateGenusLimit.Rough N)
    {F : Polynomial (ZMod 2)} (base : BaseFamily N n (M N) F)
    (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N)
    (jp : 0<N.size) (ep : 0<envSize (M N)) :
    let P:=law N (M N) (n+2) sp jp ep
    let f:=base.form
    let R:=PhysicalRootedLaw.mark (q:=q.val) f
    let A:=fun z : Tape=>accept (N:=N) z.1.1 z.1.2 (f z.1.1 z.1.2) z.2
    let save:=PhysicalRootedLaw.count P R (fun z=>if A z.1 then 1 else 0)
    let m:=PhysicalRootedLaw.count P R (fun _=>1)
    let b:=fun z : Tape×ZMod q.val=>SamplingPrimeThetaMoment.value (M N) z.1.1.1
    ∃S : SamplingPrimeMarkedMain.Setup N,∀(mp : 0<m) (_sa : 0<save) (k : ℕ),
      (conditioned (PhysicalRootedLaw.rooted P R mp) (fun z=>A z.1)).mean (fun z=>(b z)^k)=S.moment k:=by
  intro P f R A save m b
  have cy : 0<childY N:=Nat.pow_pos (by decide)
  have cu : 0<FifthChildAlgebra.cutoff N:=Nat.pow_pos (by decide)
  have sq : childY N≤(childY N)^2:=by simpa only [pow_one] using (Nat.pow_le_pow_right cy (show 1≤2 by decide))
  let S : SamplingPrimeMarkedMain.Setup N:=
    ⟨NeZero.pos N,odd,rough,n,dn,F,base,q.val,(incomingData q).1,q2,
      (incomingData q).2.2.trans (sq.trans (Nat.le_mul_of_pos_right _ cu)),large,sp⟩
  refine ⟨S,?_⟩
  intro mp sa k
  rw [PhysicalRootedLaw.accepted P R mp A sa]
  have h₁:=PhysicalRootedLaw.original (q:=q.val) N (M N) large sp jp ep f
    (fun Q r _ xs=>if accept (N:=N) Q r (f Q r) xs then (SamplingPrimeThetaMoment.value (M N) Q)^k else 0)
  have h₂:=PhysicalRootedLaw.original (q:=q.val) N (M N) large sp jp ep f
    (fun Q r _ xs=>if accept (N:=N) Q r (f Q r) xs then 1 else 0)
  change _=(_/_)
  exact congrArg₂ (fun x y : ℝ=>x/y) h₁ h₂

theorem mass (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → MainPrivateGenusLimit.Rough N →
    ∀(n : ℕ) (dn : n+2=mainDegree N) (q : Incoming N),
    ∀{F : Polynomial (ZMod 2)} (mon : F.Monic) (irr : Irreducible F) (fd : F.natDegree=n+2)
      (base : BaseFamily N n (M N) F) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N)
      (jp : 0<N.size) (ep : 0<envSize (M N)),
    let P:=law N (M N) (n+2) sp jp ep
    let f:=base.form
    let R:=PhysicalRootedLaw.mark (q:=q.val) f
    let A:=fun z : Tape=>accept (N:=N) z.1.1 z.1.2 (f z.1.1 z.1.2) z.2
    let s:=PhysicalRootedLaw.count P R (fun z=>if A z.1 then 1 else 0)
    let m:=PhysicalRootedLaw.count P R (fun _=>1)
    1/8≤m ∧ 1/16≤s ∧ ∀mp : 0<m,
      let J:=PhysicalRootedLaw.rooted P R mp
      1/2≤J.prob (fun z=>A z.1) ∧ 1-J.prob (fun z=>A z.1)≤48*exp (-H N):=by
  filter_upwards [PhysicalInternalGuardMass.original rh 1 zero_lt_one,PhysicalMarkedSourceRestriction.main rh grh,
    NativeRoutedMarkMass.lower rh grh,incomingRootGuard] with N guard retained massLo valid
  intro nz odd rough n dn q F mon irr fd base large sp jp ep P f R A s m
  let u:=originalSampler N large sp
  let f' := OriginalMainLocalCount.fieldForm (MainCommonPrintedBase.internal dn mon irr fd base)
  have id (g : ℕ→ℕ→ZMod q.val→List (Option ℤ)→ℝ) :
      markedMean u (M N) f' g=markedMean u (M N) f g:=
    NativeMainIncomingUnifiedData.sameSupport u f' f g g (fun _ hQ _ hr=>MainCommonPrintedBase.same dn mon irr fd base hQ hr) (fun _ _ _ _ _ _=>rfl)
  have mE : m=markedMean u (M N) f (fun _ _ (_:ZMod q.val) _=>1):=
    PhysicalRootedLaw.original (q:=q.val) N (M N) large sp jp ep f (fun _ _ _ _=>1)
  have sE : s=markedMean u (M N) f (fun Q r (_:ZMod q.val) xs=>if accept (N:=N) Q r (f Q r) xs then 1 else 0):=
    PhysicalRootedLaw.original (q:=q.val) N (M N) large sp jp ep f (fun Q r _ xs=>if accept (N:=N) Q r (f Q r) xs then 1 else 0)
  have m0 : 1/8≤m:=mE ▸ massLo n dn q f large sp
  obtain ⟨sl,sh,_⟩:=retained odd rough n dn q mon irr fd base large sp
  obtain ⟨de,eq⟩:=guard odd rough n q.val dn (incomingData q).1 (valid q).1 (incomingData q).2.2 mon irr fd base large sp
  simp only [one_mul] at de
  have d : m-s≤6*exp (-H N):=by
    rw [mE,sE,←id,←id]
    exact eq.le.trans de
  have low : 1/16≤s:=by rw [sE,←id];exact sl
  have half : m/2≤s:=by rw [mE,sE,←id,←id];exact sh
  refine ⟨m0,low,?_⟩
  intro mp J
  have ae : J.prob (fun z=>A z.1)=s/m:=PhysicalRootedLaw.mean P R mp _
  rw [ae]
  refine ⟨(le_div_iff₀ mp).mpr (by linarith only [half]),?_⟩
  rw [show 1-s/m=(m-s)/m by field_simp [mp.ne']]
  apply (div_le_iff₀ mp).mpr
  have h:=mul_le_mul_of_nonneg_right m0 (exp_pos (-H N)).le
  linarith only [d,h]
end PhysicalMarkedMainMarginal
#print axioms PhysicalMarkedMainMarginal.measured
#print axioms PhysicalMarkedMainMarginal.mass
