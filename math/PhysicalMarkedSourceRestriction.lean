module

public import PhysicalInternalGuardMass
public import NativeRoutedMarkMass
import all FifthIncomingPublic

@[expose] public section

/-! Astra 6.2. Retaining the accepted part of the original joint root-count law on each main incoming prime. -/
noncomputable section
namespace PhysicalMarkedSourceRestriction
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainPrivateGenusLimit (Rough)
open FifthOwnRationalPopulation (timeTop)
open PhysicalAcceptedMoments MainCommonPrintedBase OriginalMainLocalCount
open FifthIncomingAllPrimes (Incoming incomingData incomingRootGuard)
open FifthIncomingPublic (originalSampler markedMean)
open private markedMono from FifthIncomingPublic
open scoped Classical Topology BigOperators
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

local instance {N : ℕ} (q : Incoming N) : NeZero q.val := ⟨(incomingData q).1.ne_zero⟩

theorem main (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → Rough N →
    ∀(n : ℕ) (dn : n+2=mainDegree N) (q : Incoming N),
    ∀{F : Polynomial (ZMod 2)} (mon : F.Monic) (irr : Irreducible F) (fd : F.natDegree=n+2)
      (base : FifthIncomingPublic.BaseFamily N n (M N) F) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
    let u:=originalSampler N large sp
    let f:=fieldForm (internal dn mon irr fd base)
    let A:=fun Q r=>accept (N:=N) Q r (base.form Q r)
    let ν:=markedMean u (M N) f (q:=q.val)
    let mass:=ν (fun _ _ _ _=>1)
    let saved:=ν (fun Q r _ xs=>if A Q r xs then 1 else 0)
    1/16≤saved ∧ mass/2≤saved ∧ ∀X : ℕ→ℕ→ZMod q.val→List (Option ℤ)→ℝ,
      (∀Q r t xs,0≤X Q r t xs) →
      ν (fun Q r t xs=>if A Q r xs then X Q r t xs else 0)/saved≤16*ν X := by
  have et : Tendsto (fun N=>exp (-H N)) atTop (𝓝 0):=tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp timeTop)
  filter_upwards [PhysicalInternalGuardMass.original rh 1 zero_lt_one,
    NativeRoutedMarkMass.lower rh grh,incomingRootGuard,et.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/96))]
    with N guard lower valid limit
  intro nz odd rough n dn q F mon irr fd base large sp u f A ν mass saved
  have m : (1:ℝ)/8≤mass:=lower n dn q f large sp
  obtain ⟨lost,eq⟩:=guard odd rough n q.val dn (incomingData q).1 (valid q).1 (incomingData q).2.2 mon irr fd base large sp
  simp only [one_mul] at lost
  have cut : mass-saved≤6*exp (-H N):=eq.le.trans lost
  have sl : (1:ℝ)/16≤saved:=by linarith only [cut,limit,m]
  refine ⟨sl,by linarith only [cut,limit,m],?_⟩
  intro X non
  let Y:=fun Q r t xs=>if A Q r xs then X Q r t xs else 0
  have cont : ν Y≤ν X:=markedMono u (M N) f Y X (fun Q _ r _ t xs _=>by
    dsimp only [Y];split
    · rfl
    · exact non Q r t xs)
  have zn : 0≤ν X:=by
    have eq0:=FifthIncomingPublic.scaleOnMarks u (M N) f 0 X
    have ident : (fun Q r t xs=>0*X Q r t xs)=(fun _ _ _ _=>0):=by funext;simp
    rw [ident,zero_mul] at eq0
    exact eq0 ▸ markedMono u (M N) f (fun _ _ _ _=>0) X (fun Q _ r _ t xs _=>non Q r t xs)
  apply (div_le_iff₀ ((by norm_num : (0:ℝ)<1/16).trans_le sl)).mpr
  have pay:=mul_le_mul_of_nonneg_left sl zn
  exact cont.trans (by linarith only [pay])

end PhysicalMarkedSourceRestriction
#print axioms PhysicalMarkedSourceRestriction.main
