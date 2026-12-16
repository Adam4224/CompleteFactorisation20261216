module

public import LateInternalDepths
public import LateInternalCountTail
public import LateInternalSelectedDebit
public import LateInternalOctaveBudget

@[expose] public section

/-! Astra 6.2. A selected parent subcount paid in the original unnormalized root measure at every late main depth. -/
noncomputable section
namespace LateInternalOriginalDebit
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
open OriginalFieldLaw FiniteExpectation
open LateInternalOctaveNormalization (weight mode weightNonneg)
open scoped Classical Topology
set_option maxHeartbeats 5500000
set_option maxRecDepth 18000
local instance {k N : ℕ} (q : Incoming k N) : NeZero q.val:=⟨(incomingData q).1.ne_zero⟩

open MainSelectedBand (MarkFunction)
theorem all {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀j : ℕ,
      let e:=levelBits k N (j+1)
      ∀[NeZero N],Odd N → Rough N →
      ∀q : Incoming k N,q.val≤2^cut k N e →
      ∀p (lo : 2^cut k N e≤p) (hi : 2*p≤2^e),
      ∀n,n+2=mainDegree N → ∀{b : Polynomial (ZMod 2)},Irreducible b → b.Monic → b.natDegree=n+2 →
      ∀(base : BaseFamily N n (M N) b) (large : 64≤N.size) (env : 0<envSize (M N)),

      let ν:=markedMean (originalSampler k N large) (M N) base.form (q:=q.val)
      let o:=mode lo hi
      let Z:=fun Q r (s : ZMod q.val) xs=>observed k N e o.ask (base.form Q r) Q r s xs
      let η:=8*LateInternalCountTail.charge*(D N)^(-7*B N)
      ∀(bad : MarkFunction q.val Prop) (Y : MarkFunction q.val ℝ),
        (∀Q r s xs,Y Q r s xs≤weight k N e p*Z Q r s xs) →
        ν (fun Q r s xs=>if bad Q r s xs then Y Q r s xs else 0)≤
        ((D N)^(23:ℝ)/(q.val:ℝ))*(3*ν (fun Q r s xs=>if bad Q r s xs then 1 else 0)+6*sqrt η) := by
  filter_upwards [LateInternalDepths.all late,LateInternalSelectedDebit.all late rh grh 1 zero_lt_one,
    LateInternalOctaveBudget.budget rh grh late,NativeLateMainMark.original late rh,geometry] with N levels select prices marks geom
  intro j e nz odd rough q qc p bot top n dn b irr mon bd base large env ν o Z η bad Y sub
  let P:=law k N (M N) (n+2) large env
  let R:=PhysicalRootedLaw.mark (q:=q.val) base.form
  let mass:=PhysicalRootedLaw.count P R (fun _=>1)
  let w:=weight k N e p
  let U:=(D N)^(23:ℝ)/(q.val:ℝ)
  let c:=scale k N e q.val o.ask
  have qe : q.val≤2^e := qc.trans (bot.trans ((by omega : p≤2*p).trans top))
  obtain ⟨_,mp,deb⟩:=select j odd rough q qe o n dn irr mon bd base large env
  let J:=PhysicalRootedLaw.rooted P R mp
  let T:=fun z : NativeLateMainJointLaw.Tape×ZMod q.val=>bad z.1.1.1 z.1.1.2 z.2 z.1.2
  let X:=lift Z
  have project (F : MarkFunction q.val ℝ) : J.mean (lift F)*mass=ν F := by
    change (PhysicalRootedLaw.rooted P R mp).mean (lift F)*mass=_
    rw [PhysicalRootedLaw.mean]
    change PhysicalRootedLaw.count P R (lift F)/mass*mass=ν F
    rw [div_mul_cancel₀ _ mp.ne']
    exact NativeLateMainJointLaw.original (k:=k) large env base.form F
  have per:= (deb mp T X (fun _=>le_rfl)).1
  change J.mean (keep T X)≤3*c*J.prob T+sqrt η*(2*c) at per
  have w0:=weightNonneg k N e p
  have U0 : 0≤U:=div_nonneg (rpow_nonneg (zero_le_one.trans geom.1) _) (Nat.cast_nonneg _)
  have cap : w*c≤U:=prices e q.val p (levels j) (incomingData q).1 (incomingData q).2.1.le qc bot top
  have pb := SameFieldMeasure.probNonneg J T
  have pay : w*J.mean (keep T X)≤U*(3*J.prob T+2*sqrt η) := calc
    _ ≤ w*(3*c*J.prob T+sqrt η*(2*c)) := mul_le_mul_of_nonneg_left per w0
    _ = (w*c)*(3*J.prob T+2*sqrt η) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right cap (add_nonneg (mul_nonneg (by norm_num) pb) (mul_nonneg (by norm_num) (sqrt_nonneg _)))
  have selected : J.mean (keep T (lift Y))≤w*J.mean (keep T X) := by
    rw [←J.mean_scale]
    apply J.mono
    intro z _
    by_cases hit:T z
    · simpa only [keep,if_pos hit] using! sub z.1.1.1 z.1.1.2 z.2 z.1.2
    · simp only [keep,if_neg hit,mul_zero,le_refl]
  have prior : J.prob T*mass=ν (fun Q r s xs=>if bad Q r s xs then 1 else 0) := project (fun Q r s xs=>if bad Q r s xs then 1 else 0)
  have left : J.mean (keep T (lift Y))*mass=ν (fun Q r s xs=>if bad Q r s xs then Y Q r s xs else 0) := project (fun Q r s xs=>if bad Q r s xs then Y Q r s xs else 0)
  have massEq : mass=ν (fun _ _ _ _=>1) := NativeLateMainJointLaw.original (k:=k) (q:=q.val) large env base.form (fun _ _ _ _=>1)
  have bound : mass≤3:=massEq.le.trans (marks n dn q large base.form).2.1
  rw [←left,←prior]
  calc
    _ ≤ (U*(3*J.prob T+2*sqrt η))*mass := mul_le_mul_of_nonneg_right (selected.trans pay) mp.le
    _ = U*(3*(J.prob T*mass)+(2*sqrt η)*mass) := by ring
    _ ≤ U*(3*(J.prob T*mass)+(2*sqrt η)*3) := mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_left bound (mul_nonneg (by norm_num) (sqrt_nonneg _))) _) U0
    _ = _ := by dsimp only [U];ring

end LateInternalOriginalDebit
set_option linter.hashCommand false in
#print axioms LateInternalOriginalDebit.all
