module

public import PhysicalAllFixedTagMoments
public import PhysicalTopPrintedReference
public import PhysicalPrintedMomentTransfer
public import PhysicalEarlyPrintedReference
import all PhysicalPrintedMomentTransfer

@[expose] public section

/-! Astra 6.2. Transfer of moment limits to the actual denominator-weighted normalizer. -/
noncomputable section
namespace PhysicalAllFixedTagPrintedMoments
open Filter Real Finset FifthIncoming FifthWindowCase IntegerInputScales OriginalMainLocalCount
open MainRoutedSchedule FifthOwnRationalPopulation PhysicalAcceptedMoments MainCommonPrintedBase OriginalFieldLaw
open FiniteExpectation PhysicalJointPrimeMoments PhysicalEarlyDeterministicMoments
open scoped Classical Topology
open private move from PhysicalPrintedMomentTransfer
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

theorem actual (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → MainPrivateGenusLimit.Rough N →
    ∀(n : ℕ) (j : Fin 5) (p : ℕ) (dn : n+2=mainDegree N),Tagged N j p →
    ∀{F : Polynomial (ZMod 2)} (mon : F.Monic) (irr : Irreducible F) (fd : F.natDegree=n+2)
      (base : FifthIncomingPublic.BaseFamily N n (fieldHeight N) F)
      (sp : 0<ShortScorePhysicalWidth.sigma N) (jp : 0<N.size) (mp : 0<envSize (fieldHeight N)),
    let M:=fieldHeight N
    let P:=OriginalFiniteCoefficientLaw.vectors (ShortScorePhysicalWidth.sigma N) N.size sp jp (n+2)
    let J:=joint (PhysicalUnmarkedLaw.rational M mp) (fun _=>P)
    let f:=fieldForm (internal dn mon irr fd base)
    let X:=fun z : Tape (ℕ×ℕ) (List (Option ℤ))=>
      ((MainRoutedRaw.ordinaryPoints N n j p z.1.1 z.1.2 (f z.1.1 z.1.2) z.2).card:ℝ)
    let pass:=fun z : Tape (ℕ×ℕ) (List (Option ℤ))=>accept (N:=N) z.1.1 z.1.2 (base.form z.1.1 z.1.2) z.2
    let w:=PhysicalEarlyPrintedReference.normalizer N j p
    0<w ∧ Fits J X w ε ∧ Fits (conditioned J pass) X w ε:=by
  let K:=4+|first|+3*|second|
  have kp : 0<K:=by dsimp only [K];linarith only [abs_nonneg first,abs_nonneg second]
  let h:=min 1 (min ε (ε/K))
  have hp : 0<h:=lt_min zero_lt_one (lt_min ep (div_pos ep kp))
  have hu : h≤1:=min_le_left _ _
  have he : h≤ε:=(min_le_right _ _).trans (min_le_left _ _)
  have price : K*h≤ε:=by
    rw [mul_comm K h]
    exact (le_div_iff₀ kp).mp ((min_le_right _ _).trans (min_le_right _ _) : h≤ε/K)
  filter_upwards [PhysicalAllFixedTagMoments.original rh grh h hp,
    PhysicalEarlyPrintedReference.band rh (1+h) (by linarith only [hp]),
    PhysicalTopPrintedReference.band rh (1+h) (by linarith only [hp]),
    PhysicalTopPrimeLimit.original rh grh 1 zero_lt_one,
    PhysicalEarlyPrimeLimit.original rh grh 1 zero_lt_one] with N moments bands topBand top positive
  intro nz odd rough n j p dn tag F mon irr fd base sp jp mp M P J f X pass w
  let v:=PhysicalAllFixedTagMoments.referenceAt N j p
  have refs : 0<v ∧ v/(1+h)≤w ∧ w≤(1+h)*v:=by
    by_cases lower : j.val<3
    · simp only [v,PhysicalAllFixedTagMoments.referenceAt,if_pos lower]
      exact ⟨(positive n j p dn lower tag rough (internal dn mon irr fd base)).1,bands j p lower⟩
    · have upper : route j=0:=by fin_cases j <;> norm_num at lower <;> norm_num [route,Matrix.cons_val_succ]
      simp only [v,PhysicalAllFixedTagMoments.referenceAt,if_neg lower]
      exact ⟨(top n dn rough mon irr fd base j p upper tag).1,topBand j p upper⟩
  obtain ⟨vp,lo,hi⟩:=refs
  obtain ⟨raw,cond⟩:=moments odd rough n j p dn tag mon irr fd base sp jp mp
  exact ⟨(div_pos vp (by linarith only [hp])).trans_le lo,
    move J X vp hp hu he price lo hi raw,move (conditioned J pass) X vp hp hu he price lo hi cond⟩

end PhysicalAllFixedTagPrintedMoments
#print axioms PhysicalAllFixedTagPrintedMoments.actual
