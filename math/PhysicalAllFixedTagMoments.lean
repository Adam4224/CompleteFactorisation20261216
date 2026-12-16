module

public import PhysicalEarlyDeterministicMoments
public import PhysicalTopPrimeLimit
import all PhysicalEarlyDeterministicMoments

@[expose] public section

/-! Astra 6.2. Three limiting moments of the same actual fixed-tag experiment before and after field setup, on all five displayed source routes. -/
noncomputable section
namespace PhysicalAllFixedTagMoments
open Filter Real Finset FifthIncoming FifthWindowCase IntegerInputScales OriginalMainLocalCount
open MainRoutedSchedule FifthOwnRationalPopulation PhysicalAcceptedMoments MainCommonPrintedBase OriginalFieldLaw
open FiniteExpectation PhysicalJointPrimeMoments
open PhysicalEarlyDeterministicMoments (Fits)
open private assemble from PhysicalEarlyDeterministicMoments
open scoped Classical Topology
set_option maxRecDepth 19000
set_option maxHeartbeats 3900000

def referenceAt (N : ℕ) (j : Fin 5) (p : ℕ) : ℝ :=
  if j.val<3 then reference (rationalCutoff N) (fieldHeight N) (sourceWidth N j) p*MainRoutedEarlyNormalization.density N j 1
  else PhysicalTopPrimeLimit.reference N p

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ε : ℝ) (ep : 0<ε) :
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
    let v:=referenceAt N j p
    let pass:=fun z : Tape (ℕ×ℕ) (List (Option ℤ))=>accept (N:=N) z.1.1 z.1.2 (base.form z.1.1 z.1.2) z.2
    Fits J X v ε ∧ Fits (conditioned J pass) X v ε := by
  obtain ⟨d,dp,rad⟩:=PhysicalPrimeMomentTransfer.ratioRadius first second ε firstPos ep
  let h:=min 1 (min d ε/6)
  have hp : 0<h:=lt_min zero_lt_one (div_pos (lt_min dp ep) (by norm_num))
  have hu : h≤1:=min_le_left _ _
  have hh : 6*h≤min d ε:=by linarith only [(min_le_right 1 (min d ε/6) : h≤min d ε/6)]
  have cost:=hh.trans (min_le_right d ε)
  have size:=hh.trans (min_le_left d ε)
  have ratio (a b : ℝ) (ma : |a-first|≤6*h) (mb : |b-second|≤6*h) :=
    rad a b (ma.trans size) (mb.trans size)
  filter_upwards [PhysicalJointPrimeMoments.original rh h hp,PhysicalJointPrimeMoments.guarded rh h hp,
    PhysicalEarlyPrimeLimit.original rh grh (h^2/2) (half_pos (sq_pos_of_pos hp)),
    PhysicalTopPrimeLimit.original rh grh (h^2/2) (half_pos (sq_pos_of_pos hp))] with N prime guard early top
  intro nz odd rough n j p dn tag F mon irr fd base sp jp mp M P J f X v pass
  let b:=fun z : Tape (ℕ×ℕ) (List (Option ℤ))=>PhysicalSourceRationalCentre.scale M z.1.1
  have prime0:=prime P mp
  obtain ⟨half,bounds,one,two⟩:=guard odd rough dn base sp jp mp
  let Z:=fun Q r xs=>((MainRoutedRaw.ordinaryPoints N n j p Q r (f Q r) xs).card:ℝ)
  have jointError : 0<v ∧ originalMean M (fun Q r=>DyadicCoefficientDraw.tape
      (ShortScorePhysicalWidth.sigma N) N.size (n+2) (fun xs=>(Z Q r xs/v-PhysicalSourceRationalCentre.scale M Q)^2))≤h^2/2:=by
    by_cases lower : j.val<3
    · simpa only [v,referenceAt,if_pos lower] using early n j p dn lower tag rough (internal dn mon irr fd base)
    · have upper : route j=0:=by fin_cases j <;> norm_num at lower <;> norm_num [route,Matrix.cons_val_succ]
      obtain ⟨pos,fit⟩:=top n dn rough mon irr fd base j p upper tag
      have eq : v=PhysicalTopPrimeLimit.reference N p:=if_neg lower
      refine ⟨eq ▸ pos,?_⟩
      rw [eq]
      refine (originalMono M _ _ (fun Q hQ r hr=>?_)).trans fit
      dsimp only [Z]
      have e : f Q r=base.form Q r:=MainCommonPrintedBase.same dn mon irr fd base hQ hr
      rw [e]
  have vp:=jointError.1
  have exactSquare : J.mean (fun z=>(X z/v-b z)^2)≤h^2/2:=by
    have identity:=PhysicalUnmarkedLaw.integrate P M mp (fun Q r xs=>(Z Q r xs/v-PhysicalSourceRationalCentre.scale M Q)^2)
    have per (Q r : ℕ) : P.mean (fun xs=>(Z Q r xs/v-PhysicalSourceRationalCentre.scale M Q)^2)=
        DyadicCoefficientDraw.tape (ShortScorePhysicalWidth.sigma N) N.size (n+2)
          (fun xs=>(Z Q r xs/v-PhysicalSourceRationalCentre.scale M Q)^2):=
      OriginalFiniteCoefficientLaw.original _ _ _ _ _ _
    simp_rw [per] at identity
    exact identity.le.trans jointError.2
  have guardedSquare : (conditioned J pass).mean (fun z=>(X z/v-b z)^2)≤h^2:=(PhysicalPrimeSetupTransfer.square J pass (fun x=>X x/v) b (h^2/2) half exactSquare).trans_eq (by ring)
  have pbound (z) (hz : z∈J.support) : |b z|≤2:=by
    have bd:=prime0.1 z hz
    exact (abs_of_nonneg bd.1).le.trans bd.2
  exact ⟨assemble J X b v ε h vp hp hu cost ratio pbound prime0.2.1 prime0.2.2
      (exactSquare.trans (div_le_self (sq_nonneg _) (by norm_num))),
    assemble (conditioned J pass) X b v ε h vp hp hu cost ratio bounds one two guardedSquare⟩


end PhysicalAllFixedTagMoments
#print axioms PhysicalAllFixedTagMoments.original
