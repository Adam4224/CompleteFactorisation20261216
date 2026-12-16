module

public import MainParentActualCandidates
public import MainMarkedGridException

@[expose] public section

/-! Astra 6.2. The clean-parent test is charged to actual lost child
incidences using the realized ordinary mean at that very parent. -/
noncomputable section
namespace MainPrintedParentDebit
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint OriginalMainRootedResidual OriginalMainCalibration
open OriginalSignedRootTape OriginalMainLocalCount PhysicalPointTest FifthIncomingPublic
open MainParentChildIncidences MainNativeBandCalibration
open scoped Classical BigOperators Topology
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀n e p : ℕ,n+2=mainDegree N → baseBits N≤e → e≤firstBits N →
    (pr : p.Prime) → 2^baseBits N≤p → p≤2^e → (∀l : ℕ,l.Prime → l≤y N → ¬l∣N) →
    let θ:=printedTheta N e
    ∀(A : BaseFamily N n) (sp : 0<ShortScorePhysicalWidth.sigma N),
    letI : Fact p.Prime := ⟨pr⟩
    ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀(s : ZMod p) (xs : List (Option ℤ)),
    xs.length=n+2 → marked Q r (fieldForm A Q r) s xs →
    let V:=internalWidth N e
    let S:=carrier (y N) (M N) V Q r
    let F:=tapeForm Q r (fieldForm A Q r) xs
    let R:=FifthChildRootLaw.event (Q:=Q) (r:=r) (fieldForm A Q r) s
    let Z:=MainOriginalFibreMoment.hits (e:=e) (q:=p) N θ A .ordinary Q r s
    let μ:=finiteMean N.size (ShortScorePhysicalWidth.sigma N) R Z
    let obs:=Z (PhysicalFiniteSampler.decode (n+2) xs)
    let c:=OriginalMainScalarObservation.scalarConstant (1/512)/(2*AuxiliaryOuterBand.factor 1)
    let τ:=ownReference N e p θ
    ∀(children : Finset ℕ) (childBad : ℕ→ℕ→Prop) (intrinsic : Prop),
    let own:=intrinsic ∨ MainMarkedGridException.bad N e p Q r s ∨ μ/2 < |obs-μ|
    let cleaned:=DescendantRecurrence.clean F S (2^next N e θ) p s.val children childBad
    (if own ∨ (cleaned.card:ℝ)<μ/4 then 1/(p:ℝ) else 0) ≤
       (if own then 1/(p:ℝ) else 0)+(4/c)*(1/((p:ℝ)*τ))*
       (∑q∈children,∑t∈range q,if childBad q t then
          (FieldIncidences.X F S (2^next N e θ) p s.val q t:ℝ) else 0) := by
  filter_upwards [MainNativeBandCalibration.parentMean rh grh,MainNativeBandCalibration.anchorEnvelope rh grh 1 zero_lt_one,
    MainInternalRational.referenceFloor rh,printedStep] with N parent anchor floor step
  intro n e p deg elo ehi pr plo phi rough θ A sp Q hQ r hr s xs len mark V S F R Z μ obs c τ children childBad intrinsic own cleaned
  letI : Fact p.Prime := ⟨pr⟩
  have eq : obs=(FieldIncidences.candidates F S (2^next N e θ) p s.val).card :=
    MainParentActualCandidates.equality N θ A Q hQ r hr s xs len mark
  have root : FieldIncidences.isRoot F p s.val := by
    simpa only [F,onMark (fieldForm A Q r) s xs len mark] using mark.2.2
  have c0 : 0<c := div_pos (div_pos (mul_pos (exp_pos _) (by norm_num)) (by norm_num))
    (mul_pos (by norm_num) ((exp_pos _).trans_le (le_max_left _ _)))
  have st := step e elo ehi
  have τ0 : 0<τ := mul_pos ((exp_pos _).trans_le (floor e p elo ehi pr plo phi))
    ((exp_pos _).trans_le (anchor e p θ .ordinary elo ehi st.1 st.2.1 st.2.2.1 pr.pos phi sp).1)
  have base : ¬own → c*τ≤μ := by
    intro h
    have good : ¬deficient p (y N) (M N) V Q r s := fun b=>h (Or.inr (Or.inl (Or.inl b)))
    exact parent n e p deg elo ehi pr plo phi rough A sp Q hQ r hr s mark.1 good
  have count : ¬own → μ/2≤(FieldIncidences.candidates F S (2^next N e θ) p s.val).card := by
    intro h
    have tail := le_of_not_gt (fun failure=>h (Or.inr (Or.inr failure)))
    rw [←eq]
    linarith only [(abs_le.mp tail).1]
  have debit := DescendantRecurrence.parentDebit F S (2^next N e θ) p s.val pr.pos children childBad own μ
      c0 τ0 (fun _=>base) (fun _=>count)
  simpa only [root,true_and] using debit

end MainPrintedParentDebit
#print axioms MainPrintedParentDebit.original
