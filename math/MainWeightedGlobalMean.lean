module

public import MainOriginalFibreMoment
public import OriginalMainWeightedMean

@[expose] public section

/-! Astra 6.2. The normalized public marked mean for the actual
ordinary or weighted test, at the uniform density envelope. -/
noncomputable section
namespace MainWeightedGlobalMean

open Filter Real IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint OriginalMainRootedResidual OriginalMainCalibration
open OriginalMainLocalCount
open scoped Classical Topology

set_option maxHeartbeats 3400000
set_option maxRecDepth 12000

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀ n e q : ℕ,n+2=mainDegree N → baseBits N≤e → e≤firstBits N →
    (pr : q.Prime) → 2^baseBits N≤q → q≤2^e →
    (∀p : ℕ,p.Prime → p≤y N → ¬p∣N) →
    let θ := printedTheta N e
    ∀ o : Mode e (next N e θ) ω ω0,∀ A : BaseFamily N n,
    ∀ (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
    letI : Fact q.Prime := ⟨pr⟩
    let V := internalWidth N e
    let m := childReference q (y N) (M N) V
    let b := envelope N q V o.ask
    let C := AuxiliaryOuterBand.factor ω
    let α := OriginalMainScalarObservation.scalarConstant (1/512)
    let Z := MainOriginalFibreMoment.hits (e:=e) (q:=q) N θ A o.ask
    let u := FifthIncomingPublic.originalSampler N large sp
    let M₀ := FifthIncomingPublic.markedMean u (M N) (fieldForm A)
      (fun _ _ (_ : ZMod q) _ => 1)
    let EZ := FifthIncomingPublic.markedMean u (M N) (fieldForm A)
      (fun Q r s xs => Z Q r s (PhysicalFiniteSampler.decode (n+2) xs))
    1/8≤M₀ ∧ M₀≤3 ∧ (α/(48*C))*m*b≤EZ/M₀ := by
  filter_upwards [OriginalMainWeightedMean.original rh grh ω ω0,
    MainEnvelopeAtPoint.original rh grh ω ω0,printedStep] with N mean env steps
  intro n e q deg elo ehi pr qlo qhi rough θ o A large sp V m b C α Z u M₀ EZ
  letI : Fact q.Prime := ⟨pr⟩
  have hp := steps e elo ehi
  have Cp : 0<C := (exp_pos _).trans_le (le_max_left _ _)
  have bp : 0<b := (exp_pos _).trans_le (floorEnvelope N q V o.ask)
  have lower := mean n e q deg elo ehi pr qlo qhi rough large sp o A (b/C)
    (div_nonneg bp.le Cp.le) (by
      intro Q hQ r hr s _ _ v hv
      change b/C≤density N q Q r o.ask v
      apply (div_le_iff₀ Cp).mpr
      simpa only [mul_comm] using
        env e q θ o elo ehi hp.1 hp.2.1 hp.2.2.1 pr.pos qhi sp Q hQ r hr s v hv)
  refine ⟨lower.1,lower.2.1,?_⟩
  have lhs : (α/(48*C))*m*b=(α/48)*m*(b/C) := by
    field_simp [Cp.ne']
  exact lhs.le.trans lower.2.2

end MainWeightedGlobalMean

#print axioms MainWeightedGlobalMean.original
