module

public import MainNormalizedResidual
public import OriginalMainOrdinaryScalarLower

@[expose] public section

/-! Astra 6.2. The actual conditional first moment at every
rational environment and admissible root of each internal main step. -/
noncomputable section
namespace MainOrdinaryRealizedMean
open Finset Filter Real IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint OriginalMainCalibration OriginalMainRootedResidual
open OriginalMainLocalCount PhysicalPointTest OriginalSignedRootTape FifthIncomingPublic
open scoped BigOperators Topology Classical
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def alpha := OriginalMainScalarObservation.scalarConstant (1/512)
theorem positive : 0<alpha := div_pos (mul_pos (exp_pos _) (by norm_num)) (by norm_num)

theorem refIdentity {N e q Q r : ℕ} (θ : ℝ) (v : ℕ×ℕ) :
    OriginalMainLocalCount.density N q Q r (.ordinary : Request (next N e θ)) v=
    MainInternalPointReference.density N e q Q r θ v := by
  simp only [OriginalMainLocalCount.density,ref,FixedContentBand.dens,Nat.cast_one,div_one,
    PhysicalSmoothProjection.density,MainInternalPointReference.density]
  rfl

def observed {n e q : ℕ} (N : ℕ) (θ : ℝ) (A : BaseFamily N n) (Q r : ℕ) (s : ZMod q) (x : Fin (n+2)→ℤ) :=
  ∑v∈childBox q (y N) (M N) (internalWidth N e) Q r s,ScalarPopulations.ordinary (2^next N e θ)
    (FifthChildPointCase.value q Q r (fieldForm A Q r) v x)

def actual {n e q : ℕ} (N : ℕ) (θ : ℝ) (A : BaseFamily N n) (Q r : ℕ) (s : ZMod q) :=
  finiteMean N.size (ShortScorePhysicalWidth.sigma N)
    (FifthChildRootLaw.event (Q:=Q) (r:=r) (fieldForm A Q r) s) (observed (e:=e) N θ A Q r s)

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀n e q : ℕ,n+2=mainDegree N → baseBits N≤e → e≤firstBits N →
    (pr : q.Prime) → 2^baseBits N≤q → q≤2^e → (∀p : ℕ,p.Prime → p≤y N → ¬p∣N) →
    let θ := printedTheta N e
    ∀A : BaseFamily N n,∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀s : ZMod q,admissible q Q r s →
    alpha*MainInternalPointReference.mass N e q Q r θ s≤actual (e:=e) N θ A Q r s := by
  filter_upwards [OriginalMainOrdinaryScalarLower.originalAt rh grh] with N point
  intro n e q deg elo ehi pr ql qu rough θ A Q hQ r hr s hs
  unfold actual observed MainInternalPointReference.mass
  rw [mul_sum,OriginalUniformBandMix.rootMeanSum]
  apply sum_le_sum
  intro v hv
  dsimp only [alpha,θ]
  with_reducible exact point n e q deg elo ehi pr ql qu rough A Q hQ r hr s hs v hv

end MainOrdinaryRealizedMean
#print axioms MainOrdinaryRealizedMean.original
