module

public import MainModeRealizedMean
public import MainNormalizedResidual

@[expose] public section

/-! Astra 6.2. The squared count on a single rational fibre, including
deficient fibres, for the actual original main coefficient tape. -/
noncomputable section
namespace MainOriginalFibreMoment

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint OriginalMainRootedResidual OriginalMainCalibration
open OriginalSignedRootTape OriginalMainLocalCount PhysicalPointTest
open scoped Classical BigOperators Topology

set_option maxHeartbeats 3400000
set_option maxRecDepth 12000

def hits {n e q : ℕ} (N : ℕ) (θ : ℝ) (A : BaseFamily N n)
    (o : Request (next N e θ)) (Q r : ℕ) (s : ZMod q) (x : Fin (n+2)→ℤ) : ℝ :=
  ∑v∈childBox q (y N) (M N) (internalWidth N e) Q r s,
    (test o).read (FifthChildPointCase.value q Q r (fieldForm A Q r) v x)

theorem rangeHits {n e q : ℕ} (N : ℕ) (θ : ℝ) (A : BaseFamily N n)
    (o : Request (next N e θ)) (Q r : ℕ) (s : ZMod q) (x : Fin (n+2)→ℤ) :
    0≤hits (e:=e) N θ A o Q r s x ∧ hits (e:=e) N θ A o Q r s x ≤
      ((childBox q (y N) (M N) (internalWidth N e) Q r s).card : ℝ) := by
  unfold hits
  constructor
  · exact sum_nonneg (fun v _ => ((test o).unit _).1)
  · calc
      _ ≤ ∑ _v∈childBox q (y N) (M N) (internalWidth N e) Q r s, (1:ℝ) :=
        sum_le_sum (fun v _ => ((test o).unit _).2)
      _ = _ := by simp

/-- This bound uses no lower rational population, grid or separation test. -/
theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀ n e q : ℕ,n+2=mainDegree N → baseBits N≤e → e≤firstBits N →
    (pr : q.Prime) → 2^baseBits N≤q → q≤2^e →
    (∀p : ℕ,p.Prime → p≤y N → ¬p∣N) →
    let θ := printedTheta N e
    ∀ o : Mode e (next N e θ) ω ω0,∀ A : BaseFamily N n,
    ∀ (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
    letI : Fact q.Prime := ⟨pr⟩
    ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀s : ZMod q,admissible q Q r s →
    let E := FifthChildRootLaw.event (Q:=Q) (r:=r) (fieldForm A Q r) s
    let Z := hits (e:=e) N θ A o.ask Q r s
    let avg := finiteMean N.size (ShortScorePhysicalWidth.sigma N) E
    let b := envelope N q (internalWidth N e) o.ask
    let α := OriginalMainScalarObservation.scalarConstant (1/512)
    avg (fun x=>(Z x)^2)/(avg Z)^2≤AuxiliaryOuterBand.factor ω/(α*b) := by
  filter_upwards [MainModeRealizedMean.original rh grh ω ω0, MainEnvelopeAtPoint.original rh grh ω ω0,
    printedStep, OriginalMainNearTape.transfer, MainInternalRational.baseTop.eventually_ge_atTop 3]
    with N mean env step tape qmin
  intro n e q deg elo ehi pr qlo qhi rough θ o A large sp Q hQ r hr s hs E Z avg b α
  letI : Fact q.Prime := ⟨pr⟩
  let P := childBox q (y N) (M N) (internalWidth N e) Q r s
  let C := AuxiliaryOuterBand.factor ω
  have ap : 0<α := div_pos (mul_pos (exp_pos _) (by norm_num)) (by norm_num)
  have cp : 0<C := (exp_pos _).trans_le (le_max_left _ _)
  have bp : 0<b := (exp_pos _).trans_le (floorEnvelope N q _ o.ask)
  have den := mul_pos ap bp
  have jp : 0<N.size := (by decide : 0<64).trans_le large
  have q2 : 2<q := (by decide : 2<3).trans_le (qmin.trans qlo)
  have bound := tape n q Q r deg q2 (qhi.trans (Nat.pow_le_pow_right (by decide) ehi))
    (fieldForm A Q r) s hs (fun _ => 0) (by simp)
  have rp : 0≤finiteMass N.size (ShortScorePhysicalWidth.sigma N) E :=
    (div_nonneg zero_le_one (mul_nonneg (by norm_num) (Nat.cast_nonneg q))).trans bound.1
  have pair := step e elo ehi
  have price := sum_le_sum (s:=P) (fun v hv =>
    env e q θ o elo ehi pair.1 pair.2.1 pair.2.2.1 pr.pos qhi sp Q hQ r hr s v hv)
  simp only [sum_const,nsmul_eq_mul,←mul_sum] at price
  have mu := mean n e q deg elo ehi pr qlo qhi rough o A Q hQ r hr s hs
  change α*(∑v∈P,density N q Q r o.ask v)≤avg Z at mu
  change (P.card:ℝ)*b≤C*(∑v∈P,density N q Q r o.ask v) at price
  have enough : (P.card:ℝ)*(α*b)≤C*(avg Z) := by
    calc
      _ = α*((P.card:ℝ)*b) := by ring
      _ ≤ α*(C*(∑v∈P,density N q Q r o.ask v)) := mul_le_mul_of_nonneg_left price ap.le
      _ = C*(α*(∑v∈P,density N q Q r o.ask v)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left mu cp.le
  by_cases zero : avg Z=0
  · rw [zero,zero_pow (by decide : 2≠0),div_zero]
    exact div_nonneg cp.le den.le
  have mu0 : 0≤avg Z := (mul_nonneg ap.le (sum_nonneg (fun v _ => refNonneg _ _ _))).trans mu
  have mup : 0<avg Z := lt_of_le_of_ne mu0 (Ne.symm zero)
  have sq : avg (fun x => (Z x)^2)≤(P.card:ℝ)*avg Z := by
    calc
      _ ≤ finiteMean N.size _ E (fun x=>∑_v∈P,Z x) := by
        apply OriginalUniformBandMix.rootMeanMono sp jp E rp
        intro x
        have hz := rangeHits (e:=e) N θ A o.ask Q r s x
        simp only [sum_const,nsmul_eq_mul,pow_two]
        exact mul_le_mul_of_nonneg_right hz.2 hz.1
      _ = _ := by rw [OriginalUniformBandMix.rootMeanSum]; simp [avg]
  apply (div_le_div_iff₀ (sq_pos_of_pos mup) den).mpr
  calc
    _ ≤ ((P.card:ℝ)*avg Z)*(α*b) := mul_le_mul_of_nonneg_right sq den.le
    _ = ((P.card:ℝ)*(α*b))*(avg Z) := by ring
    _ ≤ (C*(avg Z))*(avg Z) := mul_le_mul_of_nonneg_right enough mu0
    _ = _ := by ring

end MainOriginalFibreMoment
#print axioms MainOriginalFibreMoment.original
