module

public import MainEnvelopeAtPoint
public import AuxiliaryNormalizedResidual

@[expose] public section

/-! Astra 6.2. Integrated signed count on the public marked law,
relative to the sum of the realized physical references in each
rationally sufficient environment of the printed main descent. -/
noncomputable section
namespace MainNormalizedResidual
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint OriginalMainCalibration OriginalMainRootedResidual
open OriginalMainLocalCount PhysicalPointTest FifthIncomingPublic
open scoped Classical BigOperators Topology
set_option maxRecDepth 11000
set_option maxHeartbeats 4000000

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop, ∀ (n e q : ℕ), n+2=mainDegree N → baseBits N≤e → e≤firstBits N →
    (pr : q.Prime) → 2^baseBits N≤q → q≤2^e → (∀p : ℕ,p.Prime → p≤y N → ¬p∣N) →
    let θ := printedTheta N e
    ∀o : Mode e (next N e θ) ω ω0, ∀a : BaseFamily N n,
    ∀(large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
    letI : Fact q.Prime := ⟨pr⟩
    let V := internalWidth N e
    let m := childReference q (y N) (M N) V
    let Z := fun Q r s x => ∑v∈childBox q (y N) (M N) V Q r s,
      residual N (FifthSourceUnit.step Q r v).natAbs o.ask (FifthChildPairAtSearch.radius N q Q r v)
        (FifthChildPointCase.value q Q r (fieldForm a Q r) v x)
    let S := fun Q r s=>∑v∈childBox q (y N) (M N) V Q r s,density N q Q r o.ask v
    let good := fun Q r s=>m/2≤((childBox q (y N) (M N) V Q r s).card:ℝ)
    markedMean (originalSampler N large sp) (M N) (fieldForm a)
      (fun Q r s xs=>if good Q r s then (Z Q r s (PhysicalFiniteSampler.decode (n+2) xs))^2/(S Q r s)^2 else 0)
      ≤2*(D N)^(-7*B N)*(2*AuxiliaryOuterBand.factor ω)^2 := by
  filter_upwards [OriginalMainCountAtPrintedStep.original rh grh ω ω0,MainEnvelopeAtPoint.original rh grh ω ω0,
    printedStep] with N square env step
  intro n e q deg elo ehi pr ql qu rough θ o a large sp V m Z S good
  letI : Fact q.Prime := ⟨pr⟩
  let b := envelope N q V o.ask
  let C := AuxiliaryOuterBand.factor ω
  let T := m*b
  let c := (2*C)^2/T^2
  let u := originalSampler N large sp
  let f := fieldForm a
  let z := fun Q r s (xs : List (Option ℤ))=>(Z Q r s (PhysicalFiniteSampler.decode (n+2) xs))^2
  have law := square n e q deg elo ehi pr ql qu rough o a large sp
  have steps := step e elo ehi
  have cp : 0<C := (exp_pos _).trans_le (le_max_left _ _)
  have tc : 0<T := (exp_pos _).trans_le law.2.1
  have bpos : 0<b := (exp_pos _).trans_le (floorEnvelope N q V o.ask)
  have c0 : 0≤c := div_nonneg (sq_nonneg _) (sq_nonneg _)
  calc
    _ ≤ markedMean u (M N) f (fun Q r s xs=>c*z Q r s xs) := by
      apply orderedOnMarks
      intro Q hm r hr s xs _
      by_cases ok : good Q r s
      · rw [if_pos ok]
        let P := childBox q (y N) (M N) V Q r s
        have sum := sum_le_sum (s:=P) (fun v hv=>env e q θ o elo ehi steps.1 steps.2.1 steps.2.2.1 pr.pos qu sp Q hm r hr s v hv)
        simp only [sum_const,nsmul_eq_mul,←mul_sum] at sum
        change (P.card:ℝ)*b≤C*S Q r s at sum
        change m/2≤(P.card:ℝ) at ok
        have two : m≤2*(P.card:ℝ) := by linarith only [ok]
        have den : T≤(2*C)*(S Q r s) := by
          calc
            m*b ≤ (2*(P.card:ℝ))*b := mul_le_mul_of_nonneg_right two bpos.le
            _ = 2*((P.card:ℝ)*b) := by ring
            _ ≤ 2*(C*S Q r s) := mul_le_mul_of_nonneg_left sum (by norm_num)
            _ = _ := by ring
        have s0 := pos_of_mul_pos_right (tc.trans_le den) (mul_pos (by norm_num : (0:ℝ)<2) cp).le
        have pay := pow_le_pow_left₀ tc.le den 2
        rw [mul_pow (2*C) (S Q r s)] at pay
        have inv : 1/(S Q r s)^2≤c := (div_le_div_iff₀ (sq_pos_of_pos s0) (sq_pos_of_pos tc)).mpr (by simpa using pay)
        change z Q r s xs/(S Q r s)^2≤c*z Q r s xs
        exact (show z Q r s xs/(S Q r s)^2=z Q r s xs*(1/(S Q r s)^2) by ring).le.trans
          ((mul_le_mul_of_nonneg_left inv (sq_nonneg _)).trans_eq (mul_comm _ _))
      · rw [if_neg ok];exact mul_nonneg c0 (sq_nonneg _)
    _ = c*markedMean u (M N) f z := scaleOnMarks _ _ _ _ _
    _ ≤ c*(2*(D N)^(-7*B N)*T^2) := mul_le_mul_of_nonneg_left law.2.2 c0
    _ = _ := by dsimp only [c];field_simp [tc.ne'] <;> ring

end MainNormalizedResidual
#print axioms MainNormalizedResidual.original
