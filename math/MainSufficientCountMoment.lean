module

public import MainOriginalFibreMoment

@[expose] public section

/-! Astra 6.2. Pay the realized conditional denominator using the
actual number of rational points on each sufficient rooted fibre. -/
noncomputable section
namespace MainSufficientCountMoment
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint OriginalMainRootedResidual OriginalMainCalibration
open OriginalSignedRootTape OriginalMainLocalCount PhysicalPointTest FifthIncomingPublic
open scoped Classical BigOperators Topology
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀n e q : ℕ,n+2=mainDegree N → baseBits N≤e → e≤firstBits N →
    (pr : q.Prime) → 2^baseBits N≤q → q≤2^e → (∀p : ℕ,p.Prime → p≤y N → ¬p∣N) →
    let θ := printedTheta N e
    ∀o : Mode e (next N e θ) ω ω0,∀A : BaseFamily N n,
    ∀(large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
    letI : Fact q.Prime := ⟨pr⟩
    let u := originalSampler N large sp
    let f := fieldForm A
    let V := internalWidth N e
    let T := childReference q (y N) (M N) V*envelope N q V o.ask
    let Z := MainOriginalFibreMoment.hits (e:=e) (q:=q) N θ A o.ask
    let μ := fun Q r (s : ZMod q) => finiteMean N.size (ShortScorePhysicalWidth.sigma N)
      (FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s) (Z Q r s)
    let α := OriginalMainScalarObservation.scalarConstant (1/512)
    let C := AuxiliaryOuterBand.factor ω
    markedMean u (M N) f (fun Q r s xs => if deficient q (y N) (M N) V Q r s then 0 else
      (Z Q r s (PhysicalFiniteSampler.decode (n+2) xs))^2/(μ Q r s)^2) ≤
      ((2*C/α)^2/T^2)*markedMean u (M N) f
        (fun Q r s xs => (Z Q r s (PhysicalFiniteSampler.decode (n+2) xs))^2) := by
  filter_upwards [MainModeRealizedMean.original rh grh ω ω0,MainEnvelopeAtPoint.original rh grh ω ω0,
    OriginalMainCountAtPrintedStep.original rh grh ω ω0,printedStep] with N mean env count step
  intro n e q deg elo ehi pr qlo qhi rough θ o A large sp u f V T Z μ α C
  letI : Fact q.Prime := ⟨pr⟩
  let b := envelope N q V o.ask
  let m := childReference q (y N) (M N) V
  have ap : 0<α := div_pos (mul_pos (exp_pos _) (by norm_num)) (by norm_num)
  have cp : 0<C := (exp_pos _).trans_le (le_max_left _ _)
  have bp : 0<b := (exp_pos _).trans_le (floorEnvelope N q V o.ask)
  have tp : 0<T := (exp_pos _).trans_le (count n e q deg elo ehi pr qlo qhi rough o A large sp).2.1
  have factp : 0<2*C/α := div_pos (mul_pos (by norm_num) cp) ap
  have coeff := div_nonneg (sq_nonneg (2*C/α)) (sq_nonneg T)
  have st := step e elo ehi
  rw [←scaleOnMarks]
  apply orderedOnMarks
  intro Q hQ r hr s xs mark
  by_cases bad : deficient q (y N) (M N) V Q r s
  · rw [if_pos bad]; exact mul_nonneg coeff (sq_nonneg _)
  · rw [if_neg bad]
    let P:=childBox q (y N) (M N) V Q r s
    have pop : m/2≤(P.card:ℝ) := by
      have l : m/2≤(childCount q (y N) (M N) V Q r s:ℝ) := le_of_not_gt (fun h=>bad ⟨mark.1,h⟩)
      rw [childBoxCount hQ hr s mark.1] at l
      exact l
    have sum := sum_le_sum (s:=P) (fun v hv=>env e q θ o elo ehi st.1 st.2.1 st.2.2.1 pr.pos qhi sp
        Q hQ r hr s v hv)
    simp only [sum_const,nsmul_eq_mul,←mul_sum] at sum
    change (P.card:ℝ)*b≤C*(∑v∈P,density N q Q r o.ask v) at sum
    have lower := mean n e q deg elo ehi pr qlo qhi rough o A Q hQ r hr s mark.1
    change α*(∑v∈P,density N q Q r o.ask v)≤μ Q r s at lower
    have den : T≤(2*C/α)*(μ Q r s) := by
      have first := mul_le_mul_of_nonneg_right (show m≤2*(P.card:ℝ) by linarith only [pop]) bp.le
      have second := mul_le_mul_of_nonneg_left sum (by norm_num : (0:ℝ)≤2)
      have third := mul_le_mul_of_nonneg_left lower (mul_nonneg (by norm_num : (0:ℝ)≤2) cp.le)
      have out : m*b*α≤2*C*μ Q r s := by
        calc
          _ ≤ (2*((P.card:ℝ)*b))*α := mul_le_mul_of_nonneg_right (first.trans_eq (by ring)) ap.le
          _ ≤ (2*(C*(∑v∈P,density N q Q r o.ask v)))*α := mul_le_mul_of_nonneg_right second ap.le
          _ = (2*C)*(α*(∑v∈P,density N q Q r o.ask v)) := by ring
          _ ≤ _ := third
      calc
        T = m*b*α/α := by dsimp only [T,m,b]; field_simp [ap.ne']
        _ ≤ (2*C*μ Q r s)/α := div_le_div_of_nonneg_right out ap.le
        _ = _ := by ring
    have mp := pos_of_mul_pos_right (tp.trans_le den) factp.le
    have sq : T^2 ≤ (2*C/α)^2*(μ Q r s)^2 :=
      (pow_le_pow_left₀ tp.le den 2).trans_eq (mul_pow (2*C/α) (μ Q r s) 2)
    have inv : 1/(μ Q r s)^2 ≤ (2*C/α)^2/T^2 :=
      (div_le_div_iff₀ (sq_pos_of_pos mp) (sq_pos_of_pos tp)).mpr (by rw [one_mul]; exact sq)
    convert mul_le_mul_of_nonneg_right inv (sq_nonneg (Z Q r s (PhysicalFiniteSampler.decode (n+2) xs))) using 1
    ring

end MainSufficientCountMoment
#print axioms MainSufficientCountMoment.original
