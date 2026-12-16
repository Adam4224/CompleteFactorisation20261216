module

public import MainMarkedFibreIntegration
public import MainExceptionalDensity

@[expose] public section

/-! Astra 6.2. Density-relative second moment on the actual exceptional
rational environments of every internal main search. Both the root mark
and its original finite coefficient observation are retained. -/
noncomputable section
namespace MainExceptionalCountMoment
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint OriginalMainRootedResidual OriginalMainCalibration
open OriginalSignedRootTape OriginalMainLocalCount PhysicalPointTest FifthIncomingPublic
open scoped Classical BigOperators Topology

set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀n e q : ℕ, n+2=mainDegree N → baseBits N≤e → e≤firstBits N →
    (pr : q.Prime) → 2^baseBits N≤q → q≤2^e → (∀p : ℕ,p.Prime → p≤y N → ¬p∣N) →
    let θ := printedTheta N e
    ∀o : Mode e (next N e θ) ω ω0,∀A : BaseFamily N n,
    ∀(large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
    letI : Fact q.Prime := ⟨pr⟩
    let u := originalSampler N large sp
    let f := fieldForm A
    let V := internalWidth N e
    let Z := MainOriginalFibreMoment.hits (e:=e) (q:=q) N θ A o.ask
    let μ := fun Q r (s : ZMod q) => finiteMean N.size (ShortScorePhysicalWidth.sigma N)
      (FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s) (Z Q r s)
    let α := OriginalMainScalarObservation.scalarConstant (1/512)
    markedMean u (M N) f (fun Q r s xs => if deficient q (y N) (M N) V Q r s then
      (Z Q r s (PhysicalFiniteSampler.decode (n+2) xs))^2/(μ Q r s)^2 else 0)
      ≤ (AuxiliaryOuterBand.factor ω/α)*exp (-(1/1000:ℝ)*H N) := by
  filter_upwards [MainOriginalFibreMoment.original rh grh ω ω0,
    MainExceptionalDensity.originalExponential rh grh, OriginalMainNearTape.transfer,
    MainInternalRational.baseTop.eventually_ge_atTop 3] with N bound rare tape qmin
  intro n e q deg elo ehi pr qlo qhi rough θ o A large sp u f V Z μ α
  letI : Fact q.Prime := ⟨pr⟩
  let C := AuxiliaryOuterBand.factor ω
  let b := envelope N q V o.ask
  let E := fun Q r (s : ZMod q) => FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s
  let bad := deficient q (y N) (M N) V
  have ap : 0<α := div_pos (mul_pos (exp_pos _) (by norm_num)) (by norm_num)
  have cp : 0<C := (exp_pos _).trans_le (le_max_left _ _)
  have bf := floorEnvelope N q V o.ask
  have bp : 0<b := (exp_pos _).trans_le bf
  have c0 : 0≤C/(α*b) := div_nonneg cp.le (mul_nonneg ap.le bp.le)
  have q2 : 2<q := (by decide : 2<3).trans_le (qmin.trans qlo)
  have per (Q : ℕ) (hQ : Q∈fieldPrimes (M N)) (r : ℕ) (hr : r∈offsets (M N))
      (s : ZMod q) (hs : admissible q Q r s) :
      0<finiteMass N.size (ShortScorePhysicalWidth.sigma N) (E Q r s) ∧
      (bad Q r s → finiteMean N.size (ShortScorePhysicalWidth.sigma N) (E Q r s)
        (fun x=>(Z Q r s x)^2)/(μ Q r s)^2≤C/(α*b)) := by
    have t := tape n q Q r deg q2 (qhi.trans (Nat.pow_le_pow_right (by decide) ehi))
      (f Q r) s hs (fun _=>0) (by simp)
    refine ⟨(div_pos zero_lt_one (mul_pos (by norm_num) (Nat.cast_pos.mpr pr.pos))).trans_le t.1,?_⟩
    intro _
    exact bound n e q deg elo ehi pr qlo qhi rough o A large sp Q hQ r hr s hs
  have small := rare e q n elo ehi qlo qhi deg large sp f
  have raw := MainMarkedFibreIntegration.restricted large sp f Z bad (C/(α*b)) μ per
  have ratio : exp (-(969/1000:ℝ)*H N) =
      exp (-(1/1000:ℝ)*H N)*exp (-(968/1000:ℝ)*H N) := by
    rw [←exp_add]; congr 1; ring
  calc
    _ ≤ (C/(α*b))*MainExceptionalDensity.markedDeficiency N e q n large sp f := raw
    _ ≤ (C/(α*b))*exp (-(969/1000:ℝ)*H N) := mul_le_mul_of_nonneg_left small c0
    _ ≤ (C/(α*b))*(exp (-(1/1000:ℝ)*H N)*b) := by
      rw [ratio]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bf (exp_pos _).le) c0
    _ = _ := by dsimp only [C]; field_simp [ap.ne',bp.ne'] <;> ring

end MainExceptionalCountMoment
#print axioms MainExceptionalCountMoment.original
