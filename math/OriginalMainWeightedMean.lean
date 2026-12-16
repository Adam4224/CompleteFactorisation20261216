module

public import OriginalMainWeightedPointLower

@[expose] public section

/-! Astra 6.2. The normalized actual complete octave count and ordinary count. -/
noncomputable section
namespace OriginalMainWeightedMean

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open OriginalMainRootedResidual MainInternalRational MainInternalPhysicalEndpoint OriginalMainLocalCount OriginalSignedRootTape
open FifthChildRationalGrid
open scoped Classical BigOperators Topology

set_option maxRecDepth 10000
set_option maxHeartbeats 3400000

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀n e q : ℕ, n+2=mainDegree N → baseBits N≤e → e≤firstBits N →
    (pr : q.Prime) → 2^baseBits N≤q → q≤2^e →
    (∀p : ℕ,p.Prime → p≤y N → ¬p∣N) →
    let θ := printedTheta N e
    ∀ (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N)
      (o : OriginalMainCalibration.Mode e (next N e θ) ω ω0) (B : BaseFamily N n),
    let f := fieldForm B
    letI : Fact q.Prime := ⟨pr⟩
    let V := internalWidth N e
    let m := childReference q (y N) (M N) V
    let A := fun Q r v x => (PhysicalPointTest.test o.ask).read
      (FifthChildPointCase.value q Q r (f Q r) v x)
    let reference := fun (Q r : ℕ) (v : ℕ×ℕ) =>
      let h := (FifthSourceUnit.step Q r v).natAbs
      PhysicalPointTest.ref o.ask ⌊ShortScorePhysicalWidth.outer N q h v.2 ((v.1:ℝ)/v.2)⌋₊ h
    ∀d : ℝ,0≤d →
    (∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀s : ZMod q,admissible q Q r s →
      ¬deficient q (y N) (M N) V Q r s → ∀v∈childBox q (y N) (M N) V Q r s,
      d≤reference Q r v) →
    let Z := fun Q r s x => ∑v∈childBox q (y N) (M N) V Q r s,A Q r v x
    let u := FifthIncomingPublic.originalSampler N large sp
    let M₀ := FifthIncomingPublic.markedMean u (M N) f (fun _ _ (_ : ZMod q) _ => 1)
    let EZ := FifthIncomingPublic.markedMean u (M N) f
      (fun Q r s xs => Z Q r s (PhysicalFiniteSampler.decode (n+2) xs))
    1/8≤M₀ ∧ M₀≤3 ∧ (OriginalMainScalarObservation.scalarConstant (1/512)/48)*m*d≤ EZ/M₀ := by
  let α := OriginalMainScalarObservation.scalarConstant (1/512)
  have αp : 0<α := div_pos (mul_pos (exp_pos _) (by norm_num)) (by norm_num)
  filter_upwards [OriginalMainMeanNormalization.goodTags rh grh,OriginalMainNearTape.transfer,
    OriginalMainWeightedPointLower.originalAt rh grh ω ω0,
    FifthIncomingPooledBudget.parentDenominatorLower rh,MainInternalRational.baseTop.eventually_ge_atTop 3]
    with N good tape point many base3
  intro n e q deg elo ehi pr qL qU rough θ large sp o B f V m A reference d d0 compare Z u M₀ EZ
  letI : Fact q.Prime := ⟨pr⟩
  let σ := ShortScorePhysicalWidth.sigma N
  let E := fun Q r (s : ZMod q) => FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s
  let W := fun Q r (s : ZMod q) => (q:ℝ)*finiteMass N.size σ (E Q r s)
  let Gu := fun Q r (s : ZMod q) => if deficient q (y N) (M N) V Q r s then (0:ℝ) else 1
  have qp : (0:ℝ)<q := Nat.cast_pos.mpr pr.pos
  have jp : 0<N.size := (by decide : 0<64).trans_le large
  have q2 : 2<q := (by decide : 2<3).trans_le (base3.trans qL)
  have qY : q≤childY N := qU.trans (Nat.pow_le_pow_right (by decide) ehi)
  have mark (Q r : ℕ) (s : ZMod q) (hs : admissible q Q r s) :
      0<finiteMass N.size σ (E Q r s) ∧ (1/4:ℝ)≤W Q r s ∧ W Q r s≤3 := by
    have t := tape n q Q r deg q2 qY (f Q r) s hs (fun _ => 0) (by simp)
    have divide : (q:ℝ)*(1/(4*(q:ℝ)))=1/4 := by field_simp [qp.ne'] <;> ring
    exact ⟨(div_pos zero_lt_one (mul_pos (by norm_num) qp)).trans_le t.1,
      divide ▸ mul_le_mul_of_nonneg_left t.1 qp.le,t.2.1⟩
  have law (F : ℕ→ℕ→ZMod q→(Fin (n+2)→ℤ)→ℝ) :
      FifthIncomingPublic.markedMean u (M N) f
        (fun Q r s xs => F Q r s (PhysicalFiniteSampler.decode (n+2) xs))=
      markedMean q (M N) (fun Q r s => W Q r s*finiteMean N.size σ (E Q r s) (F Q r s)) := by
    rw [OriginalMainCountAtPrintedStep.publicTape large sp,←sameTape E F (fun Q _ r _ s hs => (mark Q r s hs).1)]
  have massEq : M₀=markedMean q (M N) W := by
    apply (law (fun _ _ _ _ => 1)).trans
    apply le_antisymm
    all_goals
      apply markedMono
      intro Q _ r _ s hs
    all_goals
      rw [OriginalUniformBandMix.rootMeanConst _ (mark Q r s hs).1,mul_one]
  have goodMass := good e q elo ehi pr qL qU
  have Mlo : 1/8≤M₀ := by
    have h : markedMean q (M N) (fun Q r s => (1/4:ℝ)*Gu Q r s)≤M₀ := by
      rw [massEq]
      apply markedMono
      intro Q _ r _ s hs
      have t := (mark Q r s hs).2.1
      by_cases bad : deficient q (y N) (M N) V Q r s
      · dsimp only [Gu]; rw [if_pos bad,mul_zero]; linarith only [t]
      · simpa only [Gu,if_neg bad,mul_one] using t
    rw [markedScale] at h
    change 1/2≤markedMean q (M N) Gu at goodMass
    linarith only [h,goodMass]
  have Mhi : M₀≤3 := by
    rw [massEq]
    exact (markedMono q (M N) W _ (fun Q _ r _ s hs => (mark Q r s hs).2.2)).trans
      (markedConst q (M N) many.2.2.1 (by norm_num))
  have mp : 0≤m := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  let C := α*m*d/8
  have C0 : 0≤C := div_nonneg (mul_nonneg (mul_nonneg αp.le mp) d0) (by norm_num)
  have burden : markedMean q (M N) (fun Q r s => C*Gu Q r s)≤EZ := by
    change _≤FifthIncomingPublic.markedMean u (M N) f
      (fun Q r s xs => Z Q r s (PhysicalFiniteSampler.decode (n+2) xs))
    rw [law Z]
    apply markedMono
    intro Q hQ r hr s hs
    let S := childBox q (y N) (M N) V Q r s
    let Hq := finiteMean N.size σ (E Q r s)
    obtain ⟨wp,wlo,_⟩ := mark Q r s hs
    have F0 : 0≤Hq (Z Q r s) := by
      rw [←OriginalUniformBandMix.rootMeanConst _ wp 0]
      apply OriginalUniformBandMix.rootMeanMono sp jp _ wp.le
      intro x
      exact sum_nonneg (fun _ _ => (PhysicalSignedPhase.Test.unit (PhysicalPointTest.test o.ask) _).1)
    by_cases bad : deficient q (y N) (M N) V Q r s
    · dsimp only [Gu]
      rw [if_pos bad,mul_zero]
      exact mul_nonneg (mul_nonneg qp.le wp.le) F0
    · dsimp only [Gu]
      rw [if_neg bad,mul_one]
      have Slarge : m/2≤(S.card:ℝ) := by
        have p : m/2≤(childCount q (y N) (M N) V Q r s:ℝ) := le_of_not_gt (fun lt => bad ⟨hs,lt⟩)
        rw [childBoxCount hQ hr s hs] at p
        exact p
      have sum : (S.card:ℝ)*(α*d)≤Hq (Z Q r s) := by
        have term (v : ℕ×ℕ) (hv : v∈S) : α*d≤Hq (A Q r v) := by
          have data : d≤reference Q r v := by
            with_reducible exact compare Q hQ r hr s hs bad v hv
          have step : α*reference Q r v≤Hq (A Q r v) := by
            with_reducible exact point n e q deg elo ehi pr qL qU rough o B Q hQ r hr s hs v hv
          exact (mul_le_mul_of_nonneg_left data αp.le).trans step
        have z := sum_le_sum (s:=S) term
        simp only [sum_const,nsmul_eq_mul] at z
        change _≤finiteMean N.size σ (E Q r s) (fun x => ∑v∈S,A Q r v x)
        rwa [OriginalUniformBandMix.rootMeanSum]
      have v := (mul_le_mul_of_nonneg_right Slarge (mul_nonneg αp.le d0)).trans sum
      have αd := mul_nonneg (div_nonneg mp (by norm_num : (0:ℝ)≤2)) (mul_nonneg αp.le d0)
      have vv := mul_le_mul wlo v αd (mul_nonneg qp.le wp.le)
      exact (show C=(1/4:ℝ)*(m/2*(α*d)) by dsimp only [C];ring).trans_le vv
  rw [markedScale] at burden
  have low := (mul_le_mul_of_nonneg_left goodMass C0).trans burden
  have positive := (by norm_num : (0:ℝ)<1/8).trans_le Mlo
  refine ⟨Mlo,Mhi,(le_div_iff₀ positive).mpr ?_⟩
  have k := mul_le_mul_of_nonneg_left Mhi (mul_nonneg (mul_nonneg (div_nonneg αp.le (by norm_num : (0:ℝ)≤48)) mp) d0)
  have id : α/48*m*d*3=C*(1/2) := by dsimp only [C];ring
  exact (k.trans_eq id).trans low

end OriginalMainWeightedMean
#print axioms OriginalMainWeightedMean.original
