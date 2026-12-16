module

public import NativeRoutedMomentTools

@[expose] public section

/-! Astra 6.2. Pay a uniform relative same-denominator shift before any
field acceptance, using the exact complete source population square. -/
noncomputable section
namespace NativeRoutedDenominatorEnergy
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainRoutedSchedule MainRoutedRational OriginalSignedRootTape
open FifthIncomingAllPrimes (Incoming incomingData incomingRootGuard)
open FifthIncomingPublic (markedMean originalSampler)
open scoped Classical BigOperators Topology
set_option maxRecDepth 18000
set_option maxHeartbeats 7500000

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s n : ℕ),Bands N j s → n+2=mainDegree N →
    ∀q : Incoming N,q.val≤childCeiling N j →
    ∀(w : ℕ→ℝ),(∀b∈childDenominators (sourceWidth N j),0≤w b ∧ w b≤1) →
    ∀(c ε : ℝ),0≤c → 0≤ε →
    ∀U : ℕ→ℕ→ZMod q.val→ℝ,
    let Z := fun Q r (t : ZMod q.val)=> c*NativeWeightedRationalPoints.weighted
      (sourcePoints q.val (y N) (M N) (sourceWidth N j) (lowEdge s) Q r t) w
    (∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀t,|U Q r t-Z Q r t|≤ε*Z Q r t) →
    ∀(f : ℕ→ℕ→FieldIncidences.Form (n+2)) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
    let m := sourceReference q.val (y N) (M N) (sourceWidth N j) (lowEdge s)
    @markedMean (originalSampler N large sp) _ q.val ⟨(incomingData q).1.ne_zero⟩
      (M N) f (fun Q r t _=>(U Q r t-Z Q r t)^2)≤156*ε^2*(m*c)^2 := by
  filter_upwards [MainRoutedEarlyPopulation.rationalMomentsAll rh grh,MainRoutedMarked.actualRootLikelihood,
    incomingRootGuard] with N moments root guard
  intro j s n band deg q qY w weights c ε c0 ε0 U Z near f large sp m
  letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
  let cnt := fun Q r (t : ZMod q.val)=>(sourceCount q.val (y N) (M N) (sourceWidth N j) (lowEdge s) Q r t:ℝ)
  let E := fun Q r (t : ZMod q.val)=>FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) t
  let σ := ShortScorePhysicalWidth.sigma N
  let G := fun Q r (t : ZMod q.val)=>ε^2*c^2*(cnt Q r t)^2
  let F := fun Q r (t : ZMod q.val) (_ : Fin (n+2)→ℤ)=>(U Q r t-Z Q r t)^2
  have G0 Q r t : 0≤G Q r t := mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have hroot := NativeRoutedMomentTools.actualRoot N n q.val f
    (fun Q r t ht=>root j n q.val Q r deg (guard q).1 qY (f Q r) t ht)
  have h := NativeRoutedMomentTools.conditionalOnMarks large sp f F G G0
    (fun Q hQ r hr t ht=>by
      have z := hroot Q r t ht
      refine ⟨z.1,z.2,?_⟩
      change finiteMean N.size σ (E Q r t) (F Q r t)≤_
      show finiteMean N.size σ (E Q r t) (fun _=>(U Q r t-Z Q r t)^2)≤_
      rw [OriginalUniformBandMix.rootMeanConst _ z.1]
      let S := sourcePoints q.val (y N) (M N) (sourceWidth N j) (lowEdge s) Q r t
      have upper : Z Q r t≤c*cnt Q r t := by
        have one : (∑v∈S,w v.2)≤(S.card:ℝ) := by
          have b := sum_le_sum (s:=S) (g:=fun _=>(1:ℝ)) (fun v hv=>
            (weights v.2 (sourcePointGeometry t hQ hr hv).2.2.2.2.1).2)
          simpa only [sum_const,nsmul_eq_mul,mul_one] using b
        exact mul_le_mul_of_nonneg_left one c0
      have a := (near Q hQ r hr t).trans (mul_le_mul_of_nonneg_left upper ε0)
      have b := pow_le_pow_left₀ (abs_nonneg _) a 2
      rw [sq_abs,mul_pow,mul_pow] at b
      exact b.trans_eq (by dsimp only [G];ring))
  dsimp only [G] at h
  rw [FifthChildRationalGrid.markedScale] at h
  have k := (moments j s band q qY).2.1
  apply h.trans
  exact ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k
      (mul_nonneg (sq_nonneg ε) (sq_nonneg c))) (by norm_num)).trans_eq (by ring))

end NativeRoutedDenominatorEnergy
