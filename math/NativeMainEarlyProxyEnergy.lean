module

public import NativeRoutedMomentTools
public import NativeMainEarlyIncomingCount
public import NativeMainProxySubset

@[expose] public section

/-! Astra 6.2. The scaled proxy mean-square on the exact retained rational
point list of a complete early incoming octave. -/
noncomputable section
namespace NativeMainEarlyProxyEnergy
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open MainRoutedSchedule MainRoutedRational FifthOwnRationalPopulation
open FifthIncomingNormalization (M y)
open FifthIncomingAllPrimes (Incoming incomingData incomingRootGuard)
open OriginalSignedRootTape OriginalMainLocalCount
open OriginalMainProxyConcentration (order error)
open FifthIncomingPublic (markedMean originalSampler)
open NativeMainEarlyIncomingProxy (points siteSum proxySum)
open MainRoutedEarlyResidual (capDensity)
open scoped Classical Topology BigOperators
set_option maxHeartbeats 12000000
set_option maxRecDepth 19000

theorem conditional (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s n q : ℕ) [Fact q.Prime],
    j.val<3 → Bands N j s → n+2=mainDegree N → 2<q → q≤childCeiling N j →
    ∀A : BaseFamily N n,∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀t : ZMod q,
    admissible q Q r t →
    let E := FifthChildRootLaw.event (Q:=Q) (r:=r) (fieldForm A Q r) t
    let σ := ShortScorePhysicalWidth.sigma N
    0<finiteMass N.size σ E ∧ (q:ℝ)*finiteMass N.size σ E≤3 ∧
    finiteMean N.size σ E (fun x=>(proxySum N j s q Q r t (fieldForm A Q r) x-siteSum N j s q Q r t)^2)≤
      2*(error N)^2*(siteSum N j s q Q r t)^2 := by
  filter_upwards [NativeMainProxySubset.finiteSubset rh grh 1 zero_lt_one,
    MainRoutedMarked.nonzeroRoute,MainRoutedMarked.actualRootLikelihood,actualGuards,
    IntegerInputScales.schedule 2] with N subsetMom routeGuard root guard sch
  intro j s n q prime early band deg q2 qY A Q hQ r hr t ht E σ
  let V := sourceWidth N j
  let P := lowEdge s
  let e := levelBits N (route j)
  let S := points N j s q Q r t
  let o : OriginalMainCalibration.Mode e (MainInternalPhysicalEndpoint.next N e (61/50)) 1 zero_lt_one := .ordinary
  have qp := prime.out.pos
  have m := root j n q Q r deg q2 qY (fieldForm A Q r) t ht
  have ep : 0<finiteMass N.size σ E :=
    (div_pos zero_lt_one (mul_pos (by norm_num : (0:ℝ)<4) (Nat.cast_pos.mpr qp))).trans_le m.1
  refine ⟨ep,m.2,?_⟩
  by_cases he : S.Nonempty
  · obtain ⟨elo,ehi,ne,_⟩ := routeGuard j early
    have lift := @MainRoutedMarked.sourceSubset q (y N) (M N) V P Q r (guard j s band).tagAboveSmooth hQ hr t
    have sub : S⊆childBox q (2*P) (M N) V Q r t := fun _ hv=>lift hv
    have qe : q≤2^e := qY.trans (Nat.pow_le_pow_right (by decide) ne)
    have kB : 1000*B N≤(order N:ℝ) := Nat.le_ceil _
    have k : 2≤order N := Nat.cast_le.mp (by push_cast;linarith only [kB,sch.2.2.2.2.1] : (↑(2:ℕ):ℝ)≤order N)
    have mom := subsetMom n e q (2*P) deg elo ehi q2 qe (61/50) (by norm_num) (by norm_num)
      ne A Q hQ r hr t ht o 2 k S sub he
    have S0 : 0<siteSum N j s q Q r t := mom.2.1
    have rate : finiteMean N.size σ E
        (fun x=>|proxySum N j s q Q r t (fieldForm A Q r) x/siteSum N j s q Q r t-1|^2)≤
        2*(error N)^2 := mom.2.2
    exact NativeRoutedMomentTools.scaleSquare E _ S0 _ _ rate
  · have hz : S=∅ := not_nonempty_iff_eq_empty.mp he
    have zero : siteSum N j s q Q r t=0 := by change (∑v∈S,_)=0;rw [hz,sum_empty]
    have uz (x : Fin (n+2)→ℤ) : proxySum N j s q Q r t (fieldForm A Q r) x=0 := by
      change (∑v∈S,_)=0
      rw [hz,sum_empty]
    simp only [zero,uz,sub_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero]
    rw [OriginalUniformBandMix.rootMeanConst E ep]

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s n : ℕ),j.val<3 → Bands N j s → n+2=mainDegree N →
    ∀q : Incoming N,q.val≤childCeiling N j → ∀A : BaseFamily N n,
    ∀(large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
    let m := sourceReference q.val (y N) (M N) (sourceWidth N j) (lowEdge s)
    let b := capDensity N j q.val
    @markedMean (originalSampler N large sp) (n+2) q.val ⟨(FifthIncomingAllPrimes.incomingData q).1.ne_zero⟩ (M N) (fieldForm A)
      (fun Q r (t : ZMod q.val) xs=>(proxySum N j s q.val Q r t (fieldForm A Q r) (PhysicalFiniteSampler.decode (n+2) xs)-
        siteSum N j s q.val Q r t)^2)≤312*(error N)^2*(m*b)^2 := by
  filter_upwards [conditional rh grh,incomingRootGuard,MainRoutedEarlyPointPrices.compare rh grh,
    MainRoutedEarlyPopulation.rationalMoments rh grh] with N cond root compare moments
  intro j s n early band deg q qY A large sp m b
  letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
  let f := fieldForm A
  let F := fun Q r (t : ZMod q.val) (x : Fin (n+2)→ℤ)=>
    (proxySum N j s q.val Q r t (f Q r) x-siteSum N j s q.val Q r t)^2
  let count := fun Q r (t : ZMod q.val)=>(sourceCount q.val (y N) (M N) (sourceWidth N j) (lowEdge s) Q r t:ℝ)
  let C := 2*(error N)^2*b^2
  have C0 : 0≤C := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)
  have qp := (incomingData q).1.pos
  have fit := NativeRoutedMomentTools.conditionalOnMarks large sp f F (fun Q r t=>C*(count Q r t)^2)
    (fun _ _ _=>mul_nonneg C0 (sq_nonneg _)) (fun Q hQ r hr t ht=>by
      obtain ⟨ep,mark,h⟩ := cond j s n q.val early band deg (root q).1 qY A Q hQ r hr t ht
      refine ⟨ep,mark,h.trans ?_⟩
      let S := points N j s q.val Q r t
      have lo : 0≤siteSum N j s q.val Q r t := sum_nonneg (fun _ _=>PhysicalPointTest.refNonneg _ _ _)
      have hi : siteSum N j s q.val Q r t≤b*count Q r t := by
        have H := sum_le_sum (s:=S) (fun v hv=>(compare j s q.val early band qp qY Q hQ r hr t v hv).1)
        change siteSum N j s q.val Q r t≤_ at H
        rw [sum_const,nsmul_eq_mul,mul_comm] at H
        exact H
      have z := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lo hi 2)
        (mul_nonneg (by norm_num : (0:ℝ)≤2) (sq_nonneg (error N)))
      exact z.trans_eq (by simp only [mul_pow,C];ring))
  rw [FifthChildRationalGrid.markedScale] at fit
  have bnd := (moments j s early band q qY).2.1
  exact fit.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bnd C0) (by norm_num)).trans_eq
    (by dsimp only [C] <;> ring))

end NativeMainEarlyProxyEnergy
