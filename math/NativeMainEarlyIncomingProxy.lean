module

public import NativeMainProxySubset
public import NativeMainEarlyIncomingProxyData
public import MainRoutedEarlyExcess

@[expose] public section

/-! Astra 6.2. The actual main incoming proxy sum restricted to the printed
complete rational octave, under the same literal root mark as the signed sum. -/
noncomputable section
namespace NativeMainEarlyIncomingProxy
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open MainRoutedSchedule MainRoutedRational FifthOwnRationalPopulation
open FifthIncomingNormalization (M y)
open FifthIncomingAllPrimes (Incoming incomingData incomingRootGuard)
open OriginalSignedRootTape OriginalMainLocalCount OriginalMainProxyConcentration
open FifthIncomingPublic (markedMean originalSampler)
open scoped Classical Topology BigOperators
set_option maxHeartbeats 14000000
set_option maxRecDepth 19000

theorem prices : ∀ᶠ N : ℕ in atTop,
    (64:ℝ)^order N*(2*(error N)^order N)≤2*(D N)^(-7*B N) := by
  filter_upwards [geometry,IntegerInputScales.schedule 2,
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/20)).comp Dtop).eventually_ge_atTop 64]
    with N geo sched wide
  have B1 := sched.2.2.2.2.1
  have d := zero_lt_one.trans_le geo.1
  have kB : 1000*B N≤(order N:ℝ) := Nat.le_ceil _
  have power : 64*error N≤(D N)^(-(1/5:ℝ)) := by
    change (64:ℝ)≤(D N)^(1/20:ℝ) at wide
    have h := mul_le_mul_of_nonneg_right wide (rpow_nonneg d.le (-(1/4:ℝ)))
    change 64*error N≤_ at h
    rwa [←rpow_add d,show (1/20:ℝ)+ -(1/4:ℝ)= -(1/5:ℝ) by norm_num] at h
  have k := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ)≤64) (rpow_nonneg d.le _)) power (order N)
  rw [←rpow_mul_natCast d.le] at k
  have v : (64*error N)^order N≤(D N)^(-7*B N) :=
    k.trans (rpow_le_rpow_of_exponent_le geo.1 (by linarith only [B1,kB]))
  calc
    _ = 2*(64*error N)^order N := by rw [mul_pow];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left v (by norm_num)

private theorem markov {d j σ k : ℕ} (E : Set (Fin d→ℤ)) (jp : 0<j) (sp : 0<σ)
    (E0 : 0≤finiteMass j σ E) (S : ℝ) (S0 : 0<S) (a : (Fin d→ℤ)→ℝ) (C : ℝ)
    (h : finiteMean j σ E (fun x=>|a x/S-1|^k)≤C) :
    finiteMean j σ E (fun x=>fails S (a x))≤(64:ℝ)^k*C := by
  have point (x : Fin d→ℤ) : fails S (a x)≤(64:ℝ)^k*|a x/S-1|^k := by
    unfold fails
    split
    · rename_i far
      have near : (1/64:ℝ)≤|a x/S-1| := by
        rw [show a x/S-1=(a x-S)/S by field_simp [S0.ne'],abs_div,abs_of_pos S0]
        exact (le_div_iff₀ S0).mpr (by linarith only [far.le])
      rw [←mul_pow]
      simpa only [one_pow] using (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1)
        (show (1:ℝ)≤64*|a x/S-1| by linarith only [near]) k)
    · positivity
  have l := OriginalUniformBandMix.rootMeanMono sp jp E E0 point
  rw [OriginalMainProxyMoment.rootMeanScale] at l
  exact l.trans (mul_le_mul_of_nonneg_left h (by positivity))

set_option maxHeartbeats 17000000 in
theorem conditional (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s n q : ℕ) [Fact q.Prime],
    j.val<3 → Bands N j s → n+2=mainDegree N → 2<q → q≤childCeiling N j →
    ∀A : BaseFamily N n,∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀t : ZMod q,
    admissible q Q r t →
    let E := FifthChildRootLaw.event (Q:=Q) (r:=r) (fieldForm A Q r) t
    let σ := ShortScorePhysicalWidth.sigma N
    0<finiteMass N.size σ E ∧ (q:ℝ)*finiteMass N.size σ E≤3 ∧
    finiteMean N.size σ E (fun x=>fails (siteSum N j s q Q r t)
      (proxySum N j s q Q r t (fieldForm A Q r) x))≤2*(D N)^(-7*B N) := by
  filter_upwards [NativeMainProxySubset.finiteSubset rh grh 1 zero_lt_one,
    MainRoutedMarked.nonzeroRoute,MainRoutedMarked.actualRootLikelihood,actualGuards,
    FifthOwnSeparated.coefficientPrices,prices,geometry]
    with N subsetMom routeGuard root guard coeff pay geo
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
    have j0 : 0<N.size := (by decide : 0<64).trans_le coeff.1
    have mom := subsetMom n e q (2*P) deg elo ehi q2 qe (61/50) (by norm_num) (by norm_num)
      ne A Q hQ r hr t ht o (order N) le_rfl S sub he
    have S0 : 0<siteSum N j s q Q r t := mom.2.1
    have rate : finiteMean N.size σ E
        (fun x=>|proxySum N j s q Q r t (fieldForm A Q r) x/siteSum N j s q Q r t-1|^order N)≤
        2*(error N)^order N := mom.2.2
    exact (markov E j0 coeff.2.2.1 ep.le _ S0 _ _ rate).trans pay
  · have hz : S=∅ := not_nonempty_iff_eq_empty.mp he
    have zero : siteSum N j s q Q r t=0 := by change (∑v∈S,_)=0;rw [hz,sum_empty]
    have uz (x : Fin (n+2)→ℤ) : proxySum N j s q Q r t (fieldForm A Q r) x=0 := by
      change (∑v∈S,_)=0
      rw [hz,sum_empty]
    simp only [zero,uz,fails,zero_div,sub_zero,abs_zero,lt_self_iff_false,if_false]
    rw [OriginalUniformBandMix.rootMeanConst E ep]
    exact mul_nonneg (by norm_num) (rpow_nonneg (zero_le_one.trans geo.1) _)

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s n : ℕ),j.val<3 → Bands N j s → n+2=mainDegree N →
    ∀q : Incoming N,q.val≤childCeiling N j → ∀A : BaseFamily N n,
    ∀(large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
    @markedMean (originalSampler N large sp) (n+2) q.val ⟨(incomingData q).1.ne_zero⟩ (M N) (fieldForm A)
      (fun Q r (t : ZMod q.val) xs=>fails (siteSum N j s q.val Q r t)
        (proxySum N j s q.val Q r t (fieldForm A Q r) (PhysicalFiniteSampler.decode (n+2) xs)))≤
      6*(D N)^(-7*B N) := by
  filter_upwards [conditional rh grh,incomingRootGuard,FifthIncomingPooledBudget.parentDenominatorLower rh,
    geometry] with N cond root pop geo
  intro j s n early band deg q qY A large sp
  letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
  let f := fieldForm A
  let σ := ShortScorePhysicalWidth.sigma N
  let E := fun Q r (t : ZMod q.val)=>FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) t
  let G := fun Q r (t : ZMod q.val) (x : Fin (n+2)→ℤ)=>
    fails (siteSum N j s q.val Q r t) (proxySum N j s q.val Q r t (f Q r) x)
  let η := (D N)^(-7*B N)
  have η0 : 0≤η := rpow_nonneg (zero_le_one.trans geo.1) _
  have localAt (Q : ℕ) (hQ : Q∈fieldPrimes (M N)) (r : ℕ) (hr : r∈offsets (M N))
      (t : ZMod q.val) (ht : admissible q.val Q r t) :=
    cond j s n q.val early band deg (root q).1 qY A Q hQ r hr t ht
  change markedMean _ _ f (fun Q r t xs=>G Q r t (PhysicalFiniteSampler.decode (n+2) xs))≤_
  rw [OriginalMainCountAtPrintedStep.publicTape large sp f G,
    ←OriginalMainLocalCount.sameTape E G (fun Q hQ r hr t ht=>(localAt Q hQ r hr t ht).1)]
  have dom := FifthChildRationalGrid.markedMono q.val (M N) _ (fun _ _ _=>6*η)
    (fun Q hQ r hr t ht=>by
      have h := localAt Q hQ r hr t ht
      change ((q.val:ℝ)*finiteMass N.size σ (E Q r t))*finiteMean N.size σ (E Q r t) (G Q r t)≤_
      have pay := mul_le_mul h.2.2 h.2.1 (mul_nonneg (Nat.cast_nonneg _) h.1.le)
        (mul_nonneg (by norm_num : (0:ℝ)≤2) η0)
      rw [mul_comm ((q.val:ℝ)*finiteMass N.size σ (E Q r t))]
      exact pay.trans_eq (by ring))
  exact dom.trans (FifthChildRationalGrid.markedConst q.val (M N) pop.2.2.1
    (mul_nonneg (by norm_num) η0))

end NativeMainEarlyIncomingProxy
