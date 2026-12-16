module

public import MainRoutedTopEnergy
public import FifthSourceIncidence

@[expose] public section

/-! Astra 6.2. Original-field debit of first-child ordinary and numerical
failures on every complete band of either actual top source window. -/
noncomputable section
namespace MainRoutedTopDebit
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingPublic
open FifthIncomingNormalization FifthIncomingDebit FifthActiveRational FifthIncomingAllPrimes
open FifthIncomingClosed (price rateFactor)
open FifthNumericalDebit (coefficient loadAt bitsTop rootMass)
open FifthSourceIncidence MainRoutedSchedule
open MainRoutedRational (lowEdge)
open scoped Classical BigOperators Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 3600000

private theorem harmonicCost : ∀ᶠ N : ℕ in atTop, 1+log (childY N:ℝ)≤exp (ShortDescent.rate N) := by
  filter_upwards [geometry,FifthChildRationalPopulation.childExponent,Dtop.eventually_ge_atTop (exp 1),
    Dtop.eventually (TiltedLimits.logBudget 3 (by norm_num : (0:ℝ)<13/100))] with N g child large price
  have d0 := zero_lt_one.trans_le g.1
  have H1 : 1≤H N := one_le_mul_of_one_le_of_one_le (one_le_rpow g.1 (by norm_num)) g.2.1
  have x1 : 1≤FifthOwnRationalPopulation.rootScale N := one_le_rpow g.1 (by norm_num)
  have W0 : 0<FifthOwnRationalPopulation.workScale N := mul_pos (zero_lt_one.trans_le x1) (zero_lt_one.trans_le H1)
  have w := (le_mul_of_one_le_left W0.le x1).trans_eq (FifthOwnRationalPopulation.rootIdentity g.1 g.2.1)
  have logN : log (N:ℝ)=D N*lam N := (div_mul_cancel₀ _ (zero_lt_one.trans_le g.2.1).ne').symm
  have n2 : log (N:ℝ)≤(D N)^2 := by
    rw [logN,pow_two]
    exact mul_le_mul_of_nonneg_left g.2.2.2.2 d0.le
  have top : 1+log (childY N:ℝ)≤2*(D N)^2 := by
    linarith only [child.2.1,w,n2,W0,one_le_pow₀ (n := 2) g.1]
  apply top.trans
  apply (log_le_log_iff (mul_pos (by norm_num : (0:ℝ)<2) (sq_pos_of_pos d0)) (exp_pos _)).mp
  rw [log_mul (by norm_num) (pow_ne_zero _ d0.ne'),log_pow,log_exp]
  norm_num only [Nat.cast_ofNat]
  have dlog : 1≤log (D N) := by rw [←log_exp (1:ℝ)];exact log_le_log (exp_pos _) large
  change 3 * log (D N) ≤ ShortDescent.rate N at price
  linarith only [price,dlog,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem active (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∃C : ℝ,0≤C ∧ ∀ᶠ N : ℕ in atTop,∀ (j : Fin 5) (b n : ℕ),route j=0 → Bands N j b → n+2=mainDegree N →
      (∀ l : ℕ,l.Prime → l≤FifthOwnSeparated.roughCutoff N → ¬l∣N) →
      ∀F : Polynomial (ZMod 2),F.Monic → Irreducible F → F.natDegree=n+2 →
      ∀ (base : BaseFamily N n (M N) F) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N)
      (keep : ∀q : Active N,ℕ→ℕ→ZMod q.val→ℕ→(ℕ×ℕ)→List (Option ℤ)→Prop),
      let P := lowEdge b
      (∑q : Active N,
        by letI : Fact q.val.Prime := ⟨(activeData q).1⟩
           exact FifthIncomingRough.weightedLoss C N n q.val P base.form large sp (keep q))≤exp (-(27*ShortDescent.rate N)) := by
  obtain ⟨C,C0,mark⟩ := FifthActiveDebit.activeMarks rh grh
  refine ⟨C,C0,?_⟩
  filter_upwards [mark,MainRoutedTopEnergy.original rh grh,activeIncoming,geometry,FifthIncomingClosed.exponentialRate,harmonicCost]
    with N mark en map geo decay harmonic
  intro j b n top band degree rough F monic irr fd base large sp keep P
  have d := zero_lt_one.trans_le geo.1
  have price0 : 0≤rateFactor N := mul_nonneg (mul_nonneg (sqrt_nonneg _) (rpow_nonneg d.le _)) (sqrt_nonneg _)
  let I := Active N
  let loss (q : I) : ℝ := by
    letI : Fact q.val.Prime := ⟨(activeData q).1⟩
    exact FifthIncomingRough.weightedLoss C N n q.val P base.form large sp (keep q)
  have one (q : I) : loss q≤rateFactor N*(1/(q.val:ℝ)) := by
    letI : Fact q.val.Prime := ⟨(activeData q).1⟩
    let qi : Incoming N := ⟨q.val,map q⟩
    have bound := debitAtRoot large sp base.form (keep q) (FifthIncomingRough.bad C N n q.val base.form) (price N)
      (mark n degree rough q F monic irr fd base large sp)
      (en j b n top band degree rough qi F monic irr fd base large sp (keep q))
    have q0 : 0<(q.val:ℝ) := Nat.cast_pos.mpr (Fact.out : q.val.Prime).pos
    rw [abs_of_nonneg (div_nonneg (rpow_nonneg d.le _) q0.le)] at bound
    exact bound.trans_eq (by unfold rateFactor;ring)
  have sum := sum_le_sum (s:=(univ : Finset I)) (fun q _ => one q)
  rw [←mul_sum] at sum
  have harmonicBound := (FifthActiveDebit.harmonicActive N).trans harmonic
  have tail : rateFactor N≤exp (-(28*ShortDescent.rate N)) := by linarith only [price0,decay]
  refine sum.trans ((mul_le_mul tail harmonicBound ?_ (exp_pos _).le).trans_eq ?_)
  · exact sum_nonneg (fun _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _))
  · rw [←exp_add]
    congr 1
    ring

theorem numerical (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ (j : Fin 5) (b n : ℕ),route j=0 → Bands N j b → n+2=mainDegree N →
      (∀ l : ℕ,l.Prime → l≤FifthOwnSeparated.roughCutoff N → ¬l∣N) →
      ∀F : Polynomial (ZMod 2),F.Monic → Irreducible F → F.natDegree=n+2 →
      ∀ (base : BaseFamily N n (M N) F) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N)
      (keep : ∀q : Incoming N,ℕ→ℕ→ZMod q.val→ℕ→(ℕ×ℕ)→List (Option ℤ)→Prop),
      let P := lowEdge b
      (∑q : Incoming N, by letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
                           exact loadAt N n P q.val base.form large sp (keep q))≤
      coefficient N*(65536/(1-NumericalPrimeBands.ratio))*exp (-(H N)/8) := by
  filter_upwards [MainRoutedTopEnergy.original rh grh,incomingRootGuard,FifthIncomingPooledBudget.parentDenominatorLower rh,
    bitsTop.eventually (NumericalPrimeBands.reciprocal rh),baseLog,geometry] with N energy guard den recip low geom
  intro j b n top band degree rough F monic irr fd base large sp keep P
  have dp := zero_lt_one.trans_le geom.1
  have c0 : 0≤coefficient N := mul_nonneg (mul_nonneg (sqrt_nonneg _) (rpow_nonneg dp.le _)) (sqrt_nonneg _)
  let loss (q : Incoming N) : ℝ := by
    letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
    exact loadAt N n P q.val base.form large sp (keep q)
  have point (q : Incoming N) : loss q≤coefficient N*(if NumericalPrimeBands.bad q.val then 1/(q.val:ℝ) else 0) := by
    letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
    have q0 : 0<(q.val:ℝ) := Nat.cast_pos.mpr (incomingData q).1.pos
    obtain ⟨qt,w,sm⟩ := guard q
    have mass := rootMass (originalSampler N large sp) (M N) base.form qt w sm den.2.2.1
    by_cases bad : NumericalPrimeBands.bad q.val
    · have high := debitAtRoot large sp base.form (keep q) (fun _ _ _ _ => True) 6
        (by simpa using mass) (energy j b n top band degree rough q F monic irr fd base large sp (keep q))
      rw [abs_of_nonneg (div_nonneg (rpow_nonneg dp.le _) q0.le)] at high
      simp only [loss,loadAt,bad,if_true] at *
      apply high.trans_eq
      unfold coefficient
      ring
    · simp only [loss,loadAt,bad,if_false,mul_zero,markedMean,ite_self,sum_const_zero,vectorConst,originalMean,zero_div,le_refl]
  have total := sum_le_sum (s:=(univ : Finset (Incoming N))) (fun q _ => point q)
  rw [←mul_sum, show (univ : Finset (Incoming N))=(incomingPrimes N).attach from Finset.univ_eq_attach _] at total
  have attached := sum_attach (incomingPrimes N) (fun q : ℕ => if NumericalPrimeBands.bad q then (1:ℝ)/(q:ℝ) else 0)
  rw [attached,←sum_filter] at total
  have price := recip (firstBits N) (incomingPrimes N) (fun p hp =>
    ⟨(incomingData (⟨p,hp⟩ : Incoming N)).2.1.le,(incomingData (⟨p,hp⟩ : Incoming N)).2.2⟩)
  have r0 : 0<1-NumericalPrimeBands.ratio := by
    have l := log_pos (by norm_num : (1:ℝ)<2)
    exact sub_pos.mpr (exp_lt_one_iff.mpr (by linarith only [l]))
  have scale : NumericalPrimeBands.ratio^(baseBits N)≤exp (-(H N)/8) := by
    rw [NumericalPrimeBands.ratio,←exp_nat_mul,exp_le_exp]
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at low
    linarith only [low]
  change (∑q : Incoming N,loss q)≤_
  rw [Finset.univ_eq_attach (incomingPrimes N)]
  exact total.trans ((mul_le_mul_of_nonneg_left price c0).trans
    (by rw [←mul_assoc];exact mul_le_mul_of_nonneg_left scale (mul_nonneg c0 (div_nonneg (by norm_num) r0.le))))

theorem guards (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    ∀ (j : Fin 5) (b : ℕ),route j=0 → Bands N j b →
      let P := lowEdge b
      y N≤P ∧ (∀p∈sourcePrimes P,0<threshold N p) ∧
      ∀q : ℕ,0<q → q≤childY N →
        (∀Q∈fieldPrimes (M N),q<Q) ∧ q≤V N/2 ∧ q≤FifthOwnSeparated.roughCutoff N := by
  filter_upwards [MainRoutedTopNormalization.actual rh,MainRoutedTopNormalization.bandTags] with N norm tags
  intro j b top band P
  obtain ⟨h,yp,_,_,_,_,_,τ,_,_⟩ := norm j b 1 top band (by decide) (Nat.pow_pos (by decide))
  obtain ⟨p,hp⟩ := h
  refine ⟨yp,τ,?_⟩
  intro q q0 qY
  obtain ⟨_,_,qP,qV,pM,_,_,_,_,_⟩ := norm j b q top band q0 qY
  have qR := (qP.trans (sourcePrimeData hp).2.1.le).trans
    (MainRoutedTopEnergy.tagRough ((tags j b band).2 p hp).2)
  have qQ (Q : ℕ) (hQ : Q∈fieldPrimes (M N)) : q<Q := by
    exact (qP.trans ((Nat.le_mul_of_pos_left P (by decide : 0<2)).trans pM)).trans_lt (fieldPrimeData hQ).2.1
  exact ⟨qQ,qV,qR⟩

/-- All lost actual smooth source points are charged on the same original
field to the marked ordinary and numerical child failures. -/
theorem originalCap (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∃C : ℝ,0≤C ∧ ∀ᶠ N : ℕ in atTop,∀ (j : Fin 5) (b n : ℕ),
      route j=0 → Bands N j b → n+2=mainDegree N →
      (∀l : ℕ,l.Prime → l≤FifthOwnSeparated.roughCutoff N → ¬l∣N) →
      ∀F : Polynomial (ZMod 2),F.Monic → Irreducible F → F.natDegree=n+2 →
      ∀(base : BaseFamily N n (M N) F) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
      originalLoss (originalSampler N large sp) childPrime (childBad C N n base.form) N n (lowEdge b) base.form≤
        exp (-(26*ShortDescent.rate N)) := by
  obtain ⟨C,C0,act⟩ := active rh grh
  refine ⟨C,C0,?_⟩
  filter_upwards [act,numerical rh grh,guards rh,FifthNumericalDebit.totalPrice]
    with N act num bound price
  intro j b n top band deg rough F monic irr fd base large sp
  letI : ∀i : Children N,Fact (childPrime i).Prime := fun i => ⟨(childPrimeData i).1⟩
  obtain ⟨yp,τ,each⟩ := bound j b top band
  have q0 (i : Children N) : 0<childPrime i := (childPrimeData i).1.pos
  have qQ (Q : ℕ) (hQ : Q∈fieldPrimes (M N)) (i : Children N) : childPrime i<Q :=
    (each _ (q0 i) (childPrimeData i).2).1 Q hQ
  have qV (i : Children N) : childPrime i≤V N/2 := (each _ (q0 i) (childPrimeData i).2).2.1
  have qN (i : Children N) : ¬childPrime i∣N :=
    rough _ (childPrimeData i).1 (each _ (q0 i) (childPrimeData i).2).2.2
  have anchor Q hQ r hr : FieldIncidences.evaluation (base.form Q r) (r,Q)=(N:ℤ) :=
    (base.valid Q hQ r hr).2.2.2.1
  have t := averaged (originalSampler N large sp) childPrime (childBad C N n base.form)
    yp qQ qV qN (fun p hp => (τ p hp).le) base.form anchor
  rw [Fintype.sum_sum_type] at t
  exact t.trans ((add_le_add
    (act j b n top band deg rough F monic irr fd base large sp (fun _ _ _ _ _ _ _ => True))
    (num j b n top band deg rough F monic irr fd base large sp (fun _ _ _ _ _ _ _ => True))).trans price)

#print axioms MainRoutedTopDebit.originalCap
end MainRoutedTopDebit
