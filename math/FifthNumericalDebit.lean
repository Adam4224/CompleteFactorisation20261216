module

public import FifthActiveDebit
public import NumericalPrimeBands

@[expose] public section

/-! Astra 6.2. Contribution of numerically exceptional child primes on the original field draw. -/
noncomputable section
namespace FifthNumericalDebit
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open FifthIncomingPublic FifthIncomingAllPrimes FifthIncomingDebit
open scoped Classical BigOperators Topology
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

def coefficient (N : ℕ) : ℝ := sqrt (66+624*(N.size:ℝ)^30760)*(D N)^(194:ℝ)*sqrt 6

def loadAt (N n P q : ℕ) [Fact q.Prime] (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N)
    (keep : ℕ→ℕ→ZMod q→ℕ→(ℕ×ℕ)→List (Option ℤ)→Prop) : ℝ :=
  markedMean (originalSampler N large sp) (M N) f (fun Q r s xs => if NumericalPrimeBands.bad q then
    sourceLoad (y N) (childY N) (M N) (V N) P f
      (fun Q r s => sourceWeight q (y N) (M N) (V N) P Q r (threshold N) (keep Q r s)) Q r s xs else 0)

theorem rootMass (u : Sampler) {n q : ℕ} [Fact q.Prime] (m : ℕ)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (q2 : 2<q) (wide : q≤u.σ)
    (small : (q:ℝ)≤exp ((u.j:ℝ)^2)) (env : 0<envSize m) :
    markedMean (q:=q) u m f (fun _ _ _ _ => 1)≤6 := by
  have h := rationalFailureMass u m f q2 wide small (fun _ _ _ => True)
  have c : originalMean m (fun _ _ => (q:ℝ))=q := by
    unfold originalMean envSize at *
    simp only [sum_const,nsmul_eq_mul,Nat.cast_mul]
    have nz : ((fieldPrimes m).card:ℝ)*((offsets m).card:ℝ)≠0 := by exact_mod_cast env.ne'
    rw [←mul_assoc, mul_div_cancel_left₀ _ nz]
  simpa [c,ZMod.card, (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero : (q:ℝ)≠0)] using h

theorem bitsTop : Tendsto baseBits atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  have l := log_pos (by norm_num : (1:ℝ)<2)
  filter_upwards [baseLog,FifthOwnRationalPopulation.timeTop.eventually_ge_atTop (2*(a:ℝ)*log 2)] with N b t
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at b
  exact Nat.cast_le.mp ((mul_le_mul_iff_left₀ l).mp (by linarith only [b,t]))

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ (P n : ℕ),PrintedOctave N P → n+2=mainDegree N →
      (∀ l : ℕ,l.Prime → l≤FifthOwnSeparated.roughCutoff N → ¬l∣N) →
      ∀F : Polynomial (ZMod 2),F.Monic → Irreducible F → F.natDegree=n+2 →
      ∀ (base : BaseFamily N n (M N) F) (large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N)
      (keep : ∀q : Incoming N,ℕ→ℕ→ZMod q.val→ℕ→(ℕ×ℕ)→List (Option ℤ)→Prop),
      (∑q : Incoming N, by letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
                           exact loadAt N n P q.val base.form large sp (keep q))≤
      coefficient N*(65536/(1-NumericalPrimeBands.ratio))*exp (-(H N)/8) := by
  filter_upwards [actualEnergy rh grh,incomingRootGuard,FifthIncomingPooledBudget.parentDenominatorLower rh,
    bitsTop.eventually (NumericalPrimeBands.reciprocal rh),baseLog,geometry] with N energy guard den recip low geom
  intro P n band degree rough F monic irr fd base large sp keep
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
        (by simpa using mass) (energy P n band degree rough q F monic irr fd base large sp (keep q))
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

/-- Direct comparison with the ordinary marked-mass estimate keeps the numerical
prefactor and the algebraic prefactor on their common printed scales. -/
theorem totalPrice : ∀ᶠ N : ℕ in atTop,
    exp (-(27*ShortDescent.rate N))+
      coefficient N*(65536/(1-NumericalPrimeBands.ratio))*exp (-(H N)/8)≤
      exp (-(26*ShortDescent.rate N)) := by
  let A := (65536:ℝ)/(1-NumericalPrimeBands.ratio)
  have l2 := log_pos (by norm_num : (1:ℝ)<2)
  have A0 : 0<A := div_pos (by norm_num) (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith only [l2])))
  have rt := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<13/100)).comp Dtop
  have diff := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<61/300)).comp Dtop
  filter_upwards [geometry,rt.eventually_ge_atTop (max 2 (log A)),diff.eventually_ge_atTop 256,
    FifthIncomingClosed.exponentialRate] with N g big gap debit
  let R := ShortDescent.rate N
  let K := sqrt (66+624*(N.size:ℝ)^30760)*(D N)^(194:ℝ)
  have dp : 0<D N := zero_lt_one.trans_le g.1
  have rp : 0<R := rpow_pos_of_pos dp _
  have k0 : 0≤K := mul_nonneg (sqrt_nonneg _) (rpow_nonneg dp.le _)
  have r2 : 2≤R := (le_max_left _ _).trans big
  have ar : A≤exp R := (exp_log A0).symm.le.trans (exp_le_exp.mpr ((le_max_right _ _).trans big))
  have hlarge : 256*R≤H N := by
    have m := mul_le_mul_of_nonneg_right gap rp.le
    change 256*R≤(D N)^(61/300:ℝ)*R at m
    have e : (D N)^(61/300:ℝ)*R=(D N)^(1/3:ℝ) := by
      change _*(D N)^(13/100:ℝ)=_
      rw [←rpow_add dp]
      norm_num
    rw [e] at m
    exact m.trans (le_mul_of_one_le_right (rpow_nonneg dp.le _) g.2.1)
  have cut : A*exp (-(H N)/8)≤exp (-(30*R)) := by
    apply (mul_le_mul_of_nonneg_right ar (exp_pos _).le).trans
    rw [←exp_add,exp_le_exp]
    linarith only [hlarge,rp]
  have root : sqrt 6*exp (-(30*R))≤sqrt (FifthIncomingClosed.price N) := by
    have small : 6*exp (-(60*R))≤FifthIncomingClosed.price N := by
      unfold FifthIncomingClosed.price
      dsimp only [R]
      linarith only [exp_pos (-FifthOwnRationalPopulation.workScale N/2000000),
        exp_pos (-FifthOwnRationalPopulation.workScale N/4000000)]
    have b := sqrt_le_sqrt small
    rw [sqrt_mul (by norm_num : (0:ℝ)≤6),show exp (-(60*R))=(exp (-(30*R)))^2 by
      rw [pow_two,←exp_add];congr 1;ring,sqrt_sq_eq_abs,abs_of_pos (exp_pos _)] at b
    exact b
  have numerical : coefficient N*A*exp (-(H N)/8)≤FifthIncomingClosed.rateFactor N := by
    change (K*sqrt 6)*A*exp _≤K*sqrt _
    calc
      _ = K*(sqrt 6*(A*exp (-(H N)/8))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left cut (sqrt_nonneg _)).trans root) k0
  have debit0 : 0≤FifthIncomingClosed.rateFactor N := mul_nonneg k0 (sqrt_nonneg _)
  have b : FifthIncomingClosed.rateFactor N≤exp (-(27*R)) :=
    (le_trans (by linarith only [debit0] : FifthIncomingClosed.rateFactor N≤2*FifthIncomingClosed.rateFactor N) debit).trans
      (exp_le_exp.mpr (by linarith only [rp]))
  change exp (-(27*R))+coefficient N*A*exp (-(H N)/8)≤_
  apply (add_le_add_right (numerical.trans b) _).trans
  rw [←two_mul,show -(26*R)=R+ -(27*R) by ring,exp_add]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  linarith only [add_one_le_exp R,r2]

end FifthNumericalDebit

#print axioms FifthNumericalDebit.original
#print axioms FifthNumericalDebit.totalPrice
