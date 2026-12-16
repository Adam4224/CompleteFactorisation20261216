module

public import MainPrintedDirectFailure
public import FifthNumericalDebit

@[expose] public section

/-! Astra 6.2. Numerical recognition exceptions over all active main
parent bands, measured on the original marked field at the printed caps. -/
noncomputable section
namespace MainPrintedNumericalOwn
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint OriginalMainRootedResidual OriginalMainCalibration
open OriginalSignedRootTape OriginalMainLocalCount PhysicalPointTest FifthIncomingPublic
open MainSelectedBand MainNativeBandCalibration MainPrintedDirectFailure
open scoped Classical BigOperators Topology
set_option maxHeartbeats 3500000
set_option maxRecDepth 11000

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀n e : ℕ,n+2=mainDegree N → baseBits N≤e → e≤firstBits N →
    (∀p : ℕ,p.Prime → p≤y N → ¬p∣N) →
    let θ:=printedTheta N e
    ∀A : BaseFamily N n,∀(large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
    let u:=originalSampler N large sp
    let f:=fieldForm A
    (∑k∈valid N e θ,∑p : P k,
       letI : NeZero p.val := ⟨(mem_filter.mp p.property).2.ne_zero⟩
       mass (p:=p.val) u (M N) f (fun _ _ _ _=>NumericalPrimeBands.bad p.val))≤
       3*(65536/(1-NumericalPrimeBands.ratio))*exp (-(H N)/8) := by
  filter_upwards [MainWeightedGlobalMean.original rh grh 1 zero_lt_one,printedStep,
    FifthNumericalDebit.bitsTop.eventually (NumericalPrimeBands.reciprocal rh),FifthIncomingAllPrimes.baseLog]
    with N means step recip low
  intro n e deg elo ehi rough θ A large sp u f
  let w := fun p : ℕ => if NumericalPrimeBands.bad p then (1:ℝ)/(p:ℝ) else 0
  let X := fun k (p : P k) =>
     letI : NeZero p.val := ⟨(mem_filter.mp p.property).2.ne_zero⟩
     mass (p:=p.val) u (M N) f (fun _ _ _ _=>NumericalPrimeBands.bad p.val)
  have single (k : ℕ) (hk : k∈valid N e θ) (p : P k) : X k p≤3*w p.val := by
    obtain ⟨rng,pr⟩ := mem_filter.mp p.property
    letI : Fact p.val.Prime := ⟨pr⟩
    obtain ⟨pl,pu⟩ := mem_Ioc.mp rng
    have klo := (mem_Ico.mp hk).1
    have khi := (mem_Ico.mp hk).2
    have plo : 2^baseBits N≤p.val :=
      (Nat.pow_le_pow_right (by decide) ((le_max_left _ _ : baseBits N≤next N e θ).trans klo)).trans pl.le
    have phi : p.val≤2^e := by
      apply pu.trans
      rw [mul_comm,←pow_succ]
      exact Nat.pow_le_pow_right (by decide) khi
    have m := (means n e p.val deg elo ehi pr plo phi rough .ordinary A large sp).2.1
    by_cases h : NumericalPrimeBands.bad p.val
    · dsimp only [X,MainPrintedDirectFailure.mass,w]
      simp only [if_pos h]
      exact (div_le_div_of_nonneg_right m (Nat.cast_nonneg p.val)).trans_eq (by ring)
    · simp [X,MainPrintedDirectFailure.mass,w,h,markedMean,vectorConst,originalMean]
  have t := sum_le_sum (s:=valid N e θ) (fun k hk=>sum_le_sum (s:=(univ : Finset (P k))) (fun p _=>single k hk p))
  simp_rw [←mul_sum] at t
  have attach (k : ℕ) : (∑p : P k,w p.val)=∑p∈parentBand k,w p := by
    rw [show (univ : Finset (P k))=(parentBand k).attach from univ_eq_attach _]
    exact sum_attach (parentBand k) w
  simp_rw [attach] at t
  change _≤3*(∑k∈Ico (next N e θ) e,∑p∈parentBand k,w p) at t
  rw [MainPrintedCapPartition.octaves (b:=next N e θ) (c:=e) (step e elo ehi).2.2.1 w] at t
  let S:=PrimeCharacteristic.primes (2^next N e θ) (2^e)
  have price := recip e S (fun p hp => ⟨(Nat.pow_le_pow_right (by decide : 0<2)
    (le_max_left _ _ : baseBits N≤next N e θ)).trans (mem_Ioc.mp (mem_filter.mp hp).1).1.le,
    (mem_Ioc.mp (mem_filter.mp hp).1).2⟩)
  change _≤3*(∑p∈S,if NumericalPrimeBands.bad p then _ else 0) at t
  rw [←sum_filter] at t
  have r0 : 0<1-NumericalPrimeBands.ratio := by
    have l := log_pos (by norm_num : (1:ℝ)<2)
    exact sub_pos.mpr (exp_lt_one_iff.mpr (by linarith only [l]))
  have scale : NumericalPrimeBands.ratio^(baseBits N)≤exp (-(H N)/8) := by
    rw [NumericalPrimeBands.ratio,←exp_nat_mul,exp_le_exp]
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at low
    linarith only [low]
  apply t.trans
  apply (mul_le_mul_of_nonneg_left price (by norm_num : (0:ℝ)≤3)).trans
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_left scale (mul_nonneg (by norm_num) (div_nonneg (by norm_num) r0.le))
end MainPrintedNumericalOwn
#print axioms MainPrintedNumericalOwn.original
