module

public import LateRecursiveAccounting
public import MainPrintedNumericalOwn

@[expose] public section

/-! Astra 6.2. Numerical recognition exceptions on the entire active interval of any limiting main step. -/
noncomputable section
namespace LateRecursiveNumerical
open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming
open NativeLateMainSchedule NativeLateMainIncoming NativeLateMainRootTape
open LateInternalGeometry LateInternalProfile LateRecursiveAccounting MainPrintedCapPartition
open FifthIncomingNormalization (M)
open FifthIncomingPublic (markedMean)
open scoped Classical Topology BigOperators
set_option maxHeartbeats 5200000
set_option maxRecDepth 16000

def numerical {k N : ℕ} : LateInternalPhysicalExchange.Bad k N :=
  fun q _ _ _ _=>NumericalPrimeBands.bad q.val

theorem reciprocal (rh : RiemannHypothesis) {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀ e : ℕ,
      bandMass (cut k N e) e (fun p=>if NumericalPrimeBands.bad p then (1:ℝ)/p else 0)≤
      (65536/(1-NumericalPrimeBands.ratio))*exp (-(H N)/8) := by
  filter_upwards [FifthNumericalDebit.bitsTop.eventually (NumericalPrimeBands.reciprocal rh),FifthIncomingAllPrimes.baseLog]
    with N recip low
  intro e
  let S:=PrimeCharacteristic.primes (2^cut k N e) (2^e)
  have bot : FifthWindowCase.baseBits N≤cut k N e := (baseMonotone late N).trans (le_max_left _ _)
  have price:=recip e S (fun p hp=>⟨(Nat.pow_le_pow_right (by decide : 0<2) bot).trans (mem_Ioc.mp (mem_filter.mp hp).1).1.le,
    (mem_Ioc.mp (mem_filter.mp hp).1).2⟩)
  change (∑p∈S,if NumericalPrimeBands.bad p then (1:ℝ)/p else 0)≤_
  rw [←sum_filter]
  have r0 : 0<1-NumericalPrimeBands.ratio := by
    have l:=log_pos (by norm_num : (1:ℝ)<2)
    exact sub_pos.mpr (exp_lt_one_iff.mpr (by linarith only [l]))
  have scale : NumericalPrimeBands.ratio^(FifthWindowCase.baseBits N)≤exp (-(H N)/8) := by
    rw [NumericalPrimeBands.ratio,←exp_nat_mul,exp_le_exp]
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at low
    linarith only [low]
  exact price.trans (mul_le_mul_of_nonneg_left scale (div_nonneg (by norm_num) r0.le))

private theorem constantMass {p n : ℕ} [NeZero p] (u : FifthWindowCase.Sampler) (m : ℕ)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (P : Prop) [Decidable P]
    (cap : markedMean u m f (fun _ _ (_ : ZMod p) _ => 1) ≤ 3) :
    MainPrintedDirectFailure.mass (p:=p) u m f (fun _ _ _ _ => P) ≤
      3 * (if P then (1:ℝ)/p else 0) := by
  by_cases h : P
  · simp only [MainPrintedDirectFailure.mass, h, ite_true, ←mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right cap (Nat.cast_nonneg p)
  · simp only [MainPrintedDirectFailure.mass, h, ite_false, markedMean, ite_self,
      sum_const_zero, FifthWindowCase.vectorConst, originalMean, zero_div, mul_zero, le_refl]

theorem original {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀e n : ℕ,n+2=mainDegree N → ∀large : 64≤N.size,
    ∀f : ℕ→ℕ→FieldIncidences.Form (n+2),
    bandMass (cut k N e) e (label (k:=k) (N:=N) (originalSampler k N large) f numerical)≤
       3*(65536/(1-NumericalPrimeBands.ratio))*exp (-(H N)/8) := by
  filter_upwards [reciprocal rh late,NativeLateMainMark.original late rh] with N pay sums
  intro e n dn large f
  let u:=originalSampler k N large
  let w:=fun p : ℕ=>if NumericalPrimeBands.bad p then (1:ℝ)/p else 0
  have per (p : ℕ) : label u f (numerical (k:=k) (N:=N)) p≤3*w p := by
    by_cases hp:p∈pool k N
    · let q : Incoming k N:=⟨p,hp⟩
      letI : NeZero p:=⟨(incomingData q).1.ne_zero⟩
      rw [label,dif_pos hp]
      exact constantMass (p:=p) u (M N) f (NumericalPrimeBands.bad p) (sums n dn q large f).2.1
    · simp only [label,dif_neg hp,w]
      split <;> positivity
  have agg:=sum_le_sum (s:=PrimeCharacteristic.primes (2^cut k N e) (2^e)) (fun p _=>per p)
  rw [←mul_sum] at agg
  exact agg.trans ((mul_le_mul_of_nonneg_left (pay e) (by norm_num : (0:ℝ)≤3)).trans_eq (by ring))

end LateRecursiveNumerical
set_option linter.hashCommand false in
#print axioms LateRecursiveNumerical.original
