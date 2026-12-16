module

public import MainInternalRationalOdds
public import FifthPrintedStoppedSource

@[expose] public section

/-! Astra 6.2. The three printed inverse odds on a live good internal
label, its actual verified-candidate population and its full child mask. -/
noncomputable section
namespace MainInternalCleanQuotas
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational OriginalMainRootedResidual OriginalMainLocalCount FifthIncomingPublic
open MainParentChildIncidences MainParentChildExchange MainActualRecursiveMass MainActualRecursiveTree
open MainActualDescentDepth MainReciprocalChildSum
open FifthOwnRationalPopulation (timeTop)
open MainInternalRationalOddsScale (ratio high)
open scoped Classical BigOperators Topology
set_option maxRecDepth 15000
set_option maxHeartbeats 3200000

def reserve : ℚ := 1/1000000000
def epsilon : ℝ := 1/10000000000
def algHi : ℚ := 61/150+reserve
def algLo : ℚ := (69/20)/3+reserve
def rawHi : ℚ := FifthPrintedRawQuota.high reserve
def rawLo : ℚ := algLo+1/(3*FifthPrintedRawQuota.delta^2*1024)+reserve
def quota (N : ℕ) (c : ℚ) : ℕ := 2^⌈c*(timeBits N:ℚ)⌉₊
def alg (N e : ℕ) := quota N (if high N e then algHi else algLo)
def raw (N e : ℕ) := quota N (if high N e then rawHi else rawLo)
def algLoss (N e : ℕ) := (83/100:ℝ)*printedTheta N e/3+epsilon
def ratLoss (N e : ℕ) := ratio N e/3+epsilon

private theorem inverseFromTime (b : ℚ) (b0 : 0<b) (c : ℝ) (room : c<(83/100:ℝ)*(b:ℝ)) :
    ∀ᶠ N : ℕ in atTop, exp (c*H N)≤((2^⌈b*(timeBits N:ℚ)⌉₊:ℕ):ℝ) := by
  have bp : 0<(b:ℝ) := by exact_mod_cast b0
  have cb : c/(b:ℝ)<83/100 := (div_lt_iff₀ bp).mpr room
  have scale := (ActualFieldDegree.scale (by norm_num : (0:ℝ)<83/100)).2.eventually (lt_mem_nhds cb)
  filter_upwards [scale,timeTop.eventually_ge_atTop 1] with N scale time
  have H0 : 0<H N := by linarith only [time]
  have one : c/(b:ℝ)<((timeBits N:ℝ)*log 2)/H N := by simpa only [timeBits,FifthWindowCase.mainDegree,Nat.cast_mul] using scale
  have time' := mul_le_mul_of_nonneg_right ((lt_div_iff₀ H0).mp one).le bp.le
  rw [mul_right_comm (c/(b:ℝ)) _ (b:ℝ),div_mul_cancel₀ _ bp.ne'] at time'
  have ceilQ := Nat.le_ceil (b*(timeBits N:ℚ))
  have ceilR : (b:ℝ)*(timeBits N:ℝ)≤(⌈b*(timeBits N:ℚ)⌉₊:ℝ) := by exact_mod_cast ceilQ
  rw [Nat.cast_pow,Nat.cast_ofNat,←exp_log (by norm_num : (0:ℝ)<2),←exp_nat_mul]
  apply exp_le_exp.mpr
  have u := mul_le_mul_of_nonneg_right ceilR (log_nonneg (by norm_num : (1:ℝ)≤2))
  linarith only [time',u]

theorem prices : ∀ᶠ N : ℕ in atTop,∀e : ℕ,
    exp (algLoss N e*H N)≤(alg N e:ℝ) ∧ exp ((algLoss N e+ratLoss N e)*H N)≤(raw N e:ℝ) := by
  have AH := inverseFromTime algHi (by norm_num [algHi,reserve]) ((83/100:ℝ)*(61/50)/3+epsilon) (by norm_num [algHi,epsilon,reserve])
  have AL := inverseFromTime algLo (by norm_num [algLo,reserve]) ((83/100:ℝ)*(69/20)/3+epsilon) (by norm_num [algLo,epsilon,reserve])
  have RH := inverseFromTime rawHi (by norm_num [rawHi,FifthPrintedRawQuota.high,reserve,FifthPrintedRawQuota.theta,FifthPrintedRawQuota.internalLoss,FifthPrintedRawQuota.sourceLoss,FifthPrintedRawQuota.alpha,FifthPrintedRawQuota.kappa,FifthPrintedRawQuota.shrink,FifthPrintedRawQuota.delta])
    ((83/100:ℝ)*(61/50)/3+epsilon+(13159932/10000000000/3+epsilon)) (by norm_num [rawHi,FifthPrintedRawQuota.high,reserve,FifthPrintedRawQuota.theta,FifthPrintedRawQuota.internalLoss,FifthPrintedRawQuota.sourceLoss,FifthPrintedRawQuota.alpha,FifthPrintedRawQuota.kappa,FifthPrintedRawQuota.shrink,FifthPrintedRawQuota.delta,epsilon])
  have RL := inverseFromTime rawLo (by norm_num [rawLo,algLo,reserve,FifthPrintedRawQuota.delta])
    ((83/100:ℝ)*(69/20)/3+epsilon+(11765814/10000000000/3+epsilon)) (by norm_num [rawLo,algLo,reserve,FifthPrintedRawQuota.delta,epsilon])
  filter_upwards [AH,AL,RH,RL] with N ah al rh rl
  intro e
  by_cases h : high N e
  · have θ : printedTheta N e=61/50 := if_pos h
    simpa only [algLoss,ratLoss,θ,ratio,alg,raw,if_pos h,quota] using And.intro ah rh
  · have θ : printedTheta N e=69/20 := if_neg h
    simpa only [algLoss,ratLoss,θ,ratio,alg,raw,if_neg h,quota] using And.intro al rl

theorem actual (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀(n e p h : ℕ) (A : BaseFamily N n) [Fact p.Prime],
      n+2=mainDegree N → baseBits N≤e → e≤firstBits N → 2^baseBits N≤p → p≤2^e → 2^step N e<p →
      (∀l : ℕ,l.Prime → l≤y N → ¬l∣N) →
      ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀(s : ZMod p) (xs : List (Option ℤ)),xs.length=n+2 →
      marked Q r (fieldForm A Q r) s xs → ¬failedTree A (h+1) e p Q r s xs →
      let θ:=printedTheta N e
      let V:=internalWidth N e
      let S:=carrier (y N) (M N) V Q r
      let F:=tapeForm Q r (fieldForm A Q r) xs
      let R:=childBox p (y N) (M N) V Q r s
      let T:=FifthChildRationalPopulation.rawBox p (M N) V Q r s
      let Y:=2^step N e
      let Z:=FieldIncidences.candidates F S Y p s.val
      let B:=failedTree A h (step N e)
      let K:=DescendantRecurrence.clean F S Y p s.val (childPrimes N e θ)
        (childBadNat (N:=N) (e:=e) (θ:=θ) (fun q=>B q.val) Q r xs)
      R.card≤4*alg N e*K.card ∧ Z.card≤16*K.card ∧
        FifthChildRationalPopulation.rankSpace T.card≤256*raw N e*K.card := by
  have ep : 0<epsilon := by norm_num [epsilon]
  filter_upwards [prices,MainInternalSearchRanks.actual rh epsilon ep,
    MainInternalAlgebraicOdds.mean rh grh epsilon ep,MainInternalRationalOdds.reference rh epsilon ep] with N real rank means rat
  intro n e p h A inst deg lo hi pl ph live rough Q hQ r hr s xs len mark good θ V S F R T Y Z B K
  let μ:=parentMean (e:=e) θ A Q r s
  have pr:=inst.out
  have pass : ¬fails (e:=e) θ A (fun q=>B q.val) (fun _ _ _ _=>NumericalPrimeBands.bad p) Q r s xs := by
    intro fail
    apply good
    simp only [failedTree,extend,if_neg (not_le.mpr live),dif_pos pr]
    exact fail
  have clean : μ/4≤(K.card:ℝ) := le_of_not_gt (fun f=>pass (Or.inr f))
  have two := le_of_not_gt (fun f=>pass (Or.inl (Or.inr (Or.inr f))))
  have observed := MainParentActualCandidates.equality (e:=e) N θ A Q hQ r hr s xs len mark
  rw [observed] at two
  have stop : (Z.card:ℝ)≤3*μ/2 := by
    change |(Z.card:ℝ)-μ|≤μ/2 at two
    linarith only [(abs_le.mp two).2]
  have adm : admissible p Q r s := mark.1
  have rc : (R.card:ℝ)*exp (-(algLoss N e)*H N)≤μ := by
    exact means n e p deg lo hi pr pl ph rough A Q hQ r hr s adm
  let volume := (V:ℝ)^2/p
  have rv : volume*exp (-(ratLoss N e)*H N)≤childReference p (y N) (M N) V := rat e p lo hi pr pl
  obtain ⟨pop,_,_,padded⟩ := rank n e p h A lo hi pl ph live Q hQ r hr s adm xs good
  change childReference p (y N) (M N) V/2≤(R.card:ℝ) at pop
  let a := algLoss N e*H N
  let b := ratLoss N e*H N
  have re : (R.card:ℝ)≤μ*exp a := by
    have w:=mul_le_mul_of_nonneg_right rc (exp_pos a).le
    rw [mul_assoc,←exp_add,show -(algLoss N e)*H N+a=0 by dsimp only [a];ring,exp_zero,mul_one] at w
    exact w
  have vv : volume≤2*(R.card:ℝ)*exp b := by
    have v1 : volume*exp (-(ratLoss N e)*H N)≤2*(R.card:ℝ) := by linarith only [rv,pop]
    have v2:=mul_le_mul_of_nonneg_right v1 (exp_pos b).le
    rw [mul_assoc,←exp_add,show -(ratLoss N e)*H N+b=0 by dsimp only [b];ring,exp_zero,mul_one] at v2
    exact v2
  have kp : 0≤(K.card:ℝ) := Nat.cast_nonneg _
  have k4 : μ≤4*(K.card:ℝ) := by linarith only [clean]
  obtain ⟨Aq,Tq⟩:=real e
  have algUp: μ*exp a≤4*(K.card:ℝ)*(alg N e:ℝ) := mul_le_mul k4 Aq (exp_pos _).le (by linarith only [kp])
  have rr := re.trans (mul_le_mul_of_nonneg_right k4 (exp_pos a).le)
  have vcap:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rr (by norm_num : (0:ℝ)≤2)) (exp_pos b).le
  have vclean : volume≤8*(K.card:ℝ)*exp (a+b) := (vv.trans vcap).trans_eq (by rw [exp_add];ring)
  have tie : a+b=(algLoss N e+ratLoss N e)*H N := by dsimp only [a,b];ring
  rw [tie] at vclean
  have last:=vclean.trans (mul_le_mul_of_nonneg_left Tq (by linarith only [kp] : 0≤8*(K.card:ℝ)))
  have Q0 := mul_nonneg kp (Nat.cast_nonneg (raw N e) : 0≤(raw N e:ℝ))
  change (FifthChildRationalPopulation.rankSpace T.card:ℝ)≤6*volume at padded
  exact ⟨by exact_mod_cast (show (R.card:ℝ)≤4*(alg N e:ℝ)*K.card by linarith only [re,algUp]),
    by exact_mod_cast (show (Z.card:ℝ)≤16*(K.card:ℝ) by linarith only [stop,k4,kp]),
    by exact_mod_cast (show (FifthChildRationalPopulation.rankSpace T.card:ℝ)≤256*(raw N e:ℝ)*K.card by nlinarith only [last,padded,Q0])⟩

end MainInternalCleanQuotas
#print axioms MainInternalCleanQuotas.actual
