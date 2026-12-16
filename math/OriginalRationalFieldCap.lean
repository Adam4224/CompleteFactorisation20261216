module

public import OriginalRationalFieldExecution
public import Mathlib.Data.Nat.Size
public import OriginalPhysicalSetupPool
import all OriginalPhysicalSetupPool

@[expose] public section

/-! Astra 6.2. Optional finite truncation of the rational proposal
loops. The common rejection can be charged separately from the
exact original law of every accepted rational draw. -/
noncomputable section
namespace OriginalRationalFieldCap
open Filter Finset Real
open FifthIncoming FifthOwnRationalPopulation IntegerInputScales
open OriginalRationalFieldDraw OriginalRationalFieldExecution
open scoped Classical Topology BigOperators
open private slotOverhead from OriginalPhysicalSetupPool
set_option maxRecDepth 18000
set_option maxHeartbeats 5100000

private theorem probAtMostOne {T : Type*} [Fintype T] [Nonempty T] (p : T→Prop) :
    PrivateVirtualUniform.prob p≤1 := by
  rw [PrivateVirtualUniform.prob_card]
  apply (div_le_one (Nat.cast_pos.mpr Fintype.card_pos)).mpr
  exact Nat.cast_le.mpr ((card_filter_le _ _).trans_eq (card_univ))

theorem primeRateAtMostOne (M : ℕ) : primeRate M≤1 := by
  letI : Nonempty (PrimeRank M) := ⟨⟨0,Nat.pow_pos (by decide)⟩⟩
  rw [←primeRateActual]
  exact probAtMostOne _

theorem offsetRateAtMostOne (M : ℕ) : offsetRate M≤1 := by
  letI : Nonempty (OffsetRank M) := ⟨⟨0,Nat.pow_pos (by decide)⟩⟩
  rw [←offsetRateActual]
  exact probAtMostOne _

theorem exhaustedMass {M : ℕ} (env : 0<envSize M) (tQ tr : ℕ) :
    PrivateVirtualUniform.prob (fun bits : DrawTape M tQ tr=>draw M tQ tr bits=none) =
      1-(1-(1-primeRate M)^tQ)*(1-(1-offsetRate M)^tr) := by
  change uniform (fun bits : DrawTape M tQ tr=>PrivateVirtualUniform.indicator (draw M tQ tr bits=none))=_
  rw [exactOriginal M tQ tr (fun o=>PrivateVirtualUniform.indicator (o=none)),finiteLaw env]
  have funZero : (fun Q r : ℕ=>PrivateVirtualUniform.indicator (some (Q,r)=none))=(fun _ _=>0) := by
    funext Q r
    simp [PrivateVirtualUniform.indicator]
  rw [funZero]
  have z : originalMean M (fun _ _=>0)=0 := by simp [originalMean]
  simp [z,PrivateVirtualUniform.indicator]

theorem single (rh : RiemannHypothesis) {N M : ℕ} (big : 32≤M) (mN : M≤N)
    (errorPrice : primePrice M≤(M:ℝ)/32) :
    PrivateVirtualUniform.prob
        (fun bits : DrawTape M (N.size^3) (N.size^2)=>draw M (N.size^3) (N.size^2) bits=none)≤
      2*exp (-((N.size:ℝ)^2/16)) := by
  let j := (N.size:ℝ)
  have N0 : 0<N := ((by decide : 0<32).trans_le big).trans_le mN
  have j0 : 0<j := Nat.cast_pos.mpr (Nat.size_pos.mpr N0)
  have mp : 0<(M:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le big)
  have logPos : 0<log (M:ℝ) := log_pos (Nat.one_lt_cast.mpr ((by decide : 1<32).trans_le big))
  have env : 0<envSize M := (div_pos (sq_pos_of_pos mp) (mul_pos (by norm_num) logPos)).trans_le
    (envLower rh big errorPrice)
  have logRoom : log (M:ℝ)≤j := by
    have l2 : log 2≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    exact ((log_le_log mp (Nat.cast_le.mpr mN)).trans (InputDegreeScale.disparity N N0).1).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left l2 j0.le)
  have qlo : 1/(16*j)≤primeRate M :=
    (one_div_le_one_div_of_le (mul_pos (by norm_num) logPos)
      (mul_le_mul_of_nonneg_left logRoom (by norm_num))).trans (primeRateLower rh big errorPrice)
  have rlo : 1/2≤offsetRate M := offsetRateLower big
  have qhi := primeRateAtMostOne M
  have rhi := offsetRateAtMostOne M
  have qt : j^2/16≤((N.size^3:ℕ):ℝ)*primeRate M := by
    rw [Nat.cast_pow]
    refine (mul_le_mul_of_nonneg_left qlo (pow_nonneg j0.le 3)).trans_eq' ?_
    field_simp [j0.ne'] <;> ring
  have rt : j^2/16≤((N.size^2:ℕ):ℝ)*offsetRate M := by
    rw [Nat.cast_pow]
    have h := mul_le_mul_of_nonneg_left rlo (sq_nonneg j)
    nlinarith only [h,sq_nonneg j]
  have qExp : (1-primeRate M)^(N.size^3)≤exp (-(j^2/16)) :=
    (BoundedGaussian.exhaustion (by unfold primeRate; positivity) qhi (N.size^3)).trans
      (exp_le_exp.mpr (by simpa only [neg_mul] using neg_le_neg qt))
  have rExp : (1-offsetRate M)^(N.size^2)≤exp (-(j^2/16)) :=
    (BoundedGaussian.exhaustion (by unfold offsetRate; positivity) rhi (N.size^2)).trans
      (exp_le_exp.mpr (by simpa only [neg_mul] using neg_le_neg rt))
  have qnon := pow_nonneg (sub_nonneg.mpr qhi) (N.size^3)
  have rnon := pow_nonneg (sub_nonneg.mpr rhi) (N.size^2)
  rw [exhaustedMass env]
  change _≤2*exp (-(j^2/16))
  nlinarith only [qExp,rExp,mul_nonneg qnon rnon]

theorem tupleBudget (K : ℝ) (positive : 0<K) :
    ∀ᶠ N : ℕ in atTop,((N.size:ℝ)+1)*(2*exp (-((N.size:ℝ)^2/16)))≤exp (-(K*H N)) := by
  let S := K+2
  have s0 : 0<S := by dsimp only [S]; linarith only [positive]
  filter_upwards [FifthOwnSeparated.coefficientPrices,slotOverhead,timeTop.eventually_ge_atTop (log 2),
    InputDegreeScale.sizeTop.eventually_ge_atTop ⌈16*S⌉₊] with N prices overhead hLog bits
  let j := (N.size:ℝ)
  have j0 : 0≤j := Nat.cast_nonneg _
  have jS : 16*S≤j := (Nat.le_ceil _).trans (Nat.cast_le.mpr bits)
  have compare : S*H N≤j^2/16 := by
    have a := mul_le_mul_of_nonneg_left prices.2.2.2.1 s0.le
    change S*H N≤S*j at a
    have b := mul_le_mul_of_nonneg_right jS j0
    calc
      S*H N ≤ S*j := a
      _ = (16*S*j)/16 := by ring
      _ ≤ (j*j)/16 := div_le_div_of_nonneg_right b (by norm_num)
      _ = j^2/16 := by rw [pow_two]
  have two : (2:ℝ)≤exp (H N) := (exp_log (by norm_num : (0:ℝ)<2)).symm.le.trans
    (exp_le_exp.mpr hLog)
  have ep := exp_le_exp.mpr (neg_le_neg compare)
  calc
    _ ≤ exp (H N)*(2*exp (-(j^2/16))) := mul_le_mul_of_nonneg_right overhead (by positivity)
    _ ≤ exp (H N)*(exp (H N)*exp (-(S*H N))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul two ep (exp_pos _).le (exp_pos _).le) (exp_pos _).le
    _ = _ := by rw [←exp_add,←exp_add]; congr 1; dsimp only [S]; ring

end OriginalRationalFieldCap
#print axioms OriginalRationalFieldCap.single
#print axioms OriginalRationalFieldCap.tupleBudget
