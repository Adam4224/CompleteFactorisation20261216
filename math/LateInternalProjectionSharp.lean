module

public import LateInternalProjectionRates
import all PrintedMainPrefixPrice

@[expose] public section

/-! Astra 6.2. Rational deficiency at all genuine internal levels costs exp(-.969H), enough to pay the exceptional one-site reciprocal density. -/
noncomputable section
namespace LateInternalProjectionSharp
open LateInternalProjectionPrices (sizes)
open Finset Filter Real IntegerInputScales FifthWindowCase FifthOwnRationalPopulation
open FifthIncoming FifthIncomingNormalization FifthChildRationalPopulation MainInternalRational
open FifthIncomingAllPrimes NativeLateMainSchedule LateInternalGeometry
open PrintedMainWeightedEnergy (prefixError)
open private deprice from PrintedMainPrefixPrice
open scoped Classical BigOperators Topology
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
theorem residual {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,∀e q : ℕ,
    lower k N≤e → e≤upper k N → q.Prime → 2^lower k N≤q → q≤2^e →
    failureBound q (y N) (M N) (width k N e)≤exp (-(969/1000:ℝ)*H N) := by
  filter_upwards [LateInternalRational.referenceFloor late rh,sizes late,FifthIncomingPooledBudget.parentDenominatorLower rh,
    FifthOwnRationalPopulation.primeMargins,mainRanges,geometry,scaleTop.eventually_ge_atTop 10000000000,
    lamTop.eventually_ge_atTop 1,workTop.eventually_ge_atTop 2] with N ref gd many pm main geo xx ll ww
  intro e q lo hi qp qlo qhi
  let v := width k N e
  let m := childReference q (y N) (M N) v
  let T := productEnd (M N) v
  have mp : 0<m := (exp_pos _).trans_le (ref e q lo hi qp qlo qhi)
  have M0 := (by decide : 0<32).trans_le many.1
  have room := (gd e q lo hi qp.pos qhi).2.2.2.2.2.2
  have size := (Nat.cast_le.mpr (Nat.size_le_size room) : (T.size:ℝ)≤((M N)^2).size).trans
    (logSize (Nat.pow_pos M0 : 0<(M N)^2))
  rw [Nat.cast_pow,log_pow] at size
  norm_num only [Nat.cast_ofNat] at size
  have sz : (T.size:ℝ)≤6*workScale N := by linarith only [size,main.2.2.2.2.2.1,ww]
  have wp : 0<workScale N := (by norm_num : (0:ℝ)<2).trans_le ww
  have g := mul_le_mul main.2.2.2.2.2.1 sz (Nat.cast_nonneg T.size : (0:ℝ)≤T.size)
    (mul_nonneg (by norm_num : (0:ℝ)≤5/4) wp.le)
  have wN := (le_mul_of_one_le_left wp.le (by linarith only [xx] : 1≤rootScale N)).trans_eq (rootIdentity geo.1 geo.2.1)
  have logw := log_le_log wp wN
  have hBig : 10000000000*lam N≤H N := mul_le_mul_of_nonneg_right xx (zero_le_one.trans ll)
  have pay : 600000*(workScale N)^2≤exp (H N/1000) := by
    apply (log_le_log_iff (mul_pos (by norm_num) (sq_pos_of_pos wp)) (exp_pos _)).mp
    rw [log_mul (by norm_num) (sq_pos_of_pos wp).ne',log_pow,Nat.cast_ofNat,log_exp]
    change log (workScale N)≤lam N at logw
    linarith only [logw,hBig,ll,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<600000)]
  have h := finiteFailureBound rh many.1 qp.pos mp pm.2.1 room
  have p : 67584*log (M N:ℝ)*(T.size:ℝ)≤exp (H N/1000) := by
    have g' := mul_le_mul_of_nonneg_left g (by norm_num : (0:ℝ)≤67584)
    apply le_trans _ pay
    nlinarith only [g',sq_nonneg (workScale N)]
  refine h.trans ((div_le_div₀ (exp_pos _).le p (exp_pos _) (ref e q lo hi qp qlo qhi)).trans ?_)
  rw [←exp_sub]
  apply exp_le_exp.mpr
  linarith

end LateInternalProjectionSharp
#print axioms LateInternalProjectionSharp.residual
