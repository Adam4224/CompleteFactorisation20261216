module

public import PhysicalRootIndexRoom
public import OriginalPhysicalSetupPool
public import MainPrivateGenusLimit
import all OriginalPhysicalSetupPool

@[expose] public section

/-! Astra 6.2. Uniform all-guard debit on the full printed main
root-index range and on any fixed exponential auxiliary index range. -/
noncomputable section
namespace PhysicalRootGuardPrice
open Real Filter FifthWindowCase FifthOwnRationalPopulation IntegerInputScales
open AuxiliaryPrintedScales
open private slotOverhead from OriginalPhysicalSetupPool
open scoped Topology Classical

def Y (N : ℕ) : ℝ := (2:ℝ)^topBits N

theorem prime_floor {N : ℕ} (rough : MainPrivateGenusLimit.Rough N) (p : ℕ) (pr : p.Prime)
    (dv : p∣N) : Y N≤p := by
  have h : 2^topBits N<p := lt_of_not_ge (fun hi=>rough p pr hi dv)
  unfold Y
  exact_mod_cast h.le

theorem ledger (K : ℝ) (kp : 0<K) : ∀ᶠ N : ℕ in atTop,∀ σ m : ℕ,0<σ → 0<m →
    log (m:ℝ)+(K+3)*H N≤log (σ:ℝ) →
    PhysicalAcceptedMoments.debit N σ N.size m (Y N)≤exp (-(K*H N)) := by
  have sp : 0<K+3 := by linarith only [kp]
  filter_upwards [scaleTop.eventually_ge_atTop (2*(K+3)),timeTop.eventually_ge_atTop (log 25),
    timeTop.eventually_gt_atTop 0,mainRanges,slotOverhead,AuxiliaryActualRootLaw.wide (K+3) sp,
    InputDegreeScale.sizeTop.eventually_ge_atTop 1] with N scale Hlog hp top slots wide bits
  intro σ m spos mpos gap
  let S:=(K+3)*H N
  have large : (2*(K+3))*H N≤workScale N := mul_le_mul_of_nonneg_right scale hp.le
  have yp : 0<Y N := pow_pos (by norm_num) _
  have low : S≤log (Y N) := by rw [Y,log_pow];dsimp only [S];linarith only [top.1,large,mul_pos sp hp]
  have den := (exp_le_exp.mpr low).trans_eq (exp_log yp)
  have yprice : 1/Y N≤exp (-S) := by rw [exp_neg,←one_div];exact one_div_le_one_div_of_le (exp_pos _) den
  have sr : (0:ℝ)<σ := Nat.cast_pos.mpr spos
  have mr : (0:ℝ)<m := Nat.cast_pos.mpr mpos
  have mg : (m:ℝ)/σ≤exp (-S) :=
    (log_le_iff_le_exp (div_pos mr sr)).mp (by rw [log_div mr.ne' sr.ne'];dsimp only [S];linarith only [gap])
  have j1 : 1≤(N.size:ℝ) := Nat.one_le_cast.mpr bits
  have sj : sqrt (N.size:ℝ)≤(N.size:ℝ) := (sqrt_le_left (Nat.cast_nonneg _)).mpr (le_self_pow₀ j1 (by decide : (2:ℕ)≠0))
  have last : exp (-((N.size:ℝ)^9))≤exp (-S) := exp_le_exp.mpr (neg_le_neg
    (wide.trans (sj.trans (le_self_pow₀ j1 (by decide : (9:ℕ)≠0)))))
  have b : (N.size:ℝ)≤exp (H N) := by linarith only [slots]
  have one : 1≤exp (H N) := one_le_exp hp.le
  have twentyfive : (25:ℝ)≤exp (H N) := (exp_log (by norm_num : (0:ℝ)<25)).symm.le.trans (exp_le_exp.mpr Hlog)
  have price := add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ)≤12))
    (add_le_add yprice mg) (add_nonneg (one_div_pos.mpr yp).le (div_pos mr sr).le)
    (mul_nonneg (by norm_num) (exp_pos _).le)) last
  unfold PhysicalAcceptedMoments.debit
  apply price.trans
  calc _ ≤ 25*(exp (H N)*exp (-S)) := by nlinarith only [mul_le_mul_of_nonneg_right one (exp_pos (-S)).le]
       _ ≤ exp (H N)*(exp (H N)*exp (-S)) := mul_le_mul_of_nonneg_right twentyfive (by positivity)
       _ = exp (H N+(H N-S)) := by rw [←exp_add,←exp_add];ring_nf
       _ ≤ _ := exp_le_exp.mpr (by dsimp only [S];linarith only [hp])

theorem main (K : ℝ) (kp : 0<K) : ∀ᶠ N : ℕ in atTop,∀ m : ℕ,0<m → m≤PhysicalRootIndexRoom.cap N →
    PhysicalAcceptedMoments.debit N (ShortScorePhysicalWidth.sigma N) N.size m (Y N)≤exp (-(K*H N)) := by
  filter_upwards [PhysicalRootIndexRoom.main,ledger K kp,scaleTop.eventually_ge_atTop (200*(K+3)),
    timeTop.eventually_gt_atTop 0,FifthOwnSeparated.coefficientPrices] with N room fee big hp inputs
  intro m mp bound
  have v : (200*(K+3))*H N≤workScale N:=mul_le_mul_of_nonneg_right big hp.le
  have l:=log_le_log (Nat.cast_pos.mpr mp : (0:ℝ)<m) (Nat.cast_le.mpr bound)
  exact fee _ m inputs.2.2.1 mp (by linarith only [room,v,l])

theorem aux (K C : ℝ) (kp : 0<K) (cp : 0≤C) : ∀ᶠ N : ℕ in atTop,∀ m : ℕ,0<m → log (m:ℝ)≤C*H N →
    PhysicalAcceptedMoments.debit N (noise N) N.size m (Y N)≤exp (-(K*H N)) := by
  filter_upwards [ledger K kp,AuxiliaryPhysicalPair.noiseDominates 1 (C+K+3) (by norm_num)
    (by linarith only [kp,cp])] with N fee margin
  intro m mp low
  exact fee _ m (Nat.pow_pos (by decide)) mp (by linarith only [low,margin.1])
end PhysicalRootGuardPrice
#print axioms PhysicalRootGuardPrice.main
#print axioms PhysicalRootGuardPrice.aux
