module

public import LateInternalProjectionCells

@[expose] public section

/-! Astra 6.2. The original admissible rational environment for every internal box. -/
noncomputable section
namespace LateInternalProjectionAllowance
open Finset Filter Real IntegerInputScales FifthWindowCase FifthOwnRationalPopulation
open FifthIncoming FifthIncomingNormalization FifthChildRationalPopulation MainInternalRational
open FifthIncomingAllPrimes
open NativeLateMainSchedule LateInternalGeometry
open scoped Classical BigOperators Topology
set_option maxRecDepth 7000
set_option maxHeartbeats 900000

theorem allowances {j₀ : ℕ} (late : 15≤j₀) (rh : RiemannHypothesis) {C : ℝ} (C0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀e q : ℕ,lower j₀ N≤e → e≤upper j₀ N → q.Prime → 2^lower j₀ N≤q → q≤2^e →
    ∀J : ℝ,0<J → log J≤H N/1000 → ∀Q∈fieldPrimes (M N),
    childAllowance C q (M N) (width j₀ N e) Q ≤ childReference q (y N) (M N) (width j₀ N e)/(4*J^2) := by
  let K := max C 1
  have Kp : 0<K := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [LateInternalProjectionCells.interval late,LateInternalRational.afterDeletion late rh,denominators rh,LateInternalRational.logWidth late,baseTop.eventually_ge_atTop 32,
    baseLog,mainRanges,LateInternalProjectionPrices.sizes late,LateInternalRational.windows late,FifthIncomingPooledBudget.parentDenominatorLower rh,
    scaleTop.eventually_ge_atTop 1000,workTop.eventually_ge_atTop (100*log (512*K)),timeTop.eventually_ge_atTop 1]
    with N ranges nums dens logs bottom base main child win mBig xBig wBig hBig
  intro e q lo hi qr qlo qhi J Jp jlog Q hQ
  let v := width j₀ N e
  let z := numeratorEnd (M N) v
  obtain ⟨vlow,vup⟩ := ranges e lo hi
  have v32 : 32≤v := bottom.trans vlow
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr qr.pos
  have zp : 0<(z:ℝ) := Nat.cast_pos.mpr (win v v32 vup).positive
  have vz : M N≤z := (Nat.le_div_iff_mul_le (by decide : 0<8)).mpr
    (Nat.mul_le_mul_left (M N) ((by decide : 8≤32).trans v32))
  have mp : 0<(M N:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le mBig.1)
  have xl := main.2.2.2.2.1.trans (log_le_log mp (Nat.cast_le.mpr vz))
  have qmax := (child e q lo hi qr.pos qhi).2.2.1
  have smallBase : 2^FifthWindowCase.baseBits N≤q := (Nat.pow_le_pow_right (by decide : 0<2) (NativeLateMainIncoming.baseMonotone late N)).trans qlo
  have qmin := base.trans (log_le_log (Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0<2) : 0<2^FifthWindowCase.baseBits N)) (Nat.cast_le.mpr smallBase))
  have wH : 1000*H N≤workScale N := mul_le_mul_of_nonneg_right xBig (zero_le_one.trans hBig)
  have v1 : 1<(v:ℝ) := Nat.one_lt_cast.mpr ((by decide : 1<32).trans_le v32)
  have wide : 32*log (v:ℝ)≤(q:ℝ) := calc
    _ ≤ 4096*log (v:ℝ) := by linarith only [(log_pos v1).le]
    _ ≤ exp ((3/1000:ℝ)*H N) := logs v v32 vup
    _ ≤ _ := (le_log_iff_exp_le q0).mp (by linarith only [qmin,hBig])
  have costlog : log (512*K*J^2)+(33/32:ℝ)*log (q:ℝ)+(17/32:ℝ)*log (z:ℝ)+3*H N/500≤log (z:ℝ) := by
    rw [log_mul (mul_pos (by norm_num) Kp).ne' (pow_pos Jp 2).ne',log_pow,Nat.cast_ofNat]
    linarith only [xl,qmax,wH,wBig,hBig,jlog]
  have power : 512*K*J^2*(q:ℝ)^(33/32:ℝ)*(z:ℝ)^(17/32:ℝ)*exp (3*H N/500)≤(z:ℝ) := by
    have p := exp_le_exp.mpr costlog
    rw [exp_add,exp_add,exp_add,exp_log (mul_pos (mul_pos (by norm_num) Kp) (pow_pos Jp 2)),exp_log zp] at p
    rw [rpow_def_of_pos q0,rpow_def_of_pos zp]
    simpa only [mul_comm (log (q:ℝ)),mul_comm (log (z:ℝ))] using p
  have cost : 32*(C*J^2)*(q:ℝ)^(33/32:ℝ)*(z:ℝ)^(17/32:ℝ)≤(z:ℝ)*exp (-(3*H N/500))/16 := by
    have p := div_le_div_of_nonneg_right ((le_div_iff₀ (exp_pos (3*H N/500))).mpr power) (by norm_num : (0:ℝ)≤16)
    have f : 0≤32*J^2*(q:ℝ)^(33/32:ℝ)*(z:ℝ)^(17/32:ℝ) := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg J)) (rpow_nonneg q0.le _)) (rpow_nonneg zp.le _)
    have k := mul_le_mul_of_nonneg_right (le_max_left C (1:ℝ)) f
    rw [exp_neg]
    calc
      _ = C*(32*J^2*(q:ℝ)^(33/32:ℝ)*(z:ℝ)^(17/32:ℝ)) := by ring
      _ ≤ K*(32*J^2*(q:ℝ)^(33/32:ℝ)*(z:ℝ)^(17/32:ℝ)) := k
      _ = 512*K*J^2*(q:ℝ)^(33/32:ℝ)*(z:ℝ)^(17/32:ℝ)/16 := by ring
      _ ≤ _ := p.trans_eq (by ring)
  have before := FifthActiveRational.allowanceOfCounts (mul_nonneg C0 (sq_nonneg J)) mBig.1 v32 qr.pos hQ
    (dens v q vlow qr) wide (cost.trans (nums v q v32 vup qr smallBase).2)
  have eq : childAllowance (C*J^2) q (M N) v Q=childAllowance C q (M N) v Q*J^2 := by
    unfold childAllowance OriginalSmoothRationalGrid.allowance
    ring
  rw [eq] at before
  apply (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<4) (pow_pos Jp 2))).mpr
  have h := mul_le_mul_of_nonneg_left before (by norm_num : (0:ℝ)≤4)
  convert h using 1 <;> ring

end LateInternalProjectionAllowance
#print axioms LateInternalProjectionAllowance.allowances
