module

public import MainInternalRationalCells

@[expose] public section

/-! Astra 6.2. Convert the late fixed-component exponential and mesh
prices to the schedule's uniform powers of D. -/
noncomputable section
namespace LateAuxiliaryRates
open Filter Real IntegerInputScales
open FifthOwnRationalPopulation (rootScale scaleTop mesh meshExponent)
open scoped Topology

set_option maxHeartbeats 4300000
set_option maxRecDepth 11000

private theorem budget (K C : ℝ) (C0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop, log K+C*log (D N)+7*B N*log (D N)≤(L N)^5 := by
  filter_upwards [IntegerInputScales.schedule 0,geometry,
    Ltop.eventually_ge_atTop (max (4*log K) (4*C))] with N s g h
  have L1 : 1≤L N := (by norm_num : (1:ℝ)≤16).trans s.2.1
  have Dp := zero_lt_one.trans_le g.1
  have Ln := log_nonneg g.1
  have a := s.2.2.2.2.2.2.2.1
  have logBound : log (D N)≤L N := log_le_log Dp (by change D N≤2*D N;linarith only [Dp])
  have logK := (le_max_left _ _).trans h
  have c := (le_max_right _ _).trans h
  have x1 : L N≤(L N)^5 := by simpa only [pow_one] using pow_le_pow_right₀ L1 (by decide : 1≤5)
  have x2 : (L N)^2≤(L N)^5 := pow_le_pow_right₀ L1 (by decide)
  have pc := mul_le_mul_of_nonneg_left logBound C0
  have pt := mul_le_mul_of_nonneg_right c (zero_le_one.trans L1)
  have a0 : 0≤B N := zero_le_one.trans s.2.2.2.2.1
  have a1 := mul_nonneg a0 Ln
  nlinarith only [a,logK,pc,pt,x1,x2,a1]

theorem expPrice (K C η : ℝ) (K0 : 0<K) (C0 : 0≤C) (ep : 0<η) :
    ∀ᶠ N : ℕ in atTop,
      K*(D N)^C*exp (-η*H N)≤(D N)^(-7*B N) := by
  filter_upwards [budget K C C0,IntegerInputScales.schedule 0,geometry,
    Ltop.eventually_ge_atTop (1/η)] with N budget s g Llarge
  have Dp := zero_lt_one.trans_le g.1
  have L1 : 1≤L N := (by norm_num : (1:ℝ)≤16).trans s.2.1
  have hs : (L N)^16≤H N := s.2.2.2.2.2.2.1
  have big : (L N)^5≤η*H N := by
    calc
      _ ≤ (L N)^15 := pow_le_pow_right₀ L1 (by decide)
      _ ≤ (η*L N)*(L N)^15 :=
        le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans L1) 15)
          (by rw [mul_comm];exact (div_le_iff₀ ep).mp Llarge)
      _ = η*(L N)^16 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs ep.le
  apply (log_le_log_iff (mul_pos (mul_pos K0 (rpow_pos_of_pos Dp _)) (exp_pos _))
    (rpow_pos_of_pos Dp _)).mp
  rw [log_mul (mul_pos K0 (rpow_pos_of_pos Dp _)).ne' (exp_pos _).ne',
    log_mul K0.ne' (rpow_pos_of_pos Dp _).ne',log_rpow Dp,log_exp,log_rpow Dp]
  linarith only [budget,big]

theorem meshPrice (K C : ℝ) (K0 : 0<K) (C0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop,K*(D N)^C/(mesh N:ℝ)≤(D N)^(-7*B N) := by
  filter_upwards [budget K C C0,IntegerInputScales.schedule 0,geometry,powers 16] with N budget s g pw
  have Dp := zero_lt_one.trans_le g.1
  have L1 : 1≤L N := (by norm_num : (1:ℝ)≤16).trans s.2.1
  have h0 : 0≤(D N)^(1/6:ℝ) := rpow_nonneg Dp.le _
  have eta : (L N)^8≤(D N)^(1/6:ℝ) := by
    by_contra! h
    have z := pow_lt_pow_left₀ h h0 (by decide : (2:ℕ)≠0)
    have e : ((D N)^(1/6:ℝ))^2=(D N)^(1/3:ℝ) := by
      rw [←rpow_natCast,←rpow_mul Dp.le]
      norm_num
    rw [e,←pow_mul] at z
    have tooSmall : (D N)^(1/3:ℝ) < (L N)^16 := z
    exact (not_le_of_gt tooSmall) pw
  have b := le_mul_of_one_le_right h0 (one_le_pow₀ (n := 2) g.2.1)
  change (D N)^(1/6:ℝ)≤meshExponent N at b
  obtain ⟨Jpos,Jlo,_⟩ := RoundedScoreCutoffs.ceilLog (h0.trans b)
  have jr : 0<(mesh N:ℝ) := Nat.cast_pos.mpr Jpos
  have x : (L N)^5≤log (mesh N:ℝ) := (pow_le_pow_right₀ L1 (by decide : 5≤8)).trans (eta.trans (b.trans Jlo))
  apply (log_le_log_iff (div_pos (mul_pos K0 (rpow_pos_of_pos Dp _)) jr) (rpow_pos_of_pos Dp _)).mp
  rw [log_div (mul_pos K0 (rpow_pos_of_pos Dp _)).ne' jr.ne',
    log_mul K0.ne' (rpow_pos_of_pos Dp _).ne',log_rpow Dp,log_rpow Dp]
  linarith only [budget,x]

end LateAuxiliaryRates
#print axioms LateAuxiliaryRates.expPrice
#print axioms LateAuxiliaryRates.meshPrice
