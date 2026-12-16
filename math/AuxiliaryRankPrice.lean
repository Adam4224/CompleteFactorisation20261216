module

public import AuxiliaryRawRank

@[expose] public section

/-! Astra 6.2. The fixed auxiliary quota pays for the true
rational and algebraic density factors at every literal cell. -/
noncomputable section
namespace AuxiliaryRankPrice
open Filter Real Finset IntegerInputScales FifthIncoming FifthChildAlgebra
open ActualFieldDegree AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTwentyReferences
open AuxiliaryDividedAnchors AuxiliarySignedScales AuxiliaryPrintedEndpoint OriginalMainCalibration
open AuxiliaryRawRank (quota)
open FifthOwnRationalPopulation (timeTop tops dens)
open scoped Topology Classical BigOperators
set_option maxHeartbeats 5300000
set_option maxRecDepth 12000

theorem inverseLower (c : ℝ) (room : c<quota) :
    ∀ᶠ N : ℕ in atTop, exp (c*H N)≤(AuxiliaryStoppedQuota.inverse N:ℝ) := by
  let b := (OneNorm.Auxiliary.budget:ℚ)/OneNorm.Auxiliary.degreeScale
  have bp : (0:ℝ)<(b:ℝ) := by norm_num [b,OneNorm.Auxiliary.budget,OneNorm.Auxiliary.degreeScale]
  have E : quota=d*(b:ℝ) := by
    norm_num [quota,d,delta,value,units,b,OneNorm.Auxiliary.budget,OneNorm.Auxiliary.degreeScale,OneNorm.Auxiliary.scale]
  rw [E] at room
  have cb : c/(b:ℝ)<d := (div_lt_iff₀ bp).mpr room
  have sc := (ActualFieldDegree.scale constants.1).2.eventually (lt_mem_nhds cb)
  filter_upwards [sc,timeTop.eventually_gt_atTop 0] with N scale Hp
  have cut : c/(b:ℝ)<((time d N:ℝ)*log 2)/H N := by simpa only [time,Nat.cast_mul] using scale
  have mult := mul_le_mul_of_nonneg_right ((lt_div_iff₀ Hp).mp cut).le bp.le
  rw [mul_right_comm (c/(b:ℝ)) _ (b:ℝ),div_mul_cancel₀ _ bp.ne'] at mult
  have cq := Nat.le_ceil (b*(time d N:ℚ))
  have cr : (b:ℝ)*(time d N:ℝ)≤(⌈b*(time d N:ℚ)⌉₊:ℝ) := by exact_mod_cast cq
  have aux : AuxiliaryStoppedQuota.inverse N=2^⌈b*(time d N:ℚ)⌉₊ := by
    dsimp only [AuxiliaryStoppedQuota.inverse,b]
    congr 2
    ring
  rw [aux,Nat.cast_pow,Nat.cast_ofNat,←exp_log (by norm_num : (0:ℝ)<2),←exp_nat_mul]
  apply exp_le_exp.mpr
  have u := mul_le_mul_of_nonneg_right cr (log_nonneg (by norm_num : (1:ℝ)≤2))
  linarith only [mult,u]

theorem rawDensity (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) {R : Row} (row : R∈table)
    (K : ℝ) (Kp : 0<K) :
    ∀ᶠ N : ℕ in atTop,∀q p : ℕ,0<q → 0<p →
    (q=1 ∨ q.Prime ∧ alphabet mainD a N≤q) → requests R N q p →
    let V := alphabet d (value R.width) N
    K*((V:ℝ)^2/((p:ℝ)*q))≤
      (AuxiliaryStoppedQuota.inverse N:ℝ)*AuxiliaryNativeWeights.own R N q p ∧
    K≤(AuxiliaryStoppedQuota.inverse N:ℝ)*AuxiliaryNativeWeights.reference R N q := by
  let σ := AuxiliaryRawRank.rationalLoss+AuxiliaryRawRank.algebraicLoss R
  have room : σ<quota := AuxiliaryRawRank.strictPrice row
  have rp : 0<AuxiliaryRawRank.rationalLoss := div_pos (one_div_pos.mpr constants.1) (mul_pos (by norm_num) constants.2.1)
  have rl : AuxiliaryRawRank.rationalLoss<a := by
    norm_num [AuxiliaryRawRank.rationalLoss,d,delta,a,baseLevel,value,units,OneNorm.Auxiliary.scale,
      OneNorm.Auxiliary.base,OneNorm.Auxiliary.degreeScale]
  let ε := min ((quota-σ)/8) (a-AuxiliaryRawRank.rationalLoss)
  have ep : 0<ε := lt_min (div_pos (sub_pos.mpr room) (by norm_num)) (sub_pos.mpr rl)
  have eR : AuxiliaryRawRank.rationalLoss+ε/2<a := by
    have s := min_le_right ((quota-σ)/8) (a-AuxiliaryRawRank.rationalLoss)
    change ε≤a-AuxiliaryRawRank.rationalLoss at s
    linarith only [ep,s]
  have eT : σ+3*ε<quota := by
    have s := min_le_left ((quota-σ)/8) (a-AuxiliaryRawRank.rationalLoss)
    change ε≤(quota-σ)/8 at s
    calc
      σ+3*ε < σ+8*ε := add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) ep) _
      _ ≤ quota := by
        have h := (le_div_iff₀ (by norm_num : (0:ℝ)<8)).mp s
        have z := (le_sub_iff_add_le.mp h)
        simpa only [mul_comm ε (8:ℝ),add_comm σ] using z
  filter_upwards [AuxiliaryRawRank.rationalRelative rh row ε ep eR,
    AuxiliaryCellCalibration.bandFloor rh grh row 0 1 ε (by norm_num) zero_lt_one ep,
    inverseLower (σ+3*ε) eT,requestCaps row,
    (AuxiliaryFieldGeometry.heightTop d constants.1).eventually_gt_atTop 0,
    timeTop.eventually_gt_atTop 0,timeTop.eventually_ge_atTop (log K/ε)] with
    N rat floor inv caps Mp Hp big
  intro q p qp pp cond req V
  let M := height d N
  let site := AuxiliaryNativeWeights.site M V Mp (Nat.pow_pos (by decide))
  let mode : Mode (parentExp R N) (exponent R N) 1 zero_lt_one := .ordinary
  have s := (floor q site.h site.b site.t (AuxiliaryNativeWeights.anchor R N q) mode qp
    (caps q p qp pp req).2.1 site.pos site.low site.high site.left site.right site.t0 site.t1
    (by rw [rpow_zero,mul_one];exact div_le_self (AuxiliaryNativeWeights.anchorNonneg R N q) (by norm_num)) le_rfl).2
  change exp (-((AuxiliaryRawRank.algebraicLoss R+ε)*H N))≤AuxiliaryNativeWeights.reference R N q at s
  have m := rat q p qp pp cond req
  have Kexp : K≤exp (ε*H N) := by
    rw [←exp_log Kp]
    apply exp_le_exp.mpr
    rw [mul_comm]
    exact (div_le_iff₀ ep).mp big
  have X0 : 0≤(V:ℝ)^2/((p:ℝ)*q) :=
    div_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have X := mul_le_mul m s (exp_pos _).le ((mul_nonneg X0 (exp_pos _).le).trans m)
  change (V:ℝ)^2/((p:ℝ)*q)*exp (-(AuxiliaryRawRank.rationalLoss+ε)*H N)*exp (-((AuxiliaryRawRank.algebraicLoss R+ε)*H N))
    ≤AuxiliaryNativeWeights.own R N q p at X
  have W := mul_le_mul inv X (mul_nonneg (mul_nonneg X0 (exp_pos _).le) (exp_pos _).le)
    (Nat.cast_nonneg _)
  have eadd : exp (ε*H N)=
      exp ((σ+3*ε)*H N)*exp (-(AuxiliaryRawRank.rationalLoss+ε)*H N)*
        exp (-((AuxiliaryRawRank.algebraicLoss R+ε)*H N)) := by
    rw [←exp_add,←exp_add]
    congr 1
    dsimp only [σ]
    ring
  refine ⟨(mul_le_mul_of_nonneg_right Kexp X0).trans (le_trans (le_of_eq ?_) W),?_⟩
  · rw [eadd]
    ac_rfl
  · have W := mul_le_mul inv s (exp_pos _).le (Nat.cast_nonneg _)
    rw [←exp_add] at W
    apply le_trans Kexp (le_trans _ W)
    apply exp_le_exp.mpr
    have e : (σ+3*ε)*H N + -((AuxiliaryRawRank.algebraicLoss R+ε)*H N)=
        ε*H N+(AuxiliaryRawRank.rationalLoss+ε)*H N := by
      dsimp only [σ]
      ring
    rw [e]
    exact le_add_of_nonneg_right (mul_nonneg (add_nonneg rp.le ep.le) Hp.le)

end AuxiliaryRankPrice
#print axioms AuxiliaryRankPrice.inverseLower
#print axioms AuxiliaryRankPrice.rawDensity
