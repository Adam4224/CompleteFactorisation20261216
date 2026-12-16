module

public import AuxiliaryTaggedEnergy

@[expose] public section

/-! Astra 6.2. Uniform geometric guards for a fixed auxiliary box of
the original sampler. The field height dominates each fixed alphabet. -/
noncomputable section
namespace AuxiliaryFieldGeometry
open Filter Real IntegerInputScales AuxiliaryPrintedScales FifthIncoming FifthOwnRationalPopulation
open scoped Topology
set_option maxHeartbeats 800000

theorem logHeightBound (δ : ℝ) (dp : 0<δ) :
    ∀ᶠ N : ℕ in atTop,0<(height δ N:ℝ) ∧ (1/(2*δ))*workScale N≤log (height δ N:ℝ) ∧
    log (height δ N:ℝ)≤(1/δ+1)*workScale N := by
  have low : 1/(2*δ)<1/δ := by
    exact one_div_lt_one_div_of_lt dp (by linarith only [dp])
  filter_upwards [(heightScale δ dp).eventually (lt_mem_nhds low),
    (heightScale δ dp).eventually (gt_mem_nhds (lt_add_one (1/δ))),workTop.eventually_gt_atTop 0] with N lo hi wp
  have L := (lt_div_iff₀ wp).mp lo
  have U := (div_lt_iff₀ wp).mp hi
  refine ⟨?_,L.le,U.le⟩
  have h : 0<log (height δ N:ℝ) := (mul_pos (by positivity : 0<1/(2*δ)) wp).trans L
  by_contra! bad
  have z := le_antisymm bad (Nat.cast_nonneg (height δ N) : (0:ℝ)≤height δ N)
  rw [z,log_zero] at h
  exact lt_irrefl _ h

theorem heightTop (δ : ℝ) (dp : 0<δ) : Tendsto (height δ) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  have c : 0<1/(2*δ) := by positivity
  filter_upwards [logHeightBound δ dp,workTop.eventually_ge_atTop (log ((b:ℝ)+1)/(1/(2*δ)))] with N h w
  have z := (div_le_iff₀ c).mp w
  have cap := (log_le_log_iff (by positivity : 0<(b:ℝ)+1) h.1).mp ((z.trans_eq (mul_comm _ _)).trans h.2.1)
  exact Nat.cast_le.mp (show (b:ℝ)≤height δ N by linarith only [cap])

theorem alphabetPower (δ δv E β : ℝ) (dp : 0<δ) (vp : 0<δv) (ep : 0<E) (bp : 0<β) :
    ∀ᶠ N : ℕ in atTop,(alphabet δv E N:ℝ)≤(height δ N:ℝ)^β := by
  let b := β*(1/(2*δ))
  have b0 : 0<b := mul_pos bp (by positivity)
  filter_upwards [logHeightBound δ dp,(alphabetScale δv E vp ep).eventually (gt_mem_nhds (lt_add_one E)),
    scaleTop.eventually_ge_atTop ((E+1)/b),timeTop.eventually_gt_atTop 0] with N h U x hp
  have v0 : 0<(alphabet δv E N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  apply (log_le_log_iff v0 (rpow_pos_of_pos h.1 β)).mp
  rw [log_rpow h.1]
  have lo := mul_le_mul_of_nonneg_right ((div_le_iff₀ b0).mp x) hp.le
  have u := (div_lt_iff₀ hp).mp U
  have m := mul_le_mul_of_nonneg_left h.2.1 bp.le
  dsimp only [b] at lo
  change β*((1/(2*δ))*(rootScale N*H N))≤_ at m
  exact u.le.trans (lo.trans ((by ring_nf : rootScale N*(β*(1/(2*δ)))*H N=β*((1/(2*δ))*(rootScale N*H N))).le.trans m))

theorem priceSmall : ∀ᶠ M : ℕ in atTop,primePrice M≤(M:ℝ)/32 := by
  have g := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp tendsto_natCast_atTop_atTop
  filter_upwards [primePriceSmall,g.eventually_ge_atTop 32,eventually_gt_atTop (0:ℕ)] with M m h mp
  have p : 0<(M:ℝ) := Nat.cast_pos.mpr mp
  apply m.trans
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<32)).mpr
  change (32:ℝ)≤(M:ℝ)^(1/4:ℝ) at h
  have z := mul_le_mul_of_nonneg_left h (rpow_nonneg p.le (3/4:ℝ))
  rw [←rpow_add p,show (3/4:ℝ)+1/4=1 by norm_num,rpow_one] at z
  exact z

end AuxiliaryFieldGeometry
#print axioms AuxiliaryFieldGeometry.alphabetPower
#print axioms AuxiliaryFieldGeometry.priceSmall
