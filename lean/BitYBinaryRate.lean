module

public import BitYBinaryProgram
public import BitYBackendRate
public import BitYProbeFactorial

@[expose] public section

/-! The ordered binary seed is computed for the two initialization
degrees. Both full candidate lists have logarithm o(H). This estimate
is specific to the initialization fields. -/
namespace BitYBinary
open Filter Real IntegerInputScales BitYBackend
open scoped Topology
set_option maxHeartbeats 2600000
variable {X : ℕ → Type}

theorem count_rate {δ : ℝ} (pos : 0 < δ) :
    Rate (X:=X) 0 (fun N _ => scale (ActualFieldDegree.degree δ N)) := by
  let d := ActualFieldDegree.degree δ
  let v := fun N => D N ^ (1/3:ℝ)
  have lim : Tendsto (fun N => (d N:ℝ)/v N) atTop (𝓝 δ) :=
    (ActualFieldDegree.scale pos).1
  have price : Tendsto (fun N => (d N:ℝ)/v N*(log 2 * (lam N)⁻¹))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using! lim.mul (lamTop.inv_tendsto_atTop.const_mul (log 2))
  refine ⟨le_rfl,fun η hη => ?_⟩
  filter_upwards [geometry,price.eventually (gt_mem_nhds hη)] with N geo lt
  intro _
  have vp : 0<v N := Real.rpow_pos_of_pos (zero_lt_one.trans_le geo.1) _
  have lp := zero_lt_one.trans_le geo.2.1
  rw [zero_add]
  unfold scale
  push_cast
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  rw [Real.log_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_right lt.le (show 0≤v N * lam N by positivity))
  change (d N:ℝ)*log 2 ≤ _
  exact le_of_eq (by field_simp)

theorem fee_rate {δ : ℝ} (pos : 0 < δ) :
    Rate (X:=X) 0 (fun N _ => fee (ActualFieldDegree.degree δ N)) :=
  (((count_rate pos).add (.c 2)).pow (BitYSeed.exp wordFast)).add (.c 2)

theorem main (X : ℕ → Type) :
    Rate (X:=X) 0 (fun N _ => fee (BitSeedSelection.IntegerSchedule.mainDegree N)) := by
  apply (fee_rate (by norm_num : (0:ℝ)<83/100)).mono
  filter_upwards [eventually_gt_atTop 0] with N pos
  intro x
  rw [BitSeedSelection.IntegerSchedule.mainDegree_eq pos]
  exact le_rfl

theorem auxiliary (X : ℕ → Type) {k : ℕ} (late : 12≤k) :
    Rate (X:=X) 0 (fun N _ => fee (BitSeedSelection.IntegerSchedule.auxiliaryDegree k N)) := by
  apply (fee_rate (BitYProbe.aux_rate late).1).mono
  filter_upwards [eventually_gt_atTop 0] with N pos
  intro x
  rw [BitSeedSelection.IntegerSchedule.auxiliaryDegree_eq pos]
  exact le_rfl

end BitYBinary
set_option linter.hashCommand false in
#print axioms BitYBinary.main
set_option linter.hashCommand false in
#print axioms BitYBinary.auxiliary
