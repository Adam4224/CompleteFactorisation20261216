module

public import NativeRoutedMomentTools
public import OriginalWeightedExcess

@[expose] public section

/-! Astra 6.2. Relative normalization on the original rooted tape. -/
noncomputable section
namespace NativeRoutedRelativeEnergy
open Filter Real IntegerInputScales FifthOwnRationalPopulation
open scoped Topology

theorem certified {E m c mass ω ε : ℝ} (m0 : 0<m) (ωp : 0<ω) (c0 : 0<c)
    (ε0 : 0≤ε) (massLo : (1:ℝ)/8≤mass) (ref : ω*m≤c)
    (raw : E≤(ε*ω^2/8)*m^2) : E/(mass*c^2)≤ε := by
  have p : 0<mass := (by norm_num : (0:ℝ)<1/8).trans_le massLo
  apply (div_le_iff₀ (mul_pos p (sq_pos_of_pos c0))).mpr
  have sq := pow_le_pow_left₀ (mul_nonneg ωp.le m0.le) ref 2
  rw [mul_pow] at sq
  calc
    _ ≤ (ε*ω^2/8)*m^2 := raw
    _ = (ε/8)*(ω^2*m^2) := by ring
    _ ≤ (ε/8)*c^2 := mul_le_mul_of_nonneg_left sq (div_nonneg ε0 (by norm_num))
    _ ≤ (ε*mass)*c^2 := mul_le_mul_of_nonneg_right
      (show ε/8≤ε*mass by simpa only [mul_one_div,mul_one] using mul_le_mul_of_nonneg_left massLo ε0)
      (sq_nonneg c)
    _ = _ := by ring

theorem common : ∀ᶠ N : ℕ in atTop,
    (D N)^(-7*B N)≤(D N)^(-(1/2:ℝ)) ∧ 1/(mesh N:ℝ)^2≤(D N)^(-(1/2:ℝ)) := by
  filter_upwards [OriginalWeightedExcess.meshPrices 1 0 1 (by norm_num) (by norm_num) zero_lt_one,
    IntegerInputScales.schedule 2,geometry,meshRanges] with N meshBound scale geo meshLocal
  have B1 := scale.2.2.2.2.1
  have p : 0<(mesh N:ℝ) := Nat.cast_pos.mpr ((by decide : 0<2).trans_le meshLocal.1)
  have p1 : (1:ℝ)≤mesh N := Nat.one_le_cast.mpr ((by decide : 1≤2).trans meshLocal.1)
  have b : 1/(mesh N:ℝ)≤(D N)^(-(1*B N+0)) := meshBound.2.1
  refine ⟨rpow_le_rpow_of_exponent_le geo.1 (by linarith only [B1]),?_⟩
  exact (div_le_div_of_nonneg_left zero_le_one p (le_self_pow₀ p1 (by decide))).trans
    (b.trans (rpow_le_rpow_of_exponent_le geo.1 (by linarith only [B1])))

theorem small (K ε : ℝ) (εp : 0<ε) :
    ∀ᶠ N : ℕ in atTop,K*(D N)^(-(1/2:ℝ))≤ε := by
  filter_upwards [geometry,((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp Dtop).eventually_ge_atTop (K/ε)]
    with N geo amount
  have d := zero_lt_one.trans_le geo.1
  have dp := rpow_pos_of_pos d (1/2:ℝ)
  have low : K/ε≤(D N)^(1/2:ℝ) := amount
  rw [rpow_neg d.le,←div_eq_mul_inv]
  apply (div_le_iff₀ dp).mpr
  simpa only [mul_comm ε] using (div_le_iff₀ εp).mp low

end NativeRoutedRelativeEnergy
