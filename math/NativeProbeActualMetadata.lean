module

public import NativeProbeOrderHeight
public import Mathlib.Data.Nat.Size
public import ActualFieldDegree

@[expose] public section

/-! Astra 6.2. The metadata bound on actual coefficient heights and the
eventual half-bit-length degree room for every fixed reserve. -/
noncomputable section
namespace NativeProbeActualMetadata

open Filter NativeInitializedField NativeMixedLedger NativeProbeParameters NativeProbePrintedBudget
open scoped Classical Topology
set_option maxHeartbeats 4200000
set_option maxRecDepth 15500

theorem degree_half_eventually {δ : ℝ} (positive : 0≤δ) :
    ∀ᶠ N in atTop, 2*ActualFieldDegree.degree δ N≤N.size := by
  let c₀ := ⌈δ^3⌉₊
  filter_upwards [InputDegreeScale.sizeTop.eventually_ge_atTop 512,
    InputDegreeScale.sizeTop.eventually_ge_atTop c₀, eventually_ge_atTop (1:ℕ)] with N large largeδ Npos
  let b := N.size
  let d := 2*(b/8)+1
  have odd : Odd d := ⟨b/8,rfl⟩
  have d3 : 3≤d := by dsimp only [b,d]; omega
  have lo : b≤8*d := by dsimp only [b,d]; omega
  have hi : 2*d≤b := by dsimp only [b,d]; omega
  have cube : b^2≤d^3 := by
    have estimate : 512*b^2≤512*d^3 := by
      calc
        _ ≤ b*b^2 := Nat.mul_le_mul_right _ large
        _ = b^3 := by ring
        _ ≤ (8*d)^3 := Nat.pow_le_pow_left lo _
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left estimate (by decide)
  have bpos : 0<b := by omega
  have B : 1≤b.size := Nat.size_pos.mpr bpos
  have delta : δ^3≤(b:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr largeδ)
  have numerical : δ^3*(b:ℝ)≤(d:ℝ)^3*b.size := by
    calc
      _ ≤ (b:ℝ)*(b:ℝ) := mul_le_mul_of_nonneg_right delta (by positivity)
      _ = (b:ℝ)^2 := by ring
      _ ≤ (d:ℝ)^3 := by exact_mod_cast cube
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by exact_mod_cast B)
  have min := (ActualFieldDegree.specification positive (by omega : 0<N)).2.2.2 d odd d3 numerical
  exact (Nat.mul_le_mul_left _ min).trans hi

theorem actual_from_height {N k : ℕ} (F : Family N k) (big : 64≤N.size) (ks : k≤N.size)
    (half : ∀ j, 2*(F.level j+2)≤N.size)
    (height : ∀ j i, ((F.proposal j).form i).natAbs≤N)
    (bad : ∀ j, F.bad j=NativeProbeParameters.bad (F.proposal j))
    (count : ∀ j, F.probeCount j=printedCount N.size (F.level j+2) (H (F.proposal j))) :
    PhysicalColumnAllowance.metadata F ≤ N.size^10 := by
  have degrees (j : FieldSlot k) : F.level j+2≤N.size := by have h := half j;omega
  exact NativeProbeMetadata.actual F big ks degrees bad
    (fun j => NativeProbeDeterminantHeight.native_D_size (F.proposal j) big (degrees j) (height j))
    (fun j => NativeProbeOrderHeight.native_G_size (F.proposal j) big (half j) (height j)) count

end NativeProbeActualMetadata
