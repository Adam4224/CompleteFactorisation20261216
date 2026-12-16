module

public import PhysicalColumnAllowance
public import NativeProbeActualMetadata
public import LateAuxiliarySchedule
import all MainPrivateEntropyCost

@[expose] public section

/-! Astra 6.2. Size the private-row quota before any private draw, using the true limiting base, native initialized field metadata and printed probe counts. -/
noncomputable section
namespace LatePrivateColumnBudget
open Filter Finset Real IntegerInputScales NativeMixedLedger FifthOwnRationalPopulation
open PhysicalColumnAllowance (metadata)
open private normalizedSize from MainPrivateEntropyCost
open scoped Classical BigOperators Topology
variable {N k : ℕ} (F : Family N k)

def pages (k₀ : ℕ) := 1+2*LateAuxiliarySchedule.baseCut k₀ N+2+∑j : FieldSlot k,
  ((F.proposal j).f.natDegree*LateAuxiliarySchedule.baseCut k₀ N+2+F.probeCount j+(F.bad j).natAbs.size)

theorem positive (k₀ : ℕ) : 0<pages F k₀ := by unfold pages;omega

theorem before_rows (k₀ : ℕ) : pages F k₀≤metadata F*LateAuxiliarySchedule.baseCut k₀ N := by
  let Y:=LateAuxiliarySchedule.baseCut k₀ N
  have one : 1≤Y := Nat.pow_pos (by decide)
  have each (j : FieldSlot k) :
      (F.proposal j).f.natDegree*Y+2+F.probeCount j+(F.bad j).natAbs.size ≤
      ((F.proposal j).f.natDegree+2+F.probeCount j+(F.bad j).natAbs.size)*Y := by
    simp only [Nat.add_mul]
    have leY (a : ℕ) : a≤a*Y := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left a one
    have hpr:=leY (F.probeCount j)
    have hb:=leY (F.bad j).natAbs.size
    omega
  have rest:=sum_le_sum (s:=univ) (fun j _=>each j)
  unfold pages PhysicalColumnAllowance.metadata
  rw [Nat.add_mul,Finset.sum_mul]
  exact Nat.add_le_add (by omega : 1+2*Y+2≤5*Y) rest

theorem sized {k₀ : ℕ} (late : 12≤k₀) (power : ℕ) (ε : ℝ) (ep : 0<ε) : ∀ᶠ N : ℕ in atTop,∀ k : ℕ,∀F : Family N k,
    metadata F≤N.size^power → (pages F k₀:ℝ)≤exp ((LateAuxiliarySchedule.base k₀+ε)*H N) := by
  have main := (LateAuxiliarySchedule.physicalFamily late).2.2.eventually (gt_mem_nhds (by linarith only [ep] : LateAuxiliarySchedule.base k₀ < LateAuxiliarySchedule.base k₀+ε/2))
  have «meta» : Tendsto (fun N : ℕ=>(power:ℝ)*(log (N.size:ℝ)/H N)) atTop (𝓝 0) := by
    simpa only [mul_zero] using normalizedSize.const_mul (power:ℝ)
  have room := «meta».eventually (gt_mem_nhds (half_pos ep : (0:ℝ)<ε/2))
  filter_upwards [main,room,timeTop.eventually_gt_atTop 0,InputDegreeScale.sizeTop.eventually_ge_atTop 1]
    with N y m hPos size
  intro k F bounded
  have fit:= (before_rows F k₀).trans (Nat.mul_le_mul_right _ bounded)
  have sz : 0<(N.size:ℝ) := Nat.cast_pos.mpr size
  have Ypos : 0<(LateAuxiliarySchedule.baseCut k₀ N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have yl:= (div_lt_iff₀ hPos).mp y
  have ml : (power:ℝ)*log (N.size:ℝ)<(ε/2)*H N := by
    rw [←mul_div_assoc] at m
    exact (div_lt_iff₀ hPos).mp m
  have joined : log ((N.size:ℝ)^power * (LateAuxiliarySchedule.baseCut k₀ N:ℝ))≤(LateAuxiliarySchedule.base k₀+ε)*H N := by
    rw [log_mul (pow_pos sz _).ne' Ypos.ne',log_pow]
    linarith only [yl,ml]
  exact (show (pages F k₀:ℝ)≤(N.size:ℝ)^power*(LateAuxiliarySchedule.baseCut k₀ N:ℝ) from by exact_mod_cast fit).trans
    ((log_le_iff_le_exp (mul_pos (pow_pos sz _) Ypos)).mp joined)

theorem actual {k₀ : ℕ} (late : 12≤k₀) : ∀ᶠ N : ℕ in atTop,∀k : ℕ,∀F : Family N k,
    k≤N.size → (∀j,2*(F.level j+2)≤N.size) →
    (∀j i,((F.proposal j).form i).natAbs≤N) →
    (∀j,F.bad j=NativeProbeParameters.bad (F.proposal j)) →
    (∀j,F.probeCount j=NativeProbePrintedBudget.printedCount N.size (F.level j+2) (NativeProbeParameters.H (F.proposal j))) →
    0<pages F k₀ ∧ (pages F k₀:ℝ)≤exp ((LateAuxiliarySchedule.base k₀+LateAuxiliarySchedule.reserve k₀/16)*H N) := by
  have ep : 0<LateAuxiliarySchedule.reserve k₀/16 := by
    unfold LateAuxiliarySchedule.reserve LateAuxiliarySchedule.epsilon
    positivity
  filter_upwards [sized late 10 _ ep,InputDegreeScale.sizeTop.eventually_ge_atTop 64] with N fit big
  intro k F slots degree height bad probes
  exact ⟨positive F k₀,fit k F (NativeProbeActualMetadata.actual_from_height F big slots degree height bad probes)⟩

end LatePrivateColumnBudget
set_option linter.hashCommand false in
#print axioms LatePrivateColumnBudget.actual
