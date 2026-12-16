module

public import BitYBackendEstimate
public import BitAuxiliaryReportRate
public import BitAuxiliaryQuoteGrowth

@[expose] public section

/-! Every actual mounted auxiliary frame has small addresses and
reports. The only exponential per-source factor is the raw quota. -/
namespace BitYPivot
open Filter Real IntegerInputScales
open BitYBackend (Rate)
open BitYSparse (Small auxBits)
open LateAuxiliarySchedule (base charge du)
open BitAuxiliaryNumberSchedule (mount mount_value reference referenceFrame Frame)
open BitAuxiliaryPaidReport (reportAllowance)
open BitSeedSelection.IntegerSchedule (auxiliaryDegree mainDegree auxiliaryDegree_eq mainDegree_eq)
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

def levels (k N : ℕ) := (mount k N).first::(mount k N).tail
abbrev Level (k N : ℕ) := {r : Frame // r∈levels k N}

theorem levels_eq {k N : ℕ} (pos : 0<N) :
    levels k N=(LateAuxiliarySchedule.table k).map (referenceFrame k N) := by
  rw [levels,mount_value pos]
  rfl

theorem aux_small (k : ℕ) : Small (auxBits k) :=
  (((Small.const (BitYSparse.auxScale k)).mul (Small.size.mul Small.size)).add
    (Small.const 1)).add ((Small.const 3).mul Small.size)

variable {k : ℕ} (late : 15≤k)
include late

theorem charge_pos : 0<charge k := by
  have b := (LateAuxiliarySchedule.baseRange (by omega : 12≤k)).1
  have h : 0<base k := by linarith
  unfold charge LateAuxiliarySchedule.epsilon
  positivity

theorem inverse_rate (X : ℕ→Type) :
    Rate (charge k) (fun N (_ : X N)=>(mount k N).inverse) := by
  have p := charge_pos late
  have d := (LateAuxiliaryExecutionArithmetic.auxDegree (by omega : 12≤k)).1
  refine ⟨p.le,fun η pos=>?_⟩
  have law := AuxiliaryPrintedScales.alphabetScale _ _ d p
  filter_upwards [law.eventually (gt_mem_nhds (show charge k<charge k+η by linarith)),
    FifthOwnRationalPopulation.timeTop.eventually_gt_atTop 0,eventually_gt_atTop 0] with N h t y
  intro _
  rw [mount_value y]
  have pp : 0<LateAuxiliaryRawQuota.inverse k N := Nat.pow_pos (by decide)
  exact (Real.log_le_iff_le_exp (Nat.cast_pos.mpr pp)).mp ((div_lt_iff₀ t).mp h).le

theorem parameters : ∀ᶠ N : ℕ in atTop, (mount k N).height≤N ∧ (mount k N).base≤N ∧
    ∀ x : Level k N,x.val.width≤N ∧ x.val.child≤N ∧ x.val.parent.size≤auxBits k N := by
  have lt' : 12≤k := by omega
  have dk := (LateAuxiliaryExecutionArithmetic.auxDegree lt').1
  filter_upwards [LateAuxiliaryExecutedSchedule.widths lt',
    NativeProbeActualMetadata.degree_half_eventually (by norm_num : (0:ℝ)≤83/100),
    NativeProbeActualMetadata.degree_half_eventually dk.le,eventually_gt_atTop 0] with N num dm da pos
  have main : mainDegree N ≤ N.size := by
    rw [mainDegree_eq pos]
    exact (Nat.le_mul_of_pos_left _ (by decide : 0<2)).trans dm
  have aux : auxiliaryDegree k N ≤ N.size := by
    rw [auxiliaryDegree_eq pos]
    exact (Nat.le_mul_of_pos_left _ (by decide : 0<2)).trans da
  have h := LateAuxiliaryExecutionArithmetic.heightLe k pos
  have fits (r : Frame) (hr : r∈levels k N) :
      r.width≤N ∧ r.child≤N ∧ (mount k N).base≤N := by
    rw [levels_eq pos] at hr
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    obtain ⟨lo,hi,_,mid,_⟩ := num e he
    rw [mount_value pos]
    simp only [referenceFrame,reference]
    omega
  refine ⟨by rw [mount_value pos]; exact h,(fits _ List.mem_cons_self).2.2,?_⟩
  rintro ⟨r,hr⟩
  refine ⟨(fits r hr).1,(fits r hr).2.1,?_⟩
  change r∈(BitAuxiliaryNumberSchedule.table k).map (BitAuxiliaryNumberSchedule.frame k N) at hr
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
  have room := BitYSparse.entry_le k e he
  unfold BitYSparse.entry at room
  simp only [BitAuxiliaryNumberSchedule.frame]
  split
  · exact BitYSparse.alpha_bits main (by omega)
  · exact BitYSparse.alpha_bits aux (by omega)

theorem base_report : Small (fun N=>reportAllowance N (mount k N).base) := by
  intro δ hp
  filter_upwards [BitAuxiliaryReportRate.frames (by omega : 12≤k) _ hp,eventually_gt_atTop 0] with N h pos
  rw [mount_value pos]
  exact h.1

theorem child_report : Rate 0 (fun N (x : Level k N)=>reportAllowance N x.val.child) := by
  refine ⟨le_rfl,fun δ hp=>?_⟩
  filter_upwards [BitAuxiliaryReportRate.frames (by omega : 12≤k) _ hp,eventually_gt_atTop 0] with N h pos
  rintro ⟨r,hr⟩
  rw [levels_eq pos] at hr
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
  rw [zero_add]
  exact h.2 _ he

end BitYPivot
set_option linter.hashCommand false in
#print axioms BitYPivot.parameters
set_option linter.hashCommand false in
#print axioms BitYPivot.child_report
