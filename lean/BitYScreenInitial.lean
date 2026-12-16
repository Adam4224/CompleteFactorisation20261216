module

public import BitYScreenOverhead

@[expose] public section

/-! The two reserves are paid once per initialized epoch, including
failed reads. Only the ordinary overhead is paid per slot. -/
noncomputable section
namespace BitYScreen
open BitYBackend (Rate Cost)
open BitYPrivate Filter Real IntegerInputScales
open PrintedScheduleCoefficient (pivot)
open LateAuxiliarySchedule (base epsilon reserve du)
open BitReachedDescentCharge (perLaunchBudget)

theorem pivot_bound {k : ℕ} (late : 15 ≤ k) : (19221/10000:ℝ) ≤ pivot k := by
  have lower := (NativeLateMainSchedule.tightBase late).1
  change (96149971/100000000:ℝ)≤base k at lower
  have ep : 0<epsilon k := by unfold epsilon; positivity
  have z : 0≤reserve k := by unfold reserve; positivity
  have up : 0≤du k := by unfold du; linarith only [lower]
  have prod := mul_nonneg up (pow_nonneg ep.le 3)
  unfold pivot LateAuxiliarySchedule.charge
  linarith only [lower,ep.le,z,prod]

def plan (k N cols d : ℕ) : Plan := ⟨k,N,cols,d,perLaunchBudget N⟩

theorem initial_rate {X : ℕ → Type} {k : ℕ} (late : 15 ≤ k) (d : ℕ) (cols : Cost X) :
    Rate (pivot k) (fun N q => (plan k N (cols N q) d).init) := by
  have low := pivot_bound late
  refine ⟨by linarith,fun η pos => ?_⟩
  filter_upwards [initial_joined_reserve_eventually late d, FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 0,
    BitYSparse.constant_rate pos (by norm_num : (0:ℝ)<2)] with N bound nn two
  intro q
  refine (bound (cols N q)).trans ?_
  calc
    _ ≤ exp (pivot k*H N)+exp (pivot k*H N) := add_le_add
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) nn))
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right low nn))
    _ ≤ _ := by
      rw [←two_mul,add_mul,exp_add,mul_comm]
      exact mul_le_mul_of_nonneg_left two (exp_pos _).le

end BitYScreen
#print axioms BitYScreen.initial_rate
