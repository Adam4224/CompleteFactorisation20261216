module

public import BitYScreenInitial
public import BitYLastKept
public import BitTapePrivateCaptureLoop

@[expose] public section

/-! Each raw slot pays its ordinary work and debits only its reached
reports and launch. The launch tariff covers every factor in the list. -/
noncomputable section
namespace BitTape.Private.Capture
open BitYBackend (Rate Cost)
open MainPrivateScreenScan (zeroCounts)
open BitYPrivate (gateFee joinedReserve)
open BitReachedDescentCharge (perLaunchBudget)
open LateAuxiliarySchedule (base epsilon reserve du)
open PrintedScheduleCoefficient (pivot)
open BitPrivateInitializedSlot (raw caps)
open Filter
set_option maxHeartbeats 3000000

def launchFee (N : ℕ) := N.size*perLaunchBudget N
def totalLoop (k N c d ordinary : ℕ) :=
  (raw k N+1)*(ordinary+2)+joinedReserve (caps k N c) (gateFee d k N) (launchFee N) zeroCounts+1

theorem raw_rate_le {k : ℕ} (late : 15≤k) : 2*base k≤pivot k := by
  have e := (BitYCutoff.e_pos k).le
  have a := (LateAuxiliarySchedule.baseRange (show 12≤k by omega)).1
  have r : 0≤reserve k := by unfold reserve; positivity
  have d : 0≤du k := by unfold du; linarith only [a]
  have z := mul_nonneg d (pow_nonneg e 3)
  unfold pivot LateAuxiliarySchedule.charge
  linarith only [e,r,z]

theorem init_mul (k N c d : ℕ) :
    joinedReserve (caps k N c) (gateFee d k N) (launchFee N) zeroCounts ≤
      (N.size+1)*(BitYScreen.plan k N c d).init := by
  unfold BitYScreen.Plan.init BitYScreen.Plan.budget BitYScreen.plan BitYScreen.Plan.caps
    BitYScreen.Plan.gate joinedReserve launchFee
  dsimp only
  rw [Nat.mul_add,Nat.mul_left_comm (N.size+1)]
  have h := Nat.mul_le_mul_right
      (BitPrivateScreenEpoch.reserve (caps k N c) zeroCounts (gateFee d k N)) (Nat.succ_pos N.size)
  rw [Nat.one_mul] at h
  have q := Nat.mul_le_mul_left ((caps k N c).launches-zeroCounts.launches)
    (Nat.mul_le_mul_right (perLaunchBudget N) (Nat.le_succ N.size))
  exact Nat.add_le_add h q

theorem loop_rate {X : ℕ→Type} {k : ℕ} (late : 15≤k) (d : ℕ) (cols : Cost X) {ordinary : Cost X}
    (h : Rate 0 ordinary) : Rate (pivot k) (fun N x=>totalLoop k N (cols N x) d (ordinary N x)) := by
  have a := (BitYLast.raw_rate (X:=X) late).widen (raw_rate_le late)
  have sg : 0≤pivot k := a.sign
  have control := (a.add ((Rate.c 1).widen sg)).right (h.add (Rate.c 2))
  have init := ((Rate.bits.add (Rate.c 1)).left (BitYScreen.initial_rate late d cols)).mono
    (Eventually.of_forall fun N x=>init_mul k N (cols N x) d)
  exact (control.add init).add ((Rate.c 1).widen sg)

end BitTape.Private.Capture
#print axioms BitTape.Private.Capture.loop_rate
