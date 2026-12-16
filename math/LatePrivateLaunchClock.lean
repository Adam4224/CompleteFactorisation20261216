module

public import LatePrivateMeteredOutcome

@[expose] public section

/-! Astra 6.2. Charge the printed launch counter for the entire private
main descent, including charged searches that return no retained row. -/
noncomputable section
namespace LatePrivateLaunchClock

open Filter Real IntegerInputScales FifthWindowCase
open FifthOwnRationalPopulation (timeTop)
open MainPrivateScreenReports (State)
open LatePrivatePhysicalSearch (Addresses)
open scoped Topology
set_option maxRecDepth 22500
set_option maxHeartbeats 8000000

structure Launch (k N Q r : ℕ) where
  a : ℕ
  bounded : a≤N
  state : State a
  bits : Addresses k N Q r state.factors

def charged {k N n Q r : ℕ} (f : FieldIncidences.Form (n+2)) (xs : List (Option ℤ)) (bad : ℤ)
    (C d : ℕ) (u : Launch k N Q r) : ℝ :=
  (LatePrivateFloorMeter.execute k N n Q r f xs bad C d u.state.factors u.bits).1

theorem counter {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀cols : ℕ,
      ((LatePrivateCutoffs.caps k N cols).launches:ℝ)≤exp ((9614999/10000000:ℝ)*H N) := by
  have rate := LatePrivateCutoffs.counter_limit late (5:Fin 6)
  have hi := (NativeLateMainSchedule.tightBase late).2
  have eps := (NativeLateMainSchedule.reserveRange late).2
  have lt : NativeLateMainSchedule.A k+NativeLateMainSchedule.reserve k/2+
      (5-((5:Fin 6).val:ℝ))*(1077/6875)<(9614999/10000000:ℝ) := by
    rw [show ((5:Fin 6).val:ℝ)=5 from rfl,sub_self,zero_mul,add_zero]
    linarith only [hi,eps]
  filter_upwards [rate.eventually (gt_mem_nhds lt),timeTop.eventually_gt_atTop 0] with N fit Hp
  intro _
  change (LatePrivateCutoffs.counter k N (5:Fin 6):ℝ)≤_
  apply (log_le_log_iff (Nat.cast_pos.mpr (LatePrivateCutoffs.counter_pos k N _)) (exp_pos _)).mp
  rw [log_exp]
  exact ((div_lt_iff₀ Hp).mp fit).le

private theorem addCosts {U : Type} (cost : U→ℝ) (X : ℝ) :
    ∀l : List U,(∀u∈l,cost u≤X)→(l.map cost).sum≤(l.length:ℝ)*X := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons u us ih =>
    intro price
    have h := price u (List.mem_cons_self ..)
    have t := ih (fun x hx=>price x (List.mem_cons_of_mem _ hx))
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul]
    exact (add_le_add h t).trans_eq (add_comm _ _)

theorem actual {k : ℕ} (late : 15≤k) (C d : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀{n Q r : ℕ} (f : FieldIncidences.Form (n+2))
      (xs : List (Option ℤ)) (bad : ℤ) (cols : ℕ) (launches : List (Launch k N Q r)),
    launches.length≤(LatePrivateCutoffs.caps k N cols).launches →
    (launches.map (charged f xs bad C d)).sum≤exp ((961/500:ℝ)*H N) := by
  filter_upwards [counter late,LatePrivateFloorMeter.state late C d,timeTop.eventually_gt_atTop 0]
    with N c p hp
  intro n Q r f xs bad cols launches length
  have h := addCosts (charged f xs bad C d) (exp ((1921/2000:ℝ)*H N)) launches
    (fun u _=>p f xs bad u.state u.bits u.bounded)
  have b := (Nat.cast_le.mpr length : (launches.length:ℝ)≤(LatePrivateCutoffs.caps k N cols).launches).trans (c cols)
  refine h.trans ?_
  calc
    _ ≤ exp ((9614999/10000000:ℝ)*H N)*exp ((1921/2000:ℝ)*H N) :=
      mul_le_mul_of_nonneg_right b (exp_pos _).le
    _ ≤ _ := by
      rw [←exp_add]
      apply exp_le_exp.mpr
      linarith only [hp]

end LatePrivateLaunchClock
set_option linter.hashCommand false in
#print axioms LatePrivateLaunchClock.actual
