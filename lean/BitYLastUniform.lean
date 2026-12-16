module

public import BitYLastKept
public import BitYLastEarly
public import BitYDispatchRate

@[expose] public section

/-! Account for direct verification, even an unsuccessful eager
slot read, and the control surrounding the public invocation. A
uniform envelope needs no assumption of a maximizing history. -/
namespace BitYLast
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9500000

open BitYBackend (Rate Cost)
open LateAuxiliarySchedule (charge epsilon reserve du)
open BitYDispatch (ceiling)
open IntegerInputScales Filter

variable {k : ℕ} {X Y : ℕ→Type} {a : ℝ} {f : Cost X}
local notation "β" => LateAuxiliarySchedule.base

theorem slack (late : 15≤k) : β k+charge k < ceiling k := by
  have b := (LateAuxiliarySchedule.baseRange (by omega : 12≤k)).1
  have h : 0<β k := by linarith
  have t : 0<epsilon k := by unfold epsilon; positivity
  have u : 0<4*du k*(epsilon k)^3 := by unfold du; positivity
  have r : 0≤reserve k := by unfold reserve; positivity
  unfold ceiling PrintedScheduleCoefficient.pivot
  linarith only [t,u,r]

theorem envelope (gap : a<ceiling k) (fast : Rate a f) :
    ∃ (b : ℝ) (g : ℕ→ℕ), b<ceiling k ∧ Rate (X:=Y) b (fun N _=>g N) ∧
      ∀ᶠ N : ℕ in atTop,∀ x : X N,f N x≤g N := by
  obtain ⟨b,lo,hi⟩ := exists_between gap
  refine ⟨b,fun N=>⌊Real.exp (b*H N)⌋₊,hi,⟨fast.sign.trans lo.le,fun η plus=>?_⟩,?_⟩
  · filter_upwards [FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 0] with N nonneg
    intro _
    exact (Nat.floor_le (Real.exp_pos _).le).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right plus.le) nonneg))
  · filter_upwards [fast.bound (b-a) (by linarith)] with N h
    intro x
    have v := h x
    rw [show a+(b-a)=b by ring] at v
    exact Nat.le_floor v

noncomputable def overhead (k N cap : ℕ) :=
  checkPrice N N + fee k N cap + 6000

theorem overhead_rate (late : 15≤k) (r : Rate (β k) f) :
    Rate (β k) (fun N x=>overhead k N (f N x)) := by
  have c := Rate.c (X:=X)
  have w := Rate.bits (X:=X)
  have d := (((w.left (((c 159).left w).add (c 192))).add
    ((c 200).left w)).add ((c 15).left w)).add (c 1200)
  exact ((d.widen r.sign).add (fee_rate late r)).add ((c 6000).widen r.sign)

end
end BitYLast
#print axioms BitYLast.overhead_rate
#print axioms BitYLast.slack
