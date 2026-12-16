module

public import BitScheduleLimsup
public import PrintedScheduleCoefficient

@[expose] public section

/-! Astra 6.2. For a *single* input-only bit algorithm, take a fixed good
index for each epsilon. All indices are run by one dovetail and fresh fair
draws. No effective convergence rate is needed. -/
noncomputable section
namespace BitFactoringTheorem
open FairStoppedSuffix FairStoppedSuffix.Reader FairRestartDeadline
open PrintedDovetailRound PrintedDovetailExecution BitFactoringProgram
open RecursiveDovetailPrice UniformRecursiveProgram Filter Real IntegerInputScales
variable (attempt : Attempts)
private theorem positive_gate (N : ℕ) : 0<gate N := by
  unfold gate NativePrimeInstructionClock.bitClock
  apply Nat.mul_pos
  · unfold NativePrimeInstructionClock.meteredTest
    split_ifs <;> dsimp only <;> omega
  · exact Nat.pow_pos (by omega)

private theorem lower (split : Splitter) (k N : ℕ) : 1≤(execute split gate k N).mean time := by
  have positive : (1:ℝ)≤(gate N:ℝ) := by exact_mod_cast positive_gate N
  cases k with
  | zero => exact positive
  | succ k =>
    rw [RecursiveDovetailPrice.execute]
    split
    · exact positive
    · rw [mean_bind]
      apply positive.trans
      rw [←mean_const (split N) (gate N:ℝ)]
      apply mean_mono
      intro z
      cases z.1 with
      | none => simp only [mean,time,Nat.cast_add];exact le_add_of_nonneg_right (Nat.cast_nonneg _)
      | some d =>
        rw [childPrice]
        push_cast
        have nn (t : Reader Answer) : 0≤t.mean time := by
          rw [←mean_const t 0];exact mean_mono _ (fun x=>Nat.cast_nonneg x.2)
        linarith only [nn (execute split gate k d.val),nn (execute split gate k (N/d.val)),(Nat.cast_nonneg z.2 : (0:ℝ)≤z.2)]

theorem complete (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (s : ℕ)
    (family : ∀ε : ℝ,0<ε→∃j : ℕ,0<j ∧ ∃c : ℝ,0≤c ∧ c≤(64/9:ℝ)^(1/3:ℝ)+ε ∧ BitScheduleLimsup.CompositePrice attempt j c) :
    (∀N : ℕ,1<N → Every (Valid N) (program attempt s N)) ∧
    limsup (fun N : ℕ=>log ((program attempt s N).mean time)/H N) atTop≤(64/9:ℝ)^(1/3:ℝ) := by
  refine ⟨fun N np=>BitFactoringProgram.correct attempt rh grh s N np,?_⟩
  let c0:ℝ:=(64/9:ℝ)^(1/3:ℝ)
  obtain all:=BitScheduleLimsup.uniform attempt s c0 (fun ε ep=>by
    obtain ⟨j,jp,c,cp,h,raw⟩:=family ε ep
    exact ⟨j,jp,c,cp,h,raw⟩)
  let f:=fun N : ℕ=>log ((program attempt s N).mean time)/H N
  have bound (N : ℕ) : 1≤(program attempt s N).mean time := lower _ _ _
  have co : atTop.IsCoboundedUnder (·≤·) f := by
    apply isCoboundedUnder_le_of_eventually_le (atTop : Filter ℕ) (f:=f) (x:=(0:ℝ))
    filter_upwards [FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 0] with N hp
    exact div_nonneg (Real.log_nonneg (bound N)) hp
  apply le_of_forall_pos_le_add
  intro ε ep
  apply Filter.limsup_le_of_le co
  filter_upwards [all ε ep,FifthOwnRationalPopulation.timeTop.eventually_gt_atTop 0] with N price hp
  have u:=Real.log_le_log (zero_lt_one.trans_le (bound N)) price
  rw [Real.log_exp] at u
  exact (div_le_iff₀ hp).mpr u

/-- Split prices on any unbounded subset of the printed schedules suffice.
The initialized program runs the same dovetail for every accuracy. -/
theorem cofinal (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (s : ℕ)
    (prices : ∃ᶠ j : ℕ in atTop, BitScheduleLimsup.CompositePrice attempt j
      (PrintedScheduleCoefficient.pivot j+3*LateAuxiliarySchedule.epsilon j)) :
    (∀N : ℕ,1<N → Every (Valid N) (program attempt s N)) ∧
    limsup (fun N : ℕ=>log ((program attempt s N).mean time)/H N) atTop≤(64/9:ℝ)^(1/3:ℝ) := by
  apply complete attempt rh grh s
  intro η positive
  have small:=PrintedScheduleCoefficient.eps_limit.eventually (gt_mem_nhds (by linarith only [positive] : 0<η/13))
  obtain ⟨j,paid,late,room⟩ := (prices.and_eventually ((eventually_ge_atTop (15:ℕ)).and small)).exists
  have cap:=PrintedScheduleCoefficient.upper j (by omega)
  have ep : 0<LateAuxiliarySchedule.epsilon j := one_div_pos.mpr (Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0<2)))
  exact ⟨j,by omega,_,by linarith only [cap.1,ep],by linarith only [cap.2,room],paid⟩

theorem printed (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (s : ℕ)
    (prices : ∀ᶠ j : ℕ in atTop, BitScheduleLimsup.CompositePrice attempt j
      (PrintedScheduleCoefficient.pivot j+3*LateAuxiliarySchedule.epsilon j)) :
    (∀N : ℕ,1<N → Every (Valid N) (program attempt s N)) ∧
    limsup (fun N : ℕ=>log ((program attempt s N).mean time)/H N) atTop≤(64/9:ℝ)^(1/3:ℝ) :=
  cofinal attempt rh grh s prices.frequently

end BitFactoringTheorem
set_option linter.hashCommand false in
#print axioms BitFactoringTheorem.printed
