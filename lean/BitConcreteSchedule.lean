module

public import BitFactoringTheorem
public import BitAdmissible
public import MainPrivateGenusLimit

@[expose] public section

/-! Astra 6.2. The finite bit program needs a fixed positive fraction of
the inverse genus on rough inputs. The same program must pay for every
composite input, including the occasional failed preliminary screen. -/
noncomputable section
namespace BitConcreteSchedule
open Filter Real IntegerInputScales BitFactoringProgram BitInput
open PrintedScheduleCoefficient FairStoppedSuffix FairStoppedSuffix.Reader
open PrintedDovetailRound RecursiveDovetailPrice UniformRecursiveProgram
open scoped Topology
variable (attempt : Attempts)

theorem absorb {σ z : ℝ} (positive : 0<σ) (room : log (1/σ)≤z) :
    exp (-(z+z))≤σ*exp (-z) := by
  have den : 1/σ≤exp z := (exp_log (one_div_pos.mpr positive)).symm.le.trans (exp_le_exp.mpr room)
  have loss : exp (-z)≤σ := by
    rw [exp_neg,←one_div]
    simpa only [one_div_one_div] using one_div_le_one_div_of_le (one_div_pos.mpr positive) den
  rw [neg_add,exp_add]
  exact mul_le_mul_of_nonneg_right loss (exp_pos _).le

theorem price {k : ℕ} {c η σ : ℝ} (cp : 0≤c) (ep : 0<η) (sp : 0<σ)
    (rough : ∀ᶠ N : ℕ in atTop,NativeLiteralPrimeTest.test N=false → admissible N →
      σ/(MainPrivateGenusLimit.squareMapCard N:ℝ)≤(1-(attempt N k).fail))
    (preprocess : ∀ᶠ N : ℕ in atTop,NativeLiteralPrimeTest.test N=false → ¬admissible N → 1/2≤(1-(attempt N k).fail))
    (work : ∀ᶠ N : ℕ in atTop,NativeLiteralPrimeTest.test N=false → (attempt N k).ticks≤exp (c*H N)) :
    BitScheduleLimsup.CompositePrice attempt k (c+2*η) := by
  have positiveHalf : 0<η/2 := half_pos ep
  filter_upwards [MainPrivateGenusLimit.eventualCap positiveHalf,rough,preprocess,work,eventually_gt_atTop (0:ℕ),
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop (log 2/η),
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop (log (1/σ)/(η/2)),
    FifthOwnRationalPopulation.timeTop.eventually_ge_atTop 0] with N cap actual other ticks np big room hpos
  intro composite
  have twobound : (2:ℝ)≤exp (η*H N) := (exp_log (by norm_num : (0:ℝ)<2)).symm.le.trans
    (exp_le_exp.mpr (by linarith only [(div_le_iff₀ ep).mp big]))
  have base : 1≤exp (c*H N) := one_le_exp (mul_nonneg cp hpos)
  refine ⟨exp (-(η*H N)),exp_pos _,?_,?_⟩
  · change _≤(1-(attempt N k).fail)
    by_cases ok : admissible N
    · let z:ℝ:=(η/2)*H N
      have zroom : log (1/σ)≤z := by
        dsimp [z]
        linarith only [(div_le_iff₀ positiveHalf).mp room]
      have eq : η*H N=z+z := by dsimp [z]; ring
      have kp : 0<(MainPrivateGenusLimit.squareMapCard N:ℝ) :=
        Nat.cast_pos.mpr (MainPrivateGenusLimit.squareMapCard_positive np)
      have inv : exp (-z)≤1/(MainPrivateGenusLimit.squareMapCard N:ℝ) := by
        rw [exp_neg,←one_div]
        exact one_div_le_one_div_of_le kp (cap ok.2.2.1)
      rw [eq]
      calc _ ≤ σ*exp (-z) := absorb sp zroom
           _ ≤ σ*(1/(MainPrivateGenusLimit.squareMapCard N:ℝ)) := mul_le_mul_of_nonneg_left inv sp.le
           _ = σ/(MainPrivateGenusLimit.squareMapCard N:ℝ) := by ring
           _ ≤ _ := actual composite ok
    · apply le_trans _ (other composite ok)
      rw [exp_neg,←one_div]
      exact one_div_le_one_div_of_le (by norm_num) twobound
  · change ((attempt N k).ticks+1)/_≤_
    rw [exp_neg,div_inv_eq_mul]
    calc
      _ ≤ (2*exp (c*H N))*exp (η*H N) := mul_le_mul_of_nonneg_right (by linarith only [ticks composite,base]) (exp_pos _).le
      _ ≤ (exp (η*H N)*exp (c*H N))*exp (η*H N) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right twobound (exp_pos _).le) (exp_pos _).le
      _ = exp ((c+2*η)*H N) := by rw [←exp_add,←exp_add];congr 1;ring

structure Implementation (keep : ℕ→ℝ) : Prop where
  positive : ∀ᶠ k : ℕ in atTop,0<keep k
  rough : ∀ᶠ k : ℕ in atTop,∀ᶠ N : ℕ in atTop,NativeLiteralPrimeTest.test N=false →
    admissible N → (keep k)/(MainPrivateGenusLimit.squareMapCard N:ℝ)≤(1-(attempt N k).fail)
  preliminary : ∀ᶠ k : ℕ in atTop,∀ᶠ N : ℕ in atTop,NativeLiteralPrimeTest.test N=false →
    ¬admissible N → 1/2≤(1-(attempt N k).fail)
  work : ∀ᶠ k : ℕ in atTop,∀ᶠ N : ℕ in atTop,NativeLiteralPrimeTest.test N=false →
    (attempt N k).ticks≤exp ((pivot k+LateAuxiliarySchedule.epsilon k)*H N)

theorem conditional (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (keep : ℕ→ℝ) (machine : Implementation attempt keep) (s : ℕ) :
    (∀N : ℕ,1<N → Every (Valid N) (program attempt s N)) ∧
    limsup (fun N : ℕ=>log ((program attempt s N).mean time)/H N) atTop≤(64/9:ℝ)^(1/3:ℝ) := by
  apply BitFactoringTheorem.printed attempt rh grh s
  filter_upwards [eventually_ge_atTop (15:ℕ), machine.positive, machine.rough,
    machine.preliminary, machine.work] with k late kp raw first paid
  have ep : 0<LateAuxiliarySchedule.epsilon k := one_div_pos.mpr (Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0<2)))
  have bound := price attempt (add_nonneg (upper k (by omega)).1 ep.le) ep kp raw first paid
  convert bound using 1
  ring

end BitConcreteSchedule
set_option linter.hashCommand false in
#print axioms BitConcreteSchedule.conditional
