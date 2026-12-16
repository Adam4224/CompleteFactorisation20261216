module

public import PublicPivotFinishLaw
public import PhysicalRetainedLedger
public import AuxiliaryActualRootLaw

@[expose] public section

/-! Astra 6.2. The number of actual distinct pivot requests on a
returned private ledger fits the cumulative printed failure budget. -/
noncomputable section
namespace RetainedPivotBudget
open Filter Real IntegerInputScales FifthOwnRationalPopulation MainInternalDepthFirst
open FifthWindowCase MainPrivateStoppedDriver MainPrivateScreenScan PrivateAddressedSlots
open KalaiClassLaw KalaiCompositeRow KalaiCompositeHalving
open scoped Classical Topology

theorem capacity : ∀ᶠ N : ℕ in atTop,(rationalCutoff N:ℝ)*exp (H N)≤(2:ℝ)^N.size := by
  filter_upwards [mainRanges,AuxiliaryActualRootLaw.wide 2202 (by norm_num),
    InputDegreeScale.sizeTop.eventually_ge_atTop 1] with N ranges wide sz
  have xp : 0<(rationalCutoff N:ℝ) := by unfold rationalCutoff; positivity
  have lim : log (rationalCutoff N:ℝ)≤1100*H N := ranges.2.2.2.2.2.2.2
  have root : sqrt (N.size:ℝ)≤(N.size:ℝ) := sqrt_le_iff.mpr
    ⟨Nat.cast_nonneg _,le_self_pow₀ (Nat.one_le_cast.mpr sz) (by decide : (2:ℕ)≠0)⟩
  have logTwo : (1/2:ℝ)≤log 2 := (by norm_num : (1/2:ℝ)≤0.6931471803).trans log_two_gt_d9.le
  have den := mul_le_mul_of_nonneg_left logTwo (Nat.cast_nonneg N.size : (0:ℝ)≤N.size)
  have sum : log (rationalCutoff N:ℝ)+H N≤N.size*log 2 := by linarith only [wide,root,den,lim]
  have ex := exp_le_exp.mpr sum
  rw [exp_add,exp_log xp,←log_pow,exp_log (by positivity : (0:ℝ)<2^N.size)] at ex
  exact ex

theorem affordable : ∀ᶠ N : ℕ in atTop,(rationalCutoff N:ℝ)/budgetScale N≤exp (-H N) := by
  filter_upwards [capacity] with N ex
  have slack : (2:ℝ)^N.size≤(budgetScale N:ℝ) := by
    exact_mod_cast (show 2^N.size≤budgetScale N from by
      unfold budgetScale
      calc 2^N.size ≤ 16*2^N.size := by simpa only [one_mul] using (Nat.mul_le_mul_right (2^N.size) (by decide : 1≤16))
           _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have positive : 0<(budgetScale N:ℝ) := (by positivity : (0:ℝ)<2^N.size).trans_le slack
  rw [exp_neg,←one_div]
  exact (div_le_div_iff₀ positive (exp_pos _)).mpr (by simpa only [one_mul] using ex.trans slack)

theorem actual : ∀ᶠ N : ℕ in atTop,∀u v : ℕ,∀ [Fact (2<u)] [Fact (2<v)] (_eq : u*v=N),
    MainPrivateGenusLimit.Rough N → ∀(X : Context (u*v)),PhysicalRetainedLedger.admissible X →
    ∀(n : ℕ) (caps : Caps) (book : ArrayBook X n) (I : Classes u v) (ends : Fin n→Classes u v),
    let L:=recorded n caps (tapes X book) I ends
    ((RetainedPivotQueue.demanded N L).length:ℝ)/budgetScale N≤exp (-H N) := by
  filter_upwards [affordable,PhysicalRetainedLedger.all_returns] with N maxDebit sound
  intro u v hu hv eq rough X valid n caps book I ends L
  have q := (sound u v eq rough X valid n caps book I ends).2.1
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr q) (Nat.cast_nonneg _)).trans maxDebit
end RetainedPivotBudget
