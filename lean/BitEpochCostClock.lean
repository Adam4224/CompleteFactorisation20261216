module

public import BitEpochCostBudget

@[expose] public section

/-! Apply finite charged cutoffs to the physical epoch's rough/false-pass
price premises. The same interpreter supplies work and success. -/
namespace BitEpochCostClock
open FairStoppedSuffix FairStoppedSuffix.Reader BitEpochCostCutoff BitEpochCostBudget Real
set_option maxHeartbeats 2200000

noncomputable def expectedWork {σ α : Type*} (next : σ→BitEpochCostCutoff.Instruction σ α) (s : σ) (fuel wordLength limit : ℕ) : ℝ :=
  uniform wordLength (fun w=>((BitEpochCostCutoff.run next fuel limit s w).paid:ℝ))

noncomputable def success {σ α : Type*} (next : σ→BitEpochCostCutoff.Instruction σ α) (s : σ) (fuel wordLength limit : ℕ) : ℝ :=
  uniform wordLength (fun w=>event (fun tape => (BitEpochCostCutoff.run next fuel limit s tape).result.isSome) w)

theorem finite_debit {σ α : Type*} (next : σ→BitEpochCostCutoff.Instruction σ α) (s : σ)
    (fuel wordLength f L : ℕ) {T X : ℝ} (room : f≤L)
    (positive : 0<T) (affordable : T≤(f:ℝ)+1)
    (paid : expectedWork next s fuel wordLength L≤X) :
    success next s fuel wordLength L-X/T ≤ success next s fuel wordLength f := by
  have bounds := (BitEpochCostCutoff.expected next fuel f L wordLength s room).2
  change ((f:ℝ)+1)*(success next s fuel wordLength L-success next s fuel wordLength f) ≤
    expectedWork next s fuel wordLength L at bounds
  have nonneg : 0≤X := by
    apply le_trans _ paid
    rw [←uniform_const wordLength (0:ℝ)]
    exact BitEpochCostBudget.uniform_mono _ _ _ (fun _=>Nat.cast_nonneg _)
  have inv : success next s fuel wordLength L-success next s fuel wordLength f ≤ X/((f:ℝ)+1) := by
    apply (le_div_iff₀ (by positivity : 0<(f:ℝ)+1)).2
    simpa only [mul_comm] using bounds.trans paid
  linarith only [inv.trans (div_le_div_of_nonneg_left nonneg positive affordable)]

theorem rough_success {σ α : Type*} (next : σ→BitEpochCostCutoff.Instruction σ α) (s : σ)
    (fuel wordLength f L : ℕ) {c H e σk K : ℝ} (room : f≤L) (Kp : 0<K)
    (available : exp ((c+3*e/4)*H)≤(f:ℝ)+1)
    (rawWork : expectedWork next s fuel wordLength L≤exp ((c+e/4)*H))
    (rawSuccess : σk/K≤success next s fuel wordLength L)
    (smallLoss : exp (-(e*H)/2)≤σk/(2*K)) : σk/(2*K)≤success next s fuel wordLength f := by
  have bound := finite_debit next s fuel wordLength f L room (exp_pos _) available rawWork
  rw [←Real.exp_sub,show (c+e/4)*H-(c+3*e/4)*H=-(e*H)/2 by ring] at bound
  have split : σk/(2*K)+σk/(2*K)=σk/K := by field_simp [Kp.ne']; ring
  linarith only [bound,rawSuccess,smallLoss,split]

theorem wrapped_price (mount widthPrice : ℕ) {c H e : ℝ}
    (stage : 0≤(c+e/4)*H)
    (bookkeeping : (mount:ℝ)+2*(widthPrice+1)≤exp ((3*e/4)*H)) :
    (mount:ℝ)+(widthPrice+1)*(exp ((c+e/4)*H)+1)≤exp ((c+e)*H) := by
  let X := exp ((c+e/4)*H)
  let D : ℝ := widthPrice+1
  have X1 : 1≤X := one_le_exp stage
  have addBound : X+1≤2*X := by linarith only [X1]
  have mountBound := mul_le_mul_of_nonneg_left X1 (Nat.cast_nonneg mount : 0≤(mount:ℝ))
  change (mount:ℝ)+D*(X+1)≤_
  calc
    _ ≤ (mount:ℝ)*X+D*(2*X) := by
      simpa only [mul_one] using add_le_add mountBound (mul_le_mul_of_nonneg_left addBound (by positivity : 0≤D))
    _ = ((mount:ℝ)+2*D)*X := by ring
    _ ≤ exp ((3*e/4)*H)*X := mul_le_mul_of_nonneg_right bookkeeping (by dsimp only [X]; positivity)
    _ = _ := by dsimp only [X]; rw [←exp_add]; congr 1; ring

theorem rough_work {σ α : Type*} (next : σ→BitEpochCostCutoff.Instruction σ α) (s : σ)
    (fuel wordLength f L mount widthPrice : ℕ) {c H e : ℝ} (room : f≤L)
    (stage : 0≤(c+e/4)*H)
    (bookkeeping : (mount:ℝ)+2*(widthPrice+1)≤exp ((3*e/4)*H))
    (rawWork : expectedWork next s fuel wordLength L≤exp ((c+e/4)*H))
    (actualCost : List Bool→ℝ)
    (implemented : ∀w,actualCost w≤charge mount widthPrice (BitEpochCostCutoff.run next fuel f s w).paid) :
    uniform wordLength actualCost≤exp ((c+e)*H) := by
  apply (mean_wrapper next s fuel f L wordLength mount widthPrice room actualCost implemented).trans
  exact (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_left rawWork 1)
    (by positivity : 0≤(widthPrice+1:ℝ))) _).trans (wrapped_price mount widthPrice stage bookkeeping)

end BitEpochCostClock

set_option linter.hashCommand false in
#print axioms BitEpochCostClock.rough_success
set_option linter.hashCommand false in
#print axioms BitEpochCostClock.rough_work
