module

public import BitEpochCostCutoff

@[expose] public section

/-! Supervisor charge, finite mixtures, and the exceptional preliminary path. -/
namespace BitEpochCostBudget
open FairStoppedSuffix FairStoppedSuffix.Reader
open scoped BigOperators

def allowance (clock widthPrice : ℕ) : ℕ := clock/(4*(widthPrice+1))

def charge (mount widthPrice paid : ℕ) : ℕ := mount+(widthPrice+1)*(paid+1)

theorem hard_cap (clock mount widthPrice paid : ℕ)
    (mountFits : 2*(mount+(widthPrice+1))≤clock)
    (bodyFits : paid≤allowance clock widthPrice) : charge mount widthPrice paid≤clock := by
  let D := widthPrice+1
  have body : 4*(D*paid)≤clock := by
    calc
      _ ≤ (4*D)*allowance clock widthPrice := by
        simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (4*D) bodyFits
      _ = (clock/(4*D))*(4*D) := Nat.mul_comm _ _
      _ ≤ clock := Nat.div_mul_le_self clock (4*D)
  change mount+D*(paid+1)≤clock
  rw [Nat.mul_succ]
  change 2*(mount+D)≤clock at mountFits
  omega

theorem uniform_linear (m : ℕ) (offset scale : ℝ) (f : List Bool→ℝ) :
    uniform m (fun w=>offset+scale*f w)=offset+scale*uniform m f := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih => simp only [uniform,ih]; ring

theorem uniform_mono (m : ℕ) (f g : List Bool→ℝ) (order : ∀w,f w≤g w) : uniform m f≤uniform m g := by
  induction m generalizing f g with
  | zero => exact order []
  | succ m ih =>
    exact div_le_div_of_nonneg_right
      (add_le_add (ih _ _ (fun w=>order (false::w))) (ih _ _ (fun w=>order (true::w)))) (by norm_num)

theorem uniform_add (m : ℕ) (f g : List Bool→ℝ) :
    uniform m (fun w=>f w+g w)=uniform m f+uniform m g := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih => simp only [uniform,ih]; ring

theorem mean_wrapper {σ α : Type*} (next : σ→BitEpochCostCutoff.Instruction σ α)
    (s : σ) (fuel f L wordLength mount widthPrice : ℕ) (room : f≤L)
    (cost : List Bool→ℝ)
    (priced : ∀w,cost w≤charge mount widthPrice (BitEpochCostCutoff.run next fuel f s w).paid) :
    uniform wordLength cost ≤ (mount:ℝ)+(widthPrice+1:ℝ)*
      (uniform wordLength (fun w=>((BitEpochCostCutoff.run next fuel L s w).paid:ℝ))+1) := by
  apply (uniform_mono _ cost _ priced).trans
  have more := (BitEpochCostCutoff.expected next fuel f L wordLength s room).1
  simp only [charge,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  rw [uniform_linear,uniform_add,uniform_const]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_left more 1) (by positivity)) _

def event (f : List Bool→Bool) (w : List Bool) : ℝ := if f w then 1 else 0

/-- Correlation between a preliminary false pass and the later work is unrestricted. -/
theorem false_pass (m : ℕ) (base clock : ℝ) (falsePass : List Bool→Bool) (cost : List Bool→ℝ)
    (hc : ∀w,cost w≤(if falsePass w then base+clock else base)) :
    uniform m cost≤base+clock*uniform m (event falsePass) := by
  calc
    _ ≤ uniform m (fun w=>base+clock*event falsePass w) := by
      apply uniform_mono
      intro w
      have pay := hc w
      cases h : falsePass w <;> simpa [event, h] using pay
    _ = _ := uniform_linear m base clock _

/-- Fold distinct stage charges on the same word. The underlying random variables
need no independence. Stage weights already include rejection and cleanup. -/
theorem add_stages {ι : Type*} (m : ℕ) (stages : Finset ι) (cost : ι→List Bool→ℝ)
    (upper : ι→ℝ) (bound : ∀i∈stages,uniform m (cost i)≤upper i) :
    uniform m (fun w=>∑i∈stages,cost i w)≤∑i∈stages,upper i := by
  classical
  induction stages using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,uniform_const,le_refl]
  | @insert i st hi ih =>
    simp only [Finset.sum_insert hi,uniform_add]
    exact add_le_add (bound i (Finset.mem_insert_self _ _))
      (ih (fun j hj=>bound j (Finset.mem_insert_of_mem hj)))

end BitEpochCostBudget

set_option linter.hashCommand false in
#print axioms BitEpochCostBudget.hard_cap
set_option linter.hashCommand false in
#print axioms BitEpochCostBudget.mean_wrapper
set_option linter.hashCommand false in
#print axioms BitEpochCostBudget.false_pass
