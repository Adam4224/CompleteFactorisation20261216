module

public import BitEpochCostExpansion
public import FairCursorLaw

@[expose] public section

/-! Astra 6.2. A paid cutoff removes exactly the successful paths which
exceed its allowance. The reference run and the charged attempt have the
same coin law. -/
noncomputable section
namespace BitTimedAttempt

open FairStoppedSuffix FairStoppedSuffix.Reader
open BitEpochCostBudget BitEpochCostClock BitEpochCostExpansion
open BitEpochCostCutoff (Bill run trace run_trace same_prefix)
set_option maxHeartbeats 2400000

variable {σ α : Type*}
variable (next : σ→BitEpochCostCutoff.Instruction σ α)

def hit (result : Option α) : ℝ := if result.isSome then 1 else 0

def lateScore (fuel f L : ℕ) (s : σ) (w : List Bool) : ℝ :=
  let bill := run next fuel L s w
  if bill.paid≤f then 0 else hit bill.result

def lateMass (fuel words f L : ℕ) (s : σ) : ℝ :=
  uniform words (lateScore next fuel f L s)

theorem first_result (fuel f L : ℕ) (s : σ) (w : List Bool) (room : f≤L) :
    (run next fuel f s w).result =
      if (run next fuel L s w).paid≤f then (run next fuel L s w).result else none := by
  simpa only [run_trace] using (same_prefix (trace next fuel s w) room).2

theorem split_word (fuel f L : ℕ) (s : σ) (w : List Bool) (room : f≤L) :
    hit (run next fuel L s w).result =
      hit (run next fuel f s w).result + lateScore next fuel f L s w := by
  have result := first_result next fuel f L s w room
  by_cases fits : (run next fuel L s w).paid≤f
  · simp only [if_pos fits] at result
    simp only [lateScore,if_pos fits,result,add_zero]
  · simp only [if_neg fits] at result
    simp only [lateScore,if_neg fits,result,hit,Option.isSome_none,Bool.false_eq_true,if_false,zero_add]

theorem exact_loss (fuel words f L : ℕ) (s : σ) (room : f≤L) :
    success next s fuel words L - lateMass next fuel words f L s = success next s fuel words f := by
  have split : success next s fuel words L =
      success next s fuel words f + lateMass next fuel words f L s := by
    change uniform words (fun w=>hit (run next fuel L s w).result)=
      uniform words (fun w=>hit (run next fuel f s w).result)+uniform words (lateScore next fuel f L s)
    rw [←uniform_add]
    exact congrArg (uniform words) (funext (fun w=>split_word next fuel f L s w room))
  linarith only [split]

theorem charged_exact_loss (fuel words f L mount widthPrice : ℕ) (s : σ)
    (room : f≤L) (enough : fuel≤words) :
    success next s fuel words L - lateMass next fuel words f L s =
      1-(chargedEpoch next fuel f mount widthPrice s).fail :=
  (exact_loss next fuel words f L s room).trans (charge_law next fuel f mount widthPrice words s enough).2.symm

/-- Weight by cost on successes only. Work on reference failures has no
effect on the tail of successful runs. -/
def successfulWork (fuel words L : ℕ) (s : σ) : ℝ :=
  uniform words (fun w=>let bill:=run next fuel L s w; (bill.paid:ℝ)*hit bill.result)

theorem successful_debit (fuel words f L : ℕ) (s : σ) :
    ((f:ℝ)+1)*lateMass next fuel words f L s ≤ successfulWork next fuel words L s := by
  unfold lateMass successfulWork
  have scale := uniform_linear words 0 ((f:ℝ)+1) (lateScore next fuel f L s)
  rw [zero_add] at scale
  rw [←scale]
  simp only [zero_add]
  apply BitEpochCostBudget.uniform_mono
  intro w
  by_cases fits : (run next fuel L s w).paid≤f
  · simp only [lateScore,if_pos fits,mul_zero]
    apply mul_nonneg (Nat.cast_nonneg _)
    unfold hit
    split <;> norm_num
  · have step : (f:ℝ)+1≤((run next fuel L s w).paid:ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_not_ge fits)
    simp only [lateScore,if_neg fits]
    apply mul_le_mul_of_nonneg_right step
    unfold hit
    split <;> norm_num

/-- An instruction has price at least one, so any fuel at least equal to
the allowance is sufficient, including the final zero-cost halt check. -/
theorem fuel_eq (fuel shorter budget : ℕ) (s : σ) (w : List Bool)
    (left : budget≤fuel) (right : budget≤shorter) :
    run next fuel budget s w = run next shorter budget s w := by
  induction fuel generalizing shorter budget s w with
  | zero =>
    have atZero : budget=0 := by omega
    subst budget
    cases shorter with
    | zero => rfl
    | succ n => cases h : next s <;> simp [run,h]
  | succ n ih =>
    cases shorter with
    | zero =>
      have atZero : budget=0 := by omega
      subst budget
      cases h : next s <;> simp [run,h]
    | succ m =>
      cases h : next s with
      | halt a => simp only [run,h]
      | work x t =>
        by_cases fits : x+1≤budget
        · have recur := ih m (budget-(x+1)) t w (by omega) (by omega)
          simp only [run,h,if_pos fits,recur]
        · simp only [run,h,if_neg fits]
      | fair x l r =>
        by_cases fits : x+1≤budget
        · cases w with
          | nil => simp only [run,h,if_pos fits]
          | cons b tail =>
            have recur := ih m (budget-(x+1)) (if b then r else l) tail (by omega) (by omega)
            simp only [run,h,if_pos fits,recur]
        · simp only [run,h,if_neg fits]

/-- A full affordable prefix gives the complete bill even on a longer
word. No new coin can be reached through the appended portion. -/
theorem append_word (fuel budget : ℕ) (s : σ) (w tail : List Bool)
    (enough : budget≤w.length) : run next fuel budget s (w++tail) = run next fuel budget s w := by
  induction fuel generalizing budget s w with
  | zero => rfl
  | succ n ih =>
    cases h : next s with
    | halt a => simp only [run,h]
    | work x t =>
      by_cases fits : x+1≤budget
      · have recur := ih (budget-(x+1)) t w (by omega)
        simp only [run,h,if_pos fits,recur]
      · simp only [run,h,if_neg fits]
    | fair x l r =>
      by_cases fits : x+1≤budget
      · cases w with
        | nil => simp only [List.length_nil] at enough; omega
        | cons b w =>
          have recur := ih (budget-(x+1)) (if b then r else l) w (by
            simp only [List.length_cons] at enough
            omega)
          simp only [run,h,List.cons_append,if_pos fits,recur]
      · simp only [run,h,if_neg fits]

theorem take_word (fuel budget words : ℕ) (s : σ) (w : List Bool)
    (cap : budget≤words) (enough : words≤w.length) :
    run next fuel budget s w = run next fuel budget s (w.take words) := by
  have bounded : budget≤(w.take words).length := by
    simpa only [List.length_take,Nat.min_eq_left enough] using cap
  simpa only [List.take_append_drop] using append_word next fuel budget s (w.take words) (w.drop words) bounded

theorem uniform_saturation (fuel budget words extra : ℕ) (s : σ) (cap : budget≤words)
    (pay : Bill α→ℝ) :
    uniform (extra+words) (fun w=>pay (run next fuel budget s w)) =
      uniform words (fun w=>pay (run next fuel budget s w)) := by
  rw [←uniform_take words extra (fun w=>pay (run next fuel budget s w))]
  apply le_antisymm <;> apply FairCursorLaw.uniform_mono <;> intro w hw
  all_goals
    have same := take_word next fuel budget words s w cap (by omega)
    rw [same]

theorem charged_fuel_eq (fuel shorter f mount widthPrice : ℕ) (s : σ)
    (left : f≤fuel) (right : f≤shorter) :
    let old := chargedEpoch next fuel f mount widthPrice s
    let new := chargedEpoch next shorter f mount widthPrice s
    old.ticks=new.ticks ∧ old.fail=new.fail := by
  let words := max fuel shorter
  have longerLaw := charge_law next fuel f mount widthPrice words s (le_max_left _ _)
  have shorterLaw := charge_law next shorter f mount widthPrice words s (le_max_right _ _)
  have agree (pay : Bill α→ℝ) :
      uniform words (fun w=>pay (run next fuel f s w)) =
        uniform words (fun w=>pay (run next shorter f s w)) :=
    congrArg (uniform words) (funext (fun w=>congrArg pay (fuel_eq next fuel shorter f s w left right)))
  have work : expectedWork next s fuel words f = expectedWork next s shorter words f :=
    agree (fun bill=>(bill.paid:ℝ))
  have mass : success next s fuel words f = success next s shorter words f :=
    agree (fun bill=>hit bill.result)
  dsimp only
  constructor
  · rw [longerLaw.1,shorterLaw.1,work]
  · linarith only [longerLaw.2,shorterLaw.2,mass]

/-- An unspecified padding length in a reference theorem causes no loss
if all sufficiently long words agree with a charged long-horizon run. -/
theorem from_padded (f L mount widthPrice : ℕ) (s : σ) {mass loss : ℝ}
    (room : f≤L) (score : List Bool→ℝ)
    (reference : ∃B : ℕ, ∀words : ℕ, B≤words → mass≤uniform words score)
    (agrees : ∃B : ℕ, ∀w : List Bool,B≤w.length → score w≤hit (run next L L s w).result)
    (debit : lateMass next L L f L s≤loss) :
    mass-loss≤1-(chargedEpoch next f f mount widthPrice s).fail := by
  obtain ⟨B,lower⟩ := reference
  obtain ⟨C,agree⟩ := agrees
  have raw : mass≤success next s L L L := calc
    _ ≤ uniform ((B+C)+L) score := lower _ (by omega)
    _ ≤ uniform ((B+C)+L) (fun w=>hit (run next L L s w).result) :=
      FairCursorLaw.uniform_mono _ _ _ (fun w len=>agree w (by omega))
    _ = _ := uniform_saturation next L L L (B+C) s le_rfl (fun bill=>hit bill.result)
  rw [←(charged_fuel_eq next L f f mount widthPrice s room le_rfl).2,
    ←charged_exact_loss next L L f L mount widthPrice s room le_rfl]
  linarith only [raw,debit]

end BitTimedAttempt

set_option linter.hashCommand false in
#print axioms BitTimedAttempt.charged_exact_loss
set_option linter.hashCommand false in
#print axioms BitTimedAttempt.successful_debit
set_option linter.hashCommand false in
#print axioms BitTimedAttempt.fuel_eq
set_option linter.hashCommand false in
#print axioms BitTimedAttempt.charged_fuel_eq
set_option linter.hashCommand false in
#print axioms BitTimedAttempt.from_padded
