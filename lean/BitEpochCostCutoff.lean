module

public import FairStoppedSuffix

@[expose] public section

/-! Weighted bit allowances on a single reached fair execution. -/
namespace BitEpochCostCutoff
open FairStoppedSuffix FairStoppedSuffix.Reader

inductive Trace (α : Type*) where
  | stop (result : Option α)
  | act (extra : ℕ) (random : Bool) (rest : Trace α)

structure Bill (α : Type*) where
  paid : ℕ
  draws : ℕ
  result : Option α

def observe {α : Type*} : Trace α → ℕ → Bill α
  | .stop a, _ => ⟨0,0,a⟩
  | .act extra random rest, budget =>
    let price := extra+1
    if price≤budget then
      let next := observe rest (budget-price)
      ⟨price+next.paid,(if random then 1 else 0)+next.draws,next.result⟩
    else ⟨0,0,none⟩

theorem within {α : Type*} (t : Trace α) (budget : ℕ) :
    (observe t budget).draws≤(observe t budget).paid ∧ (observe t budget).paid≤budget := by
  induction t generalizing budget with
  | stop _a => simp only [observe,Nat.zero_le,and_self]
  | act extra random rest ih =>
    by_cases paid : extra+1≤budget
    · have next := ih (budget-(extra+1))
      have debit : (if random then 1 else 0)≤extra+1 := by cases random <;> simp
      refine ⟨?_,?_⟩
      · simpa only [observe,if_pos paid] using Nat.add_le_add debit next.1
      · simp only [observe,if_pos paid]
        omega
    · simp only [observe,if_neg paid,Nat.zero_le,and_self]

theorem same_prefix {α : Type*} (t : Trace α) {small large : ℕ} (room : small≤large) :
    (observe t small).paid≤(observe t large).paid ∧
    (observe t small).result=(if (observe t large).paid≤small then (observe t large).result else none) := by
  induction t generalizing small large with
  | stop a => simp only [observe,Nat.zero_le,if_true,and_self]
  | act extra random rest ih =>
    let w := extra+1
    by_cases admit : w≤small
    · have wide : w≤large := admit.trans room
      have sub : small-w≤large-w := Nat.sub_le_sub_right room w
      have cmp := ih sub
      simp only [observe,show extra+1=w from rfl,if_pos admit,if_pos wide]
      refine ⟨Nat.add_le_add_left cmp.1 w,?_⟩
      have same : w+(observe rest (large-w)).paid≤small ↔
          (observe rest (large-w)).paid≤small-w := by omega
      by_cases tailFits : (observe rest (large-w)).paid≤small-w
      · rw [if_pos (same.mpr tailFits)]
        exact cmp.2.trans (if_pos tailFits)
      · rw [if_neg (fun h => tailFits (same.mp h))]
        exact cmp.2.trans (if_neg tailFits)
    · by_cases wide : w≤large
      · have no : ¬w+(observe rest (large-w)).paid≤small := by omega
        simp only [observe,show extra+1=w from rfl,if_neg admit,if_pos wide,if_neg no,Nat.zero_le,and_self]
      · simp only [observe,show extra+1=w from rfl,if_neg admit,if_neg wide,Nat.zero_le,if_true,and_self]

inductive Instruction (σ α : Type*) where
  | halt (result : Option α)
  | work (extra : ℕ) (state : σ)
  | fair (extra : ℕ) (zero one : σ)

/-- The finite proof trace obtained from one word. It records the body even
where a smaller supervisor allowance would have stopped it. -/
def trace {σ α : Type*} (next : σ→Instruction σ α) : ℕ→σ→List Bool→Trace α
  | 0,s,_ => match next s with
    | .halt a => .stop a
    | _ => .stop none
  | fuel+1,s,tape => match next s with
    | .halt a => .stop a
    | .work extra t => .act extra false (trace next fuel t tape)
    | .fair extra l r => match tape with
      | [] => .stop none
      | b::tail => .act extra true (trace next fuel (if b then r else l) tail)

/-- The instruction interpreter checks affordability before a possible draw. -/
def run {σ α : Type*} (next : σ→Instruction σ α) : ℕ→ℕ→σ→List Bool→Bill α
  | 0,_,s,_ => match next s with
    | .halt a => ⟨0,0,a⟩
    | _ => ⟨0,0,none⟩
  | fuel+1,budget,s,tape => match next s with
    | .halt a => ⟨0,0,a⟩
    | .work extra t =>
      if extra+1≤budget then
        let z := run next fuel (budget-(extra+1)) t tape
        ⟨extra+1+z.paid,z.draws,z.result⟩
      else ⟨0,0,none⟩
    | .fair extra l r =>
      if extra+1≤budget then match tape with
        | [] => ⟨0,0,none⟩
        | b::tail =>
          let z := run next fuel (budget-(extra+1)) (if b then r else l) tail
          ⟨extra+1+z.paid,1+z.draws,z.result⟩
      else ⟨0,0,none⟩

theorem run_trace {σ α : Type*} (next : σ→Instruction σ α) (fuel budget : ℕ)
    (s : σ) (tape : List Bool) : run next fuel budget s tape = observe (trace next fuel s tape) budget := by
  induction fuel generalizing budget s tape with
  | zero => cases h : next s <;> simp only [run,trace,h,observe]
  | succ fuel ih =>
    cases h : next s with
    | halt a => simp only [run,trace,h,observe]
    | work extra t => simp only [run,trace,h,observe,Bool.false_eq_true,ite_false,Nat.zero_add,ih]
    | fair extra l r =>
      cases tape with
      | nil => by_cases room : extra+1≤budget <;> simp only [run,trace,h,room,if_true,if_false,observe]
      | cons b tail => simp only [run,trace,h,observe,if_true,ih]

def score {α : Type*} (a : Option α) : ℝ := if a.isSome then 1 else 0

private theorem loss {α : Type*} (t : Trace α) {f L : ℕ} (room : f≤L) :
    ((f:ℝ)+1)*(score (observe t L).result-score (observe t f).result) ≤ (observe t L).paid := by
  have e := (same_prefix t room).2
  by_cases pay : (observe t L).paid≤f
  · rw [if_pos pay] at e
    rw [e,sub_self,mul_zero]
    positivity
  · rw [if_neg pay] at e
    rw [e]
    have debit : (f:ℝ)+1≤(observe t L).paid := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_not_ge pay)
    cases h : (observe t L).result with
    | none => simp only [score,h,Option.isSome_none,Bool.false_eq_true,if_false,sub_self,mul_zero,Nat.cast_nonneg]
    | some a => simpa only [score,h,Option.isSome_some,if_true,Option.isSome_none,Bool.false_eq_true,
        if_false,sub_zero,mul_one] using debit

private theorem uniform_mono (n : ℕ) (f g : List Bool→ℝ) (h : ∀w,f w≤g w) :
    uniform n f≤uniform n g := by
  induction n generalizing f g with
  | zero => exact h []
  | succ n ih =>
    exact div_le_div_of_nonneg_right
      (add_le_add (ih _ _ (fun w => h (false::w))) (ih _ _ (fun w => h (true::w)))) (by norm_num)

private theorem uniform_difference (n : ℕ) (c : ℝ) (f g : List Bool→ℝ) :
    uniform n (fun w => c*(f w-g w)) = c*(uniform n f-uniform n g) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [uniform,ih]
    ring

/-- Same-fair-word deadline law for the positive bit-price interpreter. -/
theorem expected {σ α : Type*} (next : σ→Instruction σ α) (fuel f L wordLength : ℕ)
    (s : σ) (room : f≤L) :
    let cost := fun limit => uniform wordLength (fun w => ((run next fuel limit s w).paid:ℝ))
    let success := fun limit => uniform wordLength (fun w => score (run next fuel limit s w).result)
    cost f≤cost L ∧ ((f:ℝ)+1)*(success L-success f)≤cost L := by
  dsimp only
  constructor
  · apply uniform_mono
    intro w
    simp only [run_trace]
    exact Nat.cast_le.mpr (same_prefix (trace next fuel s w) room).1
  · rw [←uniform_difference]
    apply uniform_mono
    intro w
    simpa only [run_trace] using loss (trace next fuel s w) room

end BitEpochCostCutoff

set_option linter.hashCommand false in
#print axioms BitEpochCostCutoff.expected
