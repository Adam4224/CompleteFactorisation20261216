module

public import BitYTree
public import BitPublicAttempt

@[expose] public section

/-! The public guard, computed uniformly for every k and N. -/
namespace BitYSeed
open BitXCode BitYFeasible BitSeedSelection.IntegerSchedule BitYCost
set_option maxHeartbeats 3200000
variable {S : Type} {e : S → T} {w n k : S → ℕ}

theorem boolean {b : S → Bool} (h : Num e w (fun s => if b s then 1 else 0)) :
    Fast e w (fun s => .bit (b s)) := by
  obtain ⟨p,_,small,ev⟩ := h.fast
  refine ⟨.branch p (.literal (.bit false)) (.literal (.bit true)),_,small.add (.const 2),?_⟩
  intro s c
  have a := ev s c
  dsimp only
  cases v : b s
  · simp only [v,Bool.false_eq_true,ite_false] at a
    exact Within.no a .literal
  · simp only [v,ite_true] at a
    exact Within.positive a Nat.zero_lt_one .literal

theorem guardEq (k N : ℕ) : BitPublicAttempt.guard k N = true ↔
    1 ≤ N - 2*(N/2) ∧ 64 ≤ N.size ∧ 4 ≤ mainHeight N ∧ 4 ≤ auxiliaryHeight k N ∧
      mainWidth N ≤ 2^(2*N.size) ∧ auxiliaryWidth N ≤ 2^(2*N.size) := by
  have p : 1 ≤ N - 2*(N/2) ↔ N%2=1 := by omega
  simp only [BitPublicAttempt.guard,BitPublicAttempt.numericGuard,p]
  split <;> simp only [decide_eq_true_eq,Bool.false_eq_true]
  tauto

theorem guardFast (hk : Bounded e w k) (hn : Num e w n) :
    Fast e w (fun s => .bit (BitPublicAttempt.guard (k s) (n s))) := by
  have upper := (Bounded.mul (.const 2) ⟨hn.size,hn.width⟩).power
  have parity := hn.sub ((Num.const 2).mul (hn.div (.const 2)))
  have last := (auxWidth hn).branch upper (.const 1) (.const 0)
  have prev := (width hn).branch upper last (.const 0)
  have second := (Num.const 4).branch (auxSize hk.num hk.small hn) prev (.const 0)
  have first := (Num.const 4).branch (mainSize hn) second (.const 0)
  have large := (Num.const 64).branch hn.size first (.const 0)
  apply boolean
  apply ((Num.const 1).branch parity large (.const 0)).eq
  intro s
  simp only [guardEq,ite_and]

end BitYSeed
set_option linter.hashCommand false in
#print axioms BitYSeed.guardFast
