module

public import BitXCodeNatCompare

@[expose] public section

/-! Canonical left shifts and truncated subtraction. A single comparison
rules out underflow. Every suffix passed to the recursive subtraction
then satisfies the same nonnegative-difference invariant. -/
namespace BitXCode
set_option autoImplicit false
set_option maxRecDepth 6000

def doubleCode : T := .lam (.branch .arg (.literal .nil) (.mk (.literal .nil) .arg))

theorem double_eval {x ρ : T} {m : ℕ} (h : Eval x ρ (num m)) :
    Eval (.app doubleCode x) ρ (num (2*m)) := by
  refine .app .lam h ?_
  by_cases eq : m=0
  · subst m
    rw [Nat.mul_zero,num_zero]
    exact .no .arg .literal
  · rw [num_even m (by omega)]
    exact Eval.positive .arg (by omega) (.mk .literal .arg)

def withDigit (x digit : T) : T :=
  .branch digit (.app doubleCode x) (.mk (.literal (.bit true)) x)

theorem withDigit_eval {x digit ρ : T} {m : ℕ} {b : Bool}
    (h : Eval x ρ (num m)) (bit : Eval digit ρ (.bit b)) :
    Eval (withDigit x digit) ρ (num (2*m+b.toNat)) := by
  cases b with
  | false => exact .no bit (double_eval h)
  | true =>
    rw [Bool.toNat_true,num_odd]
    exact .yes bit (.mk .literal h)

theorem withLow_eval {x y ρ : T} {m n : ℕ} (a : Eval x ρ (num m)) (b : Eval y ρ (num n)) :
    Eval (withDigit x (.fst y)) ρ (num (2*m+n%2)) := by
  have eq : (decide (n%2=1)).toNat=n%2 := by
    by_cases e : n%2=1
    · rw [e]; rfl
    · rw [show n%2=0 by omega]; rfl
  exact eq ▸ withDigit_eval a b.low

def subLoop : T :=
  let x := T.fst .arg
  let y := T.snd .arg
  let high := T.app .self (.mk (.snd x) (.snd y))
  let dbl := T.app doubleCode high
  .branch y x (.branch (.fst x)
    (.branch (.fst y) dbl (.app predCode dbl))
    (.branch (.fst y) (.mk (.literal (.bit true)) high) dbl))

theorem sub_loop (ρ : T) (m n : ℕ) (le : n≤m) :
    Eval subLoop (Frame subLoop ρ m n) (num (m-n)) := by
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    by_cases hz : n=0
    · subst n
      exact .no (Eval.zero .second) .first
    refine Eval.positive .second (by omega) ?_
    have high : Eval (.app .self (.mk (.snd (.fst .arg)) (.snd (.snd .arg))))
        (Frame subLoop ρ m n) (num (m/2-n/2)) :=
      .app .self (.mk (Eval.half .first) (Eval.half .second))
        (ih (n/2) (by omega) (m/2) (by omega))
    by_cases a : m%2=1
    · refine .yes (Eval.odd .first a) ?_
      by_cases b : n%2=1
      · rw [show m-n=2*(m/2-n/2) by omega]
        exact .yes (Eval.odd .second b) (double_eval high)
      · rw [show m-n=2*(m/2-n/2)+1 by omega,num_odd]
        exact .no (Eval.even .second b) (.mk .literal high)
    · refine .no (Eval.even .first a) ?_
      by_cases b : n%2=1
      · rw [show m-n=2*(m/2-n/2)-1 by omega]
        exact .yes (Eval.odd .second b) (pred_eval (double_eval high))
      · rw [show m-n=2*(m/2-n/2) by omega]
        exact .no (Eval.even .second b) (double_eval high)

def subBody : T :=
  .branch (.app (.app ltCode (.fst .arg)) (.snd .arg))
    (.app (.lam subLoop) .arg) (.literal .nil)

def subCode := binary subBody

theorem sub_body (ρ : T) (m n : ℕ) :
    Eval subBody (Frame subBody ρ m n) (num (m-n)) := by
  have lt := lt_eval (Eval.first (body:=subBody) (ρ:=ρ) (m:=m) (n:=n)) .second
  by_cases h : m<n
  · rw [decide_eq_true h] at lt
    rw [Nat.sub_eq_zero_of_le h.le,num_zero]
    exact .yes lt .literal
  · rw [decide_eq_false h] at lt
    exact .no lt (.app .lam .arg (sub_loop _ m n (by omega)))

theorem sub_eval {x y ρ : T} {m n : ℕ} (a : Eval x ρ (num m)) (b : Eval y ρ (num n)) :
    Eval (.app (.app subCode x) y) ρ (num (m-n)) :=
  binary_eval (fun cap => sub_body cap m n) a b

theorem nat_sub (ρ : T) : Realizes RN₂ Nat.sub subCode ρ := binary_nat sub_body ρ

end BitXCode
set_option linter.hashCommand false in
#print axioms BitXCode.nat_sub
