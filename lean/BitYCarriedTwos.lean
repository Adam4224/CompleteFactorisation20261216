module

public import KalaiTonelli
public import BitYPrePrimitives
public import BitXData

@[expose] public section

/-! Peel low zero bits in the binary representation. There is one
recursive descent per removed digit and one binary successor per
return, independently of the numeric size of the odd quotient. -/
noncomputable section
namespace BitYCarried
open BitXCode BitYCost
open BitXCode (index)
open BitYPre (indexed add_apply le_apply lt_apply succ_apply)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2600000
variable {a b c d f x y z e g t u ρ : T} {i j k l n m q W : ℕ}

open KalaiTonelli (splitTwos)

def twosUpdate := T.mk (.app succCode (.fst .arg)) (.snd .arg)
def twosBody : T :=
  let done := T.mk (.literal (num 0)) .arg
  .branch .arg done (.branch (.fst .arg) (.app (.lam twosUpdate) (.app .self (.snd .arg))) done)
def twosCode := T.lam twosBody
def twosFee (w : ℕ) := 15*w*w+40*w+20

theorem twos_bound (n : ℕ) : (splitTwos n).1 ≤ n.size ∧ (splitTwos n).2 ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [splitTwos]
    split
    · rename_i h
      have b := ih (n/2) (Nat.div_lt_self h.1 (by decide))
      rw [BitYArithmetic.half_size h.1]
      exact ⟨Nat.succ_le_succ b.1,b.2.trans (Nat.div_le_self _ _)⟩
    · exact ⟨Nat.zero_le _,le_rfl⟩

theorem twos_body (n : ℕ) (ρ : T) :
    Within twosBody (.pair (num n) (.pair twosBody ρ))
      (.pair (num (splitTwos n).1) (num (splitTwos n).2)) (twosFee n.size) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have w := Within.arg (x:=num n) (f:=.pair twosBody ρ)
    by_cases h : 0<n
    · have digit : Within .arg (.pair (num n) (.pair twosBody ρ))
          (.pair (.bit (decide (n%2=1))) (num (n/2))) 2 := by
        rw [← num_pos h]
        exact w
      have test := digit.left
      by_cases odd : n%2=1
      · rw [splitTwos,dite_eq_right (by omega : ¬(0<n ∧ n%2=0))]
        rw [decide_eq_true odd] at test
        exact (Within.yes digit (.yes test (Within.literal.mk w))).mono (by unfold twosFee; omega)
      · have low : 0<n ∧ n%2=0 := by omega
        rw [splitTwos,dite_eq_left low]
        rw [decide_eq_false odd] at test
        have r := ih (n/2) (Nat.div_lt_self h (by decide))
        have s := Within.arg (x:=T.pair (num (splitTwos (n/2)).1) (num (splitTwos (n/2)).2))
          (f:=.pair twosUpdate (.pair (num n) (.pair twosBody ρ)))
        have b := succ_apply s.left
        refine (Within.yes digit (.no test (.app .lam (.app .self digit.right r)
          (b.mk s.right)))).mono ?_
        have small := (Nat.size_le.mpr (Nat.lt_two_pow_self (n:=(splitTwos (n/2)).1))).trans
          (twos_bound (n/2)).1
        rw [BitYArithmetic.half_size h]
        unfold twosFee
        nlinarith only [small,Nat.zero_le (n/2).size]
    · have z : n=0 := by omega
      subst n
      rw [splitTwos,dite_eq_right (by decide : ¬(0<0 ∧ 0%2=0))]
      rw [num_zero] at w
      exact (Within.no w (Within.literal.mk w)).mono (by unfold twosFee; omega)

theorem twos_counted (h : Within a ρ (num n) i) :
    Within (.app twosCode a) ρ (.pair (num (splitTwos n).1) (num (splitTwos n).2))
      (i+twosFee n.size+2) :=
  (Within.app .lam h (twos_body n ρ)).mono (by omega)

theorem twos_rule (ρ : T) :
    Realizes (Arrow RN (fun _ => RP RN RN)) splitTwos twosCode ρ := by
  apply Realizes.lam
  rintro n _ rfl
  exact ⟨_,(twos_body n ρ).value,_,_,rfl,rfl,rfl⟩

end BitYCarried
#print axioms BitYCarried.twos_rule
#print axioms BitYCarried.twos_counted
