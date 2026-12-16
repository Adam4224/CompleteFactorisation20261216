module

public import BitYReconstructWordSupport
public import PublicSquareSeedCounter

@[expose] public section

/-! Read a fixed-width natural address as a signed binary coefficient
word in the order used by the public seed counter. -/
namespace BitYReconstruct
open BitXCode BitYCost
open PublicSquareSeedCounter (digits)

def digitLow (P : T) := T.branch P (signed 0) (.branch (.fst P) (signed 0) (signed 1))
def digitHalf (P : T) := T.branch P (natural 0) (.snd P)

theorem digit_low {P ρ : T} {x i : ℕ} (h : Within P ρ (num x) i) :
    Within (digitLow P) ρ (integer (x%2:ℕ)) (i+i+5) := by
  by_cases hx : x=0
  · subst x
    rw [num_zero] at h
    exact (Within.no h Within.literal).mono (by omega)
  · have pos : 0<x := Nat.pos_of_ne_zero hx
    rw [num_pos pos] at h
    have d := h.left
    by_cases s : x%2=1
    · rw [decide_eq_true s] at d
      rw [s]
      exact (Within.yes h (Within.yes d Within.literal)).mono (by omega)
    · rw [decide_eq_false s] at d
      rw [show x%2=0 by omega]
      exact (Within.yes h (Within.no d Within.literal)).mono (by omega)

theorem digit_half {P ρ : T} {x i : ℕ} (h : Within P ρ (num x) i) :
    Within (digitHalf P) ρ (num (x/2)) (i+i+2) := by
  by_cases hx : x=0
  · subst x
    rw [num_zero] at h
    exact (Within.no h Within.literal).mono (by omega)
  · rw [num_pos (Nat.pos_of_ne_zero hx)] at h
    exact (Within.yes h h.right).mono (by omega)

def digitsLoop : T :=
  let d := T.fst .arg
  let x := T.snd .arg
  .branch d (.literal .nil) (.mk (digitLow x) (.app .self (.mk (pred d) (digitHalf x))))

def digitsCode (D X : T) := T.app (.lam digitsLoop) (.mk D X)

theorem digits_loop_counted (d x B : ℕ) (bound : d.size≤B) (ρ : T) :
    Within digitsLoop (push (.pair (num d) (num x)) digitsLoop ρ) (wordTree (digits d x))
      (d*(15*B+45)+5) := by
  induction d generalizing x with
  | zero =>
    have h : Within digitsLoop (push (.pair (num 0) (num x)) digitsLoop ρ) (wordTree (digits 0 x)) 5 := by
      rw [num_zero]
      exact Within.no Within.arg.left Within.literal
    simpa only [Nat.zero_mul,Nat.zero_add] using h
  | succ d ih =>
    let e := push (.pair (num (d+1)) (num x)) digitsLoop ρ
    have w : Within (.fst .arg) e (num (d+1)) 3 := Within.arg.left
    have n : Within (.snd .arg) e (num x) 3 := Within.arg.right
    have minor : d.size≤B := (Nat.size_le_size (Nat.le_succ d)).trans bound
    have next := (pred_apply w).mono (show _≤3+15*B+6 by omega)
    rw [show d+1-1=d by omega] at next
    have half := digit_half n
    have loop := Within.app Within.self (Within.mk next half) (ih (x/2) minor)
    have out := Within.positive (a:=.literal .nil) w (Nat.zero_lt_succ d) (Within.mk (digit_low n) loop)
    refine out.mono ?_
    change _≤(d+1)*(15*B+45)+5
    rw [Nat.succ_mul d]
    omega

theorem digits_counted {D X ρ : T} {d x B i j : ℕ}
    (d' : Within D ρ (num d) i) (x' : Within X ρ (num x) j) (bound : d.size≤B) :
    Within (digitsCode D X) ρ (wordTree (digits d x)) (i+j+d*(15*B+45)+8) :=
  (Within.app Within.lam (Within.mk d' x') (digits_loop_counted d x B bound ρ)).mono (by omega)

end BitYReconstruct
