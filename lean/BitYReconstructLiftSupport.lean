module

public import BitYReconstructSequence
public import BitYReconstructWordSupport

@[expose] public section

/-! Small structural operations used by the public lift. A modulus
state is represented in the same shape as the source triple. -/
namespace BitYReconstruct
open BitXCode BitYCost
open BitPublicLiftClock (State)
open BitPublicOrderClock (width signedProduct mulTicks)
open LiteralPublicOrder (Word initial)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

def stateTree (s : State) : T :=
  .pair (integer s.1) (.pair (wordTree s.2.1) (wordTree s.2.2))

def initLoop : T :=
  let d := T.fst .arg
  let a := T.snd .arg
  .branch d (.literal .nil) (.mk a (copiesCode (pred d) (signed 0)))

def initialCode (D A : T) : T := .app (.lam initLoop) (.mk D A)

theorem initial_counted {D A ρ : T} {d B i j : ℕ} {a : ℤ}
    (len : Within D ρ (num d) i) (ha : Within A ρ (integer a) j) (fit : d.size≤B) :
    Within (initialCode D A) ρ (wordTree (initial d a)) (i+j+(d+1)*(30*B+50)) := by
  let e := push (.pair (num d) (integer a)) initLoop ρ
  have d' : Within (.fst .arg) e (num d) 3 := Within.arg.left
  have a' : Within (.snd .arg) e (integer a) 3 := Within.arg.right
  cases d with
  | zero =>
    have zero : Within (.fst .arg) e .nil 3 := by simpa only [num_zero] using d'
    exact (Within.app Within.lam (Within.mk len ha) (Within.no zero Within.literal)).mono
      (by omega)
  | succ d =>
    have small : d.size≤B := (Nat.size_le_size (Nat.le_succ d)).trans fit
    have r := pred_apply d'
    rw [show d+1-1=d by omega] at r
    have zero := copies_counted integer 0 r (Within.literal (y:=integer 0)) small
    have hd := Within.positive (a:=.literal .nil) d' (Nat.zero_lt_succ d) (Within.mk a' zero)
    refine (Within.app Within.lam (Within.mk len ha) hd).mono ?_
    have term : d*(15*B+22)≤d*(30*B+50) := Nat.mul_le_mul_left d (by omega)
    change _ ≤ i+j+(d+1+1)*(30*B+50)
    rw [show (d+1+1)*(30*B+50)=d*(30*B+50)+2*(30*B+50) by ring]
    omega

def dimensionFee (A d : ℕ) := 16*(A+1)*(d+1)
def dimensionDebit (M D : T) := times (times (natural 16) (suc M)) (suc D)

theorem dimension_counted {M D ρ : T} {A d B i j : ℕ}
    (m : Within M ρ (num A) i) (r : Within D ρ (num d) j) (fit : (dimensionFee A d).size≤B) :
    Within (dimensionDebit M D) ρ (num (dimensionFee A d)) (i+j+feeBook B) := by
  let base := 16*(A+1)
  have ba : base ≤ dimensionFee A d := Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ d)
  have da : d+1 ≤ dimensionFee A d := Nat.le_mul_of_pos_left _ (by positivity)
  have ha : A+1≤base := Nat.le_mul_of_pos_left _ (by decide)
  have six : 16≤base := Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ A)
  have small {r : ℕ} (h : r≤dimensionFee A d) : r.size≤B := (Nat.size_le_size h).trans fit
  have h := times_small (Within.literal (y := num 16)) (suc_small m (small (by omega)))
    (small (six.trans ba)) (small (ha.trans ba))
  exact (times_small h (suc_small r (small (by omega))) (small ba) (small da)).mono
    (by unfold feeBook; nlinarith)

def initialDebitLoop (a : ℤ) : T :=
  .mk (initialCode (.fst .arg) (signed a)) (dimensionDebit (.snd .arg) (.fst .arg))

def initialDebit (M L : T) (a : ℤ) : T := .app (.lam (initialDebitLoop a)) (.mk (measureWord L) M)

theorem dimension_length (A d : ℕ) : d+1≤dimensionFee A d :=
  Nat.le_mul_of_pos_left _ (show 0<16*(A+1) by positivity)

theorem initial_debit_counted {M L ρ : T} {A B i j : ℕ} {low : Word} (a : ℤ)
    (m : Within M ρ (num A) i) (lo : Within L ρ (wordTree low) j)
    (fit : (dimensionFee A low.length).size≤B) :
    Within (initialDebit M L a) ρ
      (runTree wordTree (initial low.length a,dimensionFee A low.length))
      (i+j+feeBook B*dimensionFee A low.length) := by
  let d := low.length
  let price := dimensionFee A d
  have len : d+1≤price := dimension_length A d
  have small : d.size≤B := (Nat.size_le_size ((Nat.le_succ _).trans len)).trans fit
  let e := push (.pair (num d) (num A)) (initialDebitLoop a) ρ
  have D : Within (.fst .arg) e (num d) 3 := Within.arg.left
  have B' : Within (.snd .arg) e (num A) 3 := Within.arg.right
  have parsed := word_length lo small
  have created := initial_counted D (Within.literal (y:=integer a)) small
  have fee := dimension_counted B' D fit
  have all := Within.app Within.lam (Within.mk parsed m) (Within.mk created fee)
  have pos : 0<price := by omega
  have l : d≤price := by omega
  have z := Nat.mul_le_mul_right (15*B+18) l
  have c := Nat.mul_le_mul_right (30*B+50) len
  have room : (15*B+18)*price+(30*B+50)*price+feeBook B+23≤feeBook B*price := by
    have pos16 : 16≤price := by
      unfold price dimensionFee
      exact (Nat.le_mul_of_pos_right 16 (Nat.zero_lt_succ A)).trans (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ d))
    let room := 500*(B+1)^2
    have room1 : feeBook B+23 ≤ room*price := by
      apply le_trans _ (Nat.mul_le_mul_left room pos16)
      unfold room feeBook
      nlinarith
    have room2 : 15*B+18+(30*B+50)+room≤feeBook B := by
      unfold room feeBook
      nlinarith
    calc
      _ ≤ (15*B+18)*price+(30*B+50)*price+room*price := by omega
      _ = _ := by simp only [Nat.add_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ room2
  refine all.mono ?_
  change 1 + (j+d*(15*B+18)+6+i+1) + (3+1+(d+1)*(30*B+50)+(3+3+feeBook B)+1) + 1
    ≤ i+j+feeBook B*price
  rw [Nat.mul_comm price (15*B+18)] at z
  rw [Nat.mul_comm price (30*B+50)] at c
  omega

def mulIntPaid (M X Y : T) : T := .mk (mulInt X Y) (mulDebit M X Y)

theorem mul_int_paid {M X Y ρ : T} {A B i j k : ℕ} {a b : ℤ} (m : Within M ρ (num A) i)
    (x : Within X ρ (integer a) j) (y : Within Y ρ (integer b) k) (fit : (mulTicks A a b).size≤B) :
    Within (mulIntPaid M X Y) ρ (runTree integer (signedProduct a b,mulTicks A a b))
      (i+j+j+k+k+(feeBook B+100)*mulTicks A a b+1) := by
  have times := signed_mul x y
  have debit := mul_debit m x y fit
  have w : width a+width b≤mulTicks A a b := by
    have u : width a+width b+1≤(width a+1)*(width b+1) := by nlinarith
    unfold mulTicks
    rw [Nat.mul_assoc]
    exact (Nat.le_succ _).trans (u.trans (Nat.le_mul_of_pos_left _ (by positivity)))
  have big := int_mul_fee A a b
  have room := Nat.le_mul_of_pos_right (feeBook B) (show 0<mulTicks A a b by unfold mulTicks; positivity)
  refine (Within.mk times debit).mono ?_
  rw [Nat.add_mul]
  omega

end BitYReconstruct
