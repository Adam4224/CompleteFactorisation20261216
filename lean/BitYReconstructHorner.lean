module

public import BitYReconstructResidue
public import BitYReconstructWordSupport

@[expose] public section

/-! Modular Horner evaluation charges the signed cast separately
from the bounded modular operations. -/
namespace BitYReconstruct
open BitXCode BitYCost BitYPre
open LiteralPublicOrder (Word)
open BitPublicOrderClock (width)
open BitPublicLiftClock (divideTicks)
open BitPublicModularClock (unitTicks evaluateRun)

set_option maxRecDepth 21000
set_option maxHeartbeats 7200000

def hornerAfter : T :=
  let fields := T.snd (.snd .outer)
  let N := T.fst fields
  let A := T.fst (.snd fields)
  let m := T.snd (.snd fields)
  let a := T.fst (.fst .outer)
  let digit := residueInt N a
  let prod := timesMod N m (.fst .arg)
  let d := divDebit A a (.mk (.literal (.bit false)) N)
  let u := unitDebit A N
  .app (.lam billThree) (.mk (.mk (plusMod N digit prod) d) (.mk (.snd .arg) u))

def hornerLoop : T :=
  .branch .arg (.mk (.literal .nil) (suc (.fst (.snd .outer))))
    (.app (.lam hornerAfter) (.app .self (.snd .arg)))

def hornerCode (N A M P : T) := T.app (.mk (.literal hornerLoop) (.mk N (.mk A M))) P

def hornerEnv {n : ℕ} (A : ℕ) (m : ZMod n) (p : Word) :=
  push (wordTree p) hornerLoop (.pair (num n) (.pair (num A) (residue n m)))

def hornerLocal (B : ℕ) := 3*feeBook B+2000*B+1900
def hornerWork (B : ℕ) := hornerLocal B+100

theorem horner_after_counted {n : ℕ} (pos : 0<n) (A B : ℕ) (m : ZMod n) (a : ℤ) (p : Word)
    (fit : (evaluateRun A m (a::p)).2.size≤B) :
    Within hornerAfter (push (runTree (residue n) (evaluateRun A m p)) hornerAfter (hornerEnv A m (a::p)))
      (runTree (residue n) (evaluateRun A m (a::p)))
      (hornerLocal B*(divideTicks A a (n:ℤ)+unitTicks A n)) := by
  let tail := evaluateRun A m p
  let d := divideTicks A a (n:ℤ)
  let u := unitTicks A n
  let e := push (runTree (residue n) tail) hornerAfter (hornerEnv A m (a::p))
  have book {x : ℕ} (h : x≤tail.2+d+u) : x.size≤B := (Nat.size_le_size h).trans fit
  have hn : Within (.fst (.snd (.snd .outer))) e (num n) 6 := Within.outer.right.right.left
  have hA : Within (.fst (.snd (.snd (.snd .outer)))) e (num A) 7 := Within.outer.right.right.right.left
  have hm : Within (.snd (.snd (.snd (.snd .outer)))) e (residue n m) 7 := Within.outer.right.right.right.right
  have ha : Within (.fst (.fst .outer)) e (integer a) 5 := Within.outer.left.left
  have htail : Within (.fst .arg) e (residue n tail.1) 3 := Within.arg.left
  have btail : Within (.snd .arg) e (num tail.2) 3 := Within.arg.right
  have asNat : Within (.mk (.literal (.bit false)) (.fst (.snd (.snd .outer)))) e (integer (n:ℤ)) 8 :=
    Within.mk Within.literal hn
  have coeff := residue_int (A:=A) pos hn ha
  have product := mod_mul_counted pos hn hm htail
  have step := mod_add_counted pos hn coeff product
  have fieldFee := unit_debit hA hn (book (x:=u) (by omega))
  have coeffFee := div_debit hA ha asNat (book (x:=d) (by omega))
  have exactBill := bill_three (residue n ((a:ZMod n)+m*tail.1)) e (a:=tail.2) (b:=d) (c:=u)
    (book (by omega)) (book (by omega)) (book (by omega)) (book (by omega))
  have out := Within.app Within.lam (Within.mk (Within.mk step coeffFee)
    (Within.mk btail fieldFee)) exactBill
  have umin := unit_width A n
  change n.size+1≤u at umin
  have widths := divide_ticks_width A a (n:ℤ)
  change _≤d at widths
  have price : 2*residueBasicCost n.size≤50*u := by
    have w : 32*(n.size+1)^2≤u := by
      unfold u unitTicks
      gcongr
      omega
    unfold residueBasicCost
    omega
  have F : 0<d+u := by omega
  have bookfee := Nat.le_mul_of_pos_right (2*feeBook B+160*B+350) F
  have room : 156*d+126*u+(2*feeBook B+160*B+350)*(d+u)≤hornerLocal B*(d+u) := by
    have k : 156*d+126*u≤156*(d+u) := by omega
    apply (Nat.add_le_add_right k _).trans
    rw [←Nat.add_mul]
    apply Nat.mul_le_mul_right
    unfold hornerLocal
    omega
  refine out.mono ?_
  change 1 + ((6 + (6 + 6 + 5 + 20*d + 4) + (6 + 7 + 3 + residueBasicCost n.size + 24) +
    residueBasicCost n.size+24 + (7+5+5+8+8+136*(width a+width (n:ℤ))+feeBook B)+1) +
    (3+(7+6+6+76*n.size+feeBook B)+1)+1) + (160*B+80)+1 ≤ hornerLocal B*(d+u)
  omega

theorem horner_loop_counted {n : ℕ} (pos : 0<n) (A B : ℕ) (m : ZMod n) (p : Word)
    (fit : (evaluateRun A m p).2.size≤B) :
    Within hornerLoop (hornerEnv A m p) (runTree (residue n) (evaluateRun A m p))
      (hornerWork B*(evaluateRun A m p).2) := by
  induction p with
  | nil =>
    let env := hornerEnv A m []
    have a : Within (.fst (.snd .outer)) env (num A) 5 := Within.outer.right.left
    have zs : residue n (0:ZMod n)=.nil := by rw [residue_pos pos,ZMod.val_zero,num_zero]
    have hA := (Nat.size_le_size (Nat.le_succ A)).trans fit
    have h : Within hornerLoop env (.pair .nil (num (A+1))) (15*B+20) :=
      (Within.no Within.arg (Within.mk (Within.literal (y:=.nil)) (suc_small a hA))).mono (by omega)
    have hd : 15*B+20≤hornerWork B := by unfold hornerWork hornerLocal; omega
    have paid := hd.trans (Nat.le_mul_of_pos_right (hornerWork B) (show 0<A+1 by omega))
    change Within hornerLoop env (.pair (residue n (0:ZMod n)) (num (A+1))) (hornerWork B*(A+1))
    rw [zs]
    exact h.mono paid
  | cons a p ih =>
    let e := hornerEnv A m (a::p)
    let t := (evaluateRun A m p).2
    let d := divideTicks A a (n:ℤ)
    let u := unitTicks A n
    have outSize : t.size≤B :=
      (Nat.size_le_size (show t≤t+d+u by omega)).trans fit
    have tail : Within hornerLoop (hornerEnv A m p) (runTree (residue n) (evaluateRun A m p))
        (hornerWork B*t) := ih outSize
    have cur : Within (.snd .arg) e (wordTree p) 3 := Within.arg.right
    have step := horner_after_counted pos A B m a p fit
    change Within _ _ _ (hornerLocal B*(d+u)) at step
    have out := Within.yes (a:=.mk (.literal .nil) (suc (.fst (.snd .outer)))) Within.arg
      (Within.app Within.lam (Within.app Within.self cur tail) step)
    refine out.mono ?_
    change _≤hornerWork B*(t+d+u)
    rw [Nat.add_assoc t d u, Nat.mul_add (hornerWork B) t (d+u)]
    have hp : 0<d+u := by
      have h := unit_width A n
      change n.size+1≤u at h
      omega
    have space := Nat.le_mul_of_pos_right 100 hp
    have eq : hornerWork B*(d+u)=hornerLocal B*(d+u)+100*(d+u) := by
      simp only [hornerWork,Nat.add_mul]
    rw [eq]
    omega

theorem horner_counted {N M V P ρ : T} {n A B i j k l : ℕ} {m : ZMod n} {p : Word}
    (pos : 0<n) (nm : Within N ρ (num n) i) (a : Within M ρ (num A) j)
    (val : Within V ρ (residue n m) k) (h : Within P ρ (wordTree p) l)
    (fit : (evaluateRun A m p).2.size≤B) :
    Within (hornerCode N M V P) ρ (runTree (residue n) (evaluateRun A m p))
      (i+j+k+l+hornerWork B*(evaluateRun A m p).2+5) :=
  (Within.app (Within.mk Within.literal (Within.mk nm (Within.mk a val))) h
    (horner_loop_counted pos A B m p fit)).mono (by omega)

end BitYReconstruct

#print axioms BitYReconstruct.horner_counted
