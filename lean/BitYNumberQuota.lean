module

public import BitYNumberLevel

@[expose] public section

noncomputable section
namespace BitYNumber
open BitXCode BitYFeasible BitYSeed
open BitPrivateNumberSchedule (baseBits baseRat high proposed step level width rational inverse)
open BitSeedSelection.IntegerSchedule (mainTime mainTop mainDegree mainHeight ceilSqrt)
open BitPrivateNumberSchedule (reserve interior)
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
variable {S : Type} {e : S → T} {w n k d j : S → ℕ}
open FifthPrintedRawQuota (repeats theta delta internalLoss sourceLoss)
open LateInternalCounterQuotas (rawHi rawLo algHi algLo)
open FifthPrintedStoppedSource (rawFromInverse)
open BitPrivateNumberSchedule (frame schedule)

theorem room (hn : Num e w n) (hd : Bounded e w d) :
    Fast e w (fun s => T.bit (high (n s) (d s))) := by
  have a := (root (main hn)).mul (time hn).num
  obtain ⟨p,_,hp,h⟩ := a.fast
  obtain ⟨q,_,hq,l⟩ := hd.num.fast
  have fee := ((hp.add hq).add ((Small.const 38).mul a.width)).add (.const 37)
  refine ⟨.app (.app ltCode p) q,_,fee,?_⟩
  intro s c
  obtain ⟨_,le,ha⟩ := h s c
  obtain ⟨_,lt,hb⟩ := l s c
  exact BitYCost.Within.mono (BitYArithmetic.lt_counted ha hb) (by omega)

theorem numberWidth (hk : Bounded e w k) (hn : Num e w n) (hd : Bounded e w d) :
    Num e w (fun s => BitPrivateNumberSchedule.width (k s) (n s) (d s)) :=
  (((((Bounded.const 5001).mul hd).add
    ((Bounded.const 5099).mul (baseCost hk hn))).add (.const 9999)).div (.const 10000)).power

theorem rationalCost (hn : Num e w n) : Num e w (fun s => rational (n s)) :=
  (((Fraction.const 1024 (by norm_num)).mul (.nat (time hn))).div (83/100) (by norm_num)).ceil.power

theorem repeatCost (hn : Num e w n) : Num e w (fun s => repeats (n s)) :=
  (((Num.const 64).mul (Bounded.mk hn.size hn.width).power).mul (hn.size.add (.const 1))).size

theorem highCost (hk : Bounded e w k) (h : Den w k) :
    Fraction e w (fun s => rawHi (k s)) :=
  (Fraction.const (theta/3+max internalLoss sourceLoss/delta) (by norm_num [theta,internalLoss,sourceLoss,delta,FifthPrintedRawQuota.alpha,FifthPrintedRawQuota.kappa,FifthPrintedRawQuota.shrink,max_def])).add
    ((Fraction.const 2 (by norm_num)).mul (reserveCost hk h))

theorem rawLow (hk : Bounded e w k) (h : Den w k) :
    Fraction e w (fun s => rawLo (k s)) := by
  have z := reserveCost hk h
  exact (((Fraction.const ((69/20)/3) (by norm_num)).add z).add
    (Fraction.const (1/(3*delta^2*1024)) (by norm_num [delta]))).add z

variable {q r : S → ℚ}
theorem inverseCost (hn : Num e w n) (hf : Fraction e w q) :
    Num e w (fun s => inverse (n s) (q s)) :=
  (hf.mul (.nat (time hn))).ceil.power

theorem conditional (hn : Num e w n) (hd : Bounded e w d)
    (yes : Fraction e w q) (no : Fraction e w r) :
    Num e w (fun s => inverse (n s) (if high (n s) (d s) then q s else r s)) := by
  apply (hd.num.branch ((root (main hn)).mul (time hn).num)
    (inverseCost hn no) (inverseCost hn yes)).eq
  intro s
  unfold high
  simp only [decide_eq_true_eq]
  split_ifs <;> first | rfl | omega

theorem rawCost (hn : Num e w n) (x : Num e w d) :
    Num e w (fun s => rawFromInverse (d s) (n s)) :=
  ((Num.const 4096).mul (((Num.const 128).mul (repeatCost hn)).add (repeatCost hn))).mul x

theorem cutCost (hk : Bounded e w k) (h : Den w k) (hn : Num e w n) (hd : Bounded e w d) :
    Bounded e w (fun s => BitPrivateNumberSchedule.step (k s) (n s) (d s)) := by
  have lo := (proposal hk h hn hd (69/20) (by norm_num)).small
  have hi := (proposal hk h hn hd (61/50) (by norm_num)).small
  refine ⟨singleStep hk h hn hd,(lo.max hi).mono ?_⟩
  intro s
  unfold BitPrivateNumberSchedule.step
  split <;> simp

end BitYNumber
#print axioms BitYNumber.conditional
#print axioms BitYNumber.cutCost
