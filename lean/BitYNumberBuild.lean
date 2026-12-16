module

public import BitYNumberData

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

theorem frameCost (hk : Bounded e w k) (h : Den w k) (hn : Num e w n) (hd : Bounded e w d) :
    FrameData e w (fun s => frame (k s) (n s) (d s)) := by
  have z := reserveCost hk h
  have alg := conditional hn hd ((Fraction.const (61/150) (by norm_num)).add z)
    ((Fraction.const ((69/20)/3) (by norm_num)).add z)
  have raw := conditional hn hd (highCost hk h) (rawLow hk h)
  have reps := repeatCost hn
  exact ⟨mainSize hn,numberWidth hk hn hd,rationalCost hn,baseCost hk hn,levels hk h hn (.const 1),
    cutCost hk h hn hd,room hn hd,hn.size.add (.const 1),rawCost hn raw,
    ((Num.const 4096).mul alg).mul reps,(Num.const 128).mul reps⟩

variable {i : S → Fin 5}
theorem route (hi : Num e w (fun s => (i s).val)) :
    Bounded e w (fun s => MainRoutedSchedule.route (i s)) := by
  have p : ∀ j : Fin 5, MainRoutedSchedule.route j ≤ 4 := by decide
  refine ⟨?_,(Small.const 4).mono fun s => p _⟩
  apply (hi.branch (.const 0) (.const 4) (hi.branch (.const 1) (.const 2)
    (hi.branch (.const 2) (.const 1) (.const 0)))).eq
  intro s
  generalize i s = x
  fin_cases x <;> decide

theorem topCost (hk : Bounded e w k) (h : Den w k) (hn : Num e w n)
    (hi : Num e w (fun s => (i s).val)) :
    TopData e w (fun s => BitPrivateNumberSchedule.top (k s) (n s) (i s)) := by
  have alg := inverseCost hn ((Fraction.const (theta/3) (by norm_num [theta])).add (reserveCost hk h))
  have raw := inverseCost hn (highCost hk h)
  have idx := route (i:=i) hi
  have reps := repeatCost hn
  exact ⟨mainSize hn,numberWidth hk hn (levels hk h hn idx),rationalCost hn,(baseCost hk hn).power,
    (levels hk h hn (idx.add (.const 1))).power,rawCost hn raw,
    ((Num.const 4096).mul alg).mul reps,(Num.const 128).mul reps⟩
end BitYNumber
#print axioms BitYNumber.topCost
#print axioms BitYNumber.frameCost
