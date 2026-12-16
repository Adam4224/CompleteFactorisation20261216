module

public import BitYSeek

@[expose] public section

/-! Polynomial implementation of all public degrees and heights,
including boundary cases where the search predicate is degenerate. -/
namespace BitYSeed
open BitXCode BitYFeasible BitYSeek
open BitSeedSelection.IntegerSchedule
set_option maxHeartbeats 2600000
variable {S : Type} {w a b n d k : S → ℕ} {e : S → T}

theorem degree_cap (a b N : ℕ) : degree a b N ≤ 2*(N.size+1)+3 := by
  unfold degree firstTrue
  split
  · omega
  · rw [← realize _ (0,N.size)]
    have h := (small (fun j => if enoughDegree a b N j then 1 else 0) N.size N.size.size).1
    omega

theorem degrees (ha : Num e w a) (hb : Num e w b) (hn : Num e w n) :
    Num e w (fun s => degree (a s) (b s) (n s)) := by
  let score := fun s j => if enoughDegree (a s) (b s) (n s) j then 1 else 0
  have h : scores e w score := by
    intro U r env mid base arg
    have left := ((ha.bind r base).power 3).mul (hn.bind r base).size
    have right := (((hb.bind r base).power 3).mul
      ((((Num.const 2).mul arg).add (.const 3)).power 3)).mul (hn.bind r base).size.size
    apply (left.branch right (.const 1) (.const 0)).eq
    intro u
    simp only [score,enoughDegree,decide_eq_true_eq]
  have atZero : Num e w (fun s => score s 0) := h id Fast.input (.const 0)
  have t := (search hn.size h).add (.const 1)
  have start := atZero.branch (.const 0) t (.const 0)
  apply (((Num.const 2).mul start).add (.const 3)).eq
  intro s
  simp only [degree,firstTrue,score]
  cases enoughDegree (a s) (b s) (n s) 0 <;> simp

theorem degree_small (hn : Num e w n) (a b : S → ℕ) :
    Small w (fun s => degree (a s) (b s) (n s)) :=
  (((Small.const 2).mul (hn.width.add (.const 1))).add (.const 3)).mono fun _ => degree_cap _ _ _

theorem heights (hn : Num e w n) (hd : Num e w d) (small : Small w d) :
    Num e w (fun s => height (n s) (d s)) := by
  unfold height lastTrue
  apply search (hn.add (.const 1))
  intro U r env mid base arg
  apply ((arg.pow (hd.bind r base) (small.pull r)).branch (hn.bind r base) (.const 0) (.const 1)).eq
  intro u
  simp only [decide_eq_true_eq]

theorem denominator (hk : Num e w k) (low : Small w k) :
    Num e w (fun s => baseDenominator (k s)) :=
  (Num.const 2).pow (((Num.const 3).mul hk).add (.const 1))
    (((Small.const 3).mul low).add (.const 1))

theorem digit (hk : Num e w k) (low : Small w k) :
    Num e w (fun s => auxiliaryDigit (k s)) := by
  have den := denominator hk low
  unfold auxiliaryDigit lastTrue
  apply search (den.add (.const 1))
  intro U r env mid base arg
  apply (((Num.const 9).mul (arg.power 3)).branch
    ((Num.const 8).mul ((den.bind r base).power 3)) (.const 0) (.const 1)).eq
  intro u
  simp only [decide_eq_true_eq]

theorem main (hn : Num e w n) : Num e w (fun s => mainDegree (n s)) :=
  degrees (.const 83) (.const 100) hn

theorem aux (hk : Num e w k) (low : Small w k) (hn : Num e w n) :
    Num e w (fun s => auxiliaryDegree (k s) (n s)) :=
  degrees ((Num.const 3).mul (digit hk low)) ((Num.const 2).mul (denominator hk low)) hn

theorem mainSize (hn : Num e w n) : Num e w (fun s => mainHeight (n s)) :=
  heights hn (main hn) (degree_small hn (fun _ => 83) (fun _ => 100))

theorem auxSize (hk : Num e w k) (low : Small w k) (hn : Num e w n) :
    Num e w (fun s => auxiliaryHeight (k s) (n s)) :=
  heights hn (aux hk low hn) (degree_small hn (fun s => 3*auxiliaryDigit (k s))
    (fun s => 2*baseDenominator (k s)))

end BitYSeed

set_option linter.hashCommand false in
#print axioms BitYSeed.auxSize
