module

public import BitYFlagPaidSplit
import all BitCantorPaidTreeBound

@[expose] public section

/-! Recompute the numerical reserve by binary arithmetic on the two
schedule fields. This is an evaluation cost, separate from the reserve
which the public source cursor returns. -/
noncomputable section
namespace BitYFlagPaid
open BitXCode BitYCost BitYPre BitYPrivate
open BitCantorPaidTree (Receipt Kids after consume walk atNode)
open SmallFactorDispatcher (Outcome checkedPrime divideFacts joined powered)
open BitCantorPaidTreeBound (potential)
open GuardedCantorRecognition (cutoff cutoffBits)
open private split_room power_room positive node_mono after_bound from BitCantorPaidTreeBound
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option autoImplicit false

open BitYFeasible (Num Fast Small)
open BitCantorPaidNode (allowance)
abbrev Case := ℕ × ℕ × ℕ
def config (x : Case) := T.pair (num x.1) (treeParams x.2.1 x.2.2)
def weight (x : Case) := x.1.size+x.2.1.size+x.2.2.size
def tariff (x : Case) :=
  let a := x.1
  let z := x.2.1
  let price := BitCantorBudgetedTrial.price a z
  (z+1)*price+x.2.2*(BitCantorPaidNode.parsePrice a+(z+4)*price)
theorem numerical : Num config weight tariff := by
  have a : Num config weight Prod.fst :=
    ⟨Small.scale.mono (by intro x; unfold weight; omega),Fast.input.left⟩
  have z : Num config weight (fun x=>x.2.1) :=
    ⟨Small.scale.mono (by intro x; unfold weight; omega),Fast.input.right.left⟩
  have t : Num config weight (fun x=>x.2.2) :=
    ⟨Small.scale.mono (by intro x; unfold weight; omega),Fast.input.right.right⟩
  let c := Num.const (e:=config) (w:=weight)
  let k := NativeLiteralPrimeTest.constant
  have b := (a.size.add z.size).add (c 4)
  have p : Num config weight (fun x=>BitCantorBudgetedTrial.price x.1 x.2.1) :=
    (((c (2^50)).mul (b.power 12)).add ((c (128*(k+1)*(8+k.size)^2)).mul
      ((b.add (c 1)).power 8))).add (c 1)
  have parse := (c 128).mul ((a.size.add (c 1)).power 4)
  exact ((z.add (c 1)).mul p).add (t.mul (parse.add ((z.add (c 4)).mul p)))

def billCode := BitYSeed.body numerical.fast
def billPower := BitYSeed.exp numerical.fast

def bill (a z d : ℕ) := (a.size+z.size+d.size+2)^billPower

theorem charge (a y L : ℕ) (ρ : T) :
    Within billCode (.pair (.pair (num a) (scheduleValue (y,L))) ρ)
      (num (allowance a y L)) (bill a (cutoff y) (SmallPart.trials (cutoffBits y) L)) :=
  BitYSeed.priced numerical.fast (a,cutoff y,SmallPart.trials (cutoffBits y) L) ρ

end BitYFlagPaid
set_option linter.hashCommand false in
#print axioms BitYFlagPaid.charge
