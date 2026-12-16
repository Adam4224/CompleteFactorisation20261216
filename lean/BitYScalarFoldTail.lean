module

public import BitYScalarCompare
public import BitYScalarProduct
public import BitYUniform

@[expose] public section

/-! After the ordered row scan, the scalar fold uses binary lengths and
a modular power. The numeric debit retains exactly the source value. -/
namespace BitYScalar
open BitXCode BitYCost BitYFeasible BitYPre
open BitPublicModularClock (natPowerRun unitTicks natPower_value)

set_option maxRecDepth 22000
set_option maxHeartbeats 5000000
set_option linter.style.haveILetI false

structure FoldArgs where
  N : ℕ
  pos : 0<N
  A : ℕ
  start : ℕ
  count : ℕ
  selectFee : ℕ
  prod : ZMod N

def FoldArgs.input (q : FoldArgs) : T :=
  .pair (num q.N) (.pair (num q.A) (.pair (num q.start)
    (.pair (num q.count) (.pair (num q.selectFee) (residue q.N q.prod)))))

def FoldArgs.width (q : FoldArgs) : ℕ := q.N.size+q.A.size+q.start.size+q.count.size+q.selectFee.size

def FoldArgs.power (q : FoldArgs) := natPowerRun q.A (q.start : ZMod q.N) (q.count/2)

def FoldArgs.result (q : FoldArgs) : T :=
  .pair (.pair (residue q.N (q.power.1*q.prod)) .nil)
    (num (q.selectFee+q.power.2+(q.count+q.count+2)*unitTicks q.A q.N))

theorem FoldArgs.fast : Fast FoldArgs.input FoldArgs.width FoldArgs.result := by
  let e := FoldArgs.input
  let w := FoldArgs.width
  have i : Fast e w FoldArgs.input := .input
  have n : Num e w FoldArgs.N := ⟨Small.scale.mono (fun q => by unfold w FoldArgs.width; omega),i.left⟩
  have a : Num e w FoldArgs.A := ⟨Small.scale.mono (fun q => by unfold w FoldArgs.width; omega),i.right.left⟩
  have b : Num e w FoldArgs.start := ⟨Small.scale.mono (fun q => by unfold w FoldArgs.width; omega),i.right.right.left⟩
  have c : Num e w FoldArgs.count := ⟨Small.scale.mono (fun q => by unfold w FoldArgs.width; omega),i.right.right.right.left⟩
  have f : Num e w FoldArgs.selectFee := ⟨Small.scale.mono (fun q => by unfold w FoldArgs.width; omega),i.right.right.right.right.left⟩
  have pr : Fast e w (fun q => residue q.N q.prod) := i.right.right.right.right.right
  have half := c.div (.const 2)
  have nat := nat_cast_fast FoldArgs.pos n b
  have p := power_fast FoldArgs.pos n half nat
  have modProd := mul_fast FoldArgs.pos n p pr
  have charge := power_fee (n:=FoldArgs.N) (a:=fun q => (q.start : ZMod q.N)) a n half
  have bill := (f.add charge).add ((((c.add c).add (.const 2))).mul (unit_fee a n))
  exact ((modProd.pair (Fast.const .nil)).pair bill.fast).output_eq (fun q => by
    simp only [FoldArgs.result,FoldArgs.power,natPower_value])

noncomputable def foldTail : T := BitYSeed.body FoldArgs.fast
noncomputable def foldTailExp : ℕ := BitYSeed.exp FoldArgs.fast

theorem fold_tail_counted (q : FoldArgs) (ρ : T) :
    Within foldTail (.pair q.input ρ) q.result ((q.width+2)^foldTailExp) :=
  BitYSeed.priced FoldArgs.fast q ρ

end BitYScalar

#print axioms BitYScalar.fold_tail_counted
