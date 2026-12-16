module

public import BitCantorBudgetedTrial
public import LateInternalGatePrices

@[expose] public section

/-! Reserve the actual genus node before invoking its concrete preparation
and packet loop. The reserve includes the padding and worst-case scalar
work even when this node finds an earlier divisor. -/
namespace BitCantorPaidNode

open SmallFactorDispatcher (Outcome)
open GuardedCantorRecognition (cutoff cutoffBits)
open BitCantorBudgetedTrial (price)

set_option maxHeartbeats 1700000
set_option maxRecDepth 8000

structure Receipt (a : ℕ) where
  paid : ℕ
  out : Option (Outcome a × List Bool)

def parsePrice (a : ℕ) : ℕ := 128*(a.size+1)^4

def packetPrice (a z : ℕ) : ℕ := parsePrice a+BitCantorBudgetedTrial.allowance a z

def preparePrice (a y : ℕ) : ℕ := (cutoff y+1)*price a (cutoff y)

def allowance (a y L : ℕ) : ℕ :=
  preparePrice a y+SmallPart.trials (cutoffBits y) L*packetPrice a (cutoff y)

def run (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (a y L : ℕ) (pos : 0<a)
    (budget : ℕ) (tape : List Bool) : Receipt a :=
  let pay := allowance a y L
  if pay≤budget then
    ⟨pay,BitScreenArithmeticGenusPrefix.node rh grh BitCantorBudgetedTrial.execute a y L pos tape⟩
  else ⟨0,none⟩

private theorem paid_le {a : ℕ} (pay budget : ℕ) (out : Option (Outcome a × List Bool)) :
    (if pay ≤ budget then (⟨pay,out⟩ : Receipt a) else ⟨0,none⟩).paid ≤ budget := by
  split
  · assumption
  · exact Nat.zero_le _

theorem budget_bound (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (a y L : ℕ)
    (pos : 0<a) (budget : ℕ) (tape : List Bool) : (run rh grh a y L pos budget tape).paid≤budget := by
  exact paid_le (allowance a y L) budget
    (BitScreenArithmeticGenusPrefix.node rh grh BitCantorBudgetedTrial.execute a y L pos tape)

theorem result_eq (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (a y L : ℕ)
    (pos : 0<a) (budget : ℕ) (tape : List Bool) (enough : allowance a y L≤budget) :
    (run rh grh a y L pos budget tape).out = SmallFactorStreamedWalk.node rh grh a y L pos tape := by
  rw [run,if_pos enough,BitScreenArithmeticGenusPrefix.node_agrees rh grh BitCantorBudgetedTrial.execute
    (BitCantorBudgetedTrial.exact_trial rh grh)]

theorem allowance_scale (a y L : ℕ) (positive : 0<L) :
    allowance a y L ≤ LateInternalGatePrices.genus y*L*(7*price a (cutoff y)+parsePrice a) := by
  let z := cutoff y
  let T := SmallPart.trials (cutoffBits y) L
  let w := price a z
  let c := parsePrice a
  have zp : 1 ≤ z := by
    change 0<2^(cutoffBits y)
    exact Nat.pow_pos (by decide)
  have tp : 1 ≤ T := by
    change 0<2^(SmallPart.ceilDiv (1001*cutoffBits y) 1000)*L
    exact Nat.mul_pos (Nat.pow_pos (by decide)) positive
  have p1 : (z+1)*w ≤ z*T*(2*w) := calc
    (z+1)*w ≤ (2*z)*w := Nat.mul_le_mul_right _ (by omega)
    _ = z*(2*w) := by ring
    _ ≤ z*T*(2*w) := Nat.mul_le_mul_right _ (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left z tp)
  have more : c≤z*c := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right c zp
  have p2 : T*(c+(z+4)*w) ≤ z*T*(5*w+c) := calc
    T*(c+(z+4)*w) ≤ T*(z*c+(5*z)*w) := Nat.mul_le_mul_left _
      (Nat.add_le_add more (Nat.mul_le_mul_right _ (by omega)))
    _ = z*T*(5*w+c) := by ring
  change (z+1)*w+T*(c+(z+4)*w) ≤ LateInternalGatePrices.genus y*L*(7*w+c)
  rw [← LateInternalGatePrices.genusExact]
  exact (Nat.add_le_add p1 p2).trans_eq (by change z*T*(2*w)+z*T*(5*w+c)=z*T*(7*w+c); ring)

end BitCantorPaidNode

set_option linter.hashCommand false in
#print axioms BitCantorPaidNode.result_eq
set_option linter.hashCommand false in
#print axioms BitCantorPaidNode.allowance_scale
