module

public import BitTapeQuotaCap
public import BitTapeEngineHeap

@[expose] public section

/-! Endow any fixed random stack program with a one-bit-per-position
admission packet and safe, on-time returns for every bit stream. -/
noncomputable section
namespace BitTape.Quota
open BitTape.Compact (Stack)
open BitYFeasible (Small)
open BitYCutoff (f)
open BitZPrice (index)
open BitZFair (law)
open MeasureTheory
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

theorem bound (N j b : ℕ) :
    fee N j b ≤ 50*(N.size+j.size+b.size+2)^2 * 2^(1*b.size) := by
  have h := Nat.lt_size_self b
  have u : 1≤2^b.size := by omega
  rw [one_mul]
  unfold fee initCost Expand.price cost screenCost Verify.price
  have v := Nat.mul_le_mul_left (50*(N.size+j.size+b.size+2)^2)
    (show b+1≤2^b.size from h)
  apply le_trans _ v
  ring_nf
  omega

variable (B : Draw.Block Stack)
def divisor (N k : ℕ) (w : Stream) := (bounded B N (index k N) (f k N) w).choose
def tape (N k : ℕ) (w : Stream) := (bounded B N (index k N) (f k N) w).choose_spec.choose

def engine : Engine where
  gate := Engine.once
  block := block B
  scale N k := 50*(N.size+(index k N).size+(f k N).size+2)^2
  small := (Small.const 50).mul ((((BitZClock.digits.add BitYParameters.packed_index.width).add
    BitYParameters.timeout.width).add (.const 2)).pow 2)
  out := divisor B
  coins := tape B
  exec N k _ w := ((bounded B N (index k N) (f k N) w).choose_spec.choose_spec.1).mono (bound _ _ _)
  reads N k _ w := (bounded B N (index k N) (f k N) w).choose_spec.choose_spec.2.1
  safe N k _ w := (bounded B N (index k N) (f k N) w).choose_spec.choose_spec.2.2.1

theorem includes (N k : ℕ) (w : Stream) (h : Win B N (index k N) (f k N) w) :
    w ∈ (engine B).event N k :=
  (bounded B N (index k N) (f k N) w).choose_spec.choose_spec.2.2.2 h

theorem chance (N k : ℕ) :
    law.real {w | Win B N (index k N) (f k N) w} ≤ (engine B).chance N k :=
  measureReal_mono (fun w => includes B N k w)

end BitTape.Quota
#print axioms BitTape.Quota.engine
#print axioms BitTape.Quota.chance
