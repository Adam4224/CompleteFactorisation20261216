module

public import BitTapeEngine
public import BitTapeThinPair

@[expose] public section

/-! The generic scheduler admits both heap interpreters, and also
supports direct implementations that do not encode heap states. -/
noncomputable section
namespace BitTape.Engine
open BitXHeap (Program Safe)
open BitZFair (law readPrefix)
open BitYCutoff (f)
open BitZPrice (index)
open BitYFeasible (Small)
variable {r l : ℕ}
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

def once : Admission := ⟨1,le_rfl,Thin.one,Thin.one_exec⟩
def twice : Admission := ⟨2,by decide,Thin.two,Thin.two_exec⟩
def thrice : Admission := ⟨3,by decide,Thin.block,Thin.exec⟩

structure Implementation (P : Program r l) (a : Admission) where
  epoch : Epoch P Compact.Stack
  source : epoch.input=Compact.source
  target : epoch.output=Compact.output
  reserve : ℕ → ℕ → ℕ
  small : Small BitYParameters.width (fun s => reserve s.N s.k)
  paid : ∀ N k, epoch.price N (index k N) (f k N) ≤ reserve N k * 2^(a.depth*(f k N).size)

namespace Implementation
variable {P : Program r l} {a : Admission} (I : Implementation P a)

def heap : Engine where
  gate := a
  block := I.epoch.block
  scale := I.reserve
  small := I.small
  out N k w := (invoice P N (index k N) (f k N) (readPrefix (f k N) w)).result
  coins N k w := (readPrefix (f k N) w).take
    (invoice P N (index k N) (f k N) (readPrefix (f k N) w)).draws
  exec N k _ w := by
    rw [←I.source,←I.target]
    exact (I.epoch.exec N (index k N) (f k N) (readPrefix (f k N) w)
      (by simp [readPrefix])).mono (I.paid N k)
  reads _ _ _ w := Epoch.coins w _ _
  safe N k _ w d := BitXHeap.valid_result P N (index k N) (f k N) (readPrefix (f k N) w) d

theorem chance (N k : ℕ) :
    I.heap.chance N k = 1-(BitXHeap.invocation P N (index k N) (f k N)).epoch.fail := by
  rw [←I.epoch.chance]
  unfold Engine.chance
  congr 1
  ext w
  exact (I.epoch.event_iff _ _ _ w).symm

end Implementation

theorem compact_bound (x y b : ℕ) :
    Compact.cost x y b ≤ 500*(x+y+2)^3 * 2^(3*b.size) := by
  have le : Compact.cost x y b ≤ 500*(x+y+b+2)^3 := by
    have hb : b.size≤b := Nat.size_le.mpr Nat.lt_two_pow_self
    unfold Compact.cost Compact.fee Expand.price Arena.Meter.cost Arena.bodyCost Boot.price
      Arena.work Arena.tick Arena.price
    ring_nf
    omega
  have t := Nat.lt_size_self b
  have bound : x+y+b+2 ≤ (x+y+2)*2^b.size := by
    have hx := Nat.mul_le_mul_left (x+y+2) (show b+1≤2^b.size from t)
    nlinarith
  refine le.trans ?_
  rw [mul_comm 3 b.size,pow_mul,mul_assoc,←mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _)

def original (P : Program r l) : Implementation P thrice where
  epoch := Compact.epoch P
  source := rfl
  target := rfl
  reserve N k := 500*(N.size+(index k N).size+2)^3
  small := (Small.const 500).mul
    (((BitZClock.digits.add BitYParameters.packed_index.width).add (.const 2)).pow 3)
  paid N k := compact_bound _ _ _

end BitTape.Engine
#print axioms BitTape.Engine.Implementation.chance
