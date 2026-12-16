module

public import BitYPreEntryCost
public import BitYJoin
public import BitYLinkRough
public import BitZPrice

@[expose] public section

/-! One concrete tree program for the batched epoch. The numerical time
premises below refer to its actual subcomputations. -/
noncomputable section
namespace BitYMachine
open BitXCode BitXHeap BitYPhase BitYRate Filter
open LateAuxiliarySchedule (epsilon)
open PrintedScheduleCoefficient (pivot)

set_option maxRecDepth 23000
set_option maxHeartbeats 6000000

def code : T := BitYPhase.join BitYPre.preliminaryCode rough
def program := BitYBatch.program code
def attempt := BitZPrice.epoch code

variable (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)

theorem initial : First BitYPre.preliminaryCode rh grh := BitYPre.preliminary_runs rh grh
theorem continuing : Second rough rh grh := fun pos k w => rough_runs rh grh pos k w

theorem correct : Correct code rh grh :=
  BitYPhase.correct (initial rh grh) (continuing rh grh)

theorem counted (k N : ℕ) (w : Word) :
    Tree.Counted code (BitXCursor.Heap.inputCode N k w)
      (summary (BitXUncut.run k N rh grh w)) (ticks code k N w) :=
  BitYVisits.reached (correct rh grh k N w)

theorem rate {k : ℕ} (late : 15 ≤ k) (b : ContinuingCost rough k rh grh) :
    Rate code k rh grh :=
  BitYPhase.rate (initial rh grh) (continuing rh grh) (BitYPre.preliminary_initialCost rh grh late) b

theorem price {k : ℕ} (late : 15 ≤ k) (region : BitProbeZeroFree.ZeroFree)
    (work : Rate code k rh grh) :
    BitScheduleLimsup.CompositePrice attempt k (pivot k + 3 * epsilon k) :=
  BitZPrice.composite late rh grh region (budget late (correct rh grh) work)

end BitYMachine

#print axioms BitYMachine.correct
#print axioms BitYMachine.counted
#print axioms BitYMachine.rate
#print axioms BitYMachine.price
