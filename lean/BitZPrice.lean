module

public import BitYBatchInvocation
public import BitYWork

@[expose] public section

/-! The actual charged epoch of one fixed 32-register program. A work
bound on a cofinal set of schedules suffices. The final statement here
concerns recorded reader time. The scheduler implementation is separate. -/
noncomputable section
namespace BitZPrice
open BitXCode BitXInterface BitYWork BitYCutoff
open LateAuxiliarySchedule (epsilon)
open PrintedScheduleCoefficient (pivot)
open MainPrivateGenusLimit (squareMapCard)
open FairStoppedSuffix FairStoppedSuffix.Reader FairRestartDeadline
open PrintedDovetailRound PrintedDovetailExecution BitFactoringProgram
open RecursiveDovetailPrice UniformRecursiveProgram Filter Real IntegerInputScales
open scoped Classical
set_option maxRecDepth 20000
set_option maxHeartbeats 3200000

def index (k N : ℕ) := BitYBatch.pack k (g k N)
def run (p : T) := scheduled (BitYBatch.program p) index
def epoch (p : T) := attempts (run p)

variable {k : ℕ} {p : T}

theorem floor (late : 15 ≤ k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (region : BitProbeZeroFree.ZeroFree) (budget : Budget p k rh grh) :
    ∀ᶠ N : ℕ in atTop, NativeLiteralPrimeTest.test N = false →
      (if BitInput.admissible N then (41013/524288:ℝ) / (squareMapCard N:ℝ) else 3/4)
        ≤ 1 - (epoch p N k).fail := by
  filter_upwards [wins late rh grh region budget (run p) (BitYBatch.eventually_batch p late)]
    with N h
  exact fun test => (h test).floor

theorem composite (late : 15 ≤ k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (region : BitProbeZeroFree.ZeroFree) (budget : Budget p k rh grh) :
    BitScheduleLimsup.CompositePrice (epoch p) k (pivot k + 3 * epsilon k) :=
  BitYWork.composite (BitYBatch.program p) index late (BitYBatchFits.packed_small late)
    rh grh region budget (BitYBatch.eventually_batch p late)

theorem reader (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (region : BitProbeZeroFree.ZeroFree) (s : ℕ)
    (work : ∃ᶠ k : ℕ in atTop, Budget p k rh grh) :
    (∀ N : ℕ, 1 < N → Every (Valid N) (program (epoch p) s N)) ∧
    limsup (fun N : ℕ => log ((program (epoch p) s N).mean time)/H N) atTop ≤
      (64/9:ℝ)^(1/3:ℝ) := by
  apply BitFactoringTheorem.cofinal _ rh grh s
  exact (work.and_eventually (eventually_ge_atTop 15)).mono fun _ h =>
    composite h.2 rh grh region h.1

end BitZPrice

#print axioms BitZPrice.floor
#print axioms BitZPrice.composite
#print axioms BitZPrice.reader
