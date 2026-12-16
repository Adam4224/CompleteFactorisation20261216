module

public import BitYLocality
public import BitYTransfer
public import BitYProbability
public import BitYCutoffPrice

@[expose] public section

/-! A single sufficient work estimate. A program need only be fast on
credited wins on long comparison words. The locality lemma pays for a
fixed finite batch, even for code which does not implement a cursor. -/
namespace BitYWork
open BitXHeap BitXCode BitXInterface BitYTransfer BitYCutoff
open PrintedDovetailRound (Factor)
open BitXCursor.Heap (inputCode outputCode)
open BitSeededSuccess (scoreRun)
open FairStoppedSuffix.Reader (uniform)
open FifthIncoming (envSize)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight epsilon)
open PrintedScheduleCoefficient (pivot)
open MainPrivateGenusLimit (squareMapCard)
open Filter
open scoped Classical

set_option maxRecDepth 16000
set_option maxHeartbeats 3200000
variable {N k B : ℕ} {e : Invocation N} {p : T}

/-- No charge for the length of the comparison word. Every actual
inspection, including looking for a list terminator, costs visits. -/
def Fits (p : T) (k N B : ℕ) (ref : Word → BitSeededFactor.Phase N) : Prop :=
  ∃ D : ℕ, ∀ (w : Word) (d : Factor N) (tail : Word), D ≤ w.length →
    ref w = some (some d,tail) →
      ∃ n, 10*n + d.val.size + 4 ≤ B ∧
        Tree.Counted p (inputCode N k w) (outputCode (some (some d.val))) n

theorem retains (batch : Batch p k B B e) {ref : Word → BitSeededFactor.Phase N}
    {q : ℝ} {L₀ : ℕ} (floor : ∀ L : ℕ, L₀ ≤ L → q ≤ uniform L (fun w => scoreRun (ref w)))
    (fits : Fits p k N B ref) : e.Retains q := by
  obtain ⟨D,work⟩ := fits
  apply BitYTransfer.retains batch floor
  refine ⟨D,fun w d t long win => ?_⟩
  obtain ⟨n,paid,path⟩ := work w d t long win
  exact ⟨n,by omega,BitYLocality.take path paid⟩

/-- On false positives of the preliminary screen there is no obligation
to control subsequent work. Timeout is included in the hard price cap. -/
def Budget (p : T) (k : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) : Prop :=
  ∀ᶠ N : ℕ in atTop, NativeLiteralPrimeTest.test N = false →
    (BitInput.admissible N → 16 ≤ M N →
      ∀ (env : 0 < envSize (M N)) (pool : 0 < envSize (fieldHeight k N)),
        Fits p k N (g k N) (BitDirectJoinedPaidAttempt.reference k N rh grh env pool 0 0)) ∧
    (¬BitInput.admissible N → ∀ pos : 0 < N,
        Fits p k N (g k N) (BitDirectJoinedPaidAttempt.pre rh grh N pos))

theorem wins (late : 15 ≤ k) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (region : BitProbeZeroFree.ZeroFree) (budget : Budget p k rh grh)
    (run : (N k : ℕ) → Invocation N)
    (batch : ∀ᶠ N : ℕ in atTop, Batch p k (g k N) (g k N) (run N k)) :
    ∀ᶠ N : ℕ in atTop, NativeLiteralPrimeTest.test N = false →
      (run N k).Retains (if BitInput.admissible N then
        (41013/524288:ℝ) / (squareMapCard N:ℝ) else 3/4) := by
  filter_upwards [batch,budget,BitYProbability.admissible late rh grh region,
    BitYProbability.inadmissible rh grh,eventually_gt_atTop (0:ℕ)] with N ready work good bad pos
  intro test
  split
  · next ha =>
    obtain ⟨big,env,pool,L,lower⟩ := good test ha
    exact retains ready lower ((work test).1 ha big env pool)
  · next ha => exact retains ready (bad pos test ha) ((work test).2 ha pos)

theorem composite {r l : ℕ} (machine : Program r l) (j : ℕ → ℕ → ℕ) (late : 15 ≤ k)
    (small : Poly (fun N => (j k N).size))
    (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (region : BitProbeZeroFree.ZeroFree) (budget : Budget p k rh grh)
    (batch : ∀ᶠ N : ℕ in atTop, Batch p k (g k N) (g k N) (scheduled machine j N k)) :
    BitScheduleLimsup.CompositePrice (attempts (scheduled machine j)) k (pivot k + 3 * epsilon k) :=
  BitYCutoff.composite machine j late small (keep:=41013/524288) (by norm_num)
    (wins late rh grh region budget _ batch)

end BitYWork

#print axioms BitYWork.wins
#print axioms BitYWork.composite
