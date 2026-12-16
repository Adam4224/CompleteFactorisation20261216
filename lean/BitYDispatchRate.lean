module

public import BitYDispatchEnter
public import BitYJoin
public import BitYBackendRate

@[expose] public section

/-! Local targets for the Y price. Only reached calls on successful
continuations are charged. The allowance for the pre-pass covers all
words. There is no lower bound on how often an input family occurs. -/
namespace BitYDispatch
open BitXCode BitXHeap BitYPhase BitYCost Filter
open BitYBackend (Rate Cost)
open PrintedDovetailRound (Factor)
open PrintedScheduleCoefficient (pivot)
open LateAuxiliarySchedule (epsilon)
open BitYRate (h h_pos h_limit)
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 18000

structure Start (N : ℕ) where
  composite : NativeLiteralPrimeTest.test N = false
  input : Word

structure History (k : ℕ) (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (D : ℕ → ℕ) (N : ℕ) extends Start N where
  good : BitInput.admissible N
  pos : 0 < N
  long : D N ≤ input.length
  suffix : Word
  reached : BitDirectJoinedPaidAttempt.pre rh grh N pos input = some (none,suffix)
  d : Factor N
  tail : Word
  output : BitXUncut.rough k N rh grh pos suffix = some (some d,tail)

variable {k : ℕ} {rh : RiemannHypothesis} {grh : CharacterAbel.GRH} {D : ℕ → ℕ}
  {X : ℕ → Type} {a : ℝ} {p q : T}

theorem History.yes {N : ℕ} (z : History k rh grh D N) :
    BitPublicAttempt.guard k N = true := by
  by_contra miss
  have e := z.output
  rw [BitXUncut.rough,dite_eq_right miss] at e
  cases e

def ceiling (k : ℕ) := pivot k + epsilon k/8

theorem fits (late : 15 ≤ k) (gap : a < ceiling k) {f : Cost X} (fast : Rate a f) :
    ∀ᶠ N : ℕ in atTop, ∀ x : X N, f N x ≤ h k N := by
  obtain ⟨b,lo,hi⟩ := exists_between gap
  filter_upwards [fast.bound (b-a) (sub_pos.mpr lo),
    BitYCutoff.lower (h_pos k) (h_limit late) hi] with N up low
  intro x
  have e := up x
  rw [add_sub_cancel] at e
  exact_mod_cast e.trans low

def before (p : T) (k : ℕ) : Cost Start := fun N x => time p N k x.input

theorem initial (late : 15 ≤ k) (gap : a < ceiling k) (fast : Rate a (before p k)) :
    InitialCost p k := by
  refine ⟨1,0,?_⟩
  filter_upwards [fits late gap fast] with N bound
  intro composite w
  simpa [before] using (bound ⟨composite,w⟩).trans (Nat.le_add_left _ 1)

def extra (k N : ℕ) := setup k N + (k+N.size+2)^BitYSeed.exp BitYSeed.fast_guard + 500

theorem overhead (k : ℕ) : Rate (X:=X) 0 (fun N _ => extra k N) := by
  have n : BitYFeasible.Small Nat.size Nat.size := .scale
  have g := (((BitYFeasible.Small.const k).add n).add (.const 2)).pow
    (BitYSeed.exp BitYSeed.fast_guard)
  obtain ⟨m,r⟩ := ((small_setup k).add g).add (.const 500)
  exact ((Rate.bits.add (.c 2)).pow m).mono (Eventually.of_forall fun N _ => r N)

def Enters (q p : T) : Prop :=
  ∀ {k N n : ℕ} {w : Word} {y : T}, BitPublicAttempt.guard k N = true →
    AtDegrees p k N w y n → time q N k w ≤ extra k N+n

def Local (p : T) (f : Cost (History k rh grh D)) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ z : History k rh grh D N,
    ∃ y, AtDegrees p k N z.suffix y (f N z)

theorem continuing (late : 15 ≤ k) (gap : a < ceiling k)
    {f : Cost (History k rh grh D)} (fast : Rate a f)
    (run : Local p f) (link : Enters q p) :
    ContinuingCost q k rh grh := by
  refine ⟨1,0,?_⟩
  have joint := ((overhead k).widen fast.sign).add fast
  filter_upwards [fits late gap joint,run] with N bound atStep
  intro test good pos
  refine ⟨D N,?_⟩
  intro w t z d long miss hit
  let x : History k rh grh D N := ⟨⟨test,w⟩,good,pos,long,t,miss,d,z,hit⟩
  obtain ⟨_,v⟩ := atStep x
  have l := (link x.yes v).trans (bound x)
  simpa using l.trans (Nat.le_add_left _ 1)

end
end BitYDispatch
set_option linter.hashCommand false in
#print axioms BitYDispatch.continuing
