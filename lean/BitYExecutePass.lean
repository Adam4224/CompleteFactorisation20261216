module

public import BitYCallbackVisits
public import BitYExecuteCharge
public import BitYExecuteSeeds
public import Batteries.Tactic.OpenPrivate

@[expose] public section

/-! The only branch whose price must include the private driver.
Keep both the typed source record and its concrete runtime capture. -/
namespace BitYExecute
open BitXCode BitYCost BitYSeedBuild BitYSparseCode BitYFeasible
open BitYReaders (Reads Reply Tags somePair)
open BitXCode (index)
open BitYBaseCalls (Coefficients)
open BitYArithmetic (primeCode)
noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 10500000
open BitYSetup (get Produced RSeed)
open LateOpenedFieldColumns (Seed)
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)
open RoughFieldProbeComposition (Records)
open NativeLiteralPrimeTest (test)
open BitYVisits (unique reached)
open BitPublicAttempt (Ready)
open BitDenseSeededWatchdog (Runtime)
open ReachedVerifiedFactorOutput (Factor)
open LateOpenedProbePayoff (Data)
open BitIntegerProbeCursor (recordForm)
open RoughSourcedProbeCursor (initial)
open BitDenseSeededWatchdog (exactForm auxAccepted)

variable {k N n m : ℕ} [NeZero N]

structure Pass (k N n m : ℕ) [NeZero N] (w : List Bool) (ρ x y : T) where
  ready : Ready k N
  pos : 0 < N
  loaded : Loaded k N n m x y ρ
  S : Seed N n (M N)
  U : Seed N m (fieldHeight k N)
  sx : RSeed N n (M N) S x
  sy : RSeed N m (fieldHeight k N) U y
  hx : Coefficients N n x
  hy : Coefficients N m y
  p : Records n m
  t : List Bool
  ok : initial (k:=k) test S U w = some (.row p,t)
  r : T
  produced : Produced k N n m p r
  u : T
  built : Within dataExpr (cap hook r (.bits t) ρ) u 3000

namespace Pass
variable {w : List Bool} {ρ x y : T} (P : Pass k N n m w ρ x y)
  (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)

include P rh grh in
theorem supports : 0 < FifthIncoming.envSize (M N) ∧
    0 < FifthIncoming.envSize (fieldHeight k N) :=
  BitXSetup.reachedSupports P.ready P.S P.U test (NativeLiteralPrimeTest.correct rh grh) P.ok

theorem cert : RoughSourcedProbeCursor.Certificate P.S P.U P.ready.2.1 P.ready.positiveBits
    (P.supports rh grh).1 (P.supports rh grh).2 P.p :=
  RoughSourcedProbeCursor.certify test (NativeLiteralPrimeTest.correct rh grh) P.S P.U
    P.ready.2.1 P.ready.positiveBits (P.supports rh grh).1 (P.supports rh grh).2 P.ok

noncomputable def D : Data k N n m :=
  RoughSourcedProbeCursor.data P.S P.U P.ready.2.1 P.ready.positiveBits
    (P.supports rh grh).1 (P.supports rh grh).2 P.ready.widths P.p (P.cert rh grh)

theorem same : ∀ i, recordForm P.p (P.cert rh grh).size i = ((P.D rh grh).P i).form :=
  exactForm P.S P.U P.ready.2.1 P.ready.positiveBits (P.supports rh grh).1 (P.supports rh grh).2
    P.ready.widths P.p (P.cert rh grh)

theorem aux : ∃ fs, (P.D rh grh).auxResult = .row fs :=
  auxAccepted P.S P.U P.ready.2.1 P.ready.positiveBits (P.supports rh grh).1 (P.supports rh grh).2
    P.ready.widths P.p (P.cert rh grh)

noncomputable def runtime : Runtime (P.D rh grh) (Option (Factor N) × List Bool) :=
  fun probes table sound form _ _ bits =>
    BitXUncut.continued (P.D rh grh) probes rh grh table sound form P.pos bits

noncomputable def capture := save ρ P.r P.t P.u

def Paid (B : ℕ) : Prop :=
  BitYSetup.Reached (P.cert rh grh).size (P.same rh grh)
    (NativeLiteralPrimeTest.correct rh grh) P.t P.r (rest P.capture)
    (chargedEnv k N n m x y P.r P.t P.capture) B

end Pass
end
end BitYExecute
#print axioms BitYExecute.Pass.same
#print axioms BitYExecute.Pass.aux
