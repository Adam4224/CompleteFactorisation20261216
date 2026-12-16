module

public import PhysicalRationalEarlyLaw
public import LatePacketSurvival
public import NativeLateMainJointLaw
public import LateUniformOpenedProbes

@[expose] public section

/-! Astra 6.2. Integrate the real first-gcd exits on both limiting
rational packet streams. A proper divisor scores one immediately. -/
noncomputable section
namespace LatePacketStopped
open FifthIncoming FifthIncomingPublic OriginalAuxiliaryPool
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight)
open OriginalPhysicalSetupPool (execute physical)
open PhysicalRationalGcd (Packet received supportedAux)
open PhysicalRationalEarlyLaw (one pool gate one_gate pool_gate pool_zero stoppedPay gate_le_stoppedPay)
open FieldIncidences (Form)
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 17000

def withSetup {N n m : ℕ} [NeZero N] (S : ℕ→ℕ→Form (n+2)) (T : ℕ→ℕ→Form (m+2))
    (value : FieldDraw→List FieldDraw→ℝ) (a : FieldDraw) (as : List FieldDraw) : ℝ :=
  match execute (physical (N:=N) S) (physical (N:=N) T) a as with
  | .factor _ _ => 1
  | .failed => 0
  | .row _ => value a as

variable {k N n m : ℕ} (large : 64≤N.size)
def stopped (test : ℕ→Bool) [NeZero N] (S : ℕ→ℕ→Form (n+2)) (T : ℕ→ℕ→Form (m+2))
    (value : FieldDraw→List FieldDraw→ℝ) :=
  one (NativeLateMainRootTape.originalSampler k N large) (M N) (n+2) N.size (fun t=>
    pool (AuxiliaryActualRootLaw.sampler N large) (fieldHeight k N) (m+2) N.size N.size
      (stoppedPay (N:=N) test S T (fun _=>1) value t))

theorem original (test : ℕ→Bool) [NeZero N] (S : ℕ→ℕ→Form (n+2)) (T : ℕ→ℕ→Form (m+2))
    (value : FieldDraw→List FieldDraw→ℝ) :
    PhysicalRationalEpochTape.one test (NativeLateMainRootTape.originalSampler k N large) (M N) (n+2) N.size
      (fun a=>PhysicalRationalEpochTape.pool test (AuxiliaryActualRootLaw.sampler N large)
        (fieldHeight k N) (m+2) N.size N.size (withSetup (N:=N) S T value a))≤
    stopped (k:=k) large test S T (withSetup (N:=N) S T value) := by
  let aux:=AuxiliaryActualRootLaw.sampler N large
  let f:=withSetup (N:=N) S T value
  rw [←one_gate]
  apply PhysicalRationalEarlyLaw.one_mono
  intro t
  have point (ts : List (Packet (fieldHeight k N) N.size)) :=
    gate_le_stoppedPay (N:=N) test S T (fun _=>1) (fun _=>zero_le_one) f
      (fun a as h=>by simp only [f,withSetup,h]) (fun a as d pf h=>by simp only [f,withSetup,h]) t ts
  have average:=PhysicalRationalEarlyLaw.pool_mono aux (fieldHeight k N) (m+2) N.size N.size _ _ point
  apply le_trans _ average
  cases h : received test t with
  | none =>
    have e : gate test (A:=fieldHeight k N) f t=(fun _=>0) := funext (fun _=>by simp [gate,h])
    rw [e,pool_zero]
    rfl
  | some a =>
    have e : gate test (A:=fieldHeight k N) f t=(fun ts=>(supportedAux test ts).elim 0 (f a)) :=
      funext (fun _=>by simp [gate,h])
    rw [e,pool_gate]
    rfl
end LatePacketStopped
set_option linter.hashCommand false in
#print axioms LatePacketStopped.original
