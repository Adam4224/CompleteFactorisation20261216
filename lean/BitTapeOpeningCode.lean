module

public import BitTapeObserveReader
public import BitYExecuteSeeds

@[expose] public section

noncomputable section
namespace BitTape.Opening
open BitXCode BitYCost
open BitYSeedBuild (primary secondary closure)
open BitYBaseCalls (c e)
open BitYSeed (fast_mainDegree fast_auxiliaryDegree unary_count binary_count)
open BitSeedSelection.IntegerSchedule (mainDegree auxiliaryDegree mainDegree_eq auxiliaryDegree_eq)
open BitPublicAttempt (Ready mainIndex auxiliaryIndex)
open BitYArithmetic (primeCode)
open BitYSetup (RSeed)
open NativeLiteralPrimeTest (test)
open BitOrderedBaseSeed (mainSeed auxiliarySeed)
open MainInternalChildLoop (Outcome)
open FairStoppedSuffix (Reader)
open RoughFieldProbeComposition (Records)
set_option maxHeartbeats 7000000
set_option maxRecDepth 34000
set_option synthInstance.maxSize 20000
variable {k N : ℕ} {w t : List Bool}

def head (k N : ℕ) := T.pair (num k) (num N)
def src (k N : ℕ) (w : List Bool) := T.pair (head k N) (.bits w)

def key := T.fst (.fst .arg)
def base := T.snd (.fst .arg)
def deg := BitYDispatch.subTwo (.app (BitYSeed.unary fast_mainDegree) base)
def aux := BitYDispatch.subTwo (.app (.app (BitYSeed.binary fast_auxiliaryDegree) key) base)

def parser := (((((((((YPrograms.code.BitNumericalSetupCursor.run.app key).app base).app deg).app aux).app
  (.literal .nil)).app primeCode).app (closure (primary c e) key base)).app
    (closure (secondary c e) key base)).app (.snd .arg))

def env (k N : ℕ) (w : List Bool) := T.pair (src k N w) (.pair parser .nil)
def bill (k N : ℕ) := BitYSeedBuild.total k N+BitYDispatch.setup k N+
  BitYReaders.total k N (mainDegree N-2) (auxiliaryDegree k N-2)+200

theorem key_read : Within key (env k N w) (num k) 4 := Within.arg.left.left
theorem base_read : Within base (env k N w) (num N) 4 := Within.arg.left.right

theorem paid (k N' : ℕ) [NeZero N'] (w : List Bool) :
    ∃ v, Within parser (env k N' w) v (bill k N') := by
  let ρ := env k N' w
  have h : Within key ρ (num k) 4 := key_read
  have a : Within base ρ (num N') 4 := base_read
  have b : Within (.snd .arg) ρ (.bits w) 3 := Within.arg.right
  have l := BitYDispatch.takeTwo (unary_count fast_mainDegree a)
  have r := BitYDispatch.takeTwo (binary_count fast_auxiliaryDegree h a)
  obtain ⟨x,u⟩ := BitYSeedBuild.primary_count c e h a
  obtain ⟨y,v⟩ := BitYSeedBuild.secondary_count c e h a
  have hx := BitYBaseCalls.left h a u.value
  have hy := BitYBaseCalls.right h a v.value
  obtain ⟨z,p,_⟩ := BitYReaders.run (k:=k) hx hy ρ w ρ
  have t : Within primeCode ρ (.pair primeCode.right ρ) 1 := Within.lam
  refine ⟨z,(Within.app (.app (.app (.app (.app (.app (.app (.app (.app .lam h .lam)
    a .lam) l .lam) r .lam) .literal .lam) t .lam) u .lam) v .lam) b p).mono ?_⟩
  unfold bill BitYSeedBuild.total BitYDispatch.setup
  omega

end BitTape.Opening
#print axioms BitTape.Opening.paid
