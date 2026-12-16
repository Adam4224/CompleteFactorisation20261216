module

public import BitTapeProbeCacheWrite
public import BitTapeProbeCacheRestore
public import BitTapeProbeRead

@[expose] public section

/-! Generate the closed table directly from the observed transcript,
enumerating indices and eliminating projection closures before export. -/
noncomputable section
namespace BitTape.Probe.Cache
open BitXCode (T num predCode)
open BitYCost (Within Call)
open BitYProbeCount (access)
open BitYFamily (slot Lookups)
open NativeMixedLedger (FieldSlot)
open TreeIO (width)
set_option maxHeartbeats 2200000
set_option maxRecDepth 38000
set_option synthInstance.maxSize 32000
variable {k N m b : ℕ}
open BitTape.PreHit
open BitPublicAttempt (Ready mainIndex auxiliaryIndex)
open NativeProbeIdealField (Population count)
open NativeInitializedField (Proposal)
open BitXCode (residue)
open BitYFlag (PricedProbe)
open BitYBackend (Rate)
open LateAuxiliarySchedule (base)
open Filter
variable {n w : ℕ} {P : Proposal N n}
open BitYSeed (fast_mainDegree fast_auxiliaryDegree unary_count binary_count)
open BitSeedSelection.IntegerSchedule (mainDegree_eq auxiliaryDegree_eq)
open BitYSetup (σ Assembled sizeFast Installed)
open BitTape.Opening (head parser reader record limit)
open NativeLiteralPrimeTest (correct)
open BitDenseSeededWatchdog (exactForm)
variable {u : List Bool}

open ScanReader (buffer)
variable {K q : ℕ} {v : List Bool}
def recovered := T.app (.lam ScanReader.reverseCode) (.mk (.fst .arg) (.literal .nil))
def again := T.app (.literal (.pair program .nil)) (.mk (.snd .arg) recovered)
def fetch := T.fst (.fst (.fst again))
def install := T.fst (.app (.literal unpack) (.mk (.snd .arg) (.literal .nil)))
def argN := T.snd (.snd (.snd .arg))
def exportBody := T.mk (.mk (.snd .arg) (.app (.lam collect) (.mk
    (.mk (.literal field) (.mk fetch (.mk (.literal BitYSetup.metadata) install)))
    (.app (BitYSeed.unary sizeFast) argN)))) (.literal (.bit false))
def producer := T.pair exportBody .nil

def fuel (k K q N len t : ℕ) :=
  budget k K q N len+24*t+setup k N len+(N.size+2)^BitYSeed.exp sizeFast+bill N (cost k N)+150

variable [NeZero N] (l : Load k N) (x : l.D.Probes)
theorem generate (ok : Valid k N) (ready : Access k K q N) (geo : FieldsSmall k N)
    (r : Ready k N) (e : Main.setup r u=some (.row l.p,[]))
    (seen : (family l).read v=some (some x,[])) :
    Call producer (buffer (header k N u) v) (.pair (packet l x u) (.bit false))
      (fuel k K q N u.length v.length) := by
  obtain ⟨a,ev,h⟩ := ready r u v l ((Opening.reads r u).trans e) x seen
  obtain ⟨y,_,t,installable⟩ := ok r l u e
  let ρ := T.pair (buffer (header k N u) v) producer
  have d : Within .arg ρ (.pair (.bits v.reverse) (header k N u)) 2 := Within.arg
  have recv := ScanReader.reverse v.reverse [] ρ
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at recv
  have rv := Within.app Within.lam (Within.mk d.left Within.literal) recv
  have f : Within fetch ρ a (budget k K q N u.length+24*v.length+70) := by
    unfold atSlots at ev
    obtain ⟨m',lim,run⟩ := ev
    cases run with
    | fst e₁ =>
      cases e₁ with
      | fst e₂ =>
        cases e₂ with
        | fst e₃ =>
          have z := Within.app Within.literal (Within.mk d.right rv) (BitYCost.exact_cost e₃)
          exact z.fst.fst.fst.mono (by omega)
  have i : Within install ρ (entry l y) (setup k N u.length+15) := by
    have run := (installable .nil unpack).mk (Within.arg (x:=T.pair (header k N u) .nil)).right
    exact (Within.app Within.literal (d.right.mk Within.literal) run).left.mono (by omega)
  have countN : Within argN ρ (num N) 5 := d.right.right.right
  have j := unary_count sizeFast countN
  have use := Within.app Within.lam
    ((Within.mk Within.literal (f.mk (Within.mk Within.literal i))).mk j)
    (collector l x geo t h ρ)
  exact Call.body (((d.right.mk use).mk Within.literal).mono (by unfold fuel;omega))

end BitTape.Probe.Cache
#print axioms BitTape.Probe.Cache.generate
