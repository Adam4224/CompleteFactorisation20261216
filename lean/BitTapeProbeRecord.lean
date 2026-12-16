module

public import BitTapeOpeningReader
public import BitTapeScanRun
public import BitTapeProbePrice

@[expose] public section

/-! Re-run the numerical parser on precisely the prefix it consumed.
The auxiliary stream supplied to the probe family is independent of
the stored setup bits. -/
noncomputable section
namespace BitTape.Probe
open BitXCode (T num)
open BitYCost (Within Call)
open BitYSeed (fast_mainDegree fast_auxiliaryDegree unary_count binary_count)
open BitSeedSelection.IntegerSchedule (mainDegree_eq auxiliaryDegree_eq)
open BitPublicAttempt (Ready mainIndex auxiliaryIndex)
open BitYBackend (Rate)
open BitYSetup (σ Assembled sizeFast)
open BitTape.Opening (head parser bill reader record)
open NativeLiteralPrimeTest (test correct)
open FairStoppedSuffix (Reader)
open LateAuxiliarySchedule (base)
open Filter
set_option maxHeartbeats 6000000
set_option maxRecDepth 40000
set_option synthInstance.maxSize 32000
variable {k N K q : ℕ} {u w t : List Bool}

def header (k N : ℕ) (u : List Bool) := ScanReader.buffer (head k N) u
def seed := T.snd (.fst .arg)
def idx := T.fst seed
def input := T.snd seed
def nCode := BitYDispatch.subTwo (.app (BitYSeed.unary fast_mainDegree) input)
def mCode := BitYDispatch.subTwo (.app (.app (BitYSeed.binary fast_auxiliaryDegree) idx) input)
def back := T.app (.lam ScanReader.reverseCode) (.mk (.fst (.fst .arg)) (.literal .nil))
def source := T.app (.literal (.pair parser .nil)) (.mk seed back)
def rows := T.fst (.snd (.fst (.fst source)))
def table := T.mk input (.mk nCode (.mk mCode rows))
def program := T.fst (BitYSetup.probe input (.app (BitYSeed.unary sizeFast) input)
  table (.literal .nil) (.snd .arg))
def frame (k N : ℕ) (u w : List Bool) :=
  T.pair (.pair (header k N u) (.bits w)) (.pair program .nil)
def setup (k N n : ℕ) := bill k N+BitYDispatch.setup k N+24*n+150
def budget (k K q N n : ℕ) :=
  4*setup k N n+(N.size+2)^BitYSeed.exp sizeFast+cap k K q N+100

theorem input_eval : Within input (frame k N u w) (num N) 5 :=
  Within.arg.left.right.right

theorem replay [NeZero N] (r : Ready k N) {p : record k N}
    (e : (reader r).read u=some (.row p,[])) (w : List Bool) :
    ∃ x, Assembled (mainIndex N) (auxiliaryIndex k N) p x ∧
      Within table (frame k N u w) (σ N (mainIndex N) (auxiliaryIndex k N) x)
        (setup k N u.length) := by
  let ρ := frame k N u w
  obtain ⟨v,ev,h⟩ := Opening.receipt r u
  rw [e] at h
  obtain ⟨_,rfl,x,y,rfl,hx,_⟩ := h
  have a : Within seed ρ (head k N) 4 := Within.arg.left.right
  have n := BitYDispatch.takeTwo (unary_count fast_mainDegree a.right)
  have m := BitYDispatch.takeTwo (binary_count fast_auxiliaryDegree a.left a.right)
  rw [mainDegree_eq (NeZero.pos N)] at n
  rw [auxiliaryDegree_eq (NeZero.pos N)] at m
  have b : Within (.fst (.fst .arg)) ρ (.bits u.reverse) 4 := Within.arg.left.left
  have g := ScanReader.reverse u.reverse [] ρ
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at g
  have d := Within.app Within.lam (Within.mk b Within.literal) g
  have f := Within.app Within.literal (Within.mk a d) ev
  have rr := f.left.left.snd.fst
  refine ⟨_,hx.2.1,(Within.mk a.right (Within.mk n (Within.mk m rr))).mono ?_⟩
  unfold setup BitYDispatch.setup
  rw [mainDegree_eq (NeZero.pos N),auxiliaryDegree_eq (NeZero.pos N)]
  omega

end BitTape.Probe
#print axioms BitTape.Probe.replay
