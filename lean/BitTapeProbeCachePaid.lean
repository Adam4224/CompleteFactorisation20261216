module

public import BitTapeProbeCachePrice
public import BitTapeProbeCacheSource
public import BitTapeOrderControl

@[expose] public section

/-! The setup and probe prefixes enter on the actual compact tapes.
Clear the duplicate fair-bit prefix and replace the transcript with
the short callable packet. All other registers are preserved. -/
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
open Compact (Stack bin)
open BitYCutoff (f)
open BitZPrice (index)
open TreeIO (tape)
variable {v : List Bool} {K q t : ℕ}

def start := Order.Control.one (I:=Stack) (fun _ i =>
    if i=.flag then .push (.bit true) else .stay)
def block := ((Block.clear Stack.clock).seq start).seq (Opening.wire.subcall (TreeIO.body producer))
def output (k N : ℕ) (p : T) :=
  Compact.setup (bin N) (bin (index k N)) (bin (f k N)) [] (tape p) []

theorem run {p : T} {n : ℕ}
    (h : (TreeIO.body producer).Exec (TreeIO.state (buffer (header k N u) v) true)
      (TreeIO.state p false) n) :
    block.Exec (stage₃ k N u v) (output k N p) (v.length+2+1+1+1+n) := by
  let y := buffer (header k N u) v
  let z := Compact.setup (bin N) (bin (index k N)) (bin (f k N)) [] (tape y) (bin 1)
  have c := Block.clear_exec (m:=stage₃ k N u v) (s:=output k N y)
    (a:=bits v.reverse) .clock rfl rfl (by intro i e;cases i <;> first | rfl | cases (e rfl))
  rw [show (bits v.reverse).length=v.length by simp [bits]] at c
  have a : start.Exec (output k N y) z 1 := by
    apply Order.Control.exec
    intro i;cases i <;> rfl
  apply (c.seq a).seq
  apply Opening.wire.subrun h
  · intro i;cases i <;> rfl
  · intro i;cases i <;> rfl
  · intro i e;cases i <;> first | rfl | cases e

theorem physical [NeZero N] (l : Load k N) (x : l.D.Probes)
    (ok : Valid k N) (ready : Access k K q N) (geo : FieldsSmall k N)
    (r : Ready k N) (e : Main.setup r u=some (.row l.p,[]))
    (seen : (family l).read v=some (some x,[]))
    (len : u.length≤limit k N) (short : v.length≤t) :
    block.Exec (stage₃ k N u v) (output k N (packet l x u)) (t+2+1+1+1+work k K q N t) := by
  have h := generate l x ok ready geo r e seen
  have a : width (header k N u) ≤ size k N :=
    (Opening.buffer_size k N u).trans (by unfold size;omega)
  have b := small l x geo
  have w := Genus.width_bits v.reverse
  rw [List.length_reverse] at w
  have z : TreeIO.visits (buffer (header k N u) v) (packet l x u) (fuel k K q N u.length v.length)
      ≤ volume k K q N t := by
    unfold volume TreeIO.visits buffer packet fuel budget setup
    rw [TreeIO.pair_width,TreeIO.pair_width]
    omega
  have d := (TreeIO.one h).mono (TreeIO.cubic_bound producer _ _ false _ _ z)
  exact (run d).mono (by unfold work;omega)

variable {X : ℕ → Type}
theorem allowance_rate (late : 15≤k) :
    Rate (X:=X) 0 (fun N _ => allowance k N (limit k N)) := by
  have b := Opening.bill_rate (X:=X) late
  have lim : Rate (X:=X) 0 (fun N _ => limit k N) := ((Rate.c 10).left b).add (.c 1)
  have st : Rate (X:=X) 0 (fun N _ => setup k N (limit k N)) :=
    ((b.add (Opening.poly (BitYDispatch.small_setup k))).add ((Rate.c 24).left lim)).add (.c 150)
  have a : Rate (X:=X) 0 (fun N _ => BitYSeedBuild.total k N) := b.mono
    (Eventually.of_forall (fun N _ => by unfold Opening.bill;omega))
  exact (((Rate.c 5).left st).add a).add (.c 4000)

theorem complete (late : 15≤k) :
    ∃ s : ℕ → ℕ, Rate (X:=fun _ => Unit) (3*base k/2) (fun N _ => s N) ∧
      ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (r : Ready k N) (l : Load k N) (u v : List Bool),
        u.length≤limit k N → Main.setup r u=some (.row l.p,[]) →
        ∀ x, (family l).read v=some (some x,[]) →
          block.Exec (stage₃ k N u v) (output k N (packet l x u)) (s N) := by
  obtain ⟨K,q,h⟩ := Probe.valid late
  obtain ⟨V,j,g⟩ := access_ok late
  have len := length_rate (X:=fun _ => Unit) late K q
  have b := rate late V j (d:=bound k K q) len
  have short := len.widen (show base k/2≤3*base k/2 by linarith only [len.sign])
  have one := (Rate.c (X:=fun _ => Unit) 1).widen b.sign
  refine ⟨fun N => bound k K q N+2+1+1+1+work k V j N (bound k K q N),
    ((((short.add ((Rate.c 2).widen b.sign)).add one).add one).add one).add b,?_⟩
  filter_upwards [valid late,g,fields_small late,h] with N ok ready geo eh
  intro nz r l u v small e x seen
  have up := Observe.limit (eh r l.p u ((Opening.reads r u).trans e) l rfl) seen
  apply physical l x ok ready geo r e seen small
  unfold bound ScanReader.limit
  unfold budget setup at *
  omega

end BitTape.Probe.Cache
#print axioms BitTape.Probe.Cache.complete
#print axioms BitTape.Probe.Cache.allowance_rate
