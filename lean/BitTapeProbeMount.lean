module

public import BitTapeProbeRecord
public import BitTapeScanFeed
public import BitTapeOpeningStart

@[expose] public section

/-! Feed the exact setup prefix into the probe reader, retaining the
input, schedule and fence. The control uses no numerical size bound. -/
noncomputable section
namespace BitTape.Probe
open BitTape.Compact (Stack bin)
open BitTape.Opening (stage wire head limit)
open BitYCutoff (g f)
open BitZPrice (index)
open BitYBackend (Rate)
open LateAuxiliarySchedule (base)
open BitTape.PreHit
open Filter
set_option maxHeartbeats 4500000
set_option maxRecDepth 43000
set_option synthInstance.maxSize 200000
variable {k N K q : ℕ} {u w t v : List Bool}

def keep (i : Stack) := if i=Stack.clock then none else some i
def reserve : Link Stack Stack where
  toSlot := keep
  fromSlot := keep
  forward := by intro i z h;cases i <;> cases h <;> rfl
  backward := by intro i z h;cases i <;> cases h <;> rfl

def boot := reserve.subcall OpenBoot.block
def stage₁ (k N : ℕ) (u : List Bool) :=
  Compact.setup (bin N) (bin (index k N)) (bin (f k N)) (bits u.reverse)
    (TreeIO.tape (header k N [])) (bin 1)
def stage₂ (k N : ℕ) (u : List Bool) :=
  Compact.setup (bin N) (bin (index k N)) (bin (f k N)) []
    (TreeIO.tape (ScanReader.buffer (header k N u) [])) (bin 1)
def stage₃ (k N : ℕ) (u v : List Bool) :=
  Compact.setup (bin N) (bin (index k N)) (bin (f k N)) (bits v.reverse)
    (TreeIO.tape (ScanReader.buffer (header k N u) v)) []
def prepare := boot.seq (wire.subcall ScanReader.Feed.block)
def block := prepare.draw.seq (wire.drawSub (ScanReader.process program))

theorem seq_start (k N : ℕ) (u : List Bool) :
    prepare.Exec (Opening.stage N (index k N) (f k N) 0 u) (stage₂ k N u)
      (OpenBoot.price N k (g k N)+1+(7*u.length+3)) := by
  have a : boot.Exec (Opening.stage N (index k N) (f k N) 0 u) (stage₁ k N u)
      (OpenBoot.price N k (g k N)) := by
    apply reserve.subrun (OpenBoot.exec N k (g k N) (f k N))
    · intro i;cases i <;> rfl
    · intro i;cases i <;> rfl
    · intro i h;cases i <;> first | rfl | cases h
  apply a.seq
  apply wire.subrun (ScanReader.Feed.exec (head k N) u)
  · intro i;cases i <;> rfl
  · intro i;cases i <;> rfl
  · intro i h;cases i <;> first | rfl | cases h

def size (k N : ℕ) := 4*(limit k N+k.size+N.size)+5
def time (k K q N : ℕ) :=
  OpenBoot.price N k (g k N)+1+(7*limit k N+3)+1+
    ScanReader.work program (size k N) (budget k K q N (limit k N))

theorem work_le (len : u.length ≤ limit k N) :
    ScanReader.work program (TreeIO.width (header k N u)) (budget k K q N u.length) ≤
      ScanReader.work program (size k N) (budget k K q N (limit k N)) := by
  have z : TreeIO.width (header k N u)≤ size k N := by
    unfold size
    have h : TreeIO.width (header k N u) ≤ 4*(u.length+k.size+N.size)+5 :=
      Opening.buffer_size k N u
    omega
  have d : budget k K q N u.length ≤ budget k K q N (limit k N) := by
    unfold budget setup
    omega
  have a : ScanReader.limit (budget k K q N u.length) ≤ ScanReader.limit (budget k K q N (limit k N)) := by
    unfold ScanReader.limit;omega
  have h : ScanReader.room (TreeIO.width (header k N u)) (budget k K q N u.length) ≤
      ScanReader.room (size k N) (budget k K q N (limit k N)) := by
    unfold ScanReader.room ScanReader.visits
    omega
  have rate (p : BitXCode.T) {x y : ℕ} (l : x≤y) : TreeIO.cubic p x≤TreeIO.cubic p y := by
    unfold TreeIO.cubic
    dsimp only
    unfold Arena.segmentCost Boot.price Arena.work Arena.tick Extract.price Arena.price TreeIO.gas
    gcongr
  have fee := rate (ScanReader.code program) h
  unfold ScanReader.work ScanReader.fee
  gcongr

theorem exec (len : u.length ≤ limit k N)
    (run : (ScanReader.process program).Exec (ScanReader.waiting (header k N u) [])
      (ScanReader.stopped (header k N u) v) v
        (ScanReader.work program (TreeIO.width (header k N u)) (budget k K q N u.length))) :
    block.Exec (Opening.stage N (index k N) (f k N) 0 u) (stage₃ k N u v) v (time k K q N) := by
  have g := wire.drawRun (m:=stage₂ k N u) (s:=stage₃ k N u v) run
    (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl)
    (by intro i h;cases i <;> first | rfl | cases h)
  apply ((seq_start k N u).draw.seq g).mono
  unfold time
  exact Nat.add_le_add (by omega) (work_le len)

end BitTape.Probe
#print axioms BitTape.Probe.exec
