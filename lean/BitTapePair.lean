module

public import BitTapeClockVisit
public import BitTapeExtract
public import BitTapePack
public import BitTapeCompact
public import BitZGate

@[expose] public section

/-! Lower a two-integer tree computation directly to deterministic tapes.
The wrapper uses the zero-batch evaluator. Both values are returned in
canonical low-first representation with the first input preserved. -/
namespace BitTape.Pair
open BitXCode (T num)
open BitXHeap (encode)
open BitXHeap.Tree (Rep)
open BitTape.Compact (bin)
open Arena (L)
set_option maxRecDepth 10000
set_option maxHeartbeats 700000

inductive Port where
  | x | arg | first | second
  deriving DecidableEq

instance : Fintype Port :=
  ⟨{.x,.arg,.first,.second},by intro i; cases i <;> simp⟩

def setup (x k a b : L) : Store Port Cell
  | .x => x
  | .arg => k
  | .first => a
  | .second => b

def input (N k : ℕ) := setup (bin N) (bin k) [] []
def staged (N k : ℕ) := setup (bin N) [] (bin (BitYBatch.pack k 0)) []
def output (N a b : ℕ) := setup (bin N) [] (bin a) (bin b)

def packing : Link Pack.Stack Port where
  toSlot
    | .index => some (.arg)
    | .out => some (.first)
    | _ => none
  fromSlot
    | .arg => some (.index)
    | .first => some (.out)
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro j i h; cases j <;> cases h <;> rfl

def pull : Link (Arena.Stack 32) Port where
  toSlot
    | .input => some (.x)
    | .index => some (.first)
    | .data => some (.second)
    | _ => none
  fromSlot
    | .x => some (.input)
    | .first => some (.index)
    | .second => some (.data)
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro j i h; cases j <;> cases h <;> rfl


def core (p : T) := (Clock.segment p).seq Extract.block
def block (p : T) := (packing.subcall Pack.block).seq (pull.subcall (core p))

def cost (N k n a b : ℕ) :=
  let y := (BitYBatch.pack k 0).size
  Pack.price k 0+1+(Arena.segmentCost N.size y n+1+Extract.price (N.size+y+n) a.size b.size n)

theorem prep (N k : ℕ) : (packing.subcall Pack.block).Exec (input N k) (staged N k) (Pack.price k 0) :=
  packing.subrun (Pack.exec k 0) (by intro i; cases i <;> rfl)
    (by intro i; cases i <;> rfl) (by intro i h; cases i <;> first | rfl | cases h)

variable {p : T} {N k n a b : ℕ}

theorem finish {t : BitXHeap.State 32 (BitYBatch.labels p)}
    (v : BitXHeap.Valid t N) (rep : Rep t.mem t.top (.pair (num a) (num b)) (t.ptr 4))
    (top : t.top≤N.size+(BitYBatch.pack k 0).size+n)
    {o : List Bool} (len : o.length≤n)
    (run : (Clock.segment p).Exec (Clock.entryBank p N k) (Arena.bank t o)
      (Arena.segmentCost N.size (BitYBatch.pack k 0).size n)) :
    (block p).Exec (input N k) (output N a b) (cost N k n a b) := by
  have e := Extract.exec (x:=a) (y:=b) v rep o
  rw [v.input] at e
  have r := pull.subrun (run.seq e) (m:=staged N k) (s:=output N a b)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by intro i h; cases i <;> first | rfl | cases h)
  apply ((prep N k).seq r).mono
  unfold cost Extract.price Arena.price
  dsimp only
  gcongr

theorem exec (h : BitYCost.Within p (BitXCursor.Heap.inputCode N k []) (.pair (num a) (num b)) n) :
    (block p).Exec (input N k) (output N a b) (cost N k (BitZGate.fuel p N k n) a b) := by
  obtain ⟨t,⟨m,le,path⟩,label,rep⟩ := BitZGate.lift h
  obtain ⟨v,top,o,len,run⟩ := Clock.visit (p:=p) (N:=N) (k:=k) path label
  apply finish (p:=p) (t:=t) (o:=o) v rep (top.trans (Nat.add_le_add_left le _)) (len.trans le)
  apply run.mono
  unfold Arena.segmentCost Arena.work Arena.tick Arena.price
  gcongr

end BitTape.Pair
#print axioms BitTape.Pair.exec
