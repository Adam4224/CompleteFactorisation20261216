module

public import BitTapePrivateGenusSource

@[expose] public section

/-! Mount a physical divisor scan, the packet loop, and a final short
serialization on disjoint internal tapes. -/
noncomputable section
namespace BitTape.Private.Genus
open BitXCode (T num)
open TreeIO (state tape width token)
open BitTape.Compact (bin)
open BitTape.Pair (Port setup)
open BitYPre (outcomeTree reportedTree)
open GuardedCantorRecognition (cutoff)
open SmallDivisor (out)
set_option maxHeartbeats 6500000
set_option maxRecDepth 34000

abbrev Wide := Port ⊕ Packets.Port

def packets : Link Packets.Port Wide where
  toSlot i := some (.inr i)
  fromSlot
    | .inl _ => none
    | .inr i => some i
  forward := by intro i j e; cases e; rfl
  backward := by intro j i e; cases j <;> cases e <;> rfl

def portsA : Port→Wide
  | .x => .inl .x
  | .arg => .inl .arg
  | .first => .inr .x
  | .second => .inr .packet

def portsB : Port→Wide
  | .x => .inl .x
  | .arg => .inl .arg
  | .first => .inr .localState
  | .second => .inr .active

def portsF : Port→Wide
  | .x => .inl .x
  | .arg => .inl .arg
  | .first => .inr .frozen
  | .second => .inl .second

def portsOut : Port→Wide
  | .x => .inl .x
  | .arg => .inr .held
  | .first => .inl .first
  | .second => .inl .second

def cableA := Private.link portsA (by intro x y h; cases x <;> cases y <;> cases h <;> rfl)
def cableB := Private.link portsB (by intro x y h; cases x <;> cases y <;> cases h <;> rfl)
def cableF := Private.link portsF (by intro x y h; cases x <;> cases y <;> cases h <;> rfl)
def cableOut := Private.link portsOut (by intro x y h; cases x <;> cases y <;> cases h <;> rfl)

def declare := (TreeIO.body bootCode).draw.seq (Suspend.step divCode sealCode Divide.block.draw)

def mount := (cableA.subcall (RawPair.block projectionA)).seq
  ((cableB.subcall (RawPair.block projectionB)).seq (cableF.subcall (RawPair.block projectionF)))

def erase : List Wide := [.inl .x,.inr .x,.inr .packet,.inr .localState,.inr .frozen]

def finish := (cableOut.subcall (RawPair.block endCode)).seq
  ((Clear.block erase).seq (Block.move (Sum.inl Port.first) (Sum.inl Port.x) (by decide)))

def invoke := mount.draw.seq ((packets.drawSub Packets.block).seq finish.draw)

def node := (declare.seq (Private.hide invoke))

def prepared (a z d : ℕ) (v : T) (flag : Bool) :=
  Sum.elim (state (packed a z d v) false) (Packets.ready a z d 0 flag)

def loadedA (a z d : ℕ) (v : T) : Store Wide Cell :=
  Sum.elim (state (packed a z d v) false) (fun i=>match i with
    | .x => bin a | .packet=>tape (packet a z) | _=>[])

def loadedB (a z d : ℕ) (v : T) : Store Wide Cell :=
  Sum.elim (state (packed a z d v) false) (Packets.ready a z d 0 false)

def bootPrice (a z d : ℕ) (v : T) :=
  RawPair.price projectionA (packed a z d v) 0 a (token (packet a z)) (selectFee a z d)+
  RawPair.price projectionB (packed a z d v) 0 (token (num d)) (decide (0<d)).toNat (selectFee a z d)+
  RawPair.price projectionF (packed a z d v) 0 (present v).toNat 0 20+2

theorem mount_exec (a z d : ℕ) (v : T) : mount.Exec (Block.fill Packets.Port (state (packed a z d v) false))
    (prepared a z d v (present v)) (bootPrice a z d v) := by
  have A := cableA.subrun (m:=Block.fill Packets.Port (state (packed a z d v) false)) (s:=loadedA a z d v)
    (RawPair.run (rawA a z d v)) (by intro i;cases i <;> rfl)
    (by intro i;cases i <;> first | rfl | exact TreeIO.bin_token _) (by
      rintro (i|i) e
      · cases i <;> first | rfl | cases e
      · cases i <;> first | rfl | cases e)
  have B := cableB.subrun (m:=loadedA a z d v) (s:=loadedB a z d v)
    (RawPair.run (rawB a z d v)) (by intro i;cases i <;> rfl)
    (by intro i;cases i <;> first | rfl | exact TreeIO.bin_token _) (by
      rintro (i|i) e
      · cases i <;> first | rfl | cases e
      · cases i <;> first | rfl | cases e)
  have F := cableF.subrun (m:=loadedB a z d v) (s:=prepared a z d v (present v))
    (RawPair.run (rawF a z d v)) (by intro i;cases i <;> rfl)
    (by intro i;cases i <;> rfl) (by
      rintro (i|i) e
      · cases i <;> first | rfl | cases e
      · cases i <;> first | rfl | cases e)
  refine (A.seq (B.seq F)).mono ?_
  unfold bootPrice
  omega

end BitTape.Private.Genus
