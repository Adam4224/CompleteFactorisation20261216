module

public import BitTapeGenusFill

@[expose] public section

noncomputable section
namespace BitTape.Pre
open BitXCode (T num)
open BitXHeap (encode)
open BitTape.Compact (bin)
open Genus (answer)
open TreeIO (word tape)
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000
set_option synthInstance.maxSize 16384

inductive Port where
  | x | packet | d | flag
  deriving DecidableEq
instance : Fintype Port := ⟨{.x,.packet,.d,.flag}, by intro i;cases i <;> simp⟩

def state (n z : ℕ) (d f : List Cell) : Store Port Cell
  | .x => bin n
  | .packet => tape (.pair (num n) (num z))
  | .d => d
  | .flag => f
def ready (n z : ℕ) := state n z [] []
def got (n z : ℕ) (x : T) (f : Bool) := state n z (tape x) (bin f.toNat)

open Genus.Sample (I PC)
def sampleLink : Link I Port where
  toSlot
    | .n => some .x
    | .param => some .packet
    | .out => some .d
    | .flag => some .flag
    | _ => none
  fromSlot
    | .x => some .n
    | .packet => some .param
    | .d => some .out
    | .flag => some .flag
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl

def sample := sampleLink.drawCall Genus.Sample.rule .count .done (fun _ => rfl)
def drawCost (n z : ℕ) := 80*n.size + 10*z.size+16

theorem draw {n z : ℕ} {w : List Bool} (len : w.length=8*n.size) :
    sample.Exec (ready n z) (got n z (Genus.input n z w) true) w (drawCost n z) := by
  let p := T.pair (num n) (num z)
  have a := Genus.Sample.raw (encode n.size n) (word p) w (by simpa using len)
  have b : (word p).length ≤ 4*n.size+4*z.size+3 := by
    change TreeIO.width p ≤ _
    rw [TreeIO.pair_width]
    have := Genus.width_num n
    have := Genus.width_num z
    omega
  apply sampleLink.drawInvoke (fun _ => rfl) (a.mono (show _≤drawCost n z by simp [drawCost];omega))
  · intro i;cases i <;> rfl
  · intro i;cases i <;> rfl
  · intro j h;cases j <;> cases h

def link : Link Pair.Port Port where
  toSlot
    | .x => some .d
    | .second => some .flag
    | _ => none
  fromSlot
    | .d => some .x
    | .flag => some .second
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl

theorem lift {n z k : ℕ} {x y : T} {b : Bool} {P : Block Pair.Port}
    (h : P.Exec (TreeIO.state x true) (TreeIO.state y b) k) :
    (link.subcall P).Exec (got n z x true) (got n z y b) k :=
  link.subrun h (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl)
    (by intro i e;cases i <;> first | rfl | cases e)

def test := sample.seq (link.subcall Genus.trial).draw

theorem test_exec {n z : ℕ} (pos : 0<n) (big : 1<n)
    {b : GenusTwoCompositeDraw.Bits n} {w : List Bool}
    (h : SmallFactorStreamedTrials.tuple (SmallFactorStreamedTrials.digitInput n.size) 8 w=some (b,[]))
    (len : w.length=8*n.size) :
    test.Exec (ready n z) (got n z (answer pos big z b) false) w (drawCost n z+1+(z+2)*Genus.unit n z) := by
  have r := (draw (z:=z) len).seq (lift (Genus.run pos big h len z)).draw
  rw [List.append_nil] at r
  exact r
end BitTape.Pre
#print axioms BitTape.Pre.test_exec
