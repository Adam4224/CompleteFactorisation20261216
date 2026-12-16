module

public import BitTapeEpoch
public import BitTapeExpand
public import BitTapeDrawSubcall

@[expose] public section

/-! A bounded interpreter with three binary inputs, a single status
cell and a fixed-width factor output. The countdown tape starts blank. -/
namespace BitTape.Compact
open BitXHeap (Program encode)
open Arena (L tally)
variable {r l : ℕ}
set_option maxHeartbeats 2500000

inductive Stack where
  | x | j | f | clock | d | flag
  deriving DecidableEq

instance : Fintype Stack :=
  ⟨{.x,.j,.f,.clock,.d,.flag},by intro i; cases i <;> simp⟩


def setup (x j f c d a : L) : Store Stack Cell
  | .x => x
  | .j => j
  | .f => f
  | .clock => c
  | .d => d
  | .flag => a

def bin (n : ℕ) := bits (encode n.size n)

@[simp] theorem bin_len (n : ℕ) : (bin n).length=n.size := by simp [bin,bits]

def source (N j f : ℕ) := setup (bin N) (bin j) (bin f) [] [] []
def ready (N j f : ℕ) := setup (bin N) (bin j) [] (tally f) [] []
def output (N : ℕ) (d : Option ℕ) := setup (bin N) [] [] [] (Arena.payload N.size d) [.bit d.isSome]

def link : Link Bool Stack where
  toSlot
    | false => some .f
    | true => some .clock
  fromSlot
    | .f => some false
    | .clock => some true
    | _ => none
  forward := by intro i v h; cases i <;> cases h <;> rfl
  backward := by intro i v h; cases i <;> cases h <;> rfl

def prepare := (link.subcall Expand.block).seq (Block.clear .f)

def fee (f : ℕ) := Expand.price f.size f+1+(f.size+2)

theorem prepare_exec (N j f : ℕ) : prepare.Exec (source N j f) (ready N j f) (fee f) := by
  let m := setup (bin N) (bin j) (bin f) (tally f) [] []
  have a := link.subrun (Expand.exec (Nat.lt_size_self f)) (m:=source N j f) (s:=m)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by intro i h; cases i <;> first | rfl | cases h)
  have b := Block.clear_exec (m:=m) (s:=ready N j f) (a:=bin f) .f rfl rfl
    (by intro i h; cases i <;> first | rfl | exact False.elim (h rfl))
  rw [bin_len] at b
  exact a.seq b

def meter : Link (Arena.Meter.Port r) Stack where
  toSlot
    | none => some .clock
    | some .input => some .x
    | some .index => some .j
    | some .data => some .d
    | some .flag => some .flag
    | _ => none
  fromSlot
    | .clock => some none
    | .x => some (some .input)
    | .j => some (some .index)
    | .d => some (some .data)
    | .flag => some (some .flag)
    | _ => none
  forward := by
    rintro (_|i) v h
    · cases h; rfl
    · cases i <;> cases h <;> rfl
  backward := by intro i v h; cases i <;> cases h <;> rfl

def block (P : Program r l) :=
  prepare.draw.seq (meter.drawSub (Arena.Meter.program P))

def cost (x y f : ℕ) := fee f+1+Arena.Meter.cost x y f f

theorem exec (P : Program r l) (N j f : ℕ) (w : List Bool) (room : f≤w.length) :
    let z := invoice P N j f w
    (block P).Exec (source N j f) (output N z.result) (w.take z.draws) (cost N.size j.size f) := by
  intro z
  have e := (Epoch.unary P).exec N j f w room
  have a := (meter (r:=r)).drawRun e (m:=ready N j f) (s:=output N z.result)
    (by rintro (_|i); · rfl
        cases i <;> rfl)
    (by
      rintro (_|i)
      · rfl
      · cases i <;> try rfl
        case data =>
          change Arena.payload (encode N.size N).length _=Arena.payload N.size _
          rw [BitXHeap.encode_length])
    (by intro i h; cases i <;> first | rfl | cases h)
  exact (prepare_exec N j f).draw.seq a

def epoch (P : Program r l) : Epoch P Stack where
  block := block P
  input := source
  output := output
  status := .flag
  flag := by intros; rfl
  price N j f := cost N.size j.size f
  exec := exec P

end BitTape.Compact
#print axioms BitTape.Compact.epoch
