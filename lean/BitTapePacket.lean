module

public import BitTapePacketVec
public import BitTapePacketMark

@[expose] public section

/-! The physical sparse packet controller uses four preserved unary
templates, five outputs and three shared local stacks. -/
namespace BitTape.Packet
open SparseSolverField (Seed)
open LiteralSparsePacket (write writeVec)
open BitTape.Field (poly)
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

inductive Stack where
  | j | m | n | k | mark | d | e | v | u | tmp | save | mirror
  deriving DecidableEq
instance : Fintype Stack :=
  ⟨{.j,.m,.n,.k,.mark,.d,.e,.v,.u,.tmp,.save,.mirror},by intro i;cases i <;> simp⟩
def setup (j m n k : ℕ) (z d e v u : L) : Store Stack Cell
  | .j => tally j
  | .m => tally m
  | .n => tally n
  | .k => tally k
  | .mark => z
  | .d => d
  | .e => e
  | .v => v
  | .u => u
  | _ => []

def markPort : Ports Mark.Stack Stack where
  slot
    | .len => .j
    | .out => .mark
    | .tmp => .tmp
  owner
    | .j => some .len
    | .mark => some .out
    | .tmp => some .tmp
    | _ => none
  own := by intro i;cases i <;> rfl
  unique := by intro slot i h;cases slot <;> first | contradiction | (cases h;rfl)

theorem mark_put (j m n k : ℕ) (z d e v u o : L) :
    markPort.put (setup j m n k z d e v u) (Mark.st j o []) =
      setup j m n k o d e v u := by funext i; cases i <;> rfl

def dPort : Ports Vec.Stack Stack where
  slot
    | .len => .m
    | .width => .k
    | .out => .d
    | .tmp => .tmp
    | .save => .save
    | .mirror => .mirror
  owner
    | .m => some .len
    | .k => some .width
    | .d => some .out
    | .tmp => some .tmp
    | .save => some .save
    | .mirror => some .mirror
    | _ => none
  own := by intro i;cases i <;> rfl
  unique := by intro slot i h;cases slot <;> first | contradiction | (cases h;rfl)

theorem d_put (j m n k : ℕ) (z d e v u o : L) :
    dPort.put (setup j m n k z d e v u) (Vec.st m k o [] 0 0) =
      setup j m n k z o e v u := by funext i; cases i <;> rfl

def ePort : Ports Vec.Stack Stack where
  slot
    | .len => .n
    | .width => .k
    | .out => .e
    | .tmp => .tmp
    | .save => .save
    | .mirror => .mirror
  owner
    | .n => some .len
    | .k => some .width
    | .e => some .out
    | .tmp => some .tmp
    | .save => some .save
    | .mirror => some .mirror
    | _ => none
  own := by intro i;cases i <;> rfl
  unique := by intro slot i h;cases slot <;> first | contradiction | (cases h;rfl)

theorem e_put (j m n k : ℕ) (z d e v u o : L) :
    ePort.put (setup j m n k z d e v u) (Vec.st n k o [] 0 0) =
      setup j m n k z d o v u := by funext i; cases i <;> rfl

def vPort : Ports Vec.Stack Stack where
  slot
    | .len => .m
    | .width => .k
    | .out => .v
    | .tmp => .tmp
    | .save => .save
    | .mirror => .mirror
  owner
    | .m => some .len
    | .k => some .width
    | .v => some .out
    | .tmp => some .tmp
    | .save => some .save
    | .mirror => some .mirror
    | _ => none
  own := by intro i;cases i <;> rfl
  unique := by intro slot i h;cases slot <;> first | contradiction | (cases h;rfl)

theorem v_put (j m n k : ℕ) (z d e v u o : L) :
    vPort.put (setup j m n k z d e v u) (Vec.st m k o [] 0 0) =
      setup j m n k z d e o u := by funext i; cases i <;> rfl

def uPort : Ports Vec.Stack Stack where
  slot
    | .len => .m
    | .width => .k
    | .out => .u
    | .tmp => .tmp
    | .save => .save
    | .mirror => .mirror
  owner
    | .m => some .len
    | .k => some .width
    | .u => some .out
    | .tmp => some .tmp
    | .save => some .save
    | .mirror => some .mirror
    | _ => none
  own := by intro i;cases i <;> rfl
  unique := by intro slot i h;cases slot <;> first | contradiction | (cases h;rfl)

theorem u_put (j m n k : ℕ) (z d e v u o : L) :
    uPort.put (setup j m n k z d e v u) (Vec.st m k o [] 0 0) =
      setup j m n k z d e v o := by funext i; cases i <;> rfl

abbrev PC := Mark.PC ⊕ Vec.PC ⊕ Vec.PC ⊕ Vec.PC ⊕ Vec.PC
def start : PC := .inl .draw
def done : PC := .inr (.inr (.inr (.inr .done)))
def rule : Draw.Rule Stack Cell PC :=
  Draw.chain (Draw.wire markPort Mark.rule) .done
    (Draw.chain (Draw.wire dPort Vec.rule) .done
      (Draw.chain (Draw.wire ePort Vec.rule) .done
        (Draw.chain (Draw.wire vPort Vec.rule) .done (Draw.wire uPort Vec.rule) .next)
        (.inl .next))
      (.inl .next))
    (.inl .next)
theorem stopped : Draw.Stopped rule done :=
  Draw.chain_stopped _ _ _ (Draw.chain_stopped _ _ _ (Draw.chain_stopped _ _ _
    (Draw.chain_stopped _ _ _ (Draw.wire_stopped uPort Vec.stopped))))
theorem finite : Finite Stack ∧ Finite (Control Stack Cell PC) :=
  ⟨inferInstance,inferInstance⟩

variable {j m n k : ℕ}

abbrev Data (j m n k : ℕ) := KalaiExactCoin.Word j × Seed.Tape k (Fin m) (Fin n)
def result (t : Data j m n k) :=
  setup j m n k (bits (KalaiExactCoin.encode j t.1)) (poly (List.ofFn t.2.1.1))
    (poly (List.ofFn t.2.1.2)) (poly (List.ofFn t.2.2.1)) (poly (List.ofFn t.2.2.2))

def price (j m n k : ℕ) := 2*j+(3*m+n)*(3*k+5)+20

theorem run (t : Data j m n k) :
    Draw.Runs rule start (setup j m n k [] [] [] [] []) done (result t)
      (write t) (price j m n k) := by
  let z := bits (KalaiExactCoin.encode j t.1)
  let d := poly (List.ofFn t.2.1.1)
  let e := poly (List.ofFn t.2.1.2)
  let v := poly (List.ofFn t.2.2.1)
  have p := (Mark.run (KalaiExactCoin.encode j t.1)).wire markPort (setup j m n k [] [] [] [] [])
  rw [LiteralSparsePacket.encode_length,mark_put,mark_put] at p
  have a := (Vec.run t.2.1.1).wire dPort (setup j m n k z [] [] [] [])
  rw [d_put,d_put] at a
  have b := (Vec.run t.2.1.2).wire ePort (setup j m n k z d [] [] [])
  rw [e_put,e_put] at b
  have c := (Vec.run t.2.2.1).wire vPort (setup j m n k z d e [] [])
  rw [v_put,v_put] at c
  have f := (Vec.run t.2.2.2).wire uPort (setup j m n k z d e v [])
  rw [u_put,u_put] at f
  have h := p.follow (Draw.wire_stopped markPort Mark.stopped)
    (a.follow (Draw.wire_stopped dPort Vec.stopped)
    (b.follow (Draw.wire_stopped ePort Vec.stopped)
    (c.follow (Draw.wire_stopped vPort Vec.stopped) f)))
  simp only [write,List.append_assoc]
  apply h.mono
  unfold price Vec.price
  nlinarith

theorem halts (t : Data j m n k) (p : ℕ) (w : Stream) (h : Draw.Covers w p (write t)) :
    (Draw.compile rule done).Halts w (enter start (setup j m n k [] [] [] [] []) p)
      (enter done (result t) (p+(j+(3*m+n)*k))) (2*price j m n k) := by
  have a := (run t).halts stopped p w h
  rw [LiteralSparsePacket.write_length] at a
  exact a

end BitTape.Packet
#print axioms BitTape.Packet.halts
