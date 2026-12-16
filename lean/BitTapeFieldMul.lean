module

public import BitTapeFieldCore

@[expose] public section

/-! Multiplication of two keyless coefficients. The singleton mask block
is built from the first operand, used once, then completely erased.
The second operand temporarily receives an empty key. -/
namespace BitTape.FieldMul
open BitTape.Field (word literal framed)
open SparseBitField (seedWord)
open SparseSolverField (Seed)
open SparseSequentialBits (prod)
open SparseRecoveryCodec (Code)
open BitTape.Sparse (encode)
set_option synthInstance.maxSize 4096
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
variable {k : ℕ}

inductive Stage where
  | first | second | clear | done
  deriving DecidableEq

instance : Fintype Stage := ⟨{.first,.second,.clear,.done},by intro i;cases i <;> simp⟩

def idle : Stack → Cmd Cell := fun _=>.stay
def push (c : Cell) : Stack → Cmd Cell
  | .right => .push c
  | _ => .stay
def pop : Stack → Cmd Cell
  | .right | .dst => .pop
  | _ => .stay

def head : Rule Stack Cell Stage
  | .first,_ => (.second,push .sep)
  | .second,_ => (.done,push .mark)
  | _,_ => (.done,idle)

def tail : Rule Stack Cell Stage
  | .first,_ => (.second,pop)
  | .second,_ => (.clear,pop)
  | .clear,h =>
    match h .masks with
    | some _ => (.clear,fun
      | .masks => .pop
      | _ => .stay)
    | none => (.done,idle)
  | .done,_ => (.done,idle)

theorem head_stopped : Stopped head .done := fun _=>rfl
theorem tail_stopped : Stopped tail .done := fun _=>rfl

theorem attach (f a b m : L) :
    Runs head .first (hold f a b m []) .done (hold f a (framed b) m []) 2 := by
  have h : Runs head .first (hold f a b m []) .second (hold f a (.sep::b) m []) 1 :=
    .one rfl (by intro i; cases i <;> rfl)
  exact h.trans (.one rfl (by intro i; cases i <;> rfl))

theorem clear (f a b m z : L) :
    Runs tail .clear (hold f a b m z) .done (setup f a b z) (m.length+1) := by
  induction m with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons c m ih =>
    have h : Runs tail .clear (hold f a b (c::m) z) .clear (hold f a b m z) 1 :=
      .one rfl (by intro i; cases i <;> rfl)
    exact (h.trans ih).mono (by simp;omega)

theorem detach (f a b m z : L) :
    Runs tail .first (hold f a (framed b) m (framed z))
      .done (setup f a b z) (m.length+3) := by
  have h : Runs tail .first (hold f a (framed b) m (framed z))
      .second (hold f a (.sep::b) m (.sep::z)) 1 :=
    .one rfl (by intro i; cases i <;> rfl)
  have g : Runs tail .second (hold f a (.sep::b) m (.sep::z))
      .clear (hold f a b m z) 1 :=
    .one rfl (by intro i; cases i <;> rfl)
  exact ((h.trans g).trans (clear f a b m z)).mono (by omega)

abbrev PC := (MaskPrepare.PC ⊕ Stage) ⊕ (ScaleRun.State ⊕ Stage)
def start : PC := .inl (.inl MaskPrepare.start)
def done : PC := .inr (.inr .done)

def rule : Rule Stack Cell PC :=
  chain (chain (prepare.wire MaskPrepare.rule) MaskPrepare.done head .first)
    (.inr .done) (chain (scale.wire ScaleRun.rule) .done tail .first) (.inl .start)

theorem stopped : Stopped rule done :=
  chain_stopped _ _ _ (chain_stopped _ _ _ tail_stopped)

def price (k : ℕ) := 1000*(k+1)^3

theorem price_le (k : ℕ) :
    MaskPrepare.price k 1+1+2+1+(4+1*ScaleRun.fee 0 k+1+(1*(k*(k+1)+1)+3)) ≤ price k := by
  unfold MaskPrepare.price ScaleRun.fee price
  nlinarith only [Nat.zero_le k,Nat.zero_le (k*k),Nat.zero_le (k*k*k)]

theorem run (s : Seed k) (a b : Code k) :
    let f := seedWord s
    Runs rule start (setup (literal f) (word a) (word b) [])
      done (setup (literal f) (word a) (word b) (word (prod f a b))) (price k) := by
  let f := seedWord s
  let m := MaskGen.result f [(0,a)]
  have h := (MaskPrepare.run s [(0,a)]).wire prepare (setup (literal f) (word a) (word b) [])
  rw [Field.word_source,show FieldWord.literal (seedWord s) = literal f from rfl,prepare_put,prepare_put] at h
  have t := h.follow (prepare.stopped MaskPrepare.stopped) (attach (literal f) (word a) (word b) m)
  have sc := (ScaleRun.scale_run s 0 (d:=[(0,a)]) (x:=[(0,b)]) rfl).wire scale
    (setup (literal f) (word a) [] [])
  change Runs _ _ (scale.put _ (ScaleRun.setup (output 0 [(0,encode b)]) m []))
    _ (scale.put _ (ScaleRun.setup (output 0 [(0,encode b)]) m (output 0 [(0,encode (prod f a b))])))
    (4+1*ScaleRun.fee 0 k) at sc
  rw [scale_put,scale_put,Field.frame_eq,Field.frame_eq] at sc
  have right := sc.follow (scale.stopped ScaleRun.stopped)
    (detach (literal f) (word a) (word b) m (word (prod f a b)))
  have size : m.length = 1*(k*(k+1)+1) := MaskGen.length_result _ _
  rw [size] at right
  exact (t.follow (chain_stopped _ _ _ head_stopped) right).mono (price_le k)

theorem halts (s : Seed k) (a b : Code k) (p : ℕ) (r : Stream) :
    let f := seedWord s
    (compile rule done).Halts r
      (enter start (setup (literal f) (word a) (word b) []) p)
      (enter done (setup (literal f) (word a) (word b) (word (prod f a b))) p) (2*price k) :=
  (run s a b).halts stopped p r

end BitTape.FieldMul
#print axioms BitTape.FieldMul.halts
