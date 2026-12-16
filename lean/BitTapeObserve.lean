module

public import BitTapeSample
public import BitTapeReverse

@[expose] public section

/-! Observe a Krylov stream, restore chronological order and return the
final vector too. The consumed tally tape becomes the output tape. -/
namespace BitTape.Observe
open SparseSolverField (Seed)
open SparseSupportTranspose (Table)
open SparseRecoveryCodec (Code)
open SparseBitField (seedWord)
open BitSparseIndexed (observe)
open BitTape.Pass (vector weight)
open BitTape.Sample (samples prepared)
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 5500000
set_option maxRecDepth 30000

abbrev Stack := Option Sample.Stack
local instance eqSample : DecidableEq Sample.PC := inferInstance
abbrev PC := Sample.Loop ⊕ Reverse.PC
abbrev L := List Cell

def setup (p : Sample.Prepared) (x counter : L) :=
  Repeat.pair counter (Sample.store p x [])

def port : Ports Reverse.Stack Stack where
  slot
    | .src => some .out
    | .tmp => some .middle
    | .dst => none
  owner
    | some .out => some .src
    | some .middle => some .tmp
    | none => some .dst
    | _ => none
  own := by intro i; cases i <;> rfl
  unique := by
    rintro (_|j) i h
    · cases i <;> first | rfl | cases h
    · cases j <;> cases i <;> first | rfl | cases h

theorem placed (p : Sample.Prepared) (x r y : L) :
    port.put (setup p x []) (Reverse.setup r y) = Repeat.pair y (Sample.store p x r) := by
  funext i
  rcases i with _|j
  · rfl
  · cases j <;> rfl

def start : PC := .inl Repeat.start
def done : PC := .inr Reverse.done
def rule : Rule Stack Cell PC :=
  chain Sample.loop Repeat.done (port.wire Reverse.rule) Reverse.start

theorem stopped : Stopped rule done := chain_stopped _ _ _ (port.stopped Reverse.stopped)

def price (a b m n w k t : ℕ) := Sample.price a b m n w k t+1+(2*(t*(k+1))+t+1)

theorem price_le (a b m n w k t : ℕ) :
    2*price a b m n w k t ≤ 240*(t+1)*(a+b+m+n+1)*(w+k+3)^2 := by
  unfold price Sample.price Sample.fee Dot.price ScaleRun.fee Advance.fee Half.price
  ring_nf
  omega

variable {m n k w : ℕ}

theorem tape_length (xs : List (Code k)) :
    ((xs.map Sparse.encode).flatMap ScaleRun.maskRow).length = xs.length*(k+1) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul]
    simp [ScaleRun.maskRow,bits,Nat.add_comm]

variable (s : Seed k) (fw : Table m (List (Fin n))) (bw : Table n (List (Fin m)))
variable (d : Table m (Code k)) (e : Table n (Code k)) (u : Table m (Code k))

theorem run (hm : m≤2^w) (hn : n≤2^w) (t : ℕ) (x : Table m (Code k)) :
    let p := prepared s fw bw d e u w
    let last := (Iterate.step s fw bw d e)^[t] x
    Runs rule start (setup p (vector w x) (Sample.counter t))
      done (setup p (vector w last) ((samples s fw bw d e u t x).flatMap ScaleRun.maskRow))
      (price (weight fw) (weight bw) m n w k t) := by
  intro p last
  have a := Sample.loops s fw bw d e u hm hn t x
  have b := (Reverse.run (samples s fw bw d e u t x)).wire port (setup p (vector w last) [])
  rw [placed,placed,Reverse.price,Sample.size_samples] at b
  unfold samples at b
  rw [tape_length,(BitSparseIndexed.observe_visits _ fw bw d e u x t).1] at b
  exact a.follow (Repeat.stopped _ _ _) b

theorem halts (hm : m≤2^w) (hn : n≤2^w) (t : ℕ) (x : Table m (Code k)) (p : ℕ) (r : Stream) :
    let a := prepared s fw bw d e u w
    let last := (Iterate.step s fw bw d e)^[t] x
    (compile rule done).Halts r
      (enter start (setup a (vector w x) (Sample.counter t)) p)
      (enter done (setup a (vector w last)
        ((samples s fw bw d e u t x).flatMap ScaleRun.maskRow)) p)
      (240*(t+1)*(weight fw+weight bw+m+n+1)*(w+k+3)^2) := by
  intro a last
  exact ((run s fw bw d e u hm hn t x).toMachine stopped p r).mono
    (price_le _ _ _ _ _ _ _) |>.halts (by simp [compile,enter])

theorem finite : Finite Stack ∧ Finite Cell ∧ Finite (Control Stack Cell PC) :=
  ⟨inferInstance,inferInstance,inferInstance⟩

end BitTape.Observe
#print axioms BitTape.Observe.halts
#print axioms BitTape.Observe.finite
