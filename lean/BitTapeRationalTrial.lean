module

public import BitTapeRationalFlat
public import BitTapePickEndpoint

@[expose] public section

/-! Feed the selected rows to the rational side for every sample.
The arithmetic workspace is private. All persistent archive and
selection tapes are returned exactly as left by the earlier trial. -/
noncomputable section
namespace BitTape.Rational.Trial
open BitYBackend (Call Final Rate)
open LateAuxiliarySchedule (base)
open BitPrivateInitializedSlot (raw)
open _root_.Filter
open BitTape.Pick
open BitTape.Pick.Live (actual)
open BitTape.Pick.Finish (m n packet sample)
open SparseSolverField (Seed width)
open BitTape.Law (seeds)
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 36000
set_option synthInstance.maxSize 200000
variable {k N : ℕ}
variable (x : Call k N) (s : Seed (width (Fintype.card (Fin x.rows)))) (i : Fin x.rows)
variable (xs : Stage.Log N)

inductive Extra where
  | width | denoms | acc | fail | factor
  deriving DecidableEq

instance : Fintype Extra := ⟨{.width,.denoms,.acc,.fail,.factor},by intro i;cases i <;> simp⟩

abbrev Stack := Finish.Stack ⊕ Extra

def trialLink : Link Finish.Stack Stack where
  toSlot i := some (.inl i)
  fromSlot
    | .inl i => some i
    | .inr _ => none
  forward := by intro i j h;cases h;rfl
  backward := by rintro (j|j) i h <;> cases h; rfl

def ratLink : Link Build.Flat.Port Stack where
  toSlot
    | .width => some (.inr .width)
    | .denoms => some (.inr .denoms)
    | .acc => some (.inr .acc)
    | .fail => some (.inr .fail)
    | .factor => some (.inr .factor)
    | .words => some (.inl (.inl (.inr .rows)))
    | .modulus => some (.inl (.inr .modulus))
    | _ => none
  fromSlot
    | .inr .width => some .width
    | .inr .denoms => some .denoms
    | .inr .acc => some .acc
    | .inr .fail => some .fail
    | .inr .factor => some .factor
    | .inl (.inl (.inr .rows)) => some .words
    | .inl (.inr .modulus) => some .modulus
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by
    rintro (((j|j)|j)|j) i h
    · contradiction
    · cases j <;> cases h; rfl
    · cases j <;> cases h; rfl
    · cases j <;> cases h <;> rfl

def trial := trialLink.drawSub Finish.program
def rational := ratLink.subcall Build.Flat.program
def program := trial.seq rational.draw
def machine := Draw.compile program.rule program.done

def bank (v : Store Finish.Stack Cell) (z f g : L) : Store Stack Cell
  | .inl j => v j
  | .inr .width => Build.zeros (Build.Live.width x)
  | .inr .denoms => Build.Prepare.source x.F
  | .inr .acc => z
  | .inr .fail => f
  | .inr .factor => g

def initial (start : ℕ) := bank x (Finish.initial x s i xs start) [] [] []

def out (clock : ℕ) (ans : Answer) :=
  Build.Live.outcome x (selected x.archive ans) clock

def result (clock start : ℕ) (t : sample x s) :=
  let y := out x clock (BitSparseCost.canonical s (actual x) i t).reply
  bank x (Finish.result x s i xs clock start t)
    (Rational.result y .acc) (Rational.result y .fail) (Rational.result y .factor)

def steps := Finish.steps x xs + 1 + Build.Flat.steps x
def time := Finish.time x xs + 2 + 2*Build.Flat.steps x

theorem price_eq : 2*steps x xs = time x xs := by
  rw [steps,Nat.mul_add,Nat.mul_add,Nat.mul_one,Finish.price_eq]
  rfl

theorem trial_run (big : 1<N) (clock start : ℕ) (v : packet x)
    (order : (xs.map Prod.fst).Pairwise (·<·)) (fit : ∀ a∈xs, a.1 < raw k N) :
    trial.Exec (initial x s i xs start)
      (bank x (Finish.result x s i xs clock start (seeds s (actual x) v)) [] [] [])
      (LiteralSparsePacket.write v) (Finish.steps x xs) := by
  apply trialLink.drawRun (Finish.run x s i xs big clock start v order fit)
  · intro j;rfl
  · intro j;rfl
  · rintro (j|j) h
    · contradiction
    · cases j <;> rfl

theorem rational_run (big : 1<N) (good : Build.Live.Ready x) (clock start : ℕ) (t : sample x s) :
    rational.Exec (bank x (Finish.result x s i xs clock start t) [] [] [])
      (result x s i xs clock start t) (Build.Flat.steps x) := by
  let ans := (BitSparseCost.canonical s (actual x) i t).reply
  apply ratLink.subrun (Build.Flat.exec x big good (selected x.archive ans)
    (selected_le x.archive ans) clock)
  · intro j;cases j <;> simp only [Build.Flat.initial,Build.Flat.bank,Link.get,ratLink,bank,Finish.result,Finish.bank,Finish.clear,Finish.pending,Join.result,Join.bank]; rfl
  · intro j;cases j <;> simp only [Build.Flat.final,Build.Flat.bank,Link.get,ratLink,result,bank,Finish.result,Finish.bank,Finish.clear,Finish.pending,Join.result,Join.bank] <;> rfl
  · rintro (((j|j)|j)|j) h
    · rfl
    · rfl
    · rfl
    · cases j <;> cases h

theorem run (big : 1<N) (good : Build.Live.Ready x) (clock start : ℕ) (v : packet x)
    (order : (xs.map Prod.fst).Pairwise (·<·)) (fit : ∀ a∈xs, a.1 < raw k N) :
    program.Exec (initial x s i xs start) (result x s i xs clock start (seeds s (actual x) v))
      (LiteralSparsePacket.write v) (steps x xs) := by
  have h := (trial_run x s i xs big clock start v order fit).seq
    (rational_run x s i xs big good clock start (seeds s (actual x) v)).draw
  rwa [List.append_nil] at h

end BitTape.Rational.Trial
#print axioms BitTape.Rational.Trial.run
