module

public import BitTapePreAttempt
public import BitTapePrePrologueRate
public import BitTapeRationalBranch
public import BitTapeOrderControl

@[expose] public section

noncomputable section
namespace BitTape.Pre
open BitTape.Compact (bin)
open SmallFactorBranch (Divisor)
open BitXHeap (Safe)
open SmallDivisor (out)
open PreHit (packet z trials)
open BitCantorBudgetedTrial (execute)
set_option maxHeartbeats 3000000
set_option maxRecDepth 32000
set_option synthInstance.maxSize 16384
variable {N Z i : ℕ} {w t : List Bool}

open PrePrologue (payload divisor)
open SmallDivisor (search)
open Order.Control (one)
def bootLink : Link PrePrologue.Port Port where
  toSlot
    | .x => some .x
    | .factor => some .d
    | .packet => some .packet
    | .trials => some .flag
  fromSlot
    | .x => some .x
    | .d => some .factor
    | .packet => some .packet
    | .flag => some .trials
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl

def start (N : ℕ) : Store Port Cell
  | .x => bin N
  | _ => []

def boot := (bootLink.subcall PrePrologue.block).seq (Block.clear .flag)

theorem boot_exec (big : 1<N) :
    boot.Exec (start N) (found N (z N) (divisor N)) (PrePrologue.price N+1+(3*N.size+3)) := by
  let t := state N (z N) (bin (divisor N)) (bin (PrePrologue.trials N))
  have r := bootLink.subrun (m:=start N) (s:=t) (PrePrologue.exec big)
    (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl) (by intro i h;cases i <;> cases h)
  have a := Block.clear_exec (m:=t) (s:=found N (z N) (divisor N)) (a:=bin (PrePrologue.trials N))
    .flag rfl rfl (by intro i e;cases i <;> first | rfl | cases (e rfl))
  have := PrePrologue.trials_width (Nat.zero_lt_of_lt big)
  apply (r.seq a).mono
  rw [BitTape.Compact.bin_len]
  omega

def mark (_ : View Port Cell) : Port → Cmd Cell
  | .flag => .push (.bit true)
  | _ => .stay

def divide := (((Block.copy (Port.packet) .d (by nofun)).seq (one mark)).seq
  (link.subcall SmallDivisor.block)).seq (link.subcall SmallDivisor.decode)

def division (N : ℕ) := 40*N.size+48+(z N+1)*SmallDivisor.unit N (z N)

theorem divide_exec (pos : 0<N) :
    divide.Exec (ready N (z N)) (found N (z N) (out (search N (z N)))) (division N) := by
  let a := TreeIO.tape (payload N)
  let t := state N (z N) a []
  have c := Block.copy_exec (m:=ready N (z N)) (s:=t) (a:=a) .packet .d (by nofun) rfl rfl rfl
    (by intro i e;cases i <;> first | rfl | cases (e rfl))
  have g := Order.Control.exec mark t (got N (z N) (payload N) true) (by intro i;cases i <;> rfl)
  have u := lift (n:=N) (z:=z N) (SmallDivisor.exec N (z N))
  have v := unroll (Z:=z N) (search N (z N))
  apply (((c.seq g).seq u).seq v).mono
  have := PrePrologue.payload_width pos
  unfold division a
  rw [TreeIO.tape_len]
  omega

def present (v : View Port Cell) := (v .d).isSome
def skip := one (fun (_ : View Port Cell) _ => .stay)
def check := Rational.Branch.choose present skip divide
def initial (N : ℕ) := if divisor N=0 then out (search N (z N)) else divisor N
def prepare := boot.seq check
def setupPrice (N : ℕ) := PrePrologue.price N+1+(3*N.size+3)+1+(division N+2)

theorem prepare_exec (big : 1<N) :
    prepare.Exec (start N) (found N (z N) (initial N)) (setupPrice N) := by
  apply (boot_exec big).seq
  unfold initial
  split
  next h =>
    rw [h]
    exact Rational.Branch.choose_no rfl (divide_exec (Nat.zero_lt_of_lt big))
  next h =>
    have nz := nonempty h
    have a : present (peek (found N (z N) (divisor N)))=true := by
      change (bin (divisor N)).head?.isSome=true
      cases e : bin (divisor N) with
      | nil => exact (nz e).elim
      | cons => rfl
    apply Rational.Branch.choose_yes a
    exact (Order.Control.exec _ _ _ (fun _ => rfl)).mono (by unfold division;omega)

end BitTape.Pre
#print axioms BitTape.Pre.prepare_exec
