module

public import BitTapeOpeningParse
public import BitTapeOffer
public import BitTapeDFSLoop
public import BitTapeSmallDivisorDecode

@[expose] public section

noncomputable section
namespace BitTape.Opening
open BitXCode (T num)
open BitTape.Pair (Port setup)
open BitTape.Compact (bin)
open BitYPre (reportedTree)
open BitPublicAttempt (Ready)
open MainInternalChildLoop (Outcome)
open TreeIO (width tape)
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000
set_option synthInstance.maxSize 23000
variable {k N : ℕ} {w t u : List Bool}

def link : Link Port Port where
  toSlot
    | .x => some .x
    | .second => some .second
    | _ => none
  fromSlot
    | .x => some .x
    | .second => some .second
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl


def state (w : List Bool) (x : T) (b : Bool) := setup (tape x) (bits w.reverse) [] (bin b.toNat)
def waiting (k N : ℕ) (w : List Bool) := state w (buffer k N w) true
def stopped (w : List Bool) (o : Outcome N (record k N)) := state w (reportedTree (divisor o)) false

def limit (k N : ℕ) := 10*bill k N+1
def room (k N : ℕ) := 20*(limit k N+k.size+N.size+1)+visits k N (limit k N)
def fee (k N : ℕ) := TreeIO.fee code (room k N)
def query := link.subcall (TreeIO.body code)
def lap := Offer.block.seq query.draw
def process := query.draw.seq (lap.again .second)
def work (k N : ℕ) := fee k N+1+(limit k N*(fee k N+9)+1)

theorem buffer_size (k N : ℕ) (w : List Bool) :
    width (buffer k N w) ≤ 4*(w.length+k.size+N.size)+5 := by
  unfold buffer head
  rw [TreeIO.pair_width,TreeIO.pair_width]
  have a := Genus.width_bits w.reverse
  rw [List.length_reverse] at a
  have := Genus.width_num k
  have := Genus.width_num N
  omega

variable [NeZero N] (r : Ready k N)
theorem ask (len : w.length≤limit k N) :
    let y := returned k N w ((reader r).read w)
    query.Exec (waiting k N w) (state w y.1 y.2) (fee k N) := by
  let y := returned k N w ((reader r).read w)
  have a := buffer_size k N w
  have b : width y.1 ≤ 4*(w.length+k.size+N.size)+5 := by
    unfold y
    cases (reader r).read w with
    | none => exact a
    | some z =>
      obtain ⟨o,t⟩ := z
      exact (Genus.width_result (divisor o)).trans (by omega)
  have l : width (buffer k N w)+width y.1+visits k N w.length≤room k N := by
    unfold room visits
    omega
  have p := (TreeIO.each code).choose_spec (buffer k N w) y.1 y.2 (visits k N w.length)
  have q := p.trans (Nat.pow_le_pow_left (Nat.add_le_add_right l 2) _)
  apply link.subrun ((TreeIO.one (parse r w)).mono (Nat.le_of_add_right_le q))
  · intro i;cases i <;> rfl
  · intro i;cases i <;> rfl
  · intro i h;cases i <;> first | rfl | cases h

theorem offer (b : Bool) (w : List Bool) :
    Offer.block.Exec (waiting k N w) (waiting k N (w++[b])) [b] 6 := by
  unfold waiting state buffer
  rw [List.reverse_append]
  exact Offer.exec (head k N) w.reverse b

theorem step (b : Bool) (len : (w++[b]).length≤limit k N) :
    let p := w++[b]
    let y := returned k N p ((reader r).read p)
    lap.Exec (waiting k N w) (state p y.1 y.2) [b] (6+1+fee k N) :=
  (offer b w).seq (ask r len).draw

end BitTape.Opening
#print axioms BitTape.Opening.step
