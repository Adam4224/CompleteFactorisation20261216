module

public import BitTapeOrderRecoverPrep
public import BitTapeOrderTriples

@[expose] public section

/-! Full physical ordered-root recovery with no external arithmetic
parameters. The accepted seed is exactly the first checked source hit. -/
namespace BitTape.Order.Recover
open LiteralPublicOrder (Word multiply_length)
open LiteralPublicSquare (derivativeWord)
open BitPublicOrderClock BitPublicLiftClock
open BitTape.Order.Stream (L word)
open BitTape.Order.Add (Port bank)
open BitTape.Order.Lift (Slot Mem put fuel)
open BitTape.Order.Height (budget)
set_option maxHeartbeats 2900000
set_option maxRecDepth 9000

def triplesLink : Link Triples.Port Slot where
  toSlot
    | .low => some 0
    | .target => some 21
    | .fuel => some 19
    | .width => some 5
    | .out => some 22
  fromSlot i := match i.val with
    | 0 => some .low
    | 21 => some .target
    | 19 => some .fuel
    | 5 => some .width
    | 22 => some .out
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; fin_cases i <;> cases h <;> rfl

def ports : Link Slot Port where
  toSlot i := match i.val with
    | 0 => some .x
    | 9 => some .y
    | 22 => some .out
    | _ => none
  fromSlot
    | .x => some 0
    | .y => some 9
    | .out => some 22
  forward := by intro i j h; fin_cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

def keep (i : Slot) := decide (i.val=0 ∨ i.val=9 ∨ i.val=22)

def block := ports.subcall ((enter.seq (triplesLink.subcall Triples.block)).seq (Sweep.program keep))

def price (d r : ℕ) := (10010000+28*d)*r

theorem charge (A : ℕ) (l p : Word) (T R : ℕ) :
    2*(20*setupDebit A l p+36*T-(10*l.length+28)+1+Triples.price l.length R)+0+2 ≤
      price l.length (T+R+setupDebit A l p) := by
  have h := setup_bound A l p
  have a : 10*l.length+28 ≤ 20*setupDebit A l p+36*T := by omega
  unfold Triples.price Triples.genericPrice Triples.outerFee Triples.middleFee Triples.innerFee
    Triples.layerPrice Triples.baseFee price
  have e := Nat.sub_add_cancel a
  have c : (5000000+2*l.length+9+4*l.length+10+4*l.length+10+4*l.length+10)*R =
      5000039*R+14*(l.length*R) := by ring
  rw [c,Nat.add_mul 10010000,Nat.mul_add (28*l.length),Nat.mul_add (28*l.length),
    mul_assoc 28 l.length R]
  omega

theorem exec (A : ℕ) (l p : Word) (pos : 0<l.length) (hp : p.length=l.length) :
    block.Exec (bank (word l) (word p) [])
      (bank (word l) (word p) (Seed.result (recoverRun A l p).1))
      (price l.length (recoverRun A l p).2) := by
  let t := (budget l p).size
  let q := targetRun A l p
  let scan := triplesRun A l.length (seedRun A l q.1 t)
  let v := put (target A l p) 22 (Seed.result scan.1)
  let s := put (Height.pack l p) 22 (Seed.result scan.1)
  have h := enter_exec A l p pos hp
  have triple := triplesLink.subrun (m:=target A l p) (s:=v)
    (Triples.exec A l q.1 t pos (target_length A l p pos))
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by intro i e;fin_cases i <;> first | rfl | cases e)
  have init : ∀ i,keep i=false → (Height.pack l p i).length≤0 := by
    intro i e;fin_cases i <;> first | exact absurd e (by decide) | exact le_rfl
  have last : Sweep.retain keep v=s := by funext i;fin_cases i <;> rfl
  have run := (h.seq triple).sweep keep init last
  apply Block.Exec.mono (ports.subrun run (by intro i;fin_cases i <;> rfl)
    (by intro i;fin_cases i <;> rfl) (by intro i e;cases i <;> cases e))
  exact charge A l p q.2 scan.2

theorem paid (A : ℕ) (l p : Word) (pos : 0<l.length) (hp : p.length=l.length) :
    block.Paid (bank (word l) (word p) [])
      (bank (word l) (word p) (Seed.result (LiteralPublicSquare.recoverPrepared l p)))
      (2*price l.length (recoverRun A l p).2) := by
  rw [←recover_value A]
  exact (exec A l p pos hp).paid

end BitTape.Order.Recover
#print axioms BitTape.Order.Recover.paid
