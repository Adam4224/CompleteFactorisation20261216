module

public import BitTapeRationalClassify

@[expose] public section

namespace BitTape.Rational
open BitTape.Reduce (L header row row_form output_eq)
open BitXHeap (encode value value_encode)
open Pick.Scalar (num)
open BitTape.Mod.Update (low_eq num_length)
open LiteralPublicRational (Entry code grouped)
open FifthSignedSourceWord (RationalKey)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 11000
variable {N w d : ℕ} {a : Entry} {xs : List Entry}

namespace Guard
inductive Port where
  | base | modulus | factor | fail | tmp
  deriving DecidableEq
instance : Fintype Port := ⟨{.base,.modulus,.factor,.fail,.tmp},by intro i;cases i <;> simp⟩

def bank (b m g f t : L) : Store Port Cell
  | .base => b
  | .modulus => m
  | .factor => g
  | .fail => f
  | .tmp => t

def setup (b m g f : L) := bank b m g f []

def gcdLink : Link Gcd.Port Port where
  toSlot
    | .small => some .tmp
    | .large => some .factor
  fromSlot
    | .tmp => some .small
    | .factor => some .large
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl

def checkLink : Link Classify.I Port where
  toSlot
    | .base => some .base
    | .div => some .factor
    | .fail => some .fail
    | _ => none
  fromSlot
    | .base => some .base
    | .factor => some .div
    | .fail => some .fail
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl

def copyX : Block Port := Block.copy .base .tmp (by decide)
def copyN : Block Port := Block.copy .modulus .factor (by decide)
def check := checkLink.call Classify.rule .first .done Classify.stopped
def program := ((copyX.seq copyN).seq (gcdLink.subcall Gcd.block)).seq check
def price (w : ℕ) := 192*(w+1)^3 + 8*w+13

theorem exec {x : ℕ} (pos : 1<N) (hx : x<N) :
    program.Exec (setup (num N.size x) (num N.size N) [] [])
      (setup (num N.size x) (num N.size N) (Classify.divisor N.size x (x.gcd N))
        (Classify.failure (decide (x=0)))) (price N.size) := by
  let b := num N.size x
  let m := num N.size N
  let g := num N.size (x.gcd N)
  have a : copyX.Exec (setup b m [] []) (bank b m [] [] b) (3*b.length+4) :=
    Block.copy_exec _ _ (by decide) rfl rfl rfl (by intro i h;cases i <;> first | rfl | exact (h rfl).elim)
  have c : copyN.Exec (bank b m [] [] b) (bank b m m [] b) (3*m.length+4) :=
    Block.copy_exec _ _ (by decide) rfl rfl rfl (by intro i h;cases i <;> first | rfl | exact (h rfl).elim)
  have hN := Nat.lt_size_self N
  have lt := hx.trans hN
  have gc : (gcdLink.subcall Gcd.block).Exec (bank b m m [] b) (setup b m g []) (Gcd.price N.size x N) :=
    gcdLink.subrun (Gcd.exec lt hN) (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl)
      (by intro i h;cases i <;> first | rfl | cases h)
  have hg := (Nat.le_of_dvd (by omega : 0<N) (Nat.gcd_dvd_right x N)).trans_lt hN
  have size : 0<N.size := by
    by_contra! h
    rw [show N.size=0 by omega,pow_zero] at hN
    omega
  have last : check.Exec (setup b m g [])
      (setup b m (Classify.divisor N.size x (x.gcd N)) (Classify.failure (decide (x=0)))) (2*N.size+2) :=
    checkLink.invoke Classify.stopped (Classify.run lt hg size)
      (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl) (by intro i h;cases i <;> first | rfl | cases h)
  refine (((a.seq c).seq gc).seq last).mono ?_
  simp only [b,m,num_length,price]
  have := Gcd.price_bits N.size x N (Nat.size_le.mpr lt)
  omega

end Guard
end BitTape.Rational
#print axioms BitTape.Rational.Guard.exec
