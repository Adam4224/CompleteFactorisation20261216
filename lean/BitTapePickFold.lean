module

public import BitTapePickInitOne
public import BitTapePickPairWalk

@[expose] public section

/-! A physical private scalar fold. Start and modulus survive unchanged.
After one pass inserting a copy of the start value per pair, a single
multiplicative scan computes the power and the selected product. -/
namespace BitTape.Pick.Fold
open Scalar (num)
open Tickets (plain)
open BitTape.Mod
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 45000
variable {N w : ℕ}

abbrev L := List Cell

inductive Stack where
  | base | modulus | src | acc
  deriving DecidableEq

instance : Fintype Stack := ⟨{.base,.modulus,.src,.acc},by intro i;cases i <;> simp⟩

def bank (a n x o : L) : Store Stack Cell
  | .base => a
  | .modulus => n
  | .src => x
  | .acc => o

def oneLink : Link Scalar.Read.I Stack where
  toSlot
    | .src => some .modulus
    | .dst => some .acc
    | .tmp => none
  fromSlot
    | .modulus => some .src
    | .acc => some .dst
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl

def insertLink : Link Pairing.Stack Stack where
  toSlot
    | .src => some .src
    | .base => some .base
    | _ => none
  fromSlot
    | .src => some .src
    | .base => some .base
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl

def productLink : Link Scalar.Stack Stack where
  toSlot
    | .inl .acc => some .acc
    | .inl .modulus => some .modulus
    | .inl .mult => none
    | .inr _ => some .src
  fromSlot
    | .acc => some (.inl .acc)
    | .modulus => some (.inl .modulus)
    | .src => some (.inr ())
    | .base => none
  forward := by rintro (i|i) j h <;> cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl

def one := oneLink.call InitOne.rule .start .done InitOne.stopped
def expand := insertLink.call Pairing.rule (.take false) .done Pairing.stopped
def product := productLink.subcall (Scalar.program Update.block)
def program := (one.seq expand).seq product

def price (w n : ℕ) :=
  2*w+2+1+Pairing.price w n+1+Scalar.price w (Update.price w) (2*n)

theorem init (N w : ℕ) (a x : L) (h : 0<w) :
    one.Exec (bank a (num w N) x []) (bank a (num w N) x (num w 1)) (2*w+2) := by
  apply oneLink.invoke InitOne.stopped (InitOne.run N w h)
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro j h; cases j <;> first | rfl | cases h

theorem expand_run (a w : ℕ) (n o : L) (xs : List ℕ) :
    expand.Exec (bank (num w a) n (plain w xs) o)
      (bank (num w a) n (plain w (Pairing.insert a xs)) o) (Pairing.price w xs.length) := by
  apply insertLink.invoke Pairing.stopped (Pairing.run a w xs)
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro j h; cases j <;> first | rfl | cases h

variable [NeZero N]

theorem product_run (pos : 1<N) (fit : N<2^w) (a : L) (xs : List (ZMod N)) :
    product.Exec (bank a (num w N) (plain w (xs.map ZMod.val)) (num w 1))
      (bank a (num w N) [] (num w xs.prod.val)) (Scalar.price w (Update.price w) xs.length) := by
  have h := Scalar.residues (Update.spec (Nat.zero_lt_of_lt pos) fit) 1 xs
  rw [one_mul,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt pos] at h
  apply productLink.subrun h
  · rintro (i|i) <;> cases i <;> rfl
  · rintro (i|i) <;> cases i <;> rfl
  · intro j h; cases j <;> first | rfl | cases h

theorem run (pos : 1<N) (fit : N<2^w) (a : ZMod N) (xs : List (ZMod N)) :
    program.Exec (bank (num w a.val) (num w N) (plain w (xs.map ZMod.val)) [])
      (bank (num w a.val) (num w N) [] (num w (a^(xs.length/2)*xs.prod).val))
      (price w xs.length) := by
  have wpos : 0<w := by by_contra! eq; rw [Nat.eq_zero_of_le_zero eq,pow_zero] at fit; omega
  have h := init N w (num w a.val) (plain w (xs.map ZMod.val)) wpos
  have g := expand_run a.val w (num w N) (num w 1) (xs.map ZMod.val)
  rw [List.length_map,←Pairing.mapped] at g
  have u := product_run pos fit (num w a.val) (Pairing.insert a xs)
  rw [Pairing.prod] at u
  have bound := Pairing.length a xs
  exact ((h.seq g).seq u).mono (by unfold price Scalar.price; gcongr)

end BitTape.Pick.Fold
#print axioms BitTape.Pick.Fold.run
