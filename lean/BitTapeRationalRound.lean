module

public import BitTapeRationalSigned
public import BitTapeRationalGuard
public import BitTapeRationalBranch

@[expose] public section

/-! One grouped entry, including early exits. The raw parity bit doubles
as a failure marker. Early exits erase the unprocessed suffix and the
old accumulator, retaining the modulus and the exact exit signal. -/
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

namespace Round
open MainInternalChildLoop (Outcome)
open Branch (choose choose_yes choose_no)

inductive Port where
  | src | base | exp | neg | fail | active | acc | modulus | factor
  deriving DecidableEq
instance : Fintype Port := ⟨{.src,.base,.exp,.neg,.fail,.active,.acc,.modulus,.factor},
  by intro i;cases i <;> simp⟩

def bank (s z m b e n f a g : L) : Store Port Cell
  | .src => s
  | .acc => z
  | .modulus => m
  | .base => b
  | .exp => e
  | .neg => n
  | .fail => f
  | .active => a
  | .factor => g

def setup (s z m f g : L) := bank s z m [] [] [] f [] g
def frame (s : L) (z : ZMod N) := setup s (num N.size z.val) (num N.size N) [] []
def result : Outcome N (ZMod N) → Store Port Cell
  | .row z => frame [] z
  | .factor d _ => setup [] [] (num N.size N) [] (num N.size d)
  | .failed => setup [] [] (num N.size N) [.bit true] []

def drain : Block Port := (((Block.clear .base).seq (Block.clear .exp)).seq
    (Block.clear .neg)).seq (Block.clear .active)

def abort := (drain.seq (Block.clear .src)).seq (Block.clear .acc)

variable {s z m b e n f t g : L}
theorem drain_exec :
    drain.Exec (bank s z m b e n f t g) (setup s z m f g)
      (b.length+e.length+n.length+t.length+11) := by
  have x : (Block.clear Port.base).Exec (bank s z m b e n f t g)
      (bank s z m [] e n f t g) (b.length+2) :=
    Block.clear_exec _ rfl rfl (by intro i h;cases i <;> first | rfl | exact (h rfl).elim)
  have y : (Block.clear Port.exp).Exec (bank s z m [] e n f t g)
      (bank s z m [] [] n f t g) (e.length+2) :=
    Block.clear_exec _ rfl rfl (by intro i h;cases i <;> first | rfl | exact (h rfl).elim)
  have u : (Block.clear Port.neg).Exec (bank s z m [] [] n f t g)
      (bank s z m [] [] [] f t g) (n.length+2) :=
    Block.clear_exec _ rfl rfl (by intro i h;cases i <;> first | rfl | exact (h rfl).elim)
  have v : (Block.clear Port.active).Exec (bank s z m [] [] [] f t g)
      (setup s z m f g) (t.length+2) :=
    Block.clear_exec _ rfl rfl (by intro i h;cases i <;> first | rfl | exact (h rfl).elim)
  exact (((x.seq y).seq u).seq v).mono (by omega)

theorem abort_exec :
    abort.Exec (bank s z m b e n f t g) (setup [] [] m f g)
      (b.length+e.length+n.length+t.length+z.length+17+s.length) := by
  have x : (Block.clear Port.src).Exec (setup s z m f g) (setup [] z m f g) (s.length+2) :=
    Block.clear_exec _ rfl rfl (by intro i h;cases i <;> first | rfl | exact (h rfl).elim)
  have y : (Block.clear Port.acc).Exec (setup [] z m f g) (setup [] [] m f g) (z.length+2) :=
    Block.clear_exec _ rfl rfl (by intro i h;cases i <;> first | rfl | exact (h rfl).elim)
  exact ((drain_exec.seq x).seq y).mono (by omega)

def readLink : Link Read.I Port where
  toSlot
    | .src => some .src
    | .base => some .base
    | .exp => some .exp
    | .neg => some .neg
    | .odd => some .fail
    | .active => some .active
    | _ => none
  fromSlot
    | .src => some .src
    | .base => some .base
    | .exp => some .exp
    | .neg => some .neg
    | .fail => some .odd
    | .active => some .active
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl

def guardLink : Link Guard.Port Port where
  toSlot
    | .base => some .base
    | .modulus => some .modulus
    | .factor => some .factor
    | .fail => some .fail
    | _ => none
  fromSlot
    | .base => some .base
    | .modulus => some .modulus
    | .factor => some .factor
    | .fail => some .fail
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl

def powerLink : Link Signed.Port Port where
  toSlot
    | .acc => some .acc
    | .base => some .base
    | .modulus => some .modulus
    | .exp => some .exp
    | .neg => some .neg
    | _ => none
  fromSlot
    | .acc => some .acc
    | .base => some .base
    | .modulus => some .modulus
    | .exp => some .exp
    | .neg => some .neg
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl

def odd (v : View Port Cell) := v .fail == some (.bit true)
def active (v : View Port Cell) := v .active == some (.bit true)
def success (v : View Port Cell) := (v .fail == none) && (v .factor == none)
def read := readLink.call Read.rule .head .done Read.stopped
def test := guardLink.subcall Guard.program
def clearParity : Block Port := Block.clear .fail

variable (P : Block Signed.Port)
def applyPower := (powerLink.subcall (Signed.program P)).seq (Block.clear .active)
def guardUnit := test.seq (choose success (applyPower P) abort)
def even := clearParity.seq (choose active (guardUnit P) drain)
def visit := choose odd abort (even P)
def program := read.seq (visit P)

def loaded (s : L) (z x : ZMod N) (d : ℕ) (a : Entry) (f g : L) :=
  bank s (num N.size z.val) (num N.size N) (num N.size x.val) (num (d-1) (a.2.natAbs/2))
    [.bit (negative a.1)] f [.bit (decide (0<a.2.natAbs/2))] g

def raw (s : L) (z x : ZMod N) (d : ℕ) (a : Entry) :=
  loaded s z x d a [.bit (decide (a.2%2 ≠ 0))] []

theorem read_exec (r : RationalKey → ZMod N) (z : ZMod N) (h : a.2.natAbs<2^d) (w : ℕ) (s : L) :
    read.Exec (frame (row w (word (extra r) d a)++s) z) (raw s z (r a.1) d a) (Read.price w d N.size) :=
  readLink.invoke Read.stopped (Read.run r h w s) (by intro i;cases i <;> rfl)
    (by intro i;cases i <;> rfl) (by intro i h;cases i <;> first | rfl | cases h)

theorem test_exec (big : 1<N) [NeZero N] (z x : ZMod N) (d : ℕ) (a : Entry) (s : L) :
    test.Exec (loaded s z x d a [] [])
      (loaded s z x d a (Classify.failure (decide (x.val=0))) (Classify.divisor N.size x.val (x.val.gcd N)))
      (Guard.price N.size) :=
  guardLink.subrun (Guard.exec big (ZMod.val_lt x)) (by intro i;cases i <;> rfl)
    (by intro i;cases i <;> rfl) (by intro i h;cases i <;> first | rfl | cases h)

end Round
end BitTape.Rational
#print axioms BitTape.Rational.Round.read_exec
#print axioms BitTape.Rational.Round.test_exec
