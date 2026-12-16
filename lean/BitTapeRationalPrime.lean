module

public import BitTapeRationalIndex

@[expose] public section

/-! For one prime factor, form the Cantor key, raw residue modulo
the supplied N and the unsigned product of the two multiplicities.
Both products use full double width, including leading zeros. -/
namespace BitTape.Rational.Build
open BitTape.Reduce (L)
open BitXHeap (encode value value_encode)
open Pick.Scalar (num)
open BitTape.Mod.Update (low_eq num_length)
open LiteralPublicRational (Entry code)
open FifthSignedSourceWord (RationalKey)
open NativeMixedLedger (FieldSlot slotID Family Archive)
open Pick.Content (Code item together seq many nat coords factors atoms line bundle summary coordinates)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 14000
variable {N w k B j m p : ℕ}

namespace Prime

inductive Port where
  | mult | prime | order | modulus | key | residue | product | copy | square
  deriving DecidableEq
instance : Fintype Port := ⟨{.mult,.prime,.order,.modulus,.key,.residue,.product,.copy,.square},
  by intro i;cases i <;> simp⟩
def bank (m p e n k r a c u : L) : Store Port Cell
  | .mult => m
  | .prime => p
  | .order => e
  | .modulus => n
  | .key => k
  | .residue => r
  | .product => a
  | .copy => c
  | .square => u

def start (m p e n : L) := bank m p e n [] [] [] [] []
def ready (m n k r a : L) := bank m [] [] n k r a [] []

def squareLink : Link Rect.Stack Port where
  toSlot
    | .left => some .prime
    | .right => some .copy
    | .acc => some .square
    | _ => none
  fromSlot
    | .prime => some .left
    | .copy => some .right
    | .square => some .acc
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl

def indexLink : Link Index.I Port where
  toSlot
    | .src => some .square
    | .out => some .key
    | _ => none
  fromSlot
    | .square => some .src
    | .key => some .out
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl

def orderLink : Link Rect.Stack Port where
  toSlot
    | .left => some .mult
    | .right => some .order
    | .acc => some .product
    | _ => none
  fromSlot
    | .mult => some .left
    | .order => some .right
    | .product => some .acc
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl

def remLink : Link Mod.Rem.Port Port where
  toSlot
    | .x => some .prime
    | .d => some .modulus
    | .r => some .residue
  fromSlot
    | .prime => some .x
    | .modulus => some .d
    | .residue => some .r
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl

def copy : Block Port := Block.copy .prime .copy (by decide)
def square := squareLink.call (Rect.rule false) .seed .done (Rect.stopped false)
def index := indexLink.call Index.rule .first .done Index.stopped
def order := orderLink.call (Rect.rule false) .seed .done (Rect.stopped false)
def residue := remLink.subcall Mod.Rem.block
def before := (copy.seq square).seq index
def rest := residue.seq order
def erase : Block Port := ((Block.clear .prime).seq (Block.clear .order)).seq (Block.clear .copy)
def program := (before.seq rest).seq erase
def price (B n : ℕ) := Rect.price B B + Rect.price B B + Mod.Rem.price B n + 14*B+23

theorem mul {x y : ℕ} (hx : x<2^B) (hy : y<2^B) :
    Runs (Rect.rule false) .seed (Rect.setup (num B x) (num B y) []) .done
      (Rect.setup (num B x) (num B y) (num (B+B) (x*y))) (Rect.price B B) := by
  have h := Rect.runs_exact false (encode B x) (encode B y)
  simp only [Rect.result,Bool.false_eq_true,ite_false,Rect.mulBits_eq,
    BitXHeap.encode_length,value_encode hx,value_encode hy] at h
  rw [num,num,num,low_eq,low_eq,low_eq]
  exact h

variable {e : ℕ}
theorem exec (pos : 0<N) (width : 0<B) (hm : m<2^B) (hp : p<2^B) (he : e<2^B) :
    program.Exec (start (num B m) (num B p) (num B e) (num N.size N))
      (ready (num B m) (num N.size N) (num (B+B) (code (.prime p))) (num N.size (p%N))
        (num (B+B) (m*e))) (price B N.size) := by
  let a := num B m
  let x := num B p
  let y := num B e
  let n := num N.size N
  let u := num (B+B) (p*p)
  let k := num (B+B) (code (.prime p))
  let r := num N.size (p%N)
  let t := num (B+B) (m*e)
  have c : copy.Exec (start a x y n) (bank a x y n [] [] [] x []) (3*x.length+4) :=
    Block.copy_exec _ _ (by decide) rfl rfl rfl (by intro i h;cases i <;> first | rfl | exact (h rfl).elim)
  have q : square.Exec (bank a x y n [] [] [] x []) (bank a x y n [] [] [] x u) (Rect.price B B) :=
    squareLink.invoke (Rect.stopped false) (mul hp hp)
      (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl)
      (by intro i h;cases i <;> first | rfl | cases h)
  have pp : p*p<2^(B+B) := by rw [pow_add]; exact Nat.mul_self_lt_mul_self hp
  have ix : index.Exec (bank a x y n [] [] [] x u) (bank a x y n k [] [] x []) (4*(B+B)+4) :=
    indexLink.invoke Index.stopped (Index.run pp (by omega))
      (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl)
      (by intro i h;cases i <;> first | rfl | cases h)
  have v : residue.Exec (bank a x y n k [] [] x []) (bank a x y n k r [] x []) (Mod.Rem.price B N.size) :=
    remLink.subrun (Mod.Rem.exec_nat pos (Nat.lt_size_self N) hp)
      (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl)
      (by intro i h;cases i <;> first | rfl | cases h)
  have z : order.Exec (bank a x y n k r [] x []) (bank a x y n k r t x []) (Rect.price B B) :=
    orderLink.invoke (Rect.stopped false) (mul hm he)
      (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl)
      (by intro i h;cases i <;> first | rfl | cases h)
  have d : (Block.clear Port.prime).Exec (bank a x y n k r t x []) (bank a [] y n k r t x []) (x.length+2) :=
    Block.clear_exec _ rfl rfl (by intro i h;cases i <;> first | rfl | exact (h rfl).elim)
  have f : (Block.clear Port.order).Exec (bank a [] y n k r t x []) (bank a [] [] n k r t x []) (y.length+2) :=
    Block.clear_exec _ rfl rfl (by intro i h;cases i <;> first | rfl | exact (h rfl).elim)
  have g : (Block.clear Port.copy).Exec (bank a [] [] n k r t x []) (ready a n k r t) (x.length+2) :=
    Block.clear_exec _ rfl rfl (by intro i h;cases i <;> first | rfl | exact (h rfl).elim)
  refine ((((c.seq q).seq ix).seq (v.seq z)).seq ((d.seq f).seq g)).mono ?_
  simp only [price,x,y,num_length]
  omega

end Prime
end BitTape.Rational.Build
#print axioms BitTape.Rational.Build.Prime.exec
