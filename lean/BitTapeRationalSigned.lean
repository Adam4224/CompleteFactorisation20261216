module

public import BitTapeRationalRecord
public import BitTapeModPow
public import BitTapeSubcall

@[expose] public section

/-! Signed powers with an arbitrary starting accumulator. The
exponent width is fixed across entries and may include high zeros. -/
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

open LiteralPublicRationalEval (power)

namespace Signed

theorem half (h : Proper a) (even : a.2%2=0) (x : ZMod N) :
    power x (a.2/2) = (if negative a.1 then x⁻¹ else x)^(a.2.natAbs/2) := by
  unfold Proper at h
  cases e : negative a.1 <;> simp only [e,Bool.false_eq_true,ite_true,ite_false] at h ⊢
  · rw [show a.2/2=((a.2.natAbs/2:ℕ):ℤ) by omega]
    change power x (Int.ofNat (a.2.natAbs/2))=_
    rw [power]
  · cases z : a.2/2 with
    | ofNat i =>
      change a.2/2 = (i:ℤ) at z
      rw [power,show i=0 by omega,show a.2.natAbs/2=0 by omega,pow_zero,pow_zero]
    | negSucc i => rw [power,show a.2.natAbs/2=i+1 by omega]

theorem pow_exec [NeZero N] (z x : ZMod N) {m : ℕ} (fit : m<2^w) :
    Mod.Pow.block.Exec (Mod.Pow.setup (num N.size z.val) (num N.size x.val) (num N.size N) (num w m))
      (Mod.Pow.setup (num N.size (z*x^m).val) [] (num N.size N) []) (Mod.Pow.price N.size w) := by
  have pos := Nat.pos_of_ne_zero (NeZero.ne N)
  have h := Mod.Pow.exec pos (Nat.lt_size_self N) (ZMod.val_lt z) (ZMod.val_lt x) (low m w)
  have eq : z.val*x.val^m%N=(z*x^m).val := by
    rw [←ZMod.val_natCast,Nat.cast_mul,Nat.cast_pow,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  have v : value (low m w)=m := by rw [low_eq,value_encode fit]
  rw [v,eq] at h
  simpa only [num,low,digits_length] using h

inductive Port where
  | acc | base | modulus | exp | neg | temp
  deriving DecidableEq
instance : Fintype Port := ⟨{.acc,.base,.modulus,.exp,.neg,.temp},by intro i;cases i <;> simp⟩

def bank (a b m e n t : L) : Store Port Cell
  | .acc => a
  | .base => b
  | .modulus => m
  | .exp => e
  | .neg => n
  | .temp => t

def setup (a b m e n : L) := bank a b m e n []

def powLink : Link Mod.Pow.Port Port where
  toSlot
    | .acc => some .acc
    | .base => some .base
    | .modulus => some .modulus
    | .exponent => some .exp
  fromSlot
    | .acc => some .acc
    | .base => some .base
    | .modulus => some .modulus
    | .exp => some .exponent
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl

def Inverts (P : Block Port) (N u : ℕ) : Prop :=
  ∀ (x : ZMod N),x.val.gcd N=1 → ∀ a e : L,
    P.Exec (setup a (num N.size x.val) (num N.size N) e [])
      (bank a (num N.size x.val) (num N.size N) e [] (num N.size (x⁻¹).val)) u

def invert (P : Block Port) := (P.seq (Block.clear .base)).seq (Block.move .temp .base (by decide))
def adjust (P : Block Port) := Mod.Branch.block (invert P) .neg
def program (P : Block Port) := (adjust P).seq (powLink.subcall Mod.Pow.block)
def price (n d u : ℕ) := u+5*n+14+144*(d+1)*(n+1)^2

variable {P : Block Port} {u : ℕ}

theorem adjust_exec (inv : Inverts P N u) (x : ZMod N) (unit : x.val.gcd N=1) (a e : L) (neg : Bool) :
    (adjust P).Exec (setup a (num N.size x.val) (num N.size N) e [.bit neg])
      (setup a (num N.size (if neg then x⁻¹ else x).val) (num N.size N) e []) (u+5*N.size+13) := by
  cases neg
  · apply Block.Exec.mono (n:=1) _ (by omega)
    exact Mod.Branch.skip _ _ rfl (by intro i h;cases i <;> first | rfl | exact (h rfl).elim)
  · let b := num N.size x.val
    let m := num N.size N
    let t := num N.size (x⁻¹).val
    have c : (Block.clear Port.base).Exec (bank a b m e [] t)
        (bank a [] m e [] t) (b.length+2) :=
      Block.clear_exec _ rfl rfl (by intro i h;cases i <;> first | rfl | exact (h rfl).elim)
    have q : (Block.move Port.temp Port.base (by decide)).Exec (bank a [] m e [] t)
        (setup a t m e []) (4*t.length+7) :=
      Block.move_exec _ _ _ rfl rfl rfl rfl
        (by intro i h g;cases i <;> first | rfl | exact (h rfl).elim | exact (g rfl).elim)
    have r := ((inv x unit a e).seq c).seq q
    refine (Mod.Branch.run (invert P) .neg (s:=setup a b m e []) rfl
      (by intro i h;cases i <;> first | rfl | exact (h rfl).elim) r).mono ?_
    simp only [b,t,num_length];omega

theorem exec [NeZero N] (inv : Inverts P N u) (z x : ZMod N) (unit : x.val.gcd N=1)
    (h : Proper a) (even : a.2%2=0) (fit : a.2.natAbs<2^d) :
    (program P).Exec (setup (num N.size z.val) (num N.size x.val) (num N.size N)
        (num (d-1) (a.2.natAbs/2)) [.bit (negative a.1)])
      (setup (num N.size (z * power x (a.2/2)).val) [] (num N.size N) [] []) (price N.size d u) := by
  rw [half h even]
  let y := if negative a.1 then x⁻¹ else x
  have g := adjust_exec inv x unit (num N.size z.val) (num (d-1) (a.2.natAbs/2)) (negative a.1)
  have p := pow_exec z y (Read.half_fit fit)
  refine (g.seq (powLink.subrun p ?_ ?_ ?_)).mono ?_
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro i h;cases i <;> first | rfl | cases h
  · have a := Mod.Pow.price_le N.size (d-1)
    have b : 144*(d-1+1)*(N.size+1)^2 ≤ 144*(d+1)*(N.size+1)^2 := by gcongr;omega
    unfold price
    omega

end Signed
end BitTape.Rational
#print axioms BitTape.Rational.Signed.exec
