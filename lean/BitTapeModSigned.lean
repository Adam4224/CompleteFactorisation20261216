module

public import BitTapeModInv
public import BitTapeRationalSigned

@[expose] public section

/-! Install the certified composite-modulus inverse into the signed
power block. The caller supplies a unit witness on negative exponents. -/
namespace BitTape.Mod.Signed

open BitTape.Pick.Scalar (num)
open BitPublicModularClock (powerRun power_value)
open LiteralPublicRational (Entry)
open FifthSignedSourceWord (RationalKey)
abbrev Port := BitTape.Rational.Signed.Port
abbrev setup := BitTape.Rational.Signed.setup

def ports : Link Inv.Port Port where
  toSlot
    | .x => some .base
    | .modulus => some .modulus
    | .out => some .temp
  fromSlot
    | .base => some .x
    | .modulus => some .modulus
    | .temp => some .out
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

def inverse : Block Port := ports.subcall Inv.block

theorem inverts {N : ℕ} (big : 1<N) :
    BitTape.Rational.Signed.Inverts inverse N (Inv.price N.size) := by
  letI : NeZero N := ⟨by omega⟩
  intro x unit a e
  have h := Inv.exec big (ZMod.val_lt x) unit
  rw [ZMod.natCast_zmod_val] at h
  apply ports.subrun h
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro i h; cases i <;> first | rfl | cases h

def block := BitTape.Rational.Signed.program inverse

def price (n d : ℕ) := BitTape.Rational.Signed.price n d (Inv.price n)

private theorem signed_value {N : ℕ} (A : ℕ) (pos : 0<N) (r : ZMod N) (e : ℤ) :
    (powerRun A r e).1 = (if e<0 then r⁻¹ else r)^e.natAbs := by
  rw [power_value A pos]
  cases e <;> simp [LiteralPublicRationalEval.power]

theorem exec {N d : ℕ} [NeZero N] (big : 1<N) (A : ℕ) (z r : ZMod N) (e : ℤ)
    (fit : e.natAbs<2^d) (unit : e<0 → r.val.gcd N=1) :
    block.Exec (setup (num N.size z.val) (num N.size r.val) (num N.size N)
        (num d e.natAbs) [.bit (decide (e<0))])
      (setup (num N.size (z*(powerRun A r e).1).val) [] (num N.size N) [] []) (price N.size d) := by
  let y := if e<0 then r⁻¹ else r
  let a := num N.size z.val
  let b := num N.size r.val
  let n := num N.size N
  let es := num d e.natAbs
  have prep : (BitTape.Rational.Signed.adjust inverse).Exec (setup a b n es [.bit (decide (e<0))])
      (setup a (num N.size y.val) n es []) (Inv.price N.size+5*N.size+13) := by
    by_cases ne : e<0
    · simp only [ne,decide_true,y,ite_true]
      exact BitTape.Rational.Signed.adjust_exec (inverts big) r (unit ne) a es true
    · simp only [ne,decide_false,y,ite_false]
      refine (Branch.skip (BitTape.Rational.Signed.invert inverse) .neg
        (m:=setup a b n es [.bit false]) (s:=setup a b n es []) rfl ?_).mono (by omega)
      intro i h
      cases i <;> first | rfl | exact (h rfl).elim
  have pow := BitTape.Rational.Signed.pow_exec z y fit
  have body := BitTape.Rational.Signed.powLink.subrun pow
    (m:=setup a (num N.size y.val) n es [])
    (s:=setup (num N.size (z*y^e.natAbs).val) [] n [] [])
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by intro i h; cases i <;> first | rfl | cases h)
  rw [signed_value A (Nat.zero_lt_of_lt big)]
  refine (prep.seq body).mono ?_
  unfold price BitTape.Rational.Signed.price
  have h := Pow.price_le N.size d
  omega

theorem entry_exec {N d : ℕ} [NeZero N] (big : 1<N) (A : ℕ) (z x : ZMod N) (a : Entry)
    (unit : x.val.gcd N=1) (h : BitTape.Rational.Proper a) (even : a.2%2=0) (fit : a.2.natAbs<2^d) :
    block.Exec (setup (num N.size z.val) (num N.size x.val) (num N.size N)
        (num (d-1) (a.2.natAbs/2)) [.bit (BitTape.Rational.negative a.1)])
      (setup (num N.size (z*(powerRun A x (a.2/2)).1).val) [] (num N.size N) [] []) (price N.size d) := by
  rw [power_value A (Nat.zero_lt_of_lt big)]
  exact BitTape.Rational.Signed.exec (inverts big) z x unit h even fit

end BitTape.Mod.Signed
#print axioms BitTape.Mod.Signed.exec
#print axioms BitTape.Mod.Signed.entry_exec
