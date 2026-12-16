module

public import BitFlagLists
public import BitPublicOrderClock
public import LiteralPublicFlags

@[expose] public section

/-! Astra 6.2. Enumerate rational corrections and norm-prime entries
with their numerical word exponents. Each list append is charged for
the number of entries copied, including duplicate primes. -/
namespace BitFlagEntries
open BitSparsePaidFold BitFlagLists
open BitPublicOrderClock (mulTicks signedProduct signed_value orderedProduct ordered_value)
open MainInternalRequestLoop (Atom Word)
open FifthSignedSourceWord (RationalKey correction)
set_option autoImplicit false
set_option maxHeartbeats 1200000

abbrev RowWord := (ℕ×ℕ)×Word
abbrev Records := PrivateWordProduct.Records
abbrev Rat := RationalKey×ℤ

def multiplied (A : ℕ) (m : ℕ) (z : Rat) : Paid (z.1,(m:ℤ)*z.2) (mulTicks A (m:ℤ) z.2+4) :=
  ⟨(z.1,signedProduct (m:ℤ) z.2),_,congrArg (z.1,·) (signed_value _ _),le_rfl⟩

def correctionRun (field : ℕ) (a : Atom) : Paid (correction field a) (9*a.rational.length+12) := by
  let f := fun pe : ℕ×ℕ=>((RationalKey.prime pe.1,-(pe.2:ℤ)) : Rat)
  let p := gather (fun x=>charge (f x) 5) a.rational
  refine ⟨(.sign,1)::(.denominator field,1)::p.value,p.work+11,?_,?_⟩
  · rw [p.agrees]; rfl
  · have h := p.fits
    have bound := sum_bound a.rational (f:=fun _=>5+4) (v:=9) (by intros; exact le_rfl)
    omega

def atomPrice (A field m : ℕ) (a : Atom) := 9*a.rational.length+12+
  (sumPrice (fun z : Rat=>mulTicks A (m:ℤ) z.2+4+4) (correction field a)+1)

def atom (A field m : ℕ) (a : Atom) :
    Paid ((correction field a).map (fun z=>(z.1,(m:ℤ)*z.2))) (atomPrice A field m a) := by
  let p := correctionRun field a
  let g := gather (multiplied A m) p.value
  refine ⟨g.value,p.work+g.work,?_,?_⟩
  · rw [g.agrees,p.agrees]
  · exact Nat.add_le_add p.fits (g.fits.trans_eq (congrArg (fun zs : List Rat=>
      sumPrice (fun z=>mulTicks A (m:ℤ) z.2+4+4) zs+1) p.agrees))

def word (A field : ℕ) (w : RowWord) := flatten (atom A field w.1.2) w.2

def rational (A field : ℕ) (rs : Records) := flatten (word A field) rs

theorem rational_value (A field : ℕ) (rs : Records) :
    (rational A field rs).value=NativePhysicalExponents.entries field rs := by
  rw [(rational A field rs).agrees]
  induction rs with
  | nil => rfl
  | cons w tl ih =>
    simp only [List.map_cons,List.flatten,NativePhysicalExponents.entries]
    exact congrArg (_++·) ih

def normAtom (A m : ℕ) (a : Atom) :=
  gather (fun pe : ℕ×ℕ=>(⟨(pe.1,orderedProduct m pe.2),_,
    congrArg (pe.1,·) (ordered_value _ _),le_rfl⟩ :
      Paid (pe.1,m*pe.2) (mulTicks A (m:ℤ) (pe.2:ℤ)+4))) a.algebraic

def normWord (A : ℕ) (w : RowWord) := flatten (normAtom A w.1.2) w.2
def norm (A : ℕ) (rs : Records) := flatten (normWord A) rs

theorem norm_value (A : ℕ) (rs : Records) : (norm A rs).value=LiteralPublicFlags.normEntries rs :=
  (norm A rs).agrees

end BitFlagEntries
set_option linter.hashCommand false in
#print axioms BitFlagEntries.rational_value
set_option linter.hashCommand false in
#print axioms BitFlagEntries.norm_value
