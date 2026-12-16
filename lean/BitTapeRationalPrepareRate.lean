module

public import BitTapeRationalSign
public import BitTapeRationalTable
public import BitTapeRationalLive

@[expose] public section

/-! Initialize all headers from a list of ordinary self-delimited
denominators. No index or residue is supplied by the caller. -/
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

namespace Prepare
open BitYBackend (Call Rate Cost flat_bound)
open Live (width denominator_fit)

def price (k B n : ℕ) := tablePrice k B n+1+signPrice B n

theorem exec (F : Family N k) (big : 1<N) (size : 2≤B) (room : k<2^B)
    (den : ∀ i,i≤k → (F.denominator i).size≤B) :
    program.Exec (initial F B) (ready F B) (price k B N.size) :=
  (table_exec F (by omega) size room den).seq (sign_exec F big B)

theorem length (F : Family N k) (den : ∀ i,i≤k → (F.denominator i).size≤B) :
    (source F).length ≤ (k+1)*(2*B+1) := by
  have h := flat_bound (fun i=>stream nat (F.denominator i)) (List.range (k+1)) (2*B+1) (by
    intro i hi
    rw [nat_length]
    have := den i (Nat.le_of_lt_succ (List.mem_range.mp hi))
    omega)
  rw [List.length_range] at h
  exact h

def span (k B n : ℕ) := (k+1)*(B+(B+B+2*n+5)+1)
def work (k B n : ℕ) := 3*((k+1)*(2*B+1))+4+1+price k B n+1
def discard (k B n : ℕ) := span k B n+2+1+(B+B+2*n+5+2)

variable {X : ℕ→Type} {b : Cost X}

theorem rates (h : Rate 0 b) :
    Rate 0 (fun N x=>work N.size (b N x) N.size) ∧
    Rate 0 (fun N x=>discard N.size (b N x) N.size) := by
  have c := Rate.c (X:=X)
  have n := Rate.bits (X:=X)
  have n2 := (c 2).left n
  have w2 := (c 2).left h
  have len := n.add (c 1)
  have rect : Rate 0 (fun N x=>Rect.price (b N x) (b N x)) :=
    (((h.left (w2.add (c 3))).add w2).add ((c 4).left h)).add (c 6)
  have rem := ((h.left (n2.add (c 4))).add n2).add (c 4)
  have header := ((h.add h).add ((c 3).left n)).add (c 8)
  have row := ((((rem.add rect).add header).add ((c 18).left h)).add (c 25))
  have annot := ((h.add h).add n2).add (c 5)
  have span := len.left ((h.add annot).add (c 1))
  have table := (((len.left (row.add (c 2))).add span).add ((c 4).left h)).add (c 11)
  have sign := (((c 12).left h).add ((c 11).left n)).add (c 39)
  have copy := (((c 3).left (len.left (w2.add (c 1)))).add (c 4)).add (c 1)
  exact ⟨(copy.add ((table.add (c 1)).add sign)).add (c 1),
    ((span.add (c 2)).add (c 1)).add (annot.add (c 2))⟩

theorem for_call (x : Call k N) (big : 1<N) :
    program.Exec (initial x.F (width x)) (ready x.F (width x)) (price N.size (width x) N.size) :=
  exec x.F big (by unfold width;omega) (Live.room x) (denominator_fit x)

end Prepare
end BitTape.Rational.Build
#print axioms BitTape.Rational.Build.Prepare.for_call
#print axioms BitTape.Rational.Build.Prepare.rates
