module

public import BitSparsePaidQuotient

@[expose] public section

/-! Astra 6.2. Per-update cofactor and remainder bounds are linear in the
number of quotient coefficients multiplied by the reached frame width. -/
namespace BitSparsePaidCofactor
open BitSparsePaidFold
open BitSparsePaidDivision (frame fit)
open BitSparseCorePrice.Recovery (Tape Row steps natDegree)
open SparseBitPolynomial (Word)
set_option autoImplicit false
set_option maxHeartbeats 2500000

def cofactor {w W : ℕ} (f : Word) (hf : f.length≤w+1) (q x y : Tape w)
    (hx : x.length≤W) (hy : y.length≤W) (hq : q.length≤W) :
    Paid (BitSparseCorePrice.Recovery.trim
      (BitSparseCorePrice.Recovery.plus x (BitSparseCorePrice.Recovery.times f q y)))
      ((q.length+2)*(12*frame W w)) := by
  let p := BitSparsePaidPoly.times f hf q y
  let a := BitSparsePaidPoly.plus x p.value
  let t := BitSparsePaidScan.trim a.value
  refine ⟨t.value,p.work+a.work+t.work+4,?_,?_⟩
  · rw [t.agrees,a.agrees,p.agrees]
  · have pl : p.value.length≤q.length+y.length := by
      rw [p.agrees]; exact BitSparseCorePrice.Recovery.times_length f q y
    have len : a.value.length≤2*W := by
      rw [a.agrees,BitSparseCorePrice.Recovery.plus_length]; omega
    have ht := t.fits
    have ht' := BitSparsePaidDivision.fit w len
    have hp := p.fits
    have inc := Nat.mul_le_mul_right (BitSparsePaidPoly.unit w)
      (Nat.mul_le_mul_left (q.length+1) (show 2*y.length+4≤4*(W+1) by omega))
    have ha := a.fits.trans (fit w hx)
    have one := BitSparsePaidDivision.scan w (Nat.zero_le W)
    dsimp only [frame] at ht' inc ha one ⊢
    nlinarith only [ht,ht',hp,inc,ha,one,Nat.zero_le (q.length*((W+1)*BitSparsePaidPoly.unit w))]

end BitSparsePaidCofactor
set_option linter.hashCommand false in
#print axioms BitSparsePaidCofactor.cofactor
