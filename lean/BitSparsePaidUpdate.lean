module

public import BitSparsePaidCofactor

@[expose] public section

/-! Astra 6.2. One paid update of the three actual Euclidean buffers. -/
namespace BitSparsePaidUpdate
open BitSparsePaidFold
open BitSparsePaidDivision (frame fit)
open BitSparseCorePrice.Recovery (Tape Row steps natDegree)
open SparseBitPolynomial (Word)
set_option autoImplicit false
set_option maxHeartbeats 2500000

abbrev Fits {w : ℕ} (W : ℕ) (r : Row w) :=
  r.rem.length≤W ∧ r.num.length≤W ∧ r.den.length≤W

theorem steps_le {w : ℕ} (a : Tape w) (d : ℕ) : steps a d≤a.length := by
  unfold steps
  cases h : BitSparseCorePrice.Recovery.degree? a with
  | none => exact Nat.zero_le _
  | some j =>
    change j+1-d≤a.length
    have e := BitSparseCorePrice.Recovery.degree_small a h
    omega

theorem remainder {w W : ℕ} (f : Word) (a b : Tape w) (ha : a.length≤W) (hb : b.length≤W) :
    (BitSparseCorePrice.Recovery.divide f a b).2.length≤W := by
  unfold BitSparseCorePrice.Recovery.divide
  cases h : BitSparseCorePrice.Recovery.degree? b with
  | none => exact ha
  | some d =>
    have small := BitSparseCorePrice.Recovery.degree_small b h
    have leD (inv : BitSparseCorePrice.Packed w) (n : ℕ) (buf : Tape w) :
        (BitSparseCorePrice.Recovery.loop f d (b.take (d+1)) inv n buf).2.length≤d := by
      induction n generalizing buf with
      | zero => simp [BitSparseCorePrice.Recovery.loop,List.length_take]
      | succ i ih => apply ih
    exact (leD _ _ _).trans (by omega)

def update {w W : ℕ} (f : Word) (wp : 0<w) (hf : f.length≤w+1)
    (x y : Row w) (hx : Fits W x) (hy : Fits W y) :
    Paid (BitSparseCorePrice.Recovery.update f x y)
      ((steps x.rem (natDegree y.rem)+2)*(64*frame W w)) := by
  let q := BitSparsePaidQuotient.divide f wp hf x.rem y.rem hx.1 hy.1
  have qs : q.value.1.length≤steps x.rem (natDegree y.rem) := by
    rw [q.agrees]; exact BitSparseCorePrice.Recovery.divide_quotient_le f _ _
  have small := qs.trans ((steps_le _ _).trans hx.1)
  have rSmall : q.value.2.length≤W := by rw [q.agrees]; exact remainder f _ _ hx.1 hy.1
  let r := BitSparsePaidScan.trim q.value.2
  let num := BitSparsePaidCofactor.cofactor f hf q.value.1 x.num y.num hx.2.1 hy.2.1 small
  let den := BitSparsePaidCofactor.cofactor f hf q.value.1 x.den y.den hx.2.2 hy.2.2 small
  refine ⟨⟨r.value,num.value,den.value⟩,q.work+r.work+num.work+den.work+8,?_,?_⟩
  · rw [r.agrees,num.agrees,den.agrees,q.agrees]; rfl
  · have hq := q.fits
    have hnum := num.fits
    have hden := den.fits
    have hr := r.fits
    have inc := Nat.mul_le_mul_right (12*frame W w) (Nat.add_le_add_right qs 2)
    have fr := fit w rSmall
    have pos := BitSparsePaidDivision.scan w (Nat.zero_le W)
    nlinarith only [hq,hnum,hden,hr,inc,fr,pos,Nat.zero_le (steps x.rem (natDegree y.rem)*frame W w)]

end BitSparsePaidUpdate
set_option linter.hashCommand false in
#print axioms BitSparsePaidUpdate.update
