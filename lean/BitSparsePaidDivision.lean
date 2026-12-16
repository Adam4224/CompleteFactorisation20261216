module

public import BitSparsePaidScan

@[expose] public section

/-! Astra 6.2. Packed long division pays for the quotient append on every
shift. The bound is linear in the actual quotient length times frame width. -/
namespace BitSparsePaidDivision
open BitSparsePaidFold
open BitSparsePaidPoly (unit basic)
open BitSparseCorePrice (Packed)
open BitSparseCorePrice.Recovery (Tape)
open SparseBitPolynomial (Word)
set_option autoImplicit false
set_option maxHeartbeats 3000000

abbrev frame (W w : ℕ) := (W+1)*unit w

theorem fit {W n : ℕ} (w : ℕ) (h : n≤W) : (n+1)*unit w≤frame W w :=
  Nat.mul_le_mul_right _ (by omega)

theorem scan {W n : ℕ} (w : ℕ) (h : n≤W) : 3*(n+1)≤frame W w := by
  have hu : 3≤unit w := by have q := (basic w).1; omega
  simpa only [Nat.mul_comm 3] using Nat.mul_le_mul (Nat.succ_le_succ h) hu

def shift {w : ℕ} (j : ℕ) (a : Tape w) :
    Paid (BitSparseCorePrice.Recovery.shift j a) ((j+1)*unit w) :=
  match j with
  | 0 => widen (charge a 1) (by have h := (basic w).1; simpa using (show 1≤unit w by omega))
  | i+1 => by
    let p := shift i a
    refine ⟨BitSparseCorePrice.pack 0::p.value,p.work+w+4,?_,?_⟩
    · rw [p.agrees]; simp [BitSparseCorePrice.Recovery.shift,List.replicate_succ]
    · have hu := (basic w).1
      have hp := p.fits
      simp only [Nat.add_mul,one_mul] at hp ⊢
      omega

def eliminate {w W : ℕ} (f : Word) (hf : f.length≤w+1) (d j : ℕ) (b : Tape w)
    (inv : Packed w) (a : Tape w) (ha : a.length≤W) (hb : b.length≤W) (hj : j≤W) :
    Paid (BitSparseCorePrice.Recovery.eliminate f d j b inv a) (12*frame W w) := by
  let e := BitSparsePaidScan.get (d+j) a (BitSparseCorePrice.pack 0)
  let c := mul f hf e.value inv
  let scaled := BitSparsePaidPoly.scale f hf c.value b
  let shifted := shift j scaled.value
  let added := BitSparsePaidPoly.plus a shifted.value
  refine ⟨(c.value,added.value),e.work+c.work+scaled.work+shifted.work+added.work+w+12,?_,?_⟩
  · rw [added.agrees,shifted.agrees,scaled.agrees,c.agrees,e.agrees]; rfl
  · have h1 := e.fits
    have h2 := c.fits
    have h3 := scaled.fits.trans (fit w hb)
    have h4 := shifted.fits.trans (fit w hj)
    have h5 := added.fits.trans (fit w ha)
    have h6 := scan w ha
    have h7 := (basic w)
    have h8 : unit w≤frame W w := by simpa using (fit w (Nat.zero_le W))
    omega

def finishStep {w i cost : ℕ} {next : Packed w × Tape w}
    (rest : Tape w → Tape w × Tape w) (len : ∀ x, (rest x).1.length = i)
    (p : Paid next (12*cost)) (r : Paid (rest p.value.2) ((i+1)*(16*cost)))
    (limit : 3*(i+1) ≤ cost) :
    Paid ((rest next.2).1 ++ [next.1], (rest next.2).2) ((i+1+1)*(16*cost)) := by
  let q := BitSparsePaidScan.append r.value.1 [p.value.1]
  refine ⟨(q.value,r.value.2),p.work+r.work+q.work+6,?_,?_⟩
  · rw [q.agrees,r.agrees,p.agrees]
  · have size : r.value.1.length=i := by rw [r.agrees,len]
    have hq := q.fits.trans_eq (congrArg (fun j => 3*(j+1)) size)
    have hr := r.fits
    have hp := p.fits
    rw [Nat.add_mul (i+1) 1, Nat.one_mul]
    omega

def loop {w W : ℕ} (f : Word) (hf : f.length≤w+1) (d : ℕ) (b : Tape w)
    (inv : Packed w) (hb : b.length≤d+1) (i : ℕ) (a : Tape w)
    (ha : a.length≤W) (room : d+i≤W) :
    Paid (BitSparseCorePrice.Recovery.loop f d b inv i a) ((i+1)*(16*frame W w)) :=
  match i with
  | 0 => by
    let r := BitSparsePaidScan.take d a
    refine ⟨([],r.value),r.work+2,congrArg (Prod.mk []) r.agrees,?_⟩
    have h := r.fits.trans (scan w ha)
    have hpos := scan w (Nat.zero_le W)
    simp only [zero_add,one_mul]; omega
  | i+1 => by
    let p := eliminate f hf d i b inv a ha (by omega) (by omega)
    have hp : p.value.2.length≤W := by
      rw [p.agrees]
      exact BitSparseCorePrice.Recovery.eliminate_width f b inv a ha hb room
    let r := loop f hf d b inv hb i p.value.2 hp (by omega)
    exact finishStep (BitSparseCorePrice.Recovery.loop f d b inv i)
      (BitSparseCorePrice.Recovery.quotient_length f d b inv i) p r (scan w (show i≤W by omega))

end BitSparsePaidDivision
set_option linter.hashCommand false in
#print axioms BitSparsePaidDivision.loop
