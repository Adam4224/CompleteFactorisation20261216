module

public import BitSparsePaidFold

@[expose] public section

/-! Astra 6.2. Cost the packed recovery arithmetic by traversing its actual
coefficient lists. Shared tails of sums are returned in constant work. -/
namespace BitSparsePaidPoly
open BitSparsePaidFold
open BitSparseCorePrice (Packed)
open BitSparseCorePrice.Recovery (Tape)
open SparseBitPolynomial (Word)
set_option autoImplicit false
set_option maxHeartbeats 1500000

def unit (w : ℕ) := 128*(w+1)^3

theorem basic (w : ℕ) :
    8*(w+1)+8≤unit w ∧ 50*(w+1)^2+8≤unit w ∧ 92*(w+1)^3+8≤unit w := by
  unfold unit
  constructor
  · nlinarith only [Nat.zero_le w,Nat.zero_le (w*w),Nat.zero_le (w*w*w)]
  constructor <;> nlinarith only [Nat.zero_le w,Nat.zero_le (w*w),Nat.zero_le (w*w*w)]

def plus {w : ℕ} (a b : Tape w) :
    Paid (BitSparseCorePrice.Recovery.plus a b) ((a.length+1)*unit w) :=
  match a,b with
  | [],ys => by
    have h := (basic w).1
    cases ys <;> exact widen (charge _ 1) (by simpa using (show 1≤unit w by omega))
  | x::xs,[] => widen (charge (x::xs) 1) (by
      have h := (basic w).1
      simp only [List.length_cons,Nat.succ_eq_add_one,Nat.add_mul,one_mul]
      nlinarith only [h,Nat.zero_le (xs.length*unit w)])
  | x::xs,y::ys => by
    let p := BitSparsePaidFold.plus x y
    let r := plus xs ys
    refine ⟨p.value::r.value,p.work+r.work+4,congrArg₂ List.cons p.agrees r.agrees,?_⟩
    have h := (basic w).1
    have hp := p.fits
    have hr := r.fits
    simp only [List.length_cons,Nat.succ_eq_add_one,Nat.add_mul,one_mul] at hr ⊢
    omega

def scale {w : ℕ} (f : Word) (hf : f.length≤w+1) (x : Packed w) (a : Tape w) :
    Paid (BitSparseCorePrice.Recovery.scale f x a) ((a.length+1)*unit w) :=
  match a with
  | [] => widen (charge [] 1) (by have h := (basic w).1; simpa using (show 1≤unit w by omega))
  | y::ys => by
    let p := BitSparsePaidFold.mul f hf x y
    let r := scale f hf x ys
    refine ⟨p.value::r.value,p.work+r.work+4,congrArg₂ List.cons p.agrees r.agrees,?_⟩
    have h := (basic w).2.1
    have hp := p.fits
    have hr := r.fits
    simp only [List.length_cons,Nat.succ_eq_add_one,Nat.add_mul,one_mul] at hr ⊢
    omega

def times {w : ℕ} (f : Word) (hf : f.length≤w+1) (a b : Tape w) :
    Paid (BitSparseCorePrice.Recovery.times f a b) ((a.length+1)*(2*b.length+4)*unit w) :=
  match a with
  | [] => widen (charge [] 1) (by
      have h := (basic w).1
      simp only [List.length_nil,zero_add,one_mul]
      exact Nat.le_trans (by omega : 1≤unit w) (Nat.le_mul_of_pos_left _ (by omega)))
  | x::xs => by
    let p := scale f hf x b
    let r := times f hf xs b
    let q := plus p.value (BitSparseCorePrice.pack 0::r.value)
    refine ⟨q.value,p.work+r.work+q.work+4,?_,?_⟩
    · exact q.agrees.trans (by rw [p.agrees,r.agrees]; rfl)
    · have hp := p.fits
      have hr := r.fits
      have hq := q.fits
      have len : p.value.length=b.length := by
        rw [p.agrees]; simp [BitSparseCorePrice.Recovery.scale]
      have hq' : q.work≤(b.length+1)*unit w :=
        hq.trans_eq (congrArg (fun n=>(n+1)*unit w) len)
      simp only [List.length_cons,Nat.succ_eq_add_one] 
      have hu := (basic w).1
      nlinarith only [hp,hr,hq',hu,Nat.zero_le w]

end BitSparsePaidPoly
set_option linter.hashCommand false in
#print axioms BitSparsePaidPoly.times
