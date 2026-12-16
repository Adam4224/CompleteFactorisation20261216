module

public import BitYRetainGauss

@[expose] public section

/-! Width estimates for every reached basis and the quotient used in
the centering operation. The determinant bound uses integral squares. -/
namespace BitYRetainGauss
open EllipticGaussReduction EllipticReducedKronecker
open PrivateBoundedGauss
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 13000
variable {q : Form} {B : Basis} {m : ℤ}


def size (q : Form) := 2*(q.1+q.2.2)

theorem abs_bound {a c t x : ℤ} (p : 0<a) (w : 0≤c) (h : a≤t) (k : c≤t)
    (v : x^2≤4*a*c) : |x|≤2*t := by
  have e := mul_le_mul h k w (p.le.trans h)
  by_contra! z
  have cmp := mul_self_lt_mul_self (by omega : 0≤2*t) z
  rw [abs_mul_abs_self] at cmp
  nlinarith only [e,cmp,v]

theorem coordinate {x y : ℤ} (h : Positive q) (p : 0<value q x y)
    (r : value q x y≤q.1+q.2.2) : |x|≤size q ∧ |y|≤size q := by
  have a := h.lead
  have c := h.third
  have ea : 4*q.1*value q x y=(2*q.1*x+q.2.1*y)^2-disc q*y^2 := by
    unfold value disc
    ring
  have ec : 4*q.2.2*value q x y=(2*q.2.2*y+q.2.1*x)^2-disc q*x^2 := by
    unfold value disc
    ring
  have d : 1≤-disc q := by have := h.disc_neg; omega
  constructor
  · apply abs_bound c p.le (show q.2.2≤q.1+q.2.2 by omega) r
    have e := mul_le_mul_of_nonneg_right d (sq_nonneg x)
    linarith only [ec,e,sq_nonneg (2*q.2.2*y+q.2.1*x)]
  · apply abs_bound a p.le (show q.1≤q.1+q.2.2 by omega) r
    have e := mul_le_mul_of_nonneg_right d (sq_nonneg y)
    linarith only [ea,e,sq_nonneg (2*q.1*x+q.2.1*y)]

variable (h : Positive q)
include h

theorem Room.sides (r : Room q B) :
    first q B≤q.1+q.2.2 ∧ second q B≤q.1+q.2.2 := by
  have a := h.left B
  have b := h.right B
  unfold Room at r
  omega

theorem Room.cross_bound (r : Room q B) : |mixed q B|≤size q := by
  have d := (discChange q B).trans_lt h.disc_neg
  change mixed q B ^ 2 - 4*first q B*second q B < 0 at d
  exact abs_bound (h.left B) (h.right B).le (r.sides h).1 (r.sides h).2
    (sub_neg.mp d).le

theorem Room.shift_bound (r : Room q B) : |shift q B|≤size q := by
  have u := abs_le.mp (r.cross_bound h)
  have v := abs_le.mp ((r.centered h).cross_bound h)
  change -size q≤cross q (shear B (shift q B)) ∧ cross q (shear B (shift q B))≤size q at v
  rw [crossShear] at v
  change -size q ≤ mixed q B+2*first q B*shift q B ∧
    mixed q B+2*first q B*shift q B ≤ size q at v
  have pos : 1≤first q B := h.left B
  apply abs_le.mpr
  rcases le_total 0 (shift q B) with p|p
  · have k := mul_le_mul_of_nonneg_right pos p
    constructor <;> linarith only [u.1,u.2,v.1,v.2,p,k]
  · have k := mul_le_mul_of_nonpos_right pos p
    constructor <;> linarith only [u.1,u.2,v.1,v.2,p,k]

theorem Room.all (r : Room q B) :
    |B.x|≤size q ∧ |B.y|≤size q ∧ |B.u|≤size q ∧ |B.v|≤size q ∧
      |mixed q B|≤size q ∧ |shift q B|≤size q := by
  obtain ⟨x,y⟩ := coordinate h (h.left B) (r.sides h).1
  obtain ⟨u,v⟩ := coordinate h (h.right B) (r.sides h).2
  exact ⟨x,y,u,v,r.cross_bound h,r.shift_bound h⟩

end BitYRetainGauss
#print axioms BitYRetainGauss.Room.all
