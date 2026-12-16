module

public import BitGenusCMQuartetSpace
public import BitGenusCMPairPower

@[expose] public section

/-! Balanced quadruples of shifts have a common multiplier under
a change of argument lift, and the paired squares are special cases. -/
noncomputable section
namespace BitGenusCM.Periods
open Module BitGenusCM.Projective Normalized
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 9000
variable {M : Type} [AddCommGroup M] {L : Periods M}
variable {O : ValuationSubring ℂ} {N : L.Normalized O}


structure Quartet (L : Periods M) where
  a : Q L
  b : Q L
  c : Q L
  d : Q L
  balance : a+b+c+d = 0

namespace Quartet

def eval (U : Quartet L) (N : L.Normalized O) := N.four U.a U.b U.c U.d

def rev (U : Quartet L) : Quartet L :=
  ⟨-U.a,-U.b,-U.c,-U.d,by rw [← neg_add,← neg_add,← neg_add,U.balance,neg_zero]⟩

def double (u : Q L) : Quartet L := ⟨-u,u,-u,u,by abel⟩

variable (N : L.Normalized O)

theorem double_eval (u x : Q L) : (double u).eval N x = N.pair u x ^ 2 := by
  rw [N.pair_comm,sq]
  simp only [eval,double,four,sub_neg_eq_add]
  rw [mul_assoc (_ * _)]
  rfl

theorem rev_eval (U : Quartet L) (x : Q L) : U.rev.eval N x = U.eval N (-x) := by
  have h (a : Q L) : N.valQ (-x-a) = N.valQ (x- -a) := by
    rw [sub_neg_eq_add,← N.valQ_neg (x+a),neg_add,sub_eq_add_neg]
  simp only [eval,rev,four,h]

theorem product (U : Quartet L) (x : Q L) : U.eval N x * U.rev.eval N x =
    N.pair U.a x * N.pair U.b x * N.pair U.c x * N.pair U.d x := by
  rw [N.pair_comm U.a,N.pair_comm U.b,N.pair_comm U.c,N.pair_comm U.d]
  have h (a : Q L) : N.pair x a = N.valQ (x+a) * N.valQ (x-a) := rfl
  simp only [eval,rev,four,sub_neg_eq_add,h]
  ring

theorem congr_row (T : N.Frame) {x y : Q L} (e : L.proj y.val = L.proj x.val) :
    ∃ c : κ O, c ≠ 0 ∧ ∀ U : Quartet L, U.eval N y = c * U.eval N x := by
  rw [← sub_eq_zero,← map_sub,L.proj_zero] at e
  obtain ⟨i,hi⟩ := e
  have q : y = x + L.period i := by
    apply Subtype.ext
    change y.val = x.val + L.ι i
    rw [hi]; abel
  subst y
  have unit : O.valuation (L.χ N.char i) = 1 :=
    val_root O ⟨2,by decide,by rw [sq,L.χ_sq]⟩
  let z := red O (L.χ N.char i)
  let w := L.period i
  refine ⟨(z * rho O w x)^4,pow_ne_zero _ (mul_ne_zero (red_ne unit) (rho_ne _ _ _)),fun U => ?_⟩
  have h (a : Q L) : N.valQ (x + L.period i - a) =
      z * rho O w (x-a) * N.valQ (x-a) := by
    rw [add_sub_right_comm,N.valQ_period T]
  have eq : rho O w (x-U.a) * rho O w (x-U.b) * rho O w (x-U.c) * rho O w (x-U.d) =
      rho O w x ^ 4 := by
    rw [← rho_add',← rho_add',← rho_add',
      show x-U.a+(x-U.b)+(x-U.c)+(x-U.d) = x+x+x+x-(U.a+U.b+U.c+U.d) by abel,
      U.balance,sub_zero,rho_add',rho_add',rho_add']
    ring
  simp only [eval,four,h,mul_pow]
  rw [← eq]
  ring

end Quartet
end BitGenusCM.Periods
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Quartet.congr_row
