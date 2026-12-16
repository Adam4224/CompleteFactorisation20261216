module

public import BitGenusCMRaising

@[expose] public section

/-! Iterated derivatives of reduced sections. A horizontal factor of level divisible by the characteristic survives every step. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
open Real Periods

namespace Periods
open Riemann
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic}
open Normalized
variable {O : ValuationSubring ℂ} {n m k : ℕ}

variable {F G : V → ℂ}

variable {f g : Fn L O} {N : L.Normalized O} {v x : V}


structure Ladder (N : L.Normalized O) where
  U : Bool → Direction N
  P : Fn L O
  grade : L.Grade O 2 P

namespace Ladder
variable (A : Ladder N)

def step (b : Bool) (n : ℕ) := (A.U b).step A.P n

theorem step_eq (b : Bool) (n : ℕ) (f : Fn L O) :
    A.step b n f = 2 * (A.U b).op n f * A.P - n * f * (A.U b).op 2 A.P := rfl

theorem raised (b : Bool) (h : L.Grade O n f) : L.Grade O (n+2) (A.step b n f) :=
  (A.U b).step_grade h A.grade

theorem prod (b : Bool) (h : L.Grade O n f) (u : L.Grade O m g) :
    A.step b (n+m) (f*g) = A.step b n f * g + f * A.step b m g := by
  rw [step_eq,(A.U b).prod h u,step_eq,step_eq,Nat.cast_add]
  ring

theorem power (b : Bool) (h : L.Grade O n f) (a : ℕ) :
    A.step b (n*a) (f^a) = a • (f^(a-1) * A.step b n f) := by
  induction a with
  | zero =>
    have g : L.Grade O 0 (1 : Fn L O) := by simpa using h.pow 0
    have e := A.prod b g g
    simp only [zero_add,one_mul,mul_one] at e
    simp only [mul_zero,pow_zero,zero_smul]
    exact (add_left_cancel (e.symm.trans (add_zero _).symm))
  | succ a ih =>
    rw [Nat.mul_succ,pow_succ,A.prod b (h.pow a) h,ih,Nat.succ_sub_one,nsmul_eq_mul,nsmul_eq_mul]
    cases a with
    | zero => simp
    | succ a => rw [Nat.succ_sub_one,pow_succ]; push_cast; ring

def test (A : Ladder N) (x : Q L) : List Bool → (n : ℕ) → Fn L O →ₗ[κ O] κ O
  | [],_ => LinearMap.proj x
  | b::bs,n => (A.test x bs (n+2)).comp (A.step b n)

@[simp] theorem test_nil (x : Q L) (n : ℕ) (f : Fn L O) : A.test x [] n f = f x := rfl

theorem test_cons (x : Q L) (b : Bool) (bs : List Bool) (n : ℕ) (f : Fn L O) :
    A.test x (b::bs) n f = A.test x bs (n+2) (A.step b n f) := rfl

theorem constant (x : Q L) (bs : List Bool) (h : L.Grade O n f)
    (c : ∀ b, A.step b n f = 0) (u : L.Grade O m g) :
    A.test x bs (n+m) (f*g) = f x * A.test x bs m g := by
  induction bs generalizing m g with
  | nil => rfl
  | cons b bs ih =>
    rw [test_cons,test_cons,A.prod b h u,c,zero_mul,zero_add,add_assoc,ih (A.raised b u)]
end Ladder

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Ladder.constant
