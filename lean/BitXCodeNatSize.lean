module

public import BitXCodeNat
public import Batteries.Tactic.OpenPrivate
import all BitXCodeNat

@[expose] public section

/-! Count the actual cells of the canonical low-first representation. -/
namespace BitXCode
open private half_size from BitXCodeNat
set_option autoImplicit false

def sizeBody : T :=
  .branch .arg (.literal .nil) (.app succCode (.app .self (.snd .arg)))

def sizeCode : T := .lam sizeBody

theorem size_body (ρ : T) (n : ℕ) :
    Eval sizeBody (.pair (num n) (.pair sizeBody ρ)) (num n.size) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases eq : n=0
    · subst n
      rw [Nat.size_zero,num_zero]
      exact .no .arg .literal
    rw [half_size (by omega : 0<n)]
    exact Eval.positive .arg (by omega) (succ_eval (.app .self (Eval.half .arg) (ih (n/2) (by omega))))

theorem size_eval {x ρ : T} {n : ℕ} (h : Eval x ρ (num n)) :
    Eval (.app sizeCode x) ρ (num n.size) := .app .lam h (size_body ρ n)

theorem nat_size (ρ : T) : Realizes (Arrow RN (fun _=>RN)) Nat.size sizeCode ρ := by
  apply Realizes.lam
  rintro n x rfl
  exact ⟨_,size_body ρ n,rfl⟩

end BitXCode

set_option linter.hashCommand false in
#print axioms BitXCode.nat_size
