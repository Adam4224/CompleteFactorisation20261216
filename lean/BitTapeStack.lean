module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-! Local instructions for deterministic blocks. Each of finitely many
stacks exposes its first symbol or blank. One clock tick can update
each head with one push, one pop, or no operation. -/
namespace BitTape

inductive Cmd (Γ : Type) where
  | stay
  | pop
  | push (c : Γ)
  deriving Fintype, DecidableEq

abbrev Store (I Γ : Type) := I → List Γ
abbrev View (I Γ : Type) := I → Option Γ
abbrev Rule (I Γ Q : Type) := Q → View I Γ → Q × (I → Cmd Γ)

variable {I Γ Q : Type}

def Cmd.act : Cmd Γ → List Γ → List Γ
  | .stay, xs => xs
  | .pop, xs => xs.tail
  | .push c, xs => c :: xs

def peek (m : Store I Γ) : View I Γ := fun i => (m i).head?

def update (a : I → Cmd Γ) (m : Store I Γ) : Store I Γ := fun i => (a i).act (m i)

def step (P : Rule I Γ Q) (q : Q) (m : Store I Γ) : Q × Store I Γ :=
  let z := P q (peek m)
  (z.1, update z.2 m)

def Stopped (P : Rule I Γ Q) (q : Q) : Prop :=
  ∀ v, P q v = (q, fun _ => .stay)

/-- The last parameter is an upper bound on the number of stack ticks. -/
inductive Runs (P : Rule I Γ Q) : Q → Store I Γ → Q → Store I Γ → ℕ → Prop where
  | refl (q m) : Runs P q m q m 0
  | single {q m r s} (eq : step P q m = (r,s)) : Runs P q m r s 1
  | trans {q m r s t u a b} (x : Runs P q m r s a) (y : Runs P r s t u b) :
      Runs P q m t u (a+b)
  | mono {q m r s a b} (x : Runs P q m r s a) (le : a ≤ b) : Runs P q m r s b

namespace Runs
variable {P : Rule I Γ Q} {q r : Q} {m s : Store I Γ}

theorem one (control : (P q (peek m)).1 = r)
    (heads : ∀ i, ((P q (peek m)).2 i).act (m i) = s i) :
    Runs P q m r s 1 :=
  .single (Prod.ext control (funext heads))

theorem tick (P : Rule I Γ Q) (q : Q) (m : Store I Γ) :
    Runs P q m (step P q m).1 (step P q m).2 1 := .single rfl

end Runs
end BitTape
