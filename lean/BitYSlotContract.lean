module

public import BitYCost

@[expose] public section

/-! Interface between the screen evaluator and the outer slot induction.
The closure is called on the current count record and actual suffix. -/
namespace BitYSlotControl
open BitXCode BitYCost

def gone (c : T) := T.pair (T.tag 0) (.pair c .nil)
def kept (c t : T) := T.pair (T.tag 1) (.pair c (.pair t .nil))
def ended (t : T) := T.pair (T.tag 2) (.pair t .nil)

abbrev Credit := T → ℕ → Prop

inductive Spent (V : Credit) : T → ℕ → Prop where
  | empty {B : ℕ} : Spent V .nil B
  | halt {B : ℕ} {t : T} {w : List Bool} : Spent V (.pair (.pair (ended t) (.bits w)) .nil) B
  | drop {B : ℕ} {c : T} {w : List Bool} {P : ℕ} : V c P → P≤B → Spent V (.pair (.pair (gone c) (.bits w)) .nil) B
  | keep {B : ℕ} {c t : T} {w : List Bool} {P : ℕ} : V c P → P≤B → Spent V (.pair (.pair (kept c t) (.bits w)) .nil) B

def Serves (g b c x w y : T) (K : ℕ) :=
  ∃ s t v i j k l, Call g b s i ∧ Call s c t j ∧ Call t x v k ∧ Call v w y l ∧ i+j+k+l≤K

structure Ready (g : T) (N A R : ℕ) (V : Credit) : Prop where
  counts : ∀ c P, V c P → ∃ m, c.right.right.left=num m
  pay : ∀ c P, V c P → (∃ m, c.right.right.left=num m ∧ m<R) → ∀ b a : ℕ, 0<a → a≤N → a.gcd N=1 → ∀ w : List Bool,
    ∃ y K B, Serves g (num b) c (num a) (.bits w) y K ∧ Spent V y B ∧ K+B≤A+P

def Start (g : T) (N R A P : ℕ) := ∃ V, Ready g N A R V ∧ ∀ ρ, V (.pair (.pair (num 0).literal ρ) (.pair (num 0) (.pair (num 0) .nil))) P

end BitYSlotControl
