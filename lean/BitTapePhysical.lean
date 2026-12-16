module

public import BitTapeStack
public import Mathlib.Computability.TuringMachine.Tape
public import Mathlib.Logic.Function.Iterate

@[expose] public section

/-! A fixed finite collection of two-way Mathlib tapes. A physical
transition can inspect the heads and ask for one fresh bit. On each
tape it can either write, move by one cell, or stay. Halting is absorbing. -/
namespace BitTape
open Turing
variable {I Γ Q : Type}

inductive Motion (Γ : Type) where
  | stay
  | left
  | right
  | write (c : Option Γ)
  deriving Fintype, DecidableEq

abbrev Surface (I Γ : Type) := I → Tape (Option Γ)
abbrev Stream := ℕ → Bool

def Motion.act : Motion Γ → Tape (Option Γ) → Tape (Option Γ)
  | .stay, t => t
  | .left, t => t.move .left
  | .right, t => t.move .right
  | .write c, t => t.write c

structure State (I Γ Q : Type) where
  control : Q
  tapes : Surface I Γ
  cursor : ℕ

structure Machine (I Γ Q : Type) where
  stop : Q → Bool
  ask : Q → View I Γ → Bool
  table : Q → View I Γ → Bool → Q × (I → Motion Γ)

def heads (s : Surface I Γ) : View I Γ := fun i => (s i).head

def Machine.next (M : Machine I Γ Q) (w : Stream) (s : State I Γ Q) : State I Γ Q :=
  if M.stop s.control then s else
  let v := heads s.tapes
  let a := M.ask s.control v
  let z := M.table s.control v (if a then w s.cursor else false)
  ⟨z.1, fun i => (z.2 i).act (s.tapes i), s.cursor + a.toNat⟩

def Machine.AtMost (M : Machine I Γ Q) (w : Stream) (x y : State I Γ Q) (n : ℕ) : Prop :=
  ∃ t ≤ n, (M.next w)^[t] x = y

def Machine.Halts (M : Machine I Γ Q) (w : Stream) (x y : State I Γ Q) (n : ℕ) : Prop :=
  M.stop y.control = true ∧ ∃ t ≤ n, (M.next w)^[t] x = y ∧
    ∀ u < t, M.stop ((M.next w)^[u] x).control = false

namespace Machine
variable {M : Machine I Γ Q} {x y z : State I Γ Q} {n m : ℕ} {w : Stream}

theorem AtMost.trans (a : M.AtMost w x y n) (b : M.AtMost w y z m) :
    M.AtMost w x z (n+m) := by
  obtain ⟨i,hi,eq⟩ := a
  obtain ⟨j,hj,eq'⟩ := b
  exact ⟨j+i,by omega,by rw [Function.iterate_add_apply,eq,eq']⟩

theorem AtMost.mono (a : M.AtMost w x y n) (b : n ≤ m) : M.AtMost w x y m := by
  obtain ⟨t,h,eq⟩ := a
  exact ⟨t,h.trans b,eq⟩

theorem fixed (h : M.stop x.control = true) (t : ℕ) : (M.next w)^[t] x = x :=
  Function.iterate_fixed (by simp [next,h]) t

theorem AtMost.halts (a : M.AtMost w x y n) (h : M.stop y.control = true) :
    M.Halts w x y n := by
  classical
  obtain ⟨t,ht,eq⟩ := a
  have hit : ∃ i, (M.next w)^[i] x = y := ⟨_,eq⟩
  refine ⟨h,Nat.find hit,(Nat.find_min' hit eq).trans ht,Nat.find_spec hit,?_⟩
  intro j lt
  cases e : M.stop ((M.next w)^[j] x).control with
  | false => rfl
  | true =>
    exfalso
    apply Nat.find_min hit lt
    have reach := Nat.find_spec hit
    rwa [← Nat.sub_add_cancel lt.le,Function.iterate_add_apply,fixed e] at reach

end Machine

def load (xs : List Γ) : Tape (Option Γ) := Tape.mk₁ (xs.map some)
def mount (m : Store I Γ) : Surface I Γ := fun i => load (m i)

@[simp] theorem load_head (xs : List Γ) : (load xs).head = xs.head? := by
  cases xs <;> rfl

@[simp] theorem heads_mount (m : Store I Γ) : heads (mount m) = peek m :=
  funext fun i => load_head (m i)

def first : Cmd Γ → Motion Γ
  | .stay => .stay
  | .pop => .write none
  | .push _ => .left

def second : Cmd Γ → Motion Γ
  | .stay => .stay
  | .pop => .right
  | .push c => .write (some c)

theorem local_step (c : Cmd Γ) (xs : List Γ) :
    (second c).act ((first c).act (load xs)) = load (c.act xs) := by
  cases c with
  | stay => rfl
  | push c =>
    simp only [first,second,Motion.act,Cmd.act,load,Tape.mk₁,Tape.mk₂,
      Tape.move_left_mk',Tape.write_mk',ListBlank.tail_cons]
    rfl
  | pop =>
    have nil : (ListBlank.mk ([] : List (Option Γ))).cons none = ListBlank.mk [] :=
      ListBlank.cons_head_tail (ListBlank.mk ([] : List (Option Γ)))
    simp only [first,second,Motion.act,Cmd.act,load,Tape.mk₁,Tape.mk₂,Tape.write_mk',
      Tape.move_right_mk',ListBlank.head_cons,ListBlank.tail_cons,nil,ListBlank.tail_mk]
    cases xs <;> rfl

end BitTape
