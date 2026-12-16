module

public import BitArchiveKeys
public import BitPublicOrderClock
public import BitSparsePaidFold

@[expose] public section

/-! Astra 6.2. The dictionary key consists of at most four pairings.
Bound all intermediate words by the width of the actual encoded key.
`slots` counts indexed word instructions; `bitCost` debits a binary
shift-and-add square at the width of its actual operands. -/
namespace BitMountKeyCode
open NativeMixedLedger FifthSignedSourceWord BitSparsePaidFold
set_option autoImplicit false
set_option maxHeartbeats 1800000

inductive Expr where
  | word (v : ℕ)
  | pair (a b : Expr)

def Expr.val : Expr→ℕ
  | .word v => v
  | .pair a b => Nat.pair a.val b.val

def Expr.slots : Expr→ℕ
  | .word _ => 3
  | .pair a b => a.slots+b.slots+9

def Expr.run : Expr→ℕ
  | .word x => x
  | .pair a b =>
    let lo := a.run
    let hi := b.run
    if lo<hi then BitPublicOrderClock.orderedProduct hi hi+lo
    else BitPublicOrderClock.orderedProduct lo lo+lo+hi

theorem Expr.run_eq (e : Expr) : e.run=e.val := by
  induction e with
  | word => rfl
  | pair a b ha hb => simp only [Expr.run,Expr.val,ha,hb,BitPublicOrderClock.ordered_value,Nat.pair]

def unit (w : ℕ) := 64*(w+1)^2

def Expr.bitCost : Expr→ℕ
  | .word v => unit v.size
  | .pair a b => a.bitCost+b.bitCost+9*unit (max a.val.size b.val.size)

theorem monotone_unit : Monotone unit := by intro a b h; unfold unit; gcongr

theorem Expr.cost_bound (e : Expr) : e.bitCost≤e.slots*unit e.val.size := by
  induction e with
  | word v => change unit v.size≤3*unit v.size; omega
  | pair a b ha hb =>
    change a.bitCost+b.bitCost+9*unit (max a.val.size b.val.size)≤(a.slots+b.slots+9)*unit (Nat.pair a.val b.val).size
    have l := Nat.size_le_size (Nat.left_le_pair a.val b.val)
    have r := Nat.size_le_size (Nat.right_le_pair a.val b.val)
    rw [Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add (ha.trans (Nat.mul_le_mul_left _ (monotone_unit l)))
      (hb.trans (Nat.mul_le_mul_left _ (monotone_unit r)))) (Nat.mul_le_mul_left _ (monotone_unit (max_le l r)))

open Expr (word pair)
def rational : RationalKey→Expr
  | .sign => pair (word 0) (word 0)
  | .prime p => pair (word 1) (word p)
  | .denominator p => pair (word 2) (word p)

variable {k : ℕ} (count : FieldSlot k→ℕ)
local notation "P" => (fun f : FieldSlot k=>Fin (count f))
local notation "Inner" => PublicDependencyLedger.Key (FieldSlot k) RationalKey P
local notation "Outer" => PrintedPublicMatrixLayout.Key (FieldSlot k) RationalKey P

def inner : Inner→Expr
  | .rational r => pair (word 0) (rational r)
  | .ideal f z => pair (word 1) (pair (word (slotID f)) (pair (word z.1) (word (RetainedColumnCodes.residue z.1 z.2))))
  | .probe f j => pair (word 2) (pair (word (slotID f)) (word j.val))

def key : Outer→Expr
  | .certificate c => pair (word 0) (inner count c)
  | .occurrence f => pair (word 1) (word (slotID f))
  | .normPrime p => pair (word 2) (word p)
  | .normSign => pair (word 3) (word 0)
  | .privateParity => pair (word 4) (word 0)

theorem inner_spec (x : Inner) : (inner count x).val=RetainedColumnCodes.inner count x ∧ (inner count x).slots≤39 := by
  cases x with
  | rational r => cases r <;> exact ⟨rfl,by norm_num [inner,rational,Expr.slots]⟩
  | ideal | probe => exact ⟨rfl,by norm_num [inner,Expr.slots]⟩

theorem key_spec (x : Outer) : (key count x).val=RetainedColumnCodes.code count x ∧ (key count x).slots≤51 := by
  cases x with
  | certificate c =>
    obtain ⟨eq,cap⟩ := inner_spec count c
    exact ⟨congrArg (Nat.pair 0) eq,by change 3+_+9≤51; omega⟩
  | occurrence | normPrime | normSign | privateParity => exact ⟨rfl,by norm_num [key,Expr.slots]⟩

def encode (x : Outer) : Paid (RetainedColumnCodes.code count x) 51 :=
  ⟨(key count x).run,(key count x).slots,(Expr.run_eq _).trans (key_spec count x).1,(key_spec count x).2⟩

theorem reached {w : ℕ} (tags : 3≤w) (x : Outer) (fits : BitArchiveKeys.width count x≤w) :
    (key count x).bitCost≤51*unit (16*w) := by
  have ⟨same,cap⟩ := key_spec count x
  have width := BitArchiveKeys.code_width count tags x fits
  rw [←same] at width
  exact (Expr.cost_bound _).trans (Nat.mul_le_mul cap (monotone_unit width))

end BitMountKeyCode
set_option linter.hashCommand false in
#print axioms BitMountKeyCode.reached
