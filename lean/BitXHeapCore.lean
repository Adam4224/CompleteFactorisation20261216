module

public import BitXHeapTree

@[expose] public section

/-!
The tree-code evaluator occupies 92 labels of a reserved 128-label block.
The caller maps these labels into a finite program and supplies its return
label. Input, argument, output and stack use 2,3,4,5. Register 14 contains
null. Register 15 holds a fresh, still private node for the three writes
that construct a pair. All bit registers, 0,1 and 16 through 31 are saved
without copies since no action touches them.

Stack frames have shape ((tag,payload),rest). A pending first expression
saves (other expression,environment) and reuses the source opcode. A pending
second expression saves the first result and shortens tag 4 to 1 or 7 to 6.
There is no code lookup in the heap except binary projections, and no stack
length or numerical pointer operation in the finite program.
-/
namespace BitXHeap.Tree
set_option autoImplicit false

abbrev Label := Fin 128

def core {l : ℕ} (pc : Label → Fin l) (done : Fin l) (i : Label) : Op 32 l :=
  match i.val with
  | 0 => .act (.clear 4) (pc 1)
  | 1 => .act (.clear 6) (pc 2)
  | 2 => .act (.clear 7) (pc 3)
  | 3 => .act (.clear 8) (pc 4)
  | 4 => .act (.clear 14) (pc 5)
  -- Enter an evaluation, with expression in 2 and environment in 3.
  | 5 => .act (.follow 6 2 false) (pc 6)
  | 6 => .act (.follow 7 2 true) (pc 7)
  | 7 => .act (.move 8 6) (pc 8)
  | 8 => .equal 8 14 (pc 9) (pc 23)
  | 9 => .act (.follow 8 8 true) (pc 10)
  | 10 => .equal 8 14 (pc 11) (pc 24)
  | 11 => .act (.follow 8 8 true) (pc 12)
  | 12 => .equal 8 14 (pc 13) (pc 25)
  | 13 => .act (.follow 8 8 true) (pc 14)
  | 14 => .equal 8 14 (pc 15) (pc 25)
  | 15 => .act (.follow 8 8 true) (pc 16)
  | 16 => .equal 8 14 (pc 17) (pc 27)
  | 17 => .act (.follow 8 8 true) (pc 18)
  | 18 => .equal 8 14 (pc 19) (pc 27)
  | 19 => .act (.follow 8 8 true) (pc 20)
  | 20 => .equal 8 14 (pc 21) (pc 33)
  | 21 => .act (.follow 8 8 true) (pc 22)
  | 22 => .equal 8 14 (pc 92) (pc 27)
  -- Literal, environment, projection, two subexpressions, closure.
  | 23 => .act (.move 4 7) (pc 50)
  | 24 => .act (.move 4 3) (pc 50)
  | 25 => .act (.move 2 7) (pc 26)
  | 26 => .act (.clear 7) (pc 40)
  | 27 => .act (.follow 2 7 false) (pc 28)
  | 28 => .act (.follow 7 7 true) (pc 29)
  | 29 => .act (.fresh 15) (pc 30)
  | 30 => .act (.link 15 7 false) (pc 31)
  | 31 => .act (.link 15 3 true) (pc 32)
  | 32 => .act (.move 7 15) (pc 40)
  | 33 => .act (.fresh 15) (pc 34)
  | 34 => .act (.link 15 7 false) (pc 35)
  | 35 => .act (.link 15 3 true) (pc 36)
  | 36 => .act (.move 4 15) (pc 50)
  -- Push and recurse.
  | 40 => .act (.fresh 15) (pc 41)
  | 41 => .act (.link 15 6 false) (pc 42)
  | 42 => .act (.link 15 7 true) (pc 43)
  | 43 => .act (.move 7 15) (pc 44)
  | 44 => .act (.fresh 15) (pc 45)
  | 45 => .act (.link 15 7 false) (pc 46)
  | 46 => .act (.link 15 5 true) (pc 47)
  | 47 => .act (.move 5 15) (pc 5)
  -- A value has been computed. Pop the continuation or exit.
  | 50 => .equal 5 14 (pc 51) done
  | 51 => .act (.follow 8 5 false) (pc 52)
  | 52 => .act (.follow 5 5 true) (pc 53)
  | 53 => .act (.follow 6 8 false) (pc 54)
  | 54 => .act (.follow 7 8 true) (pc 55)
  | 55 => .act (.move 8 6) (pc 56)
  | 56 => .equal 8 14 (pc 57) (pc 92)
  | 57 => .act (.follow 8 8 true) (pc 58)
  | 58 => .equal 8 14 (pc 59) (pc 70)
  | 59 => .act (.follow 8 8 true) (pc 60)
  | 60 => .equal 8 14 (pc 61) (pc 74)
  | 61 => .act (.follow 8 8 true) (pc 62)
  | 62 => .equal 8 14 (pc 63) (pc 75)
  | 63 => .act (.follow 8 8 true) (pc 64)
  | 64 => .equal 8 14 (pc 65) (pc 76)
  | 65 => .act (.follow 8 8 true) (pc 66)
  | 66 => .equal 8 14 (pc 67) (pc 82)
  | 67 => .act (.follow 8 8 true) (pc 68)
  | 68 => .equal 8 14 (pc 69) (pc 87)
  | 69 => .act (.follow 8 8 true) (pc 93)
  | 93 => .equal 8 14 (pc 92) (pc 78)
  -- Finish a pair or a projection.
  | 70 => .act (.fresh 15) (pc 71)
  | 71 => .act (.link 15 7 false) (pc 72)
  | 72 => .act (.link 15 4 true) (pc 73)
  | 73 => .act (.move 4 15) (pc 50)
  | 74 => .act (.follow 4 4 false) (pc 50)
  | 75 => .act (.follow 4 4 true) (pc 50)
  -- Set up the second expression.
  | 76 => .act (.follow 6 6 true) (pc 77)
  | 77 => .act (.follow 6 6 true) (pc 78)
  | 78 => .act (.follow 6 6 true) (pc 79)
  | 79 => .act (.follow 2 7 false) (pc 80)
  | 80 => .act (.follow 3 7 true) (pc 81)
  | 81 => .act (.move 7 4) (pc 40)
  -- Conditional.
  | 82 => .act (.follow 3 7 true) (pc 83)
  | 83 => .act (.follow 7 7 false) (pc 84)
  | 84 => .equal 4 14 (pc 86) (pc 85)
  | 85 => .act (.follow 2 7 false) (pc 5)
  | 86 => .act (.follow 2 7 true) (pc 5)
  -- Enter the closure with environment (argument,closure).
  | 87 => .act (.follow 2 7 false) (pc 88)
  | 88 => .act (.fresh 15) (pc 89)
  | 89 => .act (.link 15 4 false) (pc 90)
  | 90 => .act (.link 15 7 true) (pc 91)
  | 91 => .act (.move 3 15) (pc 5)
  | _ => .fail

end BitXHeap.Tree
