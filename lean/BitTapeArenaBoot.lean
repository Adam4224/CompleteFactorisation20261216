module

public import BitTapeBoot
public import BitTapeSubcall

@[expose] public section

namespace BitTape.Arena
open BitXHeap (Program logical encode)
variable {r l : ℕ}
set_option maxHeartbeats 2000000

def bootLink (P : Program r l) : Link Boot.Stack (Stack r) where
  toSlot
    | .x => some .input
    | .y => some .index
    | .number => some (.ptr P.number)
    | .index => some (.ptr P.index)
    | .top => some .top
    | .tag => some (.mem .tag)
    | .left => some (.mem .left)
    | .right => some (.mem .right)
  fromSlot
    | .input => some .x
    | .index => some .y
    | .top => some .top
    | .mem .tag => some .tag
    | .mem .left => some .left
    | .mem .right => some .right
    | .ptr i => if i=P.number then some .number else if i=P.index then some .index else none
    | _ => none
  forward := by
    intro i j h
    cases i <;> cases h <;> simp [Ne.symm P.distinct]
  backward := by
    intro j i h
    cases j
    all_goals try simp at h
    case ptr k => split_ifs at h <;> cases h <;> simp_all
    case mem f => cases f <;> cases h <;> rfl
    all_goals subst i; rfl

def init (P : Program r l) := (bootLink P).subcall Boot.program

def initial (_P : Program r l) (N k : ℕ) := start r (encode N.size N) (encode k.size k)

theorem init_exec (P : Program r l) (N k : ℕ) :
    (init P).Exec (initial P N k) (bank (BitXHeap.start P N k) []) (Boot.price N.size k.size) := by
  apply (bootLink P).subrun (Boot.start P N k)
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro j h
    cases j <;> try rfl
    all_goals try contradiction
    case mem f => cases f <;> cases h
    case ptr i =>
      have a : i≠P.number := by intro e; simp [bootLink,e] at h
      have b : i≠P.index := by intro e; simp [bootLink,e,Ne.symm P.distinct] at h
      simp only [initial,start,bank,BitXHeap.start,BitXHeap.boot,ite_eq_right a,ite_eq_right b]
      rfl

end BitTape.Arena
#print axioms BitTape.Arena.init_exec
