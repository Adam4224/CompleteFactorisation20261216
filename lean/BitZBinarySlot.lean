module

public import BitZBinary

@[expose] public section

/-! Each iteration compares two equal-width registers, runs the
heap watchdog, then tests the result before resetting. -/
namespace BitZBinary
open BitXHeap BitZSlot
set_option maxHeartbeats 2200000

variable {r l : ℕ}

def loop (P : Program r l) (N j : ℕ) (lim rem : Word) (w : Word) (m : RAM) : Outcome :=
  let f := value (smaller rem lim)
  let a := runRAM P N j f w m
  let paid := a.log.price r (width N j f)
  let left := spend a.used rem
  if _h : a.result.isSome || isZero left then
    ⟨a.result,a.tail,a.mem,paid,a.log.draws,1⟩
  else
    let z := loop P N j lim (dec left) a.tail a.mem
    {z with charge := paid+z.charge, draws := a.log.draws+z.draws, attempts := 1+z.attempts}
termination_by value rem
decreasing_by
  have nz : isZero left ≠ true := by
    intro e
    exact _h (by rw [e]; simp)
  exact (dec_lt left nz).trans_le ((spend_eq _ _).2.trans_le (Nat.sub_le _ _))

theorem equivalent (P : Program r l) (N j : ℕ) (lim rem w : Word) (m : RAM)
    (same : rem.length = lim.length) :
    loop P N j lim rem w m = BitZSlot.execute P N j (value lim) (value rem) w m := by
  generalize e : value rem = b
  induction b using Nat.strong_induction_on generalizing rem w m with
  | ind b ih =>
    rw [loop,BitZSlot.execute]
    dsimp only
    rw [smaller_eq rem lim same,e]
    let a := runRAM P N j (min b (value lim)) w m
    let left := spend a.used rem
    have sub : value left = b-a.used := (spend_eq _ _).2.trans (by rw [e])
    have stop : (a.result.isSome || isZero left) = (a.result.isSome || decide (b ≤ a.used)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true,zero,sub,Nat.sub_eq_zero_iff_le,decide_eq_true_eq]
    by_cases h : (a.result.isSome || isZero left) = true
    · erw [dite_eq_left h,ite_eq_left (stop.symm.trans h)]
      rfl
    · have nz : isZero left ≠ true := fun z => h (by rw [z]; simp)
      have lt := dec_lt left nz
      have len : (dec left).length = lim.length := by
        rw [decrease nz,encode_length]
        exact (spend_eq _ _).1.trans same
      have count : value (dec left) = b-a.used-1 := by
        rw [decrease nz,value_encode ((Nat.sub_le _ _).trans_lt (value_bound left)),sub]
      have eq := ih (b-a.used-1) (by omega) (dec left) a.tail a.mem len count
      have no := mt (Eq.trans stop) h
      erw [dite_eq_right h,ite_eq_right no]
      erw [eq]
      rfl

end BitZBinary

set_option linter.hashCommand false in
#print axioms BitZBinary.equivalent
