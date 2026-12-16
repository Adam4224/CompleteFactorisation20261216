module

public import BitYBinaryVerify

@[expose] public section

/-! The printed costs of candidate enumeration can be computed from
the degree without another traversal of the candidate list. -/
namespace BitYSparseSeed
open BitXCode BitYFeasible BitYCost BitYList BitYSeed
open SparseBitPolynomial (Word)
open BitSparseSeedClock
set_option maxHeartbeats 2600000

def extFee (d : ℕ) := 1+2^d*(d+2)
def generate (d : ℕ) := (lowWords d).2

theorem ext_eq (d : ℕ) (b : ZMod 2) :
    (extend b (SparseBitSeed.lowWords d)).2 = extFee d := by
  have any (l : List Word) (short : ∀ x ∈ l, x.length = d) :
      (extend b l).2 = 1+l.length*(d+2) := by
    induction l with
    | nil => simp [extend]
    | cons x xs ih =>
      have h := ih fun t m => short t (List.mem_cons_of_mem _ m)
      have l := short x List.mem_cons_self
      simp only [extend,BitSparseSeedClock.append,h,l,List.length_cons,Nat.succ_mul]
      omega
  rw [any _ (fun _ m => SparseBitSeed.lowWords_width m),SparseBitSeed.lowWords_length]
  rfl

theorem gen_eq (d : ℕ) :
    generate (d+1) = generate d + extFee d + extFee d + (2^d+1) := by
  simp only [generate,lowWords,low_words_value,ext_eq,extend_value,
    List.length_map,SparseBitSeed.lowWords_length]

theorem gen_width (d : ℕ) : (generate d).size ≤ d+1+(8*(d+1)).size := by
  have t := Nat.size_le_size ((low_words_slots d).trans (BitSparseCorePrice.low_word_slots d))
  exact (t.trans (BitYArithmetic.size_mul _ _)).trans (by rw [Nat.size_pow])

variable {S : Type} {e : S → T} {w n : S → ℕ}

theorem extNum (h : Bounded e w n) : Num e w (fun s => extFee (n s)) :=
  (Num.const 1).add (h.power.mul (h.num.add (.const 2)))

theorem genNum (h : Bounded e w n) : Num e w (fun s => generate (n s)) := by
  have cnt := h.small.add (.const 1)
  have width := cnt.add (((Small.const 8).mul cnt).bits)
  refine Num.recursion (x:=fun _ => generate) h.num h.small width ?_ (.const 2) ?_
  · intro s i le
    exact (gen_width i).trans (Nat.add_le_add (Nat.add_le_add_right le 1)
      (Nat.size_le_size (Nat.mul_le_mul_left _ (Nat.add_le_add_right le 1))))
  intro u idx prev
  have j := Bounded.mk idx ((h.small.pull (fun t : Index n => t.1)).mono (fun t => t.2.isLt.le))
  have ext := extNum j
  exact (((prev.add ext).add ext).add (j.power.add (.const 1))).eq fun _ => (gen_eq _).symm

end BitYSparseSeed
set_option linter.hashCommand false in
#print axioms BitYSparseSeed.genNum
