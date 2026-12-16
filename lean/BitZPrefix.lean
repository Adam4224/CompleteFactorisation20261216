module

public import BitZControlPrice

@[expose] public section

/-! Appending arbitrary bits after a sufficiently long comparison
word preserves the physical trace, including all heap charges. -/
namespace BitZPrefix
open BitXHeap
set_option maxHeartbeats 2400000

variable {r l : ℕ}

theorem one (P : Program r l) (u : Physical r l) (x y : Word)
    {f w : ℕ} (cap : f < 2^w) (enough : f ≤ x.length) :
    execute w P (encode w f) u (x++y) =
      let a := execute w P (encode w f) u x
      {a with tail := a.tail++y} := by
  induction f generalizing u x with
  | zero => rw [execute_zero,execute_zero]; rfl
  | succ f ih =>
    rw [execute_succ cap,execute_succ cap]
    have lo : f < 2^w := by omega
    cases e : next w P u with
    | halt a => rfl
    | work i t =>
      dsimp only
      rw [ih t x lo (by omega)]
      rfl
    | fair i a b =>
      cases x with
      | nil => simp at enough
      | cons c x =>
        simp only [List.cons_append]
        rw [ih _ x lo (by simpa using enough)]
        rfl

theorem ram (P : Program r l) (N j f : ℕ) (x y : Word) (m : RAM) (enough : f ≤ x.length) :
    runRAM P N j f (x++y) m =
      let a := runRAM P N j f x m
      {a with tail := a.tail++y} := by
  have cap := width_room N j f
  simp only [runRAM,one P _ x y (by omega : f < 2 ^ width N j f) enough]

theorem slot (P : Program r l) (N j f b : ℕ) (x y : Word) (m : RAM) (enough : b ≤ x.length) :
    BitZSlot.execute P N j f b (x++y) m =
      let a := BitZSlot.execute P N j f b x m
      {a with tail := a.tail++y} := by
  induction b using Nat.strong_induction_on generalizing x m with
  | ind b ih =>
    let a := BitZSlot.segment P N j f b x m
    have h := BitZSlot.account P N j f b x m
    have len : x.length ≤ a.tail.length + a.used := by
      have tail : a.tail = _ := h.tail
      have used : a.used = _ := h.used
      have le := h.le
      rw [tail,List.length_drop]
      omega
    have eq : BitZSlot.segment P N j f b (x++y) m = {a with tail := a.tail++y} :=
      ram P N j _ _ _ _ ((min_le_left _ _).trans enough)
    conv_lhs => rw [BitZSlot.execute,eq]
    conv_rhs => rw [BitZSlot.execute]
    dsimp only
    by_cases stop : (a.result.isSome || decide (b ≤ a.used)) = true
    · erw [ite_eq_left stop,ite_eq_left stop]
    · have lt : a.used < b := by
        simp only [Bool.or_eq_true,decide_eq_true_eq,not_or] at stop
        omega
      have tail := ih (b-a.used-1) (by omega) a.tail a.mem (by omega)
      erw [ite_eq_right stop,ite_eq_right stop,tail]

end BitZPrefix
