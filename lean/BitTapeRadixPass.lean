module

public import BitTapeRadixRecord

@[expose] public section

/-! A full pass builds a reversed stable stream in each bucket, then
clears the buckets while rebuilding the source stream. -/
namespace BitTape.StableRadix

@[simp] theorem block_nil (d r : ℕ) : block d r [] = [] := rfl

theorem block_cons (d r : ℕ) (x : Row) (xs : List Row) :
    block d r (x :: xs) = stage d r x ++ block d r xs := rfl

theorem block_append (d r : ℕ) (xs ys : List Row) :
    block d r (xs ++ ys) = block d r xs ++ block d r ys := by
  simp [block, List.flatMap_append]

theorem length_width {d r d' r' : ℕ} (h : d+r=d'+r') (xs : List Row) :
    (block d r xs).length = (block d' r' xs).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [block_cons, List.length_append, ih, length_stage]; omega

theorem length_rows (d r : ℕ) (xs : List Row) : xs.length ≤ (block d r xs).length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih => simp only [block_cons, List.length_append, length_stage, List.length_cons]; omega

/-- The bucket stream after moving the next bit into each processed prefix. -/
def side (d r : ℕ) (b : Bool) (xs : List Row) :=
  block (d+1) r (xs.filter (fun x => x.1.testBit d == b))

theorem side_nil (d r : ℕ) (b : Bool) : side d r b [] = [] := rfl

theorem side_cons (d r : ℕ) (b : Bool) (x : Row) (xs : List Row) :
    side d r b (x :: xs) =
      if (x.1.testBit d == b) = true then stage (d+1) r x ++ side d r b xs else side d r b xs := by
  cases b <;> cases h : x.1.testBit d <;> simp [side, h, block_cons]

theorem sides_append (d r : ℕ) (xs : List Row) :
    side d r false xs ++ side d r true xs = block (d+1) r (bucket d xs) := by
  simp [bucket, side, block_append]

theorem length_sides (d r : ℕ) (xs : List Row) :
    (side d r false xs).length+(side d r true xs).length = (block (d+1) r xs).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : x.1.testBit d <;> simp [side_cons, block_cons, h] <;> omega

theorem length_bucket_block (d r : ℕ) (xs : List Row) :
    (block (d+1) r (bucket d xs)).length = (block (d+1) r xs).length := by
  rw [←sides_append, List.length_append, length_sides]

private theorem stage_record (first : Bool) (d r : ℕ) (x : Row) (tail dst spare : List Cell) :
    Runs rule (startRecord first) (orient (x.1.testBit d) (stage d (r+1) x ++ tail) dst spare)
      .next (orient (x.1.testBit d) tail ((stage (d+1) r x).reverse ++ dst) spare)
      ((stage d (r+1) x).length+1) := by
  have nextStage : stage (d+1) r x = pack (digits x.1 (d+1) r) (x.1.testBit d :: high x.1 d) x.2 := by
    simp only [stage, high_succ]
  rw [nextStage]
  exact record first (x.1.testBit d) (digits x.1 (d+1) r) (high x.1 d) x.2 tail dst spare

theorem scatter (d r : ℕ) (xs : List Row) (zero one : List Cell) (first : Bool)
    (nonempty : first = true → xs ≠ []) :
    Runs rule (startRecord first) (store (block d (r+1) xs) zero one) (.drain true)
      (store [] ((side d r false xs).reverse ++ zero) ((side d r true xs).reverse ++ one))
      ((block d (r+1) xs).length+xs.length+1) := by
  induction xs generalizing first zero one with
  | nil =>
    have h : first = false := by cases first <;> simp_all
    subst first
    exact Control.scatter_empty
  | cons x xs ih =>
    rw [block_cons, List.length_append, List.length_cons]
    have ticks : ((stage d (r+1) x).length+1)+((block d (r+1) xs).length+xs.length+1) =
        (stage d (r+1) x).length+(block d (r+1) xs).length+(xs.length+1)+1 := by omega
    rw [←ticks]
    cases b : x.1.testBit d with
    | false =>
      have h := stage_record first d r x (block d (r+1) xs) zero one
      rw [b] at h
      have s := ih ((stage (d+1) r x).reverse ++ zero) one false (by simp)
      simpa [orient, side_cons, b, List.reverse_append, List.append_assoc] using h.trans s
    | true =>
      have h := stage_record first d r x (block d (r+1) xs) one zero
      rw [b] at h
      have s := ih zero ((stage (d+1) r x).reverse ++ one) false (by simp)
      simpa [orient, side_cons, b, List.reverse_append, List.append_assoc] using h.trans s

theorem pass (d r : ℕ) (xs : List Row) (nonempty : xs ≠ []) :
    Runs rule .start (store (block d (r+1) xs) [] [])
      .start (store (block (d+1) r (bucket d xs)) [] []) (3*(block d (r+1) xs).length+3) := by
  have scatterRun := scatter d r xs [] [] true (fun _ => nonempty)
  simp only [List.append_nil] at scatterRun
  have gatherRun := gather (side d r false xs) (side d r true xs)
  rw [sides_append, length_sides] at gatherRun
  have lengths : (block (d+1) r xs).length = (block d (r+1) xs).length :=
    length_width (by omega) xs
  have rows := length_rows d (r+1) xs
  exact (scatterRun.trans gatherRun).mono (by rw [lengths]; omega)

end BitTape.StableRadix
