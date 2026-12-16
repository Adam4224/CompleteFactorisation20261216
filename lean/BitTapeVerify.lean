module

public import BitTapeVerifyStart
public import BitTapeVerifyRound
public import BitTapeLink

@[expose] public section

/-! The fixed tape verifier implements the original finite-heap exit
predicate. Its status cell is the only new caller-visible output. -/
namespace BitTape.Verify
open BitXHeap (encode rem reduce verify)

def price (n : ℕ) := n*(2*n+3)+3*n+4

theorem price_le (n : ℕ) : price n ≤ 4*(n+1)^2 := by
  unfold price
  ring_nf
  omega

private theorem scan_high (d rev r : List Bool) (x : List Cell) (good : Bool) (size : r.length = d.length) :
    Runs rule (.loop good) (store x (bits d) (bits rev) [] (bits r) [] [] []) (.zeroRem good)
      (store ((bits rev).reverse ++ x) (bits d) [] [] (bits (rev.foldl (fun r b => reduce d b r) r)) [] [] [])
      (rev.length*(2*d.length+3)+1) := by
  induction rev generalizing r x with
  | nil =>
    simpa [bits] using (show Runs rule (.loop good) (store x (bits d) [] [] (bits r) [] [] []) (.zeroRem good)
      (store x (bits d) [] [] (bits r) [] [] []) 1 from Runs.one rfl (fun i => by cases i <;> rfl))
  | cons b rev ih =>
    have here := digit d r b good x (bits rev) size
    have more := ih (reduce d b r) (.bit b :: x) (reduce_width d b r size)
    have h := here.trans more
    simp only [List.foldl_cons,bits,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact h.mono (by rw [List.length_cons,Nat.add_mul,one_mul]; omega)

private theorem fold_rem (d x : List Bool) :
    x.reverse.foldl (fun r b => reduce d b r) (encode d.length 0) = rem d x := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [List.reverse_cons,List.foldl_append,rem,ih]

private theorem rem_width (d x : List Bool) : (rem d x).length = d.length := by
  induction x with
  | nil => exact BitXHeap.encode_length _ _
  | cons b x ih => exact reduce_width d b _ ih

theorem runs (x d : List Bool) (width : x.length = d.length) :
    Runs rule start (setup (bits x) (bits d) []) .done
      (setup (bits x) (bits d) [.bit (verify x d)]) (price x.length) := by
  have a := begin x d width
  have b := scan_high d x.reverse (encode d.length 0) [] (gate x d) (BitXHeap.encode_length _ _)
  have rev : bits x.reverse = (bits x).reverse := by simp [bits]
  rw [rev,fold_rem] at b
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at b
  have c := zero_scan (bits x) (bits d) (rem d x) (gate x d)
  rw [rem_width] at c
  exact ((a.trans b).trans c).mono (by unfold price; rw [←width]; omega)

theorem halts (x d : List Bool) (width : x.length = d.length) (p : ℕ) (stream : Stream) :
    (compile rule .done).Halts stream (enter start (setup (bits x) (bits d) []) p)
      (enter .done (setup (bits x) (bits d) [.bit (verify x d)]) p) (2*price x.length) :=
  (runs x d width).halts stopped p stream

inductive Port where
  | x
  | d
  | status
  deriving DecidableEq

instance : Fintype Port where
  elems := {.x,.d,.status}
  complete i := by cases i <;> simp

def portStore (x d s : List Cell) : Store Port Cell
  | .x => x
  | .d => d
  | .status => s

def link : Link Stack Port where
  toSlot
    | .x => some .x
    | .d => some .d
    | .status => some .status
    | _ => none
  fromSlot
    | .x => some .x
    | .d => some .d
    | .status => some .status
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

def block : Block Port := link.call rule start .done stopped

theorem exec (x d : List Bool) (width : x.length = d.length) :
    block.Exec (portStore (bits x) (bits d) []) (portStore (bits x) (bits d) [.bit (verify x d)]) (price x.length) := by
  apply link.invoke stopped (runs x d width)
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro j h; cases j <;> first | rfl | cases h

theorem paid (x d : List Bool) (width : x.length = d.length) :
    block.Paid (portStore (bits x) (bits d) []) (portStore (bits x) (bits d) [.bit (verify x d)]) (2*price x.length) :=
  (exec x d width).paid

end BitTape.Verify
#print axioms BitTape.Verify.paid
