module

public import BitTapeZeroRecord
public import BitTapeCompile

@[expose] public section

/-! Construct one zero row per tally cell and clear all work tapes.
The formation and restoration of the binary counter are interleaved
with writing the records. -/
namespace BitTape.Zero

def rows (k m : ℕ) : List Row := (List.range m).map (fun i => (i,List.replicate k false))

def initial (w k m : ℕ) : Store Stack Cell :=
  store (List.replicate m .mark) (bits (List.replicate w false)) (bits (List.replicate k false)) [] []

def price (w k m : ℕ) : ℕ := m*(3*w+3*k+8)+w+k+4

private def segment (w k i m : ℕ) :=
  input w ((List.range' i m).map (fun j => (j,List.replicate k false)))

private theorem segment_succ (w k i m : ℕ) : segment w k i (m+1) =
    pack (low i w) [] (List.replicate k false) ++ segment w k (i+1) m := by
  simp only [segment,List.range'_succ,List.map_cons]
  rfl

private theorem low_length (n w : ℕ) : (low n w).length = w := by simp [low]

private theorem segment_length (w k i m : ℕ) : (segment w k i m).length = m*(w+k+3) := by
  induction m generalizing i with
  | zero => simp [segment,input,block]
  | succ m ih =>
    rw [segment_succ,List.length_append,ih,Nat.add_mul,one_mul]
    simp [pack,bits,low_length]
    omega

private theorem emit (w k i : ℕ) (tally o : List Cell) :
    Runs rule .start (store tally (bits (low i w)) (bits (List.replicate k false)) [] o)
      .start (store [] (bits (low (i+tally.length) w)) (bits (List.replicate k false)) []
        ((segment w k i tally.length).reverse ++ o))
      (tally.length*(2*w+2*k+5)) := by
  induction tally generalizing i o with
  | nil => simpa [segment,input,block] using
      Runs.refl (P:=rule) .start (store [] (bits (low i w)) (bits (List.replicate k false)) [] o)
  | cons c cs ih =>
    have one := record c cs o (low i w) (List.replicate k false)
    rw [bump_low] at one
    simp only [Bool.toNat_true,low_length,List.length_replicate] at one
    have tail := ih (i+1) ((pack (low i w) [] (List.replicate k false)).reverse ++ o)
    simp only [List.length_cons,segment_succ,List.reverse_append,List.append_assoc]
    rw [show i+(cs.length+1)=i+1+cs.length by omega]
    exact (one.trans tail).mono (by rw [Nat.add_mul,one_mul]; omega)

private theorem clear_key (n p o : List Cell) :
    Runs rule .clearKey (store [] n p [] o) .clearPayload (store [] [] p [] o) (n.length+1) := by
  induction n with
  | nil => exact Control.clear_key_empty
  | cons c n ih =>
    have step := Control.clear_key_cell (a:=[]) (c:=c) (n:=n) (p:=p) (s:=[]) (o:=o)
    simpa [Nat.add_left_comm 1] using step.trans ih

private theorem clear_payload (p o : List Cell) :
    Runs rule .clearPayload (store [] [] p [] o) .output (store [] [] [] [] o) (p.length+1) := by
  induction p with
  | nil => exact Control.clear_payload_empty
  | cons c p ih =>
    have step := Control.clear_payload_cell (a:=[]) (c:=c) (n:=[]) (p:=p) (s:=[]) (o:=o)
    simpa [Nat.add_left_comm 1] using step.trans ih

private theorem drain (a o : List Cell) :
    Runs rule .output (store a [] [] [] o) .done (store (o.reverse ++ a) [] [] [] []) (o.length+1) := by
  induction o generalizing a with
  | nil => exact Control.output_empty
  | cons c o ih =>
    have step := Control.output_cell (a:=a) (c:=c) (n:=[]) (p:=[]) (s:=[]) (o:=o)
    simpa [List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using step.trans (ih (c :: a))

/-- The tally can consist of arbitrary cells, with one cell per row. -/
theorem runs_from_tally (w k : ℕ) (tally : List Cell) :
    Runs rule .start (store tally (bits (List.replicate w false)) (bits (List.replicate k false)) [] [])
      .done (store (input w (rows k tally.length)) [] [] [] []) (price w k tally.length) := by
  let o := (segment w k 0 tally.length).reverse
  let n := bits (low (0+tally.length) w)
  let p := bits (List.replicate k false)
  have build := emit w k 0 tally []
  simp only [low_zero,List.append_nil] at build
  have stop := Control.start_empty (n:=n) (p:=p) (s:=[]) (o:=o)
  have resetN := clear_key n p o
  have resetP := clear_payload p o
  have put := drain [] o
  have work := (((build.trans stop).trans resetN).trans resetP).trans put
  have result : o.reverse ++ [] = input w (rows k tally.length) := by
    simp only [o,List.reverse_reverse,List.append_nil,segment,rows,List.range_eq_range']
  rw [result] at work
  have combined : tally.length*(2*w+2*k+5)+tally.length*(w+k+3) = tally.length*(3*w+3*k+8) := by
    rw [←Nat.mul_add]
    congr 1
    omega
  exact work.mono (by simp [n,p,o,bits,low_length,segment_length,price]; omega)

theorem runs (w k m : ℕ) :
    Runs rule .start (initial w k m) .done (store (input w (rows k m)) [] [] [] []) (price w k m) := by
  simpa [initial] using runs_from_tally w k (List.replicate m Cell.mark)

theorem halts (w k m p : ℕ) (stream : Stream) :
    (compile rule .done).Halts stream (enter .start (initial w k m) p)
      (enter .done (store (input w (rows k m)) [] [] [] []) p) (2*price w k m) :=
  (runs w k m).halts stopped p stream

end BitTape.Zero
#print axioms BitTape.Zero.runs
#print axioms BitTape.Zero.halts
