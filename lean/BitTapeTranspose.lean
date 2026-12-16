module

public import BitTapeTransposeRow
public import BitTapeCompile

@[expose] public section

/-! A single fixed machine transposes all square blocks in a stream.
The input and result use the same delimiter format. -/
namespace BitTape.Transpose
open ScaleRun (masks maskRow masks_cons)
open ScaleMath (transposeBits)

def serialized (blocks : List Matrix) : List Cell := blocks.flatMap masks

def Square (k : ℕ) (blocks : List Matrix) : Prop := ∀ cs ∈ blocks, cs.length = k ∧ Wide k cs

def blockWork (n h : ℕ) : ℕ := 2*(n*(h+1)+1)+2+h*(n*(2*h+3)+4)+n+2

def price (k m : ℕ) : ℕ := m*(blockWork k k+(k*(k+1)+1))+2

private theorem process (h : ℕ) (cs : Matrix) (a o : List Cell) (fit : Wide h cs)
    (nonempty : 0<h → cs ≠ []) :
    Runs rule .pick (store a (masks cs) [] o) .start
      (store a [] [] ((masks (transposeBits h cs)).reverse ++ o))
      (h*(cs.length*(2*h+3)+4)+cs.length+2) := by
  induction h generalizing cs o with
  | zero => simpa [transpose_zero,masks] using finish_block cs a o fit
  | succ h ih =>
    have present := nonempty (Nat.succ_pos _)
    have here := row h cs a o fit present
    have more (eq : tails cs = []) : False := by
      have length := tails_length cs
      rw [eq,List.length_nil] at length
      exact present (List.length_eq_zero_iff.mp length.symm)
    have rest := ih (tails cs) ((maskRow (front cs)).reverse ++ o) (tail_width fit) (fun _ => more)
    rw [tails_length] at rest
    rw [transpose_step h cs fit,masks_cons,List.reverse_append,List.append_assoc]
    have fee : cs.length*(2*h+3)+4 ≤ cs.length*(2*(h+1)+3)+4 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
    have scale := Nat.mul_le_mul_left (h+1) fee
    rw [Nat.add_mul,one_mul] at scale
    exact (here.trans rest).mono (by omega)

theorem block (h : ℕ) (cs : Matrix) (a o : List Cell) (fit : Wide h cs)
    (nonempty : 0<h → cs ≠ []) :
    Runs rule .start (store (masks cs ++ a) [] [] o) .start
      (store a [] [] ((masks (transposeBits h cs)).reverse ++ o)) (blockWork cs.length h) := by
  have load := load_block cs a o
  rw [mask_length h cs fit] at load
  exact (load.trans (process h cs a o fit nonempty)).mono (by unfold blockWork; omega)

private theorem serialized_cons (cs : Matrix) (blocks : List Matrix) :
    serialized (cs :: blocks) = masks cs ++ serialized blocks := rfl

theorem length_serialized (k : ℕ) (blocks : List Matrix) (fit : Square k blocks) :
    (serialized blocks).length = blocks.length*(k*(k+1)+1) := by
  induction blocks with
  | nil => simp [serialized]
  | cons cs bs ih =>
    have shape := fit cs List.mem_cons_self
    rw [serialized_cons,List.length_append,mask_length k cs shape.2,shape.1,
      ih (fun u hu => fit u (List.mem_cons_of_mem _ hu)),List.length_cons,Nat.add_mul,one_mul]
    omega

private theorem square_output {k : ℕ} {blocks : List Matrix} (fit : Square k blocks) :
    Square k (blocks.map (transposeBits k)) := by
  intro cs hc
  obtain ⟨wide,hw,rfl⟩ := List.mem_map.mp hc
  obtain ⟨n,h⟩ := fit wide hw
  simpa only [n] using transpose_shape k wide h

private theorem stream_blocks (k : ℕ) (blocks : List Matrix) (o : List Cell) (fit : Square k blocks) :
    Runs rule .start (store (serialized blocks) [] [] o) .emit
      (store [] [] [] ((serialized (blocks.map (transposeBits k))).reverse ++ o))
      (blocks.length*blockWork k k+1) := by
  induction blocks generalizing o with
  | nil => simpa [serialized] using (Control.start_empty (cs:=[]) (s:=[]) (o:=o))
  | cons cs bs ih =>
    have shape := fit cs List.mem_cons_self
    have here := block k cs (serialized bs) o shape.2
      (fun pos empty => by simp [empty] at shape; omega)
    rw [shape.1] at here
    have rest := ih ((masks (transposeBits k cs)).reverse ++ o)
      (fun u hu => fit u (List.mem_cons_of_mem _ hu))
    simp only [serialized_cons,List.map_cons,List.reverse_append,List.append_assoc]
    exact (here.trans rest).mono (by rw [List.length_cons,Nat.add_mul,one_mul]; omega)

theorem runs (k : ℕ) (blocks : List Matrix) (fit : Square k blocks) :
    Runs rule .start (store (serialized blocks) [] [] []) .done
      (store (serialized (blocks.map (transposeBits k))) [] [] []) (price k blocks.length) := by
  have h := stream_blocks k blocks [] fit
  have t := emit [] (serialized (blocks.map (transposeBits k))).reverse
  simp only [List.append_nil] at h
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse,length_serialized k _ (square_output fit),
    List.length_map] at t
  exact (h.trans t).mono (by simp only [price,Nat.mul_add,Nat.mul_one]; omega)

theorem halts (k : ℕ) (blocks : List Matrix) (fit : Square k blocks) (p : ℕ) (stream : Stream) :
    (compile rule .done).Halts stream (enter .start (store (serialized blocks) [] [] []) p)
      (enter .done (store (serialized (blocks.map (transposeBits k))) [] [] []) p)
      (2*price k blocks.length) :=
  (runs k blocks fit).halts stopped p stream

end BitTape.Transpose
#print axioms BitTape.Transpose.runs
#print axioms BitTape.Transpose.halts
