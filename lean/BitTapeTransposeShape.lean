module

public import BitTapeScaleMathCache
public import BitTapeScaleRunCore

@[expose] public section

/-! The first output row is the heads of the input columns. A pass on
the residual tails then realizes the remaining fold-defined transpose. -/
namespace BitTape.Transpose
open ScaleMath (transposeBits)
open ScaleRun (masks maskRow masks_cons)

abbrev Matrix := List (List Bool)

def Wide (h : ℕ) (cs : Matrix) : Prop := ∀ c ∈ cs, c.length = h

def front (cs : Matrix) : List Bool := cs.map (fun c => c.headD false)

def tails (cs : Matrix) : Matrix := cs.map List.tail

theorem tail_width {h : ℕ} {cs : Matrix} (fit : Wide (h+1) cs) : Wide h (tails cs) := by
  intro c hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  have length := fit _ hd
  cases d <;> simp_all

@[simp] theorem tails_length (cs : Matrix) : (tails cs).length = cs.length := by simp [tails]

@[simp] theorem front_length (cs : Matrix) : (front cs).length = cs.length := by simp [front]

theorem mask_length (h : ℕ) (cs : Matrix) (fit : Wide h cs) :
    (masks cs).length = cs.length*(h+1)+1 := by
  induction cs with
  | nil => simp [masks]
  | cons c cs ih =>
    rw [masks_cons,List.length_append,ih (fun d hd => fit d (List.mem_cons_of_mem _ hd))]
    have hc := fit c List.mem_cons_self
    simp [maskRow,bits,Nat.add_mul,hc]
    omega

theorem transpose_step (h : ℕ) (cs : Matrix) (fit : Wide (h+1) cs) :
    transposeBits (h+1) cs = front cs :: transposeBits h (tails cs) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc := fit c List.mem_cons_self
    cases c with
    | nil => simp at hc
    | cons b bs =>
      change List.zipWith List.cons (b :: bs) (transposeBits (h+1) cs) =
        (b :: front cs) :: List.zipWith List.cons bs (transposeBits h (tails cs))
      rw [ih (fun d hd => fit d (List.mem_cons_of_mem _ hd))]
      rfl

theorem transpose_zero (cs : Matrix) : transposeBits 0 cs = [] := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change List.zipWith List.cons c (transposeBits 0 cs) = []
    rw [ih]
    simp

theorem transpose_shape (h : ℕ) (cs : Matrix) (fit : Wide h cs) :
    (transposeBits h cs).length = h ∧ Wide cs.length (transposeBits h cs) := by
  induction h generalizing cs with
  | zero => simp [transpose_zero,Wide]
  | succ h ih =>
    obtain ⟨len,width⟩ := ih (tails cs) (tail_width fit)
    rw [transpose_step h cs fit]
    refine ⟨by simp [len],?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact front_length cs
    · simpa using width c hc

end BitTape.Transpose
