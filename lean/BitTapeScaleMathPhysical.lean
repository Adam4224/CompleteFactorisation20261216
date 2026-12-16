module

public import BitTapeScaleMathRun
public import BitTapeCompile

@[expose] public section

/-! The physical column block. The field word is the low-to-high
monic word already selected by the solver, without any advice. -/
namespace BitTape.Column

open SparseBitPolynomial (Word)
open SparseBitField (seedWord)
open SparseSequentialBits (Tape)
open SparseSolverField (Seed)
open SparseBitSeed (search candidates exact_word)
open SparseFieldSeedSearch (picked)
open BitTape.ScaleMath (bit taps encode_take)
variable {k : ℕ}

theorem halts (field : Seed k) (d : Tape k) (p : ℕ) (stream : Stream) :
    let f := seedWord field
    (compile rule .done).Halts stream (enter .start (setup (source d) (modulus k f) []) p)
      (enter .done (setup (source d) (modulus k f) (serialized f d)) p)
      (2*cost k d.length) := (run field d).halts stopped p stream

theorem word_taps (field : Seed k) :
    (seedWord field).map bit = (taps k (seedWord field)).reverse ++ [true] := by
  have high : field.f.coeff k = 1 := by simpa only [field.exactDegree] using field.monic.coeff_natDegree
  have len : (seedWord field).length=k+1 := by simp [seedWord]
  rw [taps,List.reverse_reverse,encode_take _ (by omega)]
  have e : seedWord field = (seedWord field).take k ++ [1] := by
    conv_lhs => rw [seedWord,List.ofFn_succ_last]
    rw [show (Fin.last k).val = k by rfl,high]
    have t : (seedWord field).take k =
        List.ofFn (fun i : Fin k=>field.f.coeff i.castSucc.val) := by
      rw [seedWord,List.ofFn_succ_last]
      exact List.take_left' (by simp)
    rw [t]
  conv_lhs => rw [e,List.map_append]
  rw [←List.map_take]
  rfl

theorem halts_selected (d : Tape k) (pos : 0<k) (f : Word)
    (chosen : search k (candidates k) = some f) (p : ℕ) (stream : Stream) :
    (compile rule .done).Halts stream (enter .start (setup (source d) (modulus k f) []) p)
      (enter .done (setup (source d) (modulus k f) (serialized f d)) p)
      (2*cost k d.length) := by
  rw [exact_word k pos] at chosen
  rw [←Option.some.inj chosen]
  exact halts (picked k pos) d p stream

end BitTape.Column
#print axioms BitTape.Column.halts_selected
