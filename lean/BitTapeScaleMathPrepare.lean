module

public import BitTapeScaleMathPrepareRule
public import BitTapeScaleMathSetup

@[expose] public section

/-! Physical generation of all masks, starting with only the literal
field word and the row scalars. Both tapes are restored at the end. -/
namespace BitTape.MaskPrepare
open SparseBitPolynomial (Word)
open SparseBitField (seedWord)
open SparseSequentialBits (Tape)
open SparseSolverField (Seed)
open SparseBitSeed (search candidates exact_word)
open SparseFieldSeedSearch (picked)
open BitTape.Column (source)
open BitTape.FieldWord (literal)
open BitTape.MaskGen (result)
variable {k : ℕ}

theorem run (field : Seed k) (d : Tape k) :
    let f := seedWord field
    Runs rule start (setup (source d) (literal f) [])
      done (setup (source d) (literal f) (result f d)) (price k d.length) :=
  with_modulus field (MaskGen.run field d)

theorem halts (field : Seed k) (d : Tape k) (p : ℕ) (stream : Stream) :
    let f := seedWord field
    (compile rule done).Halts stream (enter start (setup (source d) (literal f) []) p)
      (enter done (setup (source d) (literal f) (result f d)) p)
      (2*price k d.length) := (run field d).halts stopped p stream

theorem halts_selected (d : Tape k) (pos : 0<k) (f : Word)
    (chosen : search k (candidates k) = some f) (p : ℕ) (stream : Stream) :
    (compile rule done).Halts stream (enter start (setup (source d) (literal f) []) p)
      (enter done (setup (source d) (literal f) (result f d)) p)
      (2*price k d.length) := by
  rw [exact_word k pos] at chosen
  rw [←Option.some.inj chosen]
  exact halts (picked k pos) d p stream

end BitTape.MaskPrepare
#print axioms BitTape.MaskPrepare.halts_selected
