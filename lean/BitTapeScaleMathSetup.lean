module

public import BitTapeScaleMathSetupBase
public import BitTapeTranspose

@[expose] public section

namespace BitTape.MaskGen
open SparseBitPolynomial (Word)
open SparseBitField (seedWord)
open SparseSequentialBits (Tape)
open SparseSolverField (Seed)
open SparseBitSeed (search candidates exact_word)
open SparseFieldSeedSearch (picked)
open BitTape.ScaleMath (columnBlocks blocks)
open BitTape.Column (source modulus)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
variable {k : ℕ}

theorem priced (k n : ℕ) : Column.cost k n+1+Transpose.price k n ≤ price k n := by
  unfold Column.cost Transpose.price price Transpose.blockWork
  nlinarith only [Nat.zero_le k,Nat.zero_le n,Nat.zero_le (k*k),Nat.zero_le (k*k*k),
    Nat.zero_le (n*k),Nat.zero_le (n*k*k),Nat.zero_le (n*k*k*k)]

theorem run (field : Seed k) (d : Tape k) :
    let f := seedWord field
    Runs rule start (setup (source d) (modulus k f) [])
      done (setup (source d) (modulus k f) (result f d)) (price k d.length) := by
  let f := seedWord field
  have dims := ScaleMath.columnBlocks_width f d
  have t := (Transpose.runs k (columnBlocks f d) dims.2).wire wires
    (setup (source d) (modulus k f) [])
  rw [restored,restored,dims.1,ScaleMath.transpose_blocks] at t
  exact ((Column.run field d).follow Column.stopped t).mono (priced k d.length)

theorem halts (field : Seed k) (d : Tape k) (p : ℕ) (stream : Stream) :
    let f := seedWord field
    (compile rule done).Halts stream (enter start (setup (source d) (modulus k f) []) p)
      (enter done (setup (source d) (modulus k f) (result f d)) p)
      (2*price k d.length) := (run field d).halts stopped p stream

theorem halts_selected (d : Tape k) (pos : 0<k) (f : Word)
    (chosen : search k (candidates k) = some f) (p : ℕ) (stream : Stream) :
    (compile rule done).Halts stream (enter start (setup (source d) (modulus k f) []) p)
      (enter done (setup (source d) (modulus k f) (result f d)) p)
      (2*price k d.length) := by
  rw [exact_word k pos] at chosen
  rw [←Option.some.inj chosen]
  exact halts (picked k pos) d p stream

end BitTape.MaskGen
#print axioms BitTape.MaskGen.halts_selected
