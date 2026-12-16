module

public import BitTapeDotAdd
public import BitTapeDotPorts
public import BitTapeHalf

@[expose] public section

/-! A scalar observation adds exactly one field element to a stack
of observations. The vector and precomputed per-row masks survive. -/
namespace BitTape.Dot
open SparseSolverField (Seed)
open SparseBitField (seedWord)
open SparseRecoveryCodec (Code)
open SparseSupportTranspose (Table)
open SparseSequentialBits (scaleTape)
open BitSparseIndexed (keyed keyed_length dot dot_value)
open Sparse (payloads encode)
open Pass (vector)
variable {k m : ℕ}

noncomputable abbrev prepared (s : Seed k) (u : Table m (Code k)) := Half.diagonal s u
def blank (k : ℕ) := ScaleRun.maskRow (encode (0 : Code k))
def price (m w k : ℕ) := 4+m*ScaleRun.fee w k+1+(m*(w+2*k+4)+(4*k+9))

theorem run (s : Seed k) (w : ℕ) (u x : Table m (Code k)) (suffix : Cells) :
    Runs rule start (setup (vector w x) (prepared s u) (blank k) suffix)
      done (setup (vector w x) (prepared s u) (blank k)
        (ScaleRun.maskRow (encode (dot (seedWord s) u x)) ++ suffix)) (price m w k) := by
  let raw := scaleTape (seedWord s) (keyed u) (keyed x)
  let base := setup (vector w x) (prepared s u) (blank k) suffix
  have load := (ScaleRun.scale_run s w (d:=keyed u) (x:=keyed x) (by simp)).wire scalePort base
  have len : raw.length=m := by
    rw [show raw=keyed (BitSparseIndexed.scale (seedWord s) u x) from
      (BitSparseIndexed.scale_value _ _ _).symm,keyed_length]
  have eq : (raw.map Prod.snd).sum=dot (seedWord s) u x := (dot_value _ _ _).symm
  have consume := (Sum.run w raw suffix).wire sumPort base
  unfold base at load consume
  unfold vector prepared Half.diagonal at load
  unfold Sum.stored blank at consume
  rw [scale_store,scale_store,keyed_length] at load
  rw [sum_store,sum_store,eq,len] at consume
  exact load.follow (scalePort.stopped ScaleRun.stopped) consume

theorem halts (s : Seed k) (w : ℕ) (u x : Table m (Code k)) (suffix : Cells)
    (p : ℕ) (r : Stream) :
    (compile rule done).Halts r
      (enter start (setup (vector w x) (prepared s u) (blank k) suffix) p)
      (enter done (setup (vector w x) (prepared s u) (blank k)
        (ScaleRun.maskRow (encode (dot (seedWord s) u x)) ++ suffix)) p)
      (2*price m w k) :=
  (run s w u x suffix).halts stopped p r

end BitTape.Dot
#print axioms BitTape.Dot.run
#print axioms BitTape.Dot.halts
