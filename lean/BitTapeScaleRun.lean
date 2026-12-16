module

public import BitTapeScaleRunWalk
public import BitTapeCompile

@[expose] public section

/-! Physical application of the diagonal in the sparse solver.
Each row gets the masks for its own multiplier. Both input streams
and the fair-bit cursor are preserved. -/
namespace BitTape.ScaleRun
set_option autoImplicit false
set_option maxRecDepth 4096

open SparseSolverField (Seed)
open SparseBitField (seedWord)
open SparseSequentialBits (Tape scaleTape)
open BitTape.Sparse (encode payloads)
open ScaleMath (applyBlocks)
variable {k : ℕ}

theorem halts {blocks : List Block} {xs : List Row}
    (w : ℕ) (same : blocks.length=xs.length)
    (square : ∀ ms∈blocks, ms.length=k ∧ ∀ m∈ms, m.length=k)
    (width : ∀ x∈xs, x.2.length=k) (p : ℕ) (r : Stream) :
    (compile rule .done).Halts r
      (enter .start (setup (output w xs) (blocks.flatMap masks) []) p)
      (enter .done (setup (output w xs) (blocks.flatMap masks)
        (output w (applyBlocks blocks xs))) p)
      (2*(4+xs.length*fee w k)) :=
  (run w same square width).halts stopped p r

theorem scale_run (s : Seed k) (w : ℕ) {d x : Tape k} (same : d.length=x.length) :
    Runs rule .start
      (setup (output w (payloads encode x)) ((ScaleMath.blocks (seedWord s) d).flatMap masks) [])
      .done (setup (output w (payloads encode x)) ((ScaleMath.blocks (seedWord s) d).flatMap masks)
        (output w (payloads encode (scaleTape (seedWord s) d x))))
      (4+x.length*fee w k) := by
  have len : (ScaleMath.blocks (seedWord s) d).length=(payloads encode x).length := by
    simp [ScaleMath.blocks,same]
  have square : ∀ ms∈ScaleMath.blocks (seedWord s) d, ms.length=k ∧ ∀ m∈ms, m.length=k := by
    intro ms h
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    exact ⟨ScaleMath.length_masks _ _,ScaleMath.masks_width _ _⟩
  have width : ∀ y∈payloads encode x, y.2.length=k := by
    intro y h
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
    exact Sparse.length_encode _
  have h := run w len square width
  rw [ScaleMath.applyBlocks_scaleTape,Sparse.length_payloads] at h
  exact h

theorem scale_halts (s : Seed k) (w : ℕ) {d x : Tape k} (same : d.length=x.length)
    (p : ℕ) (r : Stream) :
    (compile rule .done).Halts r
      (enter .start (setup (output w (payloads encode x))
        ((ScaleMath.blocks (seedWord s) d).flatMap masks) []) p)
      (enter .done (setup (output w (payloads encode x))
        ((ScaleMath.blocks (seedWord s) d).flatMap masks)
        (output w (payloads encode (scaleTape (seedWord s) d x)))) p)
      (2*(4+x.length*fee w k)) :=
  (scale_run s w same).halts stopped p r

end BitTape.ScaleRun
#print axioms BitTape.ScaleRun.halts
#print axioms BitTape.ScaleRun.scale_halts
