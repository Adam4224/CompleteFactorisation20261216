module

public import BitTapeSiteHeaders
public import BitTapeScaleMathPrepare

@[expose] public section

/-! The three fixed scalar families are imported as raw words and
compiled into masks exactly once. All generators use the same seven
temporary stacks, empty on each return. -/
namespace BitTape.Site
open SparseSupportTranspose (Table columns)
open SparseSequentialProducts (edges)
open SparseSolverField (Seed)
open SparseBitField (seedWord)
open SparseRecoveryCodec (Code)
open BitSparseIndexed (keyed keyed_length)
open BitTape.Pass (edgeTape vector weight)
set_option maxHeartbeats 5000000
set_option maxRecDepth 26000
set_option synthInstance.maxSize 4096

abbrev MaskPC := MaskPrepare.PC ⊕ MaskPrepare.PC ⊕ MaskPrepare.PC
def maskStart : MaskPC := .inl MaskPrepare.start
def maskDone : MaskPC := .inr (.inr MaskPrepare.done)
def lastTwo := chain (colMask.wire MaskPrepare.rule) MaskPrepare.done
  (obsMask.wire MaskPrepare.rule) MaskPrepare.start
def build := chain (rowMask.wire MaskPrepare.rule) MaskPrepare.done
  lastTwo (.inl MaskPrepare.start)
theorem build_stop : Stopped build maskDone :=
  chain_stopped _ _ _ (chain_stopped _ _ _ (obsMask.stopped MaskPrepare.stopped))

def maskFee (m n k : ℕ) := MaskPrepare.price k m + 1 +
  (MaskPrepare.price k n + 1 + MaskPrepare.price k m)

variable {m n k : ℕ}
variable (s : Seed k) (a : Table m (List (Fin n)))
variable (d : Table m (Code k)) (e : Table n (Code k)) (u : Table m (Code k))

noncomputable def source (w t : ℕ) (x : Table m (Code k)) : Supply :=
  ⟨Column.source (keyed d),Column.source (keyed e),Column.source (keyed u),
    FieldWord.literal (seedWord s),vector w x, Dot.blank k, Sample.counter t⟩

noncomputable def result (w : ℕ) :=
  Sample.prepared s a (columns a.get) d e u w

theorem masks_run (w t : ℕ) (x : Table m (Code k)) :
    let b := source s d e u w t x
    Runs build maskStart (bank (blanked b w k m n (edgeTape w a) (edgeTape w (columns a.get))))
      maskDone (bank (placed (base b) (result s a d e u w) (vector w x) (Sample.counter t)))
      (maskFee m n k) := by
  intro b
  let v := blanked b w k m n (edgeTape w a) (edgeTape w (columns a.get))
  let f := seedWord s
  let y : Layout := {v with fwMasks := MaskGen.result f (keyed d)}
  let z : Layout := {y with bwMasks := MaskGen.result f (keyed e)}
  have hd := (MaskPrepare.run s (keyed d)).wire rowMask (bank v)
  have he := (MaskPrepare.run s (keyed e)).wire colMask (bank y)
  have hu := (MaskPrepare.run s (keyed u)).wire obsMask (bank z)
  rw [rowMask_bank,rowMask_bank,keyed_length] at hd
  rw [colMask_bank,colMask_bank,keyed_length] at he
  rw [obsMask_bank,obsMask_bank,keyed_length] at hu
  exact hd.follow (rowMask.stopped MaskPrepare.stopped)
    (he.follow (colMask.stopped MaskPrepare.stopped) hu)

end BitTape.Site
#print axioms BitTape.Site.masks_run
