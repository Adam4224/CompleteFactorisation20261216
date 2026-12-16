module

public import BitTapeScaleMathCache

@[expose] public section

/-! The retained column stream before transposition. A matrix is emitted
even for a row with scalar zero. -/
namespace BitTape.ScaleMath
open SparseBitPolynomial (Word)
open SparseRecoveryCodec (Code)
open SparseSequentialBits (Tape)
variable {k : ℕ}

def columnBlocks (f : Word) (d : Tape k) := d.map fun a => columns f a.2

theorem columnBlocks_width (f : Word) (d : Tape k) :
    (columnBlocks f d).length = d.length ∧
    ∀ ms∈columnBlocks f d, ms.length=k ∧ ∀ col∈ms, col.length=k := by
  refine ⟨List.length_map _,?_⟩
  intro ms h
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
  exact ⟨columns_length _ _,columns_width _ _⟩

theorem transpose_columns (f : Word) (a : Code k) :
    transposeBits k (columns f a) = masks f a := generate_eq f a

theorem transpose_blocks (f : Word) (d : Tape k) :
    (columnBlocks f d).map (transposeBits k) = blocks f d := by
  rw [columnBlocks,List.map_map]
  exact generateBlocks_eq f d

end BitTape.ScaleMath
#print axioms BitTape.ScaleMath.transpose_blocks
