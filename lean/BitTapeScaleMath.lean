module

public import BitTapeSparseCode

@[expose] public section

/-! Fixed scalar multiplication by binary row masks. Each column is the
product with a unit input. Rows are obtained by interchanging the two indices. -/
namespace BitTape.ScaleMath
open SparseBitPolynomial (Word)
open SparseRecoveryCodec (Code)
open SparseSequentialBits (prod)
open BitTape.Sparse (encode length_encode)
variable {k : ℕ}

def dot (m x : List Bool) := (List.zipWith (· && ·) m x).foldl Bool.xor false

def applyMasks (ms : List (List Bool)) (x : List Bool) := ms.map fun m => dot m x

def unit (j : Fin k) : Code k := fun i=>if i=j then 1 else 0

def coefficients (f : Word) (a : Code k) (i : Fin k) : Code k :=
  fun j=>prod f a (unit j) i

def masks (f : Word) (a : Code k) : List (List Bool) :=
  List.ofFn fun i=>encode (coefficients f a i)

@[simp] theorem length_masks (f : Word) (a : Code k) : (masks f a).length = k := List.length_ofFn

theorem masks_width (f : Word) (a : Code k) : ∀ m∈masks f a, m.length = k := by
  intro m h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  exact length_encode _

end BitTape.ScaleMath
