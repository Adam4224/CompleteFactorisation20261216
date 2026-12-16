module

public import SparseDiagonalLine
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Astra 6.2. Independent row and column diagonals of the printed
iteration have at most a two-rank debit. The rank witnesses are used
in the proof only, while the computation uses the original matrix. -/
noncomputable section
namespace SparseDiagonalGram
open Finset
open scoped Classical BigOperators Matrix

variable {F : Type*} [Field F] [Fintype F]
variable {R C J : Type*} [Fintype R] [Fintype C] [Fintype J]
  [DecidableEq R] [DecidableEq C] [DecidableEq J]

def gram (B : Matrix R J F) : (R → F) →ₗ[F] Matrix J J F where
  toFun d := B.transpose * Matrix.diagonal d * B
  map_add' d e := by
    change B.transpose * Matrix.diagonal (fun z : R => d z + e z) * B = B.transpose * Matrix.diagonal d * B + B.transpose * Matrix.diagonal e * B
    rw [←Matrix.diagonal_add,Matrix.mul_add,Matrix.add_mul]
  map_smul' t d := by
    change B.transpose * Matrix.diagonal (t • d) * B=t • (B.transpose * Matrix.diagonal d * B)
    rw [Matrix.diagonal_smul,Matrix.mul_smul,Matrix.smul_mul]

theorem entry (B : Matrix R J F) (d : R → F) (i j : J) :
    gram B d i j = ∑ z : R,B z i * (d z * B z j) := by
  change (B.transpose * Matrix.diagonal d * B) i j = _
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  simp only [Matrix.diagonal_mul,Matrix.transpose_apply]

def direction (e : J ↪ R) : R → F :=
  fun r => if r ∈ (univ : Finset J).map e then 1 else 0

theorem directionGram (B : Matrix R J F) (e : J ↪ R) :
    gram B (direction e) = (B.submatrix e id).transpose * (B.submatrix e id) := by
  ext i j
  rw [entry,Matrix.mul_apply]
  let I := (univ : Finset J).map e
  calc
    (∑ z : R,B z i * (direction e z * B z j)) =
        ∑ z∈I,B z i * (direction e z * B z j) := by
      symm
      apply Fintype.sum_subset
      intro z nz
      by_contra h
      exact nz (by simp [direction,I] at h ⊢; simp [h])
    _ = ∑ z∈I,B z i*B z j := by
      apply sum_congr rfl
      intro z hz
      simp [direction,show z ∈ (univ : Finset J).map e from hz]
    _ = _ := by
      change (∑ z ∈ (univ : Finset J).map e,B z i*B z j) = _
      rw [sum_map]
      rfl

theorem goodDirection (B : Matrix R J F) (e : J ↪ R)
    (minor : (B.submatrix e id).det≠0) :
    (gram B (direction e)).det≠0 := by
  rw [directionGram,Matrix.det_mul,Matrix.det_transpose]
  exact mul_ne_zero minor minor

theorem badGram (B : Matrix R J F) (e : J ↪ R) (minor : (B.submatrix e id).det≠0) :
    (SparseDiagonalLine.bad (gram B)).card * Fintype.card F ≤
      Fintype.card (R → F)*Fintype.card J :=
  SparseDiagonalLine.count (gram B) (direction e) (goodDirection B e minor)

def runMatrix (A : Matrix R C F) (d : R → F) (e : C → F) : Matrix R R F :=
  Matrix.diagonal d*A*Matrix.diagonal e*A.transpose

def badPair (B : Matrix R J F) (C₀ : Matrix J C F) : Finset ((R → F)×(C → F)) :=
  univ.filter (fun t=>(gram B t.1).det=0 ∨ (gram C₀.transpose t.2).det=0)

theorem pair_count (B : Matrix R J F) (C₀ : Matrix J C F)
    (r : J ↪ R) (c : J ↪ C)
    (rows : (B.submatrix r id).det≠0) (cols : (C₀.transpose.submatrix c id).det≠0) :
    (badPair B C₀).card * Fintype.card F ≤
      (2*Fintype.card J)*Fintype.card ((R → F)×(C → F)) := by
  let X := SparseDiagonalLine.bad (gram B)
  let Y := SparseDiagonalLine.bad (gram C₀.transpose)
  have included : badPair B C₀ ⊆
      (X ×ˢ (univ : Finset (C → F))) ∪ ((univ : Finset (R → F)) ×ˢ Y) := by
    rintro ⟨d,e⟩ h
    rcases (mem_filter.mp h).2 with l|k
    · exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,l⟩,mem_univ _⟩)
    · exact mem_union_right _ (mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,k⟩⟩)
  have cnt := (card_le_card included).trans (card_union_le _ _)
  simp only [card_product,card_univ] at cnt
  have hB : X.card*Fintype.card F≤Fintype.card (R→F)*Fintype.card J := badGram B r rows
  have hC : Y.card*Fintype.card F≤Fintype.card (C→F)*Fintype.card J := badGram C₀.transpose c cols
  calc
    (badPair B C₀).card * Fintype.card F ≤
      (X.card*Fintype.card (C→F)+Fintype.card (R→F)*Y.card)*Fintype.card F :=
        Nat.mul_le_mul_right _ cnt
    _ = (X.card*Fintype.card F)*Fintype.card (C→F)+Fintype.card (R→F)*(Y.card*Fintype.card F) := by ring
    _ ≤ (Fintype.card (R→F)*Fintype.card J)*Fintype.card (C→F)+
        Fintype.card (R→F)*(Fintype.card (C→F)*Fintype.card J) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hB) (Nat.mul_le_mul_left _ hC)
    _ = _ := by rw [Fintype.card_prod]; ring

end SparseDiagonalGram
#print axioms SparseDiagonalGram.pair_count
