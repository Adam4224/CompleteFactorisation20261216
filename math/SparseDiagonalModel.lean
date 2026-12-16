module

public import SparseActualRank

@[expose] public section

/-! Astra 6.2. The original diagonal tape for every actual finite matrix
has a split zero eigenspace outside the explicit two-rank probability. -/
noncomputable section
namespace SparseDiagonalModel
open Finset SparseDiagonalGram SparseDiagonalSplit
open scoped Classical BigOperators Matrix

variable {F : Type*} [Field F]
variable {R C J : Type*} [Fintype R] [Fintype C] [Fintype J]
  [DecidableEq R] [DecidableEq C] [DecidableEq J]

structure Model (A : Matrix R C F) (T : Matrix R R F) where
  proj : (R→F) →ₗ[F] (R→F)
  zero_iff : ∀ x,T.mulVec x=0 ↔ A.transpose.mulVec x=0
  proj_kernel : ∀ x,A.transpose.mulVec (proj x)=0
  fixes : ∀ x,A.transpose.mulVec x=0 → proj x=x
  kills : ∀ x,proj (T.mulVec x)=0
  decompose : ∀ x,∃ y,x=proj x+T.mulVec y

def fromGram (B : Matrix R J F) (C₀ : Matrix J C F) (d : R→F) (e : C→F)
    (goodD : (rowGram B d).det≠0) (goodE : (colGram C₀ e).det≠0) :
    Model (B*C₀) (runMatrix (B*C₀) d e) where
  proj := projection B d
  zero_iff := sameKernel B C₀ d e goodD goodE
  proj_kernel x := (complementary B C₀ d e goodD goodE x).1
  fixes x zero := proj_fixed B d x ((kernel_right B C₀ e goodE x).mp zero)
  kills x := by
    rw [factored,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,proj_image B d goodD]
  decompose x := (complementary B C₀ d e goodD goodE x).2

section Finite
variable [Fintype F]
abbrev Diagonals (R C F : Type*) := (R→F)×(C→F)

def bad (A : Matrix R C F) : Finset (Diagonals R C F) :=
  univ.filter (fun t => ¬Nonempty (Model A (runMatrix A t.1 t.2)))

/-- Applies directly to the compacted binary matrix after scalar extension. -/
theorem actual (A : Matrix R C F) :
    (bad A).card * Fintype.card F ≤ (2*Fintype.card R)*Fintype.card (Diagonals R C F) := by
  obtain ⟨k,B,C₀,r,c,rnz,cm,cn⟩ := SparseActualRank.factor A
  subst A
  have incl : bad (B*C₀) ⊆ badPair B C₀ := by
    intro t ht
    have blocked := (mem_filter.mp ht).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    by_contra h
    have both := not_or.mp h
    exact blocked ⟨fromGram B C₀ t.1 t.2 both.1 both.2⟩
  have rate := pair_count B C₀ r c cm cn
  have rank : k≤Fintype.card R := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding r
  calc
    _ ≤ (badPair B C₀).card * Fintype.card F := Nat.mul_le_mul_right _ (card_le_card incl)
    _ ≤ (2*Fintype.card (Fin k))*Fintype.card (Diagonals R C F) := rate
    _ ≤ _ := by rw [Fintype.card_fin]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ rank)

end Finite
end SparseDiagonalModel
#print axioms SparseDiagonalModel.actual
