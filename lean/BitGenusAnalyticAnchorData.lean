module

public import LPPPrimeProductSmall

@[expose] public section

/-! Astra 6.2. Prime interval sums for the finite prime-product bound. -/
namespace BitGenusAnalyticAnchorData
open scoped BigOperators

def block (a b : ℕ) : Finset ℕ := (Finset.Ioc a b).filter Nat.Prime

def weight (p : ℕ) : ℕ := (10000000 + p - 2) / (p - 1)

def weightSum (a b : ℕ) : ℕ := ∑ p ∈ block a b, weight p

def bitSum (a b : ℕ) : ℕ := ∑ p ∈ block a b, Nat.log2 p

theorem block_split {a b c : ℕ} (ab : a ≤ b) (bc : b ≤ c) :
    block a c = block a b ∪ block b c := by
  ext p
  simp only [block, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨hap,hpc⟩,hp⟩
    by_cases hpb : p ≤ b
    · exact Or.inl ⟨⟨hap,hpb⟩,hp⟩
    · exact Or.inr ⟨⟨by omega,hpc⟩,hp⟩
  · rintro (⟨⟨hap,hpb⟩,hp⟩ | ⟨⟨hbp,hpc⟩,hp⟩)
    · exact ⟨⟨hap,hpb.trans bc⟩,hp⟩
    · exact ⟨⟨ab.trans_lt hbp,hpc⟩,hp⟩

theorem block_disjoint (a b c : ℕ) : Disjoint (block a b) (block b c) := by
  rw [Finset.disjoint_left]
  intro p left right
  simp only [block, Finset.mem_filter, Finset.mem_Ioc] at left right
  omega

theorem weight_split {a b c : ℕ} (ab : a ≤ b) (bc : b ≤ c) :
    weightSum a c = weightSum a b + weightSum b c := by
  simp only [weightSum, block_split ab bc, Finset.sum_union (block_disjoint a b c)]

theorem bit_split {a b c : ℕ} (ab : a ≤ b) (bc : b ≤ c) :
    bitSum a c = bitSum a b + bitSum b c := by
  simp only [bitSum, block_split ab bc, Finset.sum_union (block_disjoint a b c)]

end BitGenusAnalyticAnchorData
