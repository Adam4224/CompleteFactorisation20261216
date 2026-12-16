module

public import BitCMReduce

@[expose] public section

/-! A common scaling for a pair of polynomials at a valuation ring. -/
noncomputable section
namespace BitCMPrimitive
open BitGenusCM Polynomial IsLocalRing
open scoped Classical
set_option maxHeartbeats 900000

theorem integral (O : ValuationSubring ℂ) (P : Polynomial ℂ)
    (h : ∀ i : ℕ, O.valuation (P.coeff i) ≤ 1) :
    ∃ A : Polynomial O, A.map O.subtype = P := by
  let a : ℕ → O := fun i => ⟨P.coeff i,(O.valuation_le_one_iff _).mp (h i)⟩
  refine ⟨∑ i ∈ P.support, monomial i (a i),?_⟩
  rw [Polynomial.map_sum]
  simp only [map_monomial]
  exact P.sum_monomial_eq

private theorem survives (O : ValuationSubring ℂ) {A : Polynomial O} {i : ℕ}
    (h : (A.map O.subtype).coeff i = 1) : A.map (residue O) ≠ 0 := by
  rw [coeff_map] at h
  have unit : A.coeff i = 1 := Subtype.ext h
  intro no
  have e := congrArg (fun f : Polynomial (κ O) => f.coeff i) no
  rw [coeff_map,unit,map_one,coeff_zero] at e
  exact one_ne_zero e

theorem primitive (O : ValuationSubring ℂ) (P Q : Polynomial ℂ) (ne : Q ≠ 0) :
    ∃ (s : ℂ) (A B : Polynomial O), s ≠ 0 ∧ A.map O.subtype = C s * P ∧
      B.map O.subtype = C s * Q ∧ (A.map (residue O) ≠ 0 ∨ B.map (residue O) ≠ 0) := by
  let values := fun F : Polynomial ℂ => F.support.image F.coeff
  let S := values P ∪ values Q
  have nonempty : S.Nonempty := by
    refine ⟨Q.coeff Q.natDegree,Finset.mem_union.mpr (Or.inr ?_)⟩
    exact Finset.mem_image.mpr ⟨_,mem_support_iff.mpr (leadingCoeff_ne_zero.mpr ne),rfl⟩
  obtain ⟨t,ht,bound⟩ := Finset.exists_max_image S O.valuation nonempty
  have member {F : Polynomial ℂ} (h : t ∈ values F) : t ≠ 0 ∧ ∃ i, F.coeff i = t := by
    obtain ⟨i,hi,e⟩ := Finset.mem_image.mp h
    exact ⟨e ▸ mem_support_iff.mp hi, i,e⟩
  have nt : t ≠ 0 := (Finset.mem_union.mp ht).elim (fun h => (member h).1) (fun h => (member h).1)
  have bounded (F : Polynomial ℂ) (sub : values F ⊆ S) (i : ℕ) :
      O.valuation ((C t⁻¹ * F).coeff i) ≤ 1 := by
    rw [coeff_C_mul]
    by_cases hi : i ∈ F.support
    · have b := bound (F.coeff i) (sub (Finset.mem_image.mpr ⟨i,hi,rfl⟩))
      calc
        _ = O.valuation t⁻¹ * O.valuation (F.coeff i) := map_mul _ _ _
        _ ≤ O.valuation t⁻¹ * O.valuation t := mul_le_mul_of_nonneg_left b zero_le
        _ = 1 := by rw [← map_mul,inv_mul_cancel₀ nt,map_one]
    · rw [notMem_support_iff.mp hi,mul_zero,map_zero]
      exact zero_le
  obtain ⟨A,hA⟩ := integral O _ (bounded P Finset.subset_union_left)
  obtain ⟨B,hB⟩ := integral O _ (bounded Q Finset.subset_union_right)
  refine ⟨t⁻¹,A,B,inv_ne_zero nt,hA,hB,?_⟩
  rcases Finset.mem_union.mp ht with h|h
  · obtain ⟨i,e⟩ := (member h).2
    exact Or.inl (survives O (i:=i) (by rw [hA,coeff_C_mul,e,inv_mul_cancel₀ nt]))
  · obtain ⟨i,e⟩ := (member h).2
    exact Or.inr (survives O (i:=i) (by rw [hB,coeff_C_mul,e,inv_mul_cancel₀ nt]))

end BitCMPrimitive
#print axioms BitCMPrimitive.integral
#print axioms BitCMPrimitive.primitive
