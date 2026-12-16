module

public import BitGenusIdealZeta

@[expose] public section

/-! Astra 6.2. Finite prime-ideal support is equivalent to a finite tuple
of prime-ideal exponents. -/
noncomputable section
namespace BitGenusQuarticZeroStripIdealSupport

open UniqueFactorizationMonoid
open scoped NumberField BigOperators Classical

variable (K : Type*) [Field K] [NumberField K]
abbrev NonzeroIdeals := {I : Ideal (𝓞 K) // I ≠ ⊥}
abbrev PrimeIdeals := {P : Ideal (𝓞 K) // Prime P}

def support (I : NonzeroIdeals K) : Finset (PrimeIdeals K) :=
  (normalizedFactors I.val).toFinset.attach.image fun P =>
    ⟨P.val, prime_of_normalized_factor _ (Multiset.mem_toFinset.mp P.property)⟩

theorem mem_support (I : NonzeroIdeals K) (P : PrimeIdeals K) :
    P∈support K I ↔ P.val∈normalizedFactors I.val := by
  constructor
  · intro h
    obtain ⟨Q,_,e⟩ := Finset.mem_image.mp h
    exact congrArg Subtype.val e ▸ Multiset.mem_toFinset.mp Q.property
  · intro h
    exact Finset.mem_image.mpr ⟨⟨P.val,Multiset.mem_toFinset.mpr h⟩,
      Finset.mem_attach _ _, Subtype.ext rfl⟩

variable (S : Finset (PrimeIdeals K))

def factors (e : (↥S) → ℕ) : Multiset (Ideal (𝓞 K)) :=
  ∑ P : ↥S, Multiset.replicate (e P) P.val.val

theorem mem_factors (e : (↥S) → ℕ) {Q : Ideal (𝓞 K)}
    (h : Q∈factors K S e) : ∃ P : ↥S, Q=P.val.val := by
  unfold factors at h
  obtain ⟨P, _, hP⟩ := Multiset.mem_sum.mp h
  exact ⟨P, (Multiset.eq_of_mem_replicate hP)⟩

theorem factors_prime (e : (↥S) → ℕ) : ∀ Q∈factors K S e, Prime Q := by
  intro Q h
  obtain ⟨P,rfl⟩ := mem_factors K S e h
  exact P.val.property

theorem factor_count (e : (↥S) → ℕ) (P : ↥S) :
    (factors K S e).count P.val.val=e P := by
  rw [factors,Multiset.count_sum']
  simp only [Multiset.count_replicate]
  rw [Finset.sum_eq_single P]
  · simp
  · intro Q _ hQ
    exact if_neg (fun he => hQ (Subtype.ext (Subtype.ext he)))
  · simp

def toIdeal (e : (↥S) → ℕ) : {I : NonzeroIdeals K // support K I ⊆ S} := by
  let m := factors K S e
  let I : NonzeroIdeals K := ⟨m.prod, m.prod_ne_zero_of_prime (factors_prime K S e)⟩
  refine ⟨I, ?_⟩
  intro P hp
  have h := (mem_support K I P).mp hp
  change P.val∈normalizedFactors m.prod at h
  rw [normalizedFactors_prod_of_prime (factors_prime K S e)] at h
  obtain ⟨Q,hQ⟩ := mem_factors K S e h
  exact (Subtype.ext hQ : P=Q.val).symm ▸ Q.property

def exponents (I : {I : NonzeroIdeals K // support K I ⊆ S}) (P : ↥S) : ℕ :=
  (normalizedFactors I.val.val).count P.val.val

theorem factors_exponents (I : {I : NonzeroIdeals K // support K I ⊆ S}) :
    factors K S (exponents K S I)=normalizedFactors I.val.val := by
  apply Multiset.ext.mpr
  intro Q
  by_cases h : Q∈normalizedFactors I.val.val
  · let P : PrimeIdeals K := ⟨Q, prime_of_normalized_factor _ h⟩
    let inS : ↥S := ⟨P, I.property ((mem_support K I.val P).mpr h)⟩
    exact factor_count K S (exponents K S I) inS
  · have hn : Q∉factors K S (exponents K S I) := by
      intro mem
      obtain ⟨P,e⟩ := mem_factors K S _ mem
      have hc : (factors K S (exponents K S I)).count Q ≠ 0 :=
        (Multiset.count_ne_zero.mpr mem)
      rw [e,factor_count] at hc
      apply h
      have hm : P.val.val∈normalizedFactors I.val.val := Multiset.count_ne_zero.mp hc
      exact e.symm ▸ hm
    rw [Multiset.count_eq_zero_of_notMem hn, Multiset.count_eq_zero_of_notMem h]

def equivalence : ((↥S) → ℕ) ≃ {I : NonzeroIdeals K // support K I ⊆ S} where
  toFun := toIdeal K S
  invFun := exponents K S
  left_inv e := by
    funext P
    change (normalizedFactors (factors K S e).prod).count P.val.val=e P
    rw [normalizedFactors_prod_of_prime (factors_prime K S e),factor_count]
  right_inv I := by
    apply Subtype.ext
    apply Subtype.ext
    change (factors K S (exponents K S I)).prod=I.val.val
    rw [factors_exponents, Ideal.prod_normalizedFactors_eq_self I.val.property]

theorem equivalence_val (e : (↥S) → ℕ) :
    (equivalence K S e).val.val = ∏ P : ↥S, (P.val.val : Ideal (𝓞 K)) ^ e P := by
  change (factors K S e).prod = _
  rw [factors,Multiset.prod_sum]
  simp only [Multiset.prod_replicate]

end BitGenusQuarticZeroStripIdealSupport

set_option linter.hashCommand false in
#print axioms BitGenusQuarticZeroStripIdealSupport.equivalence_val
