module

public import KalaiLocalRootCRT

@[expose] public section

/-! Astra 6.2. Merge the prime lists actually carried by the three
completed Kalai draws into the coprime powers used by the root phase. -/

namespace KalaiCarriedFactors
open KalaiLocalRootCRT KalaiPhysicalFilter KalaiFactoredBits

def addPrime (p : ℕ) (hp : p.Prime) : List PrimePower → List PrimePower
  | [] => [⟨p, 1, hp⟩]
  | f :: fs =>
    if f.p = p then ⟨f.p, f.e + 1, f.prime⟩ :: fs
    else f :: addPrime p hp fs

theorem added_product (p : ℕ) (hp : p.Prime) (fs : List PrimePower) :
    modulus (moduli (addPrime p hp fs)) = p * modulus (moduli fs) := by
  induction fs with
  | nil => simp [addPrime, moduli, modulus]
  | cons f fs ih =>
    by_cases h : f.p = p
    · simp only [addPrime, h, ite_true, moduli, modulus, pow_succ', mul_assoc]
    · simp only [addPrime, if_neg h, moduli, modulus, ih, mul_left_comm]

theorem mem_added (p : ℕ) (hp : p.Prime) (fs : List PrimePower) (q : ℕ) :
    q ∈ (addPrime p hp fs).map PrimePower.p ↔ q = p ∨ q ∈ fs.map PrimePower.p := by
  induction fs with
  | nil => simp [addPrime]
  | cons f fs ih =>
    by_cases h : f.p = p
    · simp only [addPrime, h, if_true, List.map_cons, List.mem_cons]
      tauto
    · simp only [addPrime, if_neg h, List.map_cons, List.mem_cons, ih]
      tauto

theorem added_nodup (p : ℕ) (hp : p.Prime) (fs : List PrimePower)
    (h : (fs.map PrimePower.p).Nodup) : ((addPrime p hp fs).map PrimePower.p).Nodup := by
  induction fs with
  | nil => simp [addPrime]
  | cons f fs ih =>
    by_cases he : f.p = p
    · simpa only [addPrime, if_pos he, List.map_cons] using h
    · obtain ⟨hn, ht⟩ := List.nodup_cons.mp h
      simp only [addPrime, if_neg he, List.map_cons, List.nodup_cons]
      refine ⟨fun hr => ?_, ih ht⟩
      rcases (mem_added p hp fs f.p).mp hr with he' | hmem
      · exact he he'
      · exact hn hmem

def merge : (xs : List ℕ) → (∀ p ∈ xs, p.Prime) → List PrimePower
  | [], _ => []
  | p :: xs, h =>
    addPrime p (h p (List.mem_cons_self)) (merge xs (fun q hq => h q (List.mem_cons_of_mem _ hq)))

theorem merged_product (xs : List ℕ) (h : ∀ p ∈ xs, p.Prime) :
    modulus (moduli (merge xs h)) = xs.prod := by
  induction xs with
  | nil => rfl
  | cons p xs ih => simp only [merge, added_product, ih, List.prod_cons]

theorem merged_nodup (xs : List ℕ) (h : ∀ p ∈ xs, p.Prime) :
    ((merge xs h).map PrimePower.p).Nodup := by
  induction xs with
  | nil => simp [merge]
  | cons p xs ih => exact added_nodup _ _ _ (ih _)

private theorem coprime_of_not_mem (p e : ℕ) (hp : p.Prime) (fs : List PrimePower)
    (hn : p ∉ fs.map PrimePower.p) : (p ^ e).Coprime (modulus (moduli fs)) := by
  induction fs with
  | nil => exact Nat.coprime_one_right _
  | cons f fs ih =>
    change (p ^ e).Coprime (f.p ^ f.e * modulus (moduli fs))
    have hpf : p ≠ f.p := fun he => hn (List.mem_cons.mpr (Or.inl he))
    have ht : p ∉ fs.map PrimePower.p := fun hm => hn (List.mem_cons_of_mem _ hm)
    exact (Nat.coprime_pow_primes e f.e hp f.prime hpf).mul_right (ih ht)

theorem coprime_moduli (fs : List PrimePower) (hn : (fs.map PrimePower.p).Nodup) :
    CoprimeChain (moduli fs) := by
  induction fs with
  | nil => exact True.intro
  | cons f fs ih =>
    obtain ⟨hhead, htail⟩ := List.nodup_cons.mp hn
    exact ⟨coprime_of_not_mem f.p f.e f.prime fs hhead, ih htail⟩

/-- The terminal thinning coin retains exactly the original carried
prime list when it succeeds on the actual fair-bit execution. -/
theorem retained_primes {M blocks t : ℕ} {bits : List Bool} {xs : List ℕ}
    (out : (retainTape M blocks t bits).1 = some xs) : ∀ p ∈ xs, p.Prime := by
  unfold retainTape at out
  dsimp only at out
  cases he : (executeTape M blocks t 1 M bits).1 with
  | none => simp [he] at out
  | some fs =>
    simp only [he, Prod.fst] at out
    split_ifs at out
    have hs := Option.some.inj out
    subst fs
    have hp := executeTape_factorization M blocks t 1 M bits he
    exact fun p h => Nat.prime_of_mem_primeFactorsList (hp.mem_iff.mp h)

/-- d's prime list is merged twice because the coefficient is d²uv. -/
def coefficientFactors (d u v : List ℕ)
    (hd : ∀ p ∈ d, p.Prime) (hu : ∀ p ∈ u, p.Prime) (hv : ∀ p ∈ v, p.Prime) :
    List PrimePower :=
  merge (d ++ d ++ u ++ v) (by
    intro p h
    simp only [List.mem_append] at h
    rcases h with ((h | h) | h) | h
    · exact hd p h
    · exact hd p h
    · exact hu p h
    · exact hv p h)

theorem coefficient_product (d u v : List ℕ)
    (hd : ∀ p ∈ d, p.Prime) (hu : ∀ p ∈ u, p.Prime) (hv : ∀ p ∈ v, p.Prime) :
    modulus (moduli (coefficientFactors d u v hd hu hv)) = d.prod ^ 2 * u.prod * v.prod := by
  simp only [coefficientFactors, merged_product, List.prod_append, pow_two, mul_assoc]

theorem coefficient_coprime (d u v : List ℕ)
    (hd : ∀ p ∈ d, p.Prime) (hu : ∀ p ∈ u, p.Prime) (hv : ∀ p ∈ v, p.Prime) :
    CoprimeChain (moduli (coefficientFactors d u v hd hu hv)) :=
  coprime_moduli _ (merged_nodup _ _)

theorem proposal_coefficient {K a : ℕ} (x : KalaiDyadicProposal.Proposal K a)
    (d u v : List ℕ) (hd : ∀ p ∈ d, p.Prime) (hu : ∀ p ∈ u, p.Prime) (hv : ∀ p ∈ v, p.Prime)
    (hds : d.prod = x.d) (hus : u.prod = x.u) (hvs : v.prod = x.v) :
    modulus (moduli (coefficientFactors d u v hd hu hv)) = a := by
  rw [coefficient_product, hds, hus, hvs, x.product]

/-- Start the physical local-root phase from the three actual prime lists. -/
def runFactored (N : ℕ) (d u v : List ℕ)
    (hd : ∀ p ∈ d, p.Prime) (hu : ∀ p ∈ u, p.Prime) (hv : ∀ p ∈ v, p.Prime)
    (blocks trials : ℕ) (bits : List Bool) :
    Option (KalaiClassLaw.Reduced N) × List Bool :=
  run N (coefficientFactors d u v hd hu hv) (coefficient_coprime d u v hd hu hv) blocks trials bits

example : modulus (moduli (coefficientFactors [2,3] [5] [2]
    (by simp; decide) (by simp; decide) (by simp; decide))) = 360 := by decide

end KalaiCarriedFactors

#print axioms KalaiCarriedFactors.retained_primes
#print axioms KalaiCarriedFactors.coefficient_product
#print axioms KalaiCarriedFactors.coefficient_coprime
#print axioms KalaiCarriedFactors.proposal_coefficient
