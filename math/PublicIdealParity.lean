module

public import IdealLabels
public import PublicFieldSquares
public import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. From numerical prime/root columns to Selmer membership. -/
open NumberField Polynomial IsDedekindDomain
open scoped Classical NumberField
namespace PublicIdealParity
variable {K : Type*} [Field K] [NumberField K]

theorem parityOfSameValuation (v : HeightOneSpectrum (𝓞 K)) (x y : Kˣ)
    (same : v.valuation K (x:K) = v.valuation K (y:K)) :
    v.valuationOfNeZeroMod 2 (QuotientGroup.mk x) = v.valuationOfNeZeroMod 2 (QuotientGroup.mk y) := by
  have h : v.valuationOfNeZero x = v.valuationOfNeZero y := by
    rw [← WithZero.coe_inj, v.valuationOfNeZero_eq, v.valuationOfNeZero_eq]
    exact same
  exact congrArg (fun t : Multiplicative ℤ => Multiplicative.ofAdd ((Multiplicative.toAdd t : ℤ) : ZMod 2)) h

theorem evenValuation (v : HeightOneSpectrum (𝓞 K)) (x y : Kˣ) (k : ℕ)
    (same : v.valuation K (x:K) = v.valuation K (y:K)^(k+k)) :
    v.valuationOfNeZeroMod 2 (QuotientGroup.mk x) = 1 := by
  let s := (y^k)^2
  have val : v.valuation K (x:K) = v.valuation K (s:K) := by
    simp only [s,Units.val_pow_eq_pow_val,map_pow,pow_add,sq,Units.val_mul,map_mul] at same ⊢
    exact same
  have h := parityOfSameValuation v x s val
  have trivial : (QuotientGroup.mk s : PublicFieldSquares.SquareClass K)=1 :=
    (QuotientGroup.eq_one_iff s).mpr ⟨y^k,rfl⟩
  rw [trivial,map_one] at h
  exact h


section Columns
variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {ι : Type*}

def atomProduct (I : Finset ι) (beta : R) (A : ℤ) (a b : ι → ℤ) (mult : ι → ℕ) : R :=
  ∏ i ∈ I, ((A:R)*((A:R)*(a i:R)-(b i:R)*beta))^(mult i)

/-- The public rational prime/root columns suffice at each actual prime
ideal. Repeated occurrences may be supplied either separately or as powers.
F is the stored signed primitive homogeneous norm, with the cleared norm
polynomial equality checked before reducing any exponent modulo two. -/
theorem columnValuation (v : HeightOneSpectrum R) (p : ℕ) [Fact p.Prime]
    [CharP (R ⧸ v.asIdeal) p] (I : Finset ι) (beta : R) (g : R[X]) (A : ℤ)
    (a b F : ι → ℤ) (mult : ι → ℕ) (d : ℕ)
    (root : g.eval beta=0) (good : (derivative g).eval beta ∉ v.asIdeal)
    (hA : (A:R) ∉ v.asIdeal) (prim : ∀ i ∈ I, IsCoprime (a i) (b i))
    (nz : ∀ i ∈ I, F i ≠ 0)
    (norm : ∀ i ∈ I, (g.scaleRoots (b i:R)).eval ((A:R)*(a i:R))=(A:R)^d*(F i:R))
    (columns : ∀ r : ZMod p, Even (∑ i ∈ I,
      if IdealLabels.slopeLabel (a i) (b i) r then ((F i).natAbs.factorization p)*mult i else 0)) :
    ∃ k : ℕ, v.intValuation (atomProduct I beta A a b mult) = (v.intValuation (p:R))^(k+k) := by
  classical
  let near (i : ι) : Prop := (A:R)*(a i:R)-(b i:R)*beta ∈ v.asIdeal
  let e (i : ι) := if near i then (F i).natAbs.factorization p else 0
  have each (i : ι) (hi : i ∈ I) :
      v.intValuation ((A:R)*((A:R)*(a i:R)-(b i:R)*beta)) = (v.intValuation (p:R))^(e i) := by
    rw [map_mul,IdealLabels.localUnit v hA,one_mul]
    rw [IdealLabels.homogeneousLabel v g beta _ _ root good
      (IdealLabels.primitiveDenominator v beta A (a i) (b i) hA (prim i hi))]
    dsimp only [e,near]
    split_ifs
    · rw [norm i hi,map_mul,map_pow,IdealLabels.localUnit v hA,one_pow,one_mul,
        IdealLabels.rationalInt v p Fact.out _ (nz i hi)]
    · rw [pow_zero]
  have eq : v.intValuation (atomProduct I beta A a b mult) =
      (v.intValuation (p:R))^(∑ i ∈ I,e i*mult i) := by
    rw [atomProduct,map_prod,← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    intro i hi
    rw [map_pow,each i hi,pow_mul]
  have even : Even (∑ i ∈ I,e i*mult i) := by
    by_cases some : ∃ i ∈ I, near i
    · obtain ⟨i,hi,hit⟩ := some
      obtain ⟨r,hr⟩ := IdealLabels.slope_exists (p:=p) v beta A (a i) (b i) hA (prim i hi) hit
      have eqsum : (∑ j ∈ I,e j*mult j) = ∑ j ∈ I, if IdealLabels.slopeLabel (a j) (b j) r
          then (F j).natAbs.factorization p * mult j else 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        have hf := IdealLabels.matches_iff v beta A (a j) (b j) hA (prim j hj) r hr
        dsimp only [e,near]
        rw [if_congr hf rfl rfl]
        split_ifs <;> simp
      exact eqsum.symm ▸ columns r
    · have all (i : ι) (hi : i ∈ I) : ¬near i := fun h => some ⟨i,hi,h⟩
      have z : (∑ i ∈ I,e i * mult i)=0 := Finset.sum_eq_zero (fun i hi => by simp only [e,if_neg (all i hi),zero_mul])
      rw [z]
      exact ⟨0, rfl⟩
  obtain ⟨k,hk⟩ := even
  exact ⟨k,hk ▸ eq⟩
end Columns


/-- Publicly testable bad rational primes. The derivative test is a polynomial
gcd in the prime field. It does not require factoring the bad-prime integer. -/
def goodPrime (g : ℤ[X]) (A : ℤ) (p : ℕ) : Prop :=
  (A:ZMod p)≠0 ∧ IsCoprime (g.map (Int.castRingHom (ZMod p)))
    ((derivative g).map (Int.castRingHom (ZMod p)))

def badPlaces (K : Type*) [Field K] [NumberField K] (g : ℤ[X]) (A : ℤ) (keep : ℕ → Prop) :
    Set (HeightOneSpectrum (𝓞 K)) :=
  {v | ¬(goodPrime g A (ringChar (𝓞 K ⧸ v.asIdeal)) ∧ keep (ringChar (𝓞 K ⧸ v.asIdeal)))}

theorem supportFromColumns {ι : Type*} (I : Finset ι) (beta : 𝓞 K) (f : ℤ[X]) (A : ℤ)
    (a b : ι → ℤ) (mult : ι → ℕ) (d : ℕ) (hA : A≠0)
    (degF : f.natDegree=d+1) (degG : (minpoly ℤ beta).natDegree=d+1)
    (form : f.scaleRoots A = C A * minpoly ℤ beta) (prim : ∀ i ∈ I, IsCoprime (a i) (b i))
    (nb : ∀ i ∈ I, b i≠0) (nf : ∀ i ∈ I, (f.scaleRoots (b i)).eval (a i)≠0)
    (keep : ℕ → Prop)
    (columns : ∀ (p : ℕ) [Fact p.Prime], goodPrime (minpoly ℤ beta) A p → keep p →
      ∀ r : ZMod p, Even (∑ i ∈ I, if IdealLabels.slopeLabel (a i) (b i) r
        then (((f.scaleRoots (b i)).eval (a i)).natAbs.factorization p)*mult i else 0))
    (T : Kˣ) (target : (T:K) = algebraMap (𝓞 K) K (atomProduct I beta A a b mult)) :
    ∀ v ∉ badPlaces K (minpoly ℤ beta) A keep,
      (v : HeightOneSpectrum (𝓞 K)).valuationOfNeZeroMod 2 (QuotientGroup.mk T)=1 := by
  intro v hv
  let p := ringChar (𝓞 K ⧸ v.asIdeal)
  letI : v.asIdeal.IsMaximal := v.isMaximal
  letI := Ideal.Quotient.field v.asIdeal
  letI : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  haveI : Fact p.Prime := ⟨CharP.char_is_prime (𝓞 K ⧸ v.asIdeal) p⟩
  have conditions : goodPrime (minpoly ℤ beta) A p ∧ keep p := Classical.not_not.mp hv
  have good := conditions.1
  let g := minpoly ℤ beta
  let gR := g.map (Int.castRingHom (𝓞 K))
  have monic : g.Monic := minpoly.monic (RingOfIntegers.isIntegral beta)
  have root : gR.eval beta=0 := by
    rw [show gR=g.map (Int.castRingHom (𝓞 K)) from rfl,eval_map]
    exact minpoly.aeval ℤ beta
  have aunit : (A:𝓞 K) ∉ v.asIdeal := by
    intro h
    have eq := Ideal.Quotient.eq_zero_iff_mem.mpr h
    rw [map_intCast,CharP.intCast_eq_zero_iff _ p] at eq
    exact good.1 ((CharP.intCast_eq_zero_iff (ZMod p) p A).mpr eq)
  obtain ⟨k,hk⟩ := columnValuation v p I beta gR A a b (fun i => (f.scaleRoots (b i)).eval (a i))
    mult d root (IdealLabels.simpleOfCoprime v p g beta root good.2) aunit prim nf
    (fun i hi => IdealLabels.normInOrder f g A _ _ d hA (nb i hi) degF degG monic form)
    (columns p good conditions.2)
  let pi : Kˣ := Units.mk0 (p:K) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  apply evenValuation v T pi k
  rw [target,v.valuation_of_algebraMap]
  have emb : (pi:K) = algebraMap (𝓞 K) K (p:𝓞 K) := (map_natCast _ _).symm
  rw [emb,v.valuation_of_algebraMap]
  exact hk

#print axioms supportFromColumns

#print axioms columnValuation

#print axioms evenValuation
end PublicIdealParity
