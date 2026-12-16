module

public import SignedPhases
public import PhysicalCommonContent
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

@[expose] public section

/-! Astra 6.2. The determinant-content moment on the phases of a binary form.
The divisor sum uses the exact multiplicities of the divided coefficient grids. -/
noncomputable section
namespace DeterminantContentMoment
open Finset
open scoped BigOperators Classical

def numerator (s : ℝ) (K : ℕ) : ℝ :=
  ∑ t ∈ K.divisors, (t : ℝ) ^ s * ((K / t).totient : ℝ)

def moment (s : ℝ) (K : ℕ) : ℝ := numerator s K / K

private def powers (s : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun k => if k = 0 then 0 else (k : ℝ) ^ s, by simp⟩

private def totients : ArithmeticFunction ℝ :=
  ⟨fun k => (k.totient : ℝ), by simp⟩

private theorem powersMultiplicative (s : ℝ) : (powers s).IsMultiplicative := by
  apply ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
  constructor
  · simp [powers]
  · intro m n hm hn _
    simp [powers, hm, hn, mul_ne_zero hm hn, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]

private theorem totientsMultiplicative : totients.IsMultiplicative := by
  constructor
  · simp [totients]
  · intro m n cop
    simp [totients, Nat.totient_mul cop]

private theorem convolution (s : ℝ) (K : ℕ) :
    (powers s * totients) K = numerator s K := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => powers s a * totients b)]
  apply sum_congr rfl
  intro t ht
  simp [powers, totients, (Nat.pos_of_mem_divisors ht).ne']

theorem multiplicative (s : ℝ) {m n : ℕ} (h : m.Coprime n) :
    moment s (m*n) = moment s m * moment s n := by
  have eq := ((powersMultiplicative s).mul totientsMultiplicative).map_mul_of_coprime h
  simp only [convolution] at eq
  simp only [moment, eq, Nat.cast_mul, div_eq_mul_inv, mul_inv_rev]
  ring

theorem one (s : ℝ) : moment s 1 = 1 := by simp [moment, numerator]

theorem primeProduct (s : ℝ) {K : ℕ} (kp : 0<K) :
    moment s K = ∏ p ∈ K.primeFactors, moment s (p ^ K.factorization p) := by
  exact Nat.multiplicative_factorization (moment s) (fun m n h => multiplicative s h) (one s) kp.ne'

theorem phase (s : ℝ) (a h K k : ℕ) (kp : 0<K) (jp : 0<k)
    (divides : K∣k) (unit : h.Coprime K) :
    (∑ j ∈ range k, (SignedPhases.key a h K j : ℝ)^s) / k = moment s K := by
  rw [SignedPhases.phaseMean a h K k kp jp divides unit (fun t => (t:ℝ)^s)]
  simp only [moment, numerator, mul_comm]

private theorem numeratorStep (s : ℝ) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    numerator s (p^(a+1)) =
      ((p^(a+1)).totient : ℝ) + (p:ℝ)^s * numerator s (p^a) := by
  simp only [numerator, Nat.sum_divisors_prime_pow hp, mul_sum]
  rw [sum_range_succ']
  simp only [pow_zero, Nat.div_one, Nat.cast_one, Real.one_rpow, one_mul]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [pow_succ p a, pow_succ p j, Nat.mul_div_mul_right _ _ hp.pos, Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  ring

theorem primeStep (s : ℝ) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    moment s (p^(a+1)) = 1 - 1/(p:ℝ) + (p:ℝ)^s / p * moment s (p^a) := by
  have pp : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [moment, numeratorStep s hp, Nat.totient_prime_pow_succ hp]
  simp only [moment, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_le, Nat.cast_one, pow_succ]
  field_simp

/-- The finite local moment includes the residue zero and its full valuation. -/
theorem primePower (s : ℝ) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    moment s (p^a) =
      1 + ((p:ℝ)^s-1)/p * ∑ j ∈ range a, ((p:ℝ)^s/p)^j := by
  have pp : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  induction a with
  | zero => simp [one]
  | succ a ih =>
    rw [primeStep s hp a, ih, sum_range_succ']
    simp only [pow_succ', ← mul_sum, pow_zero]
    field_simp
    ring

/-- Equality (5) and the prime factor moment, on each physical phase of the
actual root-conditioned binary form, including separate signs for each cell. -/
theorem physical (g : BinaryCoefficientLaw.Geometry) (n : ℕ) (r : CoefficientPhaseLattice.Root g n)
    (a : PhysicalCoefficientGrid.Input g n r) (form : PhysicalCommonContent.FieldForm g n r a)
    (K : ℕ) (kp : 0<K) (kd : K∣r.k.natAbs) (hk : a.h.natAbs.Coprime K)
    (I : CoefficientCellLaw.leftInterval g n r a) (J : CoefficientCellLaw.rightInterval g n r a)
    (s : ℝ) :
    let k := r.k.natAbs
    let x := CoefficientCellLaw.leftWindow g n r a I
    let y := CoefficientCellLaw.rightWindow g n r a J
    let prod := ∏ p ∈ K.primeFactors, (1 + ((p:ℝ)^s-1)/p *
      ∑ j ∈ range (K.factorization p), ((p:ℝ)^s/p)^j)
    (∑ j : Fin k, (((x.residue j).gcd K : ℕ):ℝ)^s)/k = prod ∧
      (∑ j : Fin k, (((y.residue j).gcd K : ℕ):ℝ)^s)/k = prod := by
  intro k x y prod
  have jk : 0<k := Int.natAbs_pos.mpr (CoefficientPhaseLattice.kNonzero g n r)
  let A := (a.x : ZMod K).val
  let B := ((-a.h : ℤ) : ZMod K).val
  have congruences := PhysicalCommonContent.phases g n r a form K kd kp hk I J
  have bUnit : B.Coprime K := (congruences ⟨0,jk⟩).1
  have m := phase s A B K k kp jk kd bUnit
  rw [primeProduct s kp] at m
  have replace : (∏ p ∈ K.primeFactors, moment s (p^K.factorization p))=prod := by
    apply prod_congr rfl
    intro p hp
    exact primePower s (Nat.prime_of_mem_primeFactors hp) _
  rw [replace, ← Fin.sum_univ_eq_sum_range (fun j => (SignedPhases.key A B K j : ℝ)^s) k] at m
  constructor
  · convert m using 2
    exact sum_congr rfl (fun j _ => by rw [(congruences j).2.1])
  · convert m using 2
    exact sum_congr rfl (fun j _ => by rw [(congruences j).2.2])

end DeterminantContentMoment
#print axioms DeterminantContentMoment.physical
