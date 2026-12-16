module

public import CellPeriods
public import SmoothIntervals
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. The exceptional event on the two shared contents of the
actual integer point, without independent prime valuations. -/
open Finset ContentProjection
open scoped BigOperators
namespace DeterminantExceptions

def smallPrimes (z h : ℕ) := ((z+1).primesBelow).filter (fun p => Nat.Coprime h p)

def modulus (z h : ℕ) := ∏ p ∈ smallPrimes z h, p^(Nat.clog p z)

theorem smallPrime {p z h : ℕ} (hp : p ∈ smallPrimes z h) : p.Prime ∧ p≤z ∧ h.Coprime p := by
  obtain ⟨h1,h2⟩ := mem_filter.mp hp
  exact ⟨Nat.prime_of_mem_primesBelow h1,Nat.le_of_lt_succ (Nat.lt_of_mem_primesBelow h1),h2⟩

theorem modulusPos (z h : ℕ) : 0<modulus z h :=
  prod_pos (fun _ hp => pow_pos (smallPrime hp).1.pos _)

theorem modulusCoprime (z h : ℕ) : h.Coprime (modulus z h) := by
  unfold modulus
  exact Nat.coprime_prod_right_iff.mpr (fun _ hp => (smallPrime hp).2.2.pow_right _)

theorem modulusSmooth (z h : ℕ) : SmoothIntervals.smooth z (modulus z h) := by
  apply Nat.mem_smoothNumbers'.mpr
  intro p prime divisor
  obtain ⟨k,hk,dvd⟩ := (prime.prime.dvd_finsetProd_iff (fun p => p^(Nat.clog p z))).mp divisor
  have eq := (Nat.prime_dvd_prime_iff_eq prime (smallPrime hk).1).mp (prime.dvd_of_dvd_pow dvd)
  rw [eq]; exact Nat.lt_succ_of_le (smallPrime hk).2.1

def obstruction (Q p : ℕ) := p^(Q.factorization p+1)

theorem largeObstruction {h K : ℕ} (hk : h.Coprime K) (z : ℕ) {p : ℕ} (hp : p ∈ K.primeFactors) :
    z ≤ obstruction (modulus z h) p ∧ 0<obstruction (modulus z h) p ∧
    h.Coprime (obstruction (modulus z h) p) := by
  obtain ⟨prime,divides,_⟩ := Nat.mem_primeFactors.mp hp
  have cop := Nat.Coprime.coprime_dvd_right divides hk
  refine ⟨?_,pow_pos prime.pos _,cop.pow_right _⟩
  by_cases pz : p≤z
  · have inside : p ∈ smallPrimes z h := mem_filter.mpr
      ⟨Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le pz,prime⟩,cop⟩
    have dividesQ : p^Nat.clog p z ∣ modulus z h := dvd_prod_of_mem (fun t => t^(Nat.clog t z)) inside
    have index := (prime.pow_dvd_iff_le_factorization (modulusPos z h).ne').mp dividesQ
    exact (Nat.le_pow_clog prime.one_lt z).trans (Nat.pow_le_pow_right prime.pos (by omega))
  · have p1 : p ≤ obstruction (modulus z h) p := by
      change p≤p^(_+1)
      calc p = p^1 := by simp
           _ ≤ _ := Nat.pow_le_pow_right prime.pos (by omega)
    exact (Nat.le_of_not_ge pz).trans p1

theorem witness {K Q n : ℕ} (kp : 0<K) (qp : 0<Q)
    (diff : n.gcd K ≠ (n.gcd K).gcd Q) :
    ∃ p ∈ K.primeFactors, obstruction Q p ∣ n := by
  let t := n.gcd K
  have tp : 0<t := Nat.gcd_pos_of_pos_right _ kp
  have notDvd : ¬t∣Q := fun dvd => diff (Nat.gcd_eq_left dvd).symm
  rw [← Nat.factorization_prime_le_iff_dvd tp.ne' qp.ne'] at notDvd
  push_neg at notDvd
  obtain ⟨p,prime,hi⟩ := notDvd
  have powDvd : obstruction Q p ∣ t := (prime.pow_dvd_iff_le_factorization tp.ne').mpr hi
  have pd := (prime.dvd_iff_one_le_factorization tp.ne').mpr (by omega)
  exact ⟨p,Nat.mem_primeFactors.mpr ⟨prime,pd.trans (Nat.gcd_dvd_right _ _),kp.ne'⟩,
    powDvd.trans (Nat.gcd_dvd_left _ _)⟩

theorem disagreementLaw (x len h K z : ℕ) (kp : 0<K) (hp : 0<h) (zp : 0<z)
    (hk : h.Coprime K) (wide : 2*h≤len) :
    let s := cell x len h
    let Q := modulus z h
    (((s.filter (fun n => n.gcd K ≠ (n.gcd K).gcd Q)).card:ℝ)/s.card) ≤
      2*(K.primeFactors.card:ℝ)*((1:ℝ)/z+(h:ℝ)/len) := by
  classical
  intro s Q
  let bad := s.filter (fun n => n.gcd K ≠ (n.gcd K).gcd Q)
  let multiples (p : ℕ) := s.filter (obstruction Q p ∣ ·)
  have cover : bad ⊆ K.primeFactors.biUnion multiples := by
    intro n hn
    obtain ⟨ns,d⟩ := mem_filter.mp hn
    obtain ⟨p,hp,divides⟩ := witness kp (modulusPos z h) d
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨ns,divides⟩⟩
  have card := (card_le_card cover).trans card_biUnion_le
  have realCard : (bad.card:ℝ) ≤ ∑ p ∈ K.primeFactors, ((multiples p).card:ℝ) := by exact_mod_cast card
  apply (div_le_div_of_nonneg_right realCard (Nat.cast_nonneg s.card)).trans
  rw [sum_div]
  calc
    _ ≤ ∑ _p ∈ K.primeFactors, 2*((1:ℝ)/z+(h:ℝ)/len) := by
      apply sum_le_sum; intro p hp'
      obtain ⟨large,positive,cop⟩ := largeObstruction hk z hp'
      have divlaw := CellPeriods.multipleLaw x len h (obstruction Q p) hp positive cop wide
      have rz : (0:ℝ)<z := by exact_mod_cast zp
      have order : (z:ℝ)≤(obstruction Q p:ℝ) := by exact_mod_cast large
      exact divlaw.trans (mul_le_mul_of_nonneg_left (add_le_add_left (one_div_le_one_div_of_le rz order) _) (by norm_num))
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

end DeterminantExceptions
#print axioms DeterminantExceptions.modulusSmooth
#print axioms DeterminantExceptions.disagreementLaw
