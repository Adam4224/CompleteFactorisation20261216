module

public import SieveObservations
public import CellPeriods
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

/-! Astra 6.2. Finite Bonferroni on a single actual unit progression.
All intersection estimates are obtained by CRT, with absolute error one. -/
namespace ProgressionSieve
open Finset
open scoped BigOperators

def progression (x len m r : ℕ) := (Ico x (x+len)).filter (fun n => n ≡ r [MOD m])

theorem phaseError (x len m r : ℕ) (mp : 0<m) :
    |((progression x len m r).card:ℝ)-(len:ℝ)/m|≤1 := by
  let pred := fun n => n ≡ r [MOD m]
  have per : Function.Periodic pred m := fun n =>
    propext ⟨fun h => (Nat.add_modEq_right (n:=m) (a:=n)).symm.trans h,
      fun h => (Nat.add_modEq_right (n:=m) (a:=n)).trans h⟩
  have eq : (range m).filter pred={r%m} := by
    ext n
    simp only [mem_filter,mem_range,mem_singleton]
    constructor
    · rintro ⟨hm,h⟩
      change n%m=r%m at h; rwa [Nat.mod_eq_of_lt hm] at h
    · rintro rfl
      exact ⟨Nat.mod_lt _ mp,Nat.mod_modEq _ _⟩
  have cnt : Nat.count pred m=1 := by rw [Nat.count_eq_card_filter_range,eq,card_singleton]
  have h := CellPeriods.scaledBounds pred x len m mp per
  rw [cnt,mul_one,mul_one] at h
  let C := (progression x len m r).card
  have low : (len:ℝ) ≤ (m:ℝ)*C + m := by exact_mod_cast h.1
  have high : (m:ℝ)*C ≤ (len:ℝ)+m := by exact_mod_cast h.2
  have mp' : 0<(m:ℝ) := by exact_mod_cast mp
  change |(C:ℝ)-(len:ℝ)/m|≤1
  rw [abs_le]
  constructor
  · have b : (len:ℝ)/m ≤ C+1 := (div_le_iff₀ mp').mpr (by linarith)
    linarith
  · have b : (C:ℝ)-1 ≤ (len:ℝ)/m := (le_div_iff₀ mp').mpr (by linarith)
    linarith

theorem simultaneous (x len m r d : ℕ) (mp : 0<m) (dp : 0<d) (cop : m.Coprime d) :
    |(((progression x len m r).filter (d∣·)).card:ℝ)-(len:ℝ)/(m*d:ℕ)|≤1 := by
  let c := Nat.chineseRemainder cop r 0
  have sets : (progression x len m r).filter (d∣·) = progression x len (m*d) c := by
    ext n
    simp only [progression,mem_filter,and_assoc]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨first,second⟩
      exact Nat.chineseRemainder_modEq_unique cop first (Nat.modEq_zero_iff_dvd.mpr second)
    · intro both
      obtain ⟨a,b⟩ := (Nat.modEq_and_modEq_iff_modEq_mul cop).mpr both
      exact ⟨a.trans c.prop.1,Nat.modEq_zero_iff_dvd.mp (b.trans c.prop.2)⟩
  rw [sets]
  exact phaseError _ _ _ _ (Nat.mul_pos mp dp)

theorem productDvd (v : Finset ℕ) (primes : ∀ p∈v,p.Prime) (n : ℕ) :
    (∏ p∈v,p)∣n ↔ ∀ p∈v, p∣n := by
  constructor
  · intro h p hp
    exact (dvd_prod_of_mem id hp).trans h
  · intro h
    by_cases z : n=0
    · simp [z]
    · have sub : v⊆n.primeFactors := fun p hp => Nat.mem_primeFactors.mpr ⟨primes p hp,h p hp,z⟩
      exact (prod_dvd_prod_of_subset v _ id sub).trans (Nat.prod_primeFactors_dvd n)

theorem indicators {ι : Type*} (s : Finset ι) (P : ι → Prop) [DecidablePred P] :
    (∏ p∈s, if P p then (1:ℝ) else 0) = if ∀p∈s,P p then 1 else 0 := by
  classical
  by_cases h : ∀p∈s,P p
  · rw [if_pos h]
    exact prod_eq_one (fun p hp => if_pos (h p hp))
  · rw [if_neg h]
    push_neg at h
    obtain ⟨p,hp,miss⟩ := h
    exact prod_eq_zero hp (if_neg miss)

noncomputable def avoided (x len m r : ℕ) (s : Finset ℕ) :=
  (progression x len m r).filter (fun n => ∀ p∈s, ¬p∣n)

noncomputable def density (s : Finset ℕ) := ∏ p∈s, (1-1/(p:ℝ))
noncomputable def errorSum (s : Finset ℕ) (k : ℕ) := (∑ p∈s,1/(p:ℝ))^k/(k.factorial:ℝ)

/-- Uniform in the representative of the progression and its absolute
location. Composite moduli are allowed, subject to coprimality with the
sieving primes. The integer endpoint term is independent of the modulus. -/
theorem count (x len m r : ℕ) (mp : 0<m) (s : Finset ℕ) (k : ℕ)
    (primes : ∀ p∈s, p.Prime) (cop : ∀p∈s, m.Coprime p) :
    |((avoided x len m r s).card:ℝ)-((len:ℝ)/m)*density s| ≤
      2*((len:ℝ)/m)*errorSum s k + (1+(s.card:ℝ))^(k+1) := by
  classical
  let b := fun n p : ℕ => if p∣n then (1:ℝ) else 0
  let a := fun p : ℕ => 1/(p:ℝ)
  let o := progression x len m r
  have ap (p) (hp : p∈s) : 0≤a p ∧ a p≤1 := by
    dsimp only [a]
    exact ⟨by positivity,(div_le_one (by exact_mod_cast (primes p hp).pos)).mpr
      (by exact_mod_cast (primes p hp).one_lt.le)⟩
  have bp (n) (p) : 0≤b n p ∧ b n p≤1 := by dsimp only [b]; split <;> norm_num
  have joints (v : Finset ℕ) (vs : v⊆s) (_vk : v.card≤k) :
      |(∑ n∈o, (1:ℝ)*(∏ p∈v,b n p))-((len:ℝ)/m)*(∏ p∈v,a p)|≤1 := by
    let d := ∏ p∈v,p
    have localPrime (p) (hp : p∈v) := primes p (vs hp)
    have hit (n) : (∏ p∈v,b n p) = if d∣n then 1 else 0 := by
      rw [show (∏ p∈v,b n p) = (if ∀ p∈v, p∣n then 1 else 0) from indicators v (· ∣ n)]
      by_cases h : d∣n
      · rw [if_pos ((productDvd v localPrime n).mp h),if_pos h]
      · rw [if_neg (fun all => h ((productDvd v localPrime n).mpr all)),if_neg h]
    have aa : (∏ p∈v,a p)=(d:ℝ)⁻¹ := by
      simp only [a,one_div,prod_inv_distrib,d,Nat.cast_prod]
    simp only [one_mul,hit,aa]
    rw [ContentProjection.sumInd,one_mul]
    have joint := simultaneous x len m r d mp (prod_pos fun p hp => (localPrime p hp).pos)
      (Nat.coprime_prod_right_iff.mpr (fun p hp => cop p (vs hp)))
    rw [show (len:ℝ)/m*(d:ℝ)⁻¹=(len:ℝ)/(m*d:ℕ) by push_cast; ring]
    exact joint
  have check := SieveObservations.comparison s o a b (fun _ => 1) ((len:ℝ)/m) 1 k (by positivity)
    (fun _ _ => zero_le_one) ap (fun n _ p _ => bp n p) joints
  have avoid (n) : (∏ p∈s,(1-b n p)) = if ∀p∈s,¬p∣n then 1 else 0 := by
    apply Eq.trans _ (indicators s (fun p => ¬p∣n))
    apply prod_congr rfl
    intro p _
    by_cases h : p∣n <;> simp [b,h]
  simp only [one_mul,avoid] at check
  rw [ContentProjection.sumInd,one_mul] at check
  change |((avoided x len m r s).card:ℝ)-((len:ℝ)/m)*density s|≤_ at check
  apply check.trans
  rw [errorSum,mul_div_assoc]
  exact add_le_add le_rfl (SieveObservations.termCount s k)

end ProgressionSieve
#print axioms ProgressionSieve.phaseError
#print axioms ProgressionSieve.simultaneous
#print axioms ProgressionSieve.count
