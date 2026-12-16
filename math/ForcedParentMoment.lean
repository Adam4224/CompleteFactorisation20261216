module

public import DeterminantContentMoment

@[expose] public section

/-! Astra 6.2. Forced large parents on the actual affine determinant phases. -/
noncomputable section
namespace ForcedParentMoment
open Finset FiniteExpectation SignedPhases DeterminantContentMoment
open scoped Classical BigOperators

/-- On every affine period exactly 1/p of the grids have content divisible
by a given divisor p of K. This also works for a prime power. -/
theorem divisorHit (a h K k p : ℕ) (pp : 0<p) (kp : 0<k) (pK : p∣K) (Kk : K∣k)
    (unit : h.Coprime K) :
    (uniform k kp).prob (fun j => p∣key a h K j) = 1/(p:ℝ) := by
  let f (v : ℕ) : ℝ := if v=p then 1 else 0
  have ident (j : ℕ) : (if p∣key a h K j then (1:ℝ) else 0)=f (key a h p j) := by
    have iff : p∣key a h K j ↔ key a h p j=p := by
      constructor
      · intro mask
        exact Nat.gcd_eq_right (mask.trans (Nat.gcd_dvd_left _ _))
      · intro eq
        have d := Nat.gcd_dvd_left (a+h*j) p
        rw [show (a+h*j).gcd p=p from eq] at d
        exact Nat.dvd_gcd d pK
    simp only [f,iff]
  change (uniform k kp).mean _ = _
  calc (uniform k kp).mean _ = (uniform k kp).mean (fun j => f (key a h p j)) := by
         apply (uniform k kp).congr
         intro j _
         by_cases yes : p∣key a h K j <;> simpa [yes] using ident j
       _ = _ := ?_
  rw [uniformMean]
  rw [phaseMean a h p k pp kp (pK.trans Kk) (unit.coprime_dvd_right pK)]
  congr 1
  have mp : p∈p.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl,pp.ne'⟩
  rw [sum_eq_single_of_mem p mp]
  · simp [Nat.div_self pp, f]
  · intro v _ ne
    simp [f,ne]

def event (a h K : ℕ) (J : Finset ℕ) (j : ℕ) : Prop := ∃p∈J,p∣key a h K j

theorem band (a h K k y : ℕ) (J : Finset ℕ) (kp : 0<k) (Kp : 0<K) (Kk : K∣k)
    (unit : h.Coprime K) (yp : 0<y) (large : ∀p∈J, p.Prime ∧ y≤p) :
    (uniform k kp).prob (event a h K J) ≤ (K.primeFactors.card:ℝ)/y := by
  let S := J∩K.primeFactors
  let P := uniform k kp
  let hit (p j : ℕ) : ℝ := if p∣key a h K j then 1 else 0
  have single (p) (hp : p∈S) : P.mean (hit p)=1/(p:ℝ) := by
    obtain ⟨_,dvd,_⟩ := Nat.mem_primeFactors.mp (mem_inter.mp hp).2
    calc P.mean (hit p) = (uniform k kp).prob (fun j => p∣key a h K j) := by
           apply P.congr
           intro j _
           by_cases yes : p∣key a h K j <;> simp [hit,yes]
         _ = _ := divisorHit a h K k p (Nat.prime_of_mem_primeFactors (mem_inter.mp hp).2).pos kp dvd Kk unit
  have test (j : ℕ) :
      (if event a h K J j then (1:ℝ) else 0)≤∑p∈S, hit p j := by
    by_cases ok : event a h K J j
    · obtain ⟨p,pJ,pdv⟩ := ok
      have pd : p∣K := pdv.trans (Nat.gcd_dvd_right _ _)
      have ps : p∈S := mem_inter.mpr ⟨pJ,Nat.mem_primeFactors.mpr ⟨(large p pJ).1,pd,Kp.ne'⟩⟩
      rw [if_pos (show event a h K J j from ⟨p,pJ,pdv⟩)]
      have t := single_le_sum (f:=fun l => hit l j)
        (fun l _ => by dsimp only [hit]; split <;> norm_num) ps
      simpa only [hit,if_pos pdv] using t
    · rw [if_neg ok]
      exact sum_nonneg (fun p _ => by dsimp only [hit]; split <;> norm_num)
  apply (P.mono (fun j _ => test j)).trans
  rw [P.mean_sum]
  calc _ = ∑p∈S,1/(p:ℝ) := sum_congr rfl single
       _ ≤ ∑_p∈S,1/(y:ℝ) := by
         apply sum_le_sum;intro p hp
         exact one_div_le_one_div_of_le (Nat.cast_pos.mpr yp) (Nat.cast_le.mpr (large p (mem_inter.mp hp).1).2)
       _ ≤ _ := by
         rw [sum_const,nsmul_eq_mul,mul_one_div]
         exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card Finset.inter_subset_right)) (Nat.cast_nonneg y)

/-- Uniform-grid mean of the squared worst band multiplier. Both coordinates
can force a parent in the same grid. No independence assumption is used. -/
theorem weighted (a h K k y : ℕ) (J : Finset ℕ) (kp : 0<k) (Kp : 0<K) (Kk : K∣k)
    (unit : h.Coprime K) (yp : 0<y) (large : ∀p∈J, p.Prime ∧ y≤p)
    (s L : ℝ) (Lz : 0≤L) :
    let P := uniform k kp
    let t := key a h K
    let mask (j : ℕ) : ℝ := if event a h K J j then 1 else 0
    P.mean (fun j => (t j:ℝ)^s*(1+L*mask j)^2) ≤
      Real.sqrt (moment (2*s) K) *
      (1+(2*L+L^2)*Real.sqrt ((K.primeFactors.card:ℝ)/y)) := by
  intro P t mask
  let f (j : ℕ) := (t j:ℝ)^s
  have pair : P.mean (fun j => (f j)^2) = moment (2*s) K := by
    rw [uniformMean]
    have square (j : ℕ) : (f j)^2=(t j:ℝ)^(2*s) := by
      rw [show 2*s=s*(2:ℝ) by ring, Real.rpow_mul (Nat.cast_nonneg _)];simp [f]
    simp_rw [square]
    exact phase _ a h K k Kp kp Kk unit
  have unionBound := band a h K k y J kp Kp Kk unit yp large
  have mask2 : P.mean (fun j => (mask j)^2) = P.prob (event a h K J) := by
    apply P.congr;intro j _;dsimp only [mask];split <;> norm_num
  have first := P.cs f (fun _ => 1)
  rw [pair] at first
  simp only [mul_one, one_pow, P.mean_const, Real.sqrt_one] at first
  have second := P.cs f mask
  rw [pair,mask2] at second
  have bad := second.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt unionBound) (Real.sqrt_nonneg _))
  let cost := 2*L+L^2
  have cz : 0≤cost := by dsimp only [cost];positivity
  have split : P.mean (fun j => (t j:ℝ)^s*(1+L*mask j)^2) =
      P.mean f + cost*P.mean (fun j => f j * mask j) := by
    rw [←P.mean_scale,←P.mean_add]
    apply P.congr;intro j _
    dsimp only [mask,f,cost]
    split <;> ring
  rw [split]
  nlinarith only [first, mul_le_mul_of_nonneg_left bad cz]

end ForcedParentMoment
#print axioms ForcedParentMoment.weighted
