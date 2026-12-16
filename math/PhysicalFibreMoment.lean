module

public import FibreMomentPrice

@[expose] public section

/-! Astra 6.2. A bound independent of the degree for the original
determinant phase law, including simultaneous forced parents. -/
noncomputable section
namespace PhysicalFibreMoment
open Finset Filter Real FibreMomentPrice DeterminantContentMoment
open ContentProjection FixedContentBand DividedUnitContent RetainedScalarCharge
open scoped BigOperators Classical Topology

theorem surcharge {d K y : ℕ} (d2 : 2≤d) (kp : 0<K) (bits : (K.size:ℝ)≤(d:ℝ)^4)
    (cut : (d:ℝ)^24≤y) {M : ℝ} (mz : 0≤M) (peak : M≤(d:ℝ)^4) :
    (2*M+M^2)*sqrt ((K.primeFactors.card:ℝ)/y)≤3/(d:ℝ)^2 := by
  have dr : (2:ℝ)≤d := Nat.ofNat_le_cast.mpr d2
  have dp : 0<(d:ℝ) := by linarith only [dr]
  have d1 : 1≤(d:ℝ) := by linarith only [dr]
  have d4 := one_le_pow₀ (n := 4) d1
  have yp := (pow_pos dp 24).trans_le cut
  have card := (Nat.cast_le.mpr (TotientLoss.primeCount K kp).le).trans bits
  have div : (K.primeFactors.card:ℝ)/y ≤ (1/(d:ℝ)^10)^2 := by
    apply (div_le_iff₀ yp).mpr
    have dy := mul_le_mul_of_nonneg_left cut (sq_nonneg (1/(d:ℝ)^10))
    have eq : (d:ℝ)^4=(1/(d:ℝ)^10)^2*(d:ℝ)^24 := by field_simp [dp.ne'] <;> ring
    exact card.trans (eq.le.trans dy)
  have root := sqrt_le_sqrt div
  rw [sqrt_sq (by positivity : 0≤1/(d:ℝ)^10)] at root
  have m2 := pow_le_pow_left₀ mz peak 2
  have pow4 := mul_le_mul_of_nonneg_right d4 (pow_nonneg dp.le 4)
  have cap : 2*M+M^2≤3*(d:ℝ)^8 := by nlinarith only [peak,m2,pow4]
  have bound := mul_le_mul cap root (sqrt_nonneg _) (by positivity : 0≤3*(d:ℝ)^8)
  exact bound.trans_eq (by field_simp [dp.ne'] <;> ring)

theorem priceUniform (A : ℝ) : ∀ᶠ d : ℕ in atTop,∀(K y : ℕ) (γ M : ℝ),0<K →
    (K.size:ℝ)≤(d:ℝ)^4 → 0≤γ → γ≤A/(d:ℝ) → 0≤M → M≤(d:ℝ)^4 → (d:ℝ)^24≤y →
    price K y γ M≤4 := by
  filter_upwards [eventually_ge_atTop 2,DeterminantMomentBound.uniform (4*A) 1 zero_lt_one] with d d2 det
  intro K y γ M kp bits gz small mz peak cut
  have dr : (2:ℝ)≤d := Nat.ofNat_le_cast.mpr d2
  have dp : 0<(d:ℝ) := by linarith only [dr]
  have charge := det K (4*γ) kp bits (by positivity)
    ((mul_le_mul_of_nonneg_left small (by norm_num : (0:ℝ)≤4)).trans_eq (by ring))
  have two : sqrt (moment (4*γ) K)≤2 := (Real.sqrt_le_left (by norm_num : (0:ℝ)≤2)).mpr (by linarith only [charge.2])
  have sur := surcharge d2 kp bits cut mz peak
  have inv : (3:ℝ)/(d:ℝ)^2≤1 := (div_le_iff₀ (sq_pos_of_pos dp)).mpr (by nlinarith only [dr,sq_nonneg ((d:ℝ)-2)])
  have factor : 1+(2*M+M^2)*sqrt ((K.primeFactors.card:ℝ)/y)≤2 := by linarith only [sur,inv]
  exact (mul_le_mul two factor (by positivity) (by norm_num : (0:ℝ)≤2)).trans_eq (by norm_num)

theorem marked (rh : RiemannHypothesis) (A : ℝ) :
    ∃v : ℝ,∀ᶠ d : ℕ in atTop,∀(e x len h K : ℕ) (J : Finset ℕ) (w : ℕ→ℝ) (γ M : ℝ),
    64≤e → 0<x → 0<h → 0<K → h.Coprime K → 2*(h*K)≤len → 0<γ → γ≤1/2 →
    (K.size:ℝ)≤(d:ℝ)^4 → γ≤A/(d:ℝ) → M≤(d:ℝ)^4 → (d:ℝ)^24≤((2^e:ℕ):ℝ) →
    let J₀ := J.filter (fun p => ¬p∣h)
    let c := ∑p∈J₀,w p*dens e x p/(p:ℝ)
    (∀p∈J,p.Prime ∧ 2^e<p ∧ 0≤w p) →
    (∀t∈K.divisors,∀p∈J₀,Sizes v γ e x len (cofactorModulus h K t) p (DividedMarkedCount.residual t p)) →
    (∀p∈J₀,w p*dens e x p≤M*c) → 0≤M →
    squareMean K (mean (cell x len h) (fun n => n.gcd K) (ScalarPopulations.marked (2^e) J w))≤256*c^2 := by
  obtain ⟨v,raw⟩ := FibreMomentPrice.band rh
  refine ⟨v,?_⟩
  filter_upwards [priceUniform A] with d good
  intro e x len h K J w γ M wide xp hp kp hk wd gp gs bits tilt peak cut J₀ c pr par comp mz
  have b := raw e x len h K J w γ M wide xp hp kp hk wd gp gs pr par comp mz
  have price := good K (2^e) γ M kp bits gp.le tilt mz peak cut
  exact b.trans ((mul_le_mul_of_nonneg_left price (sq_nonneg (8*c))).trans_eq (by ring))

end PhysicalFibreMoment
#print axioms PhysicalFibreMoment.marked
