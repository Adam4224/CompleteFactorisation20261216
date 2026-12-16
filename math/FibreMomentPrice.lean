module

public import RetainedScalarCharge
public import ForcedParentMoment
public import PhysicalDeterminantMoment

@[expose] public section

/-! Astra 6.2. Normalized original-content second moments for the actual
ordinary and complete marked integer tests. -/
noncomputable section
namespace FibreMomentPrice
open Finset FiniteExpectation SignedPhases DeterminantContentMoment
open ContentProjection ScalarPopulations CellPeriods DividedUnitContent
open DividedMarkedCount FixedContentBand RetainedScalarCharge
open scoped BigOperators Classical

def squareMean (K : ℕ) (A : ℕ→ℝ) := (∑t∈K.divisors,((K/t).totient:ℝ)*(A t)^2)/(K:ℝ)

def price (K y : ℕ) (γ M : ℝ) :=
  Real.sqrt (moment (4*γ) K)*(1+(2*M+M^2)*Real.sqrt ((K.primeFactors.card:ℝ)/y))

theorem estimate (K y : ℕ) (J : Finset ℕ) (A : ℕ→ℝ) (c γ M : ℝ)
    (kp : 0<K) (yp : 0<y) (_cz : 0≤c) (mz : 0≤M) (parents : ∀p∈J,p.Prime ∧ y≤p)
    (az : ∀t∈K.divisors,0≤A t)
    (bounds : ∀t∈K.divisors,A t≤8*(t:ℝ)^γ*c*(1+if ∃p∈J,p∣t then M else 0)) :
    squareMean K A≤(8*c)^2*price K y γ M := by
  let P := uniform K kp
  let t := key 0 1 K
  have keymem (j) : t j∈K.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,kp.ne'⟩
  have raw := ForcedParentMoment.weighted 0 1 K K y J kp kp dvd_rfl (Nat.coprime_one_left K) yp parents (2*γ) M mz
  let mask (j : ℕ) : ℝ := if ForcedParentMoment.event 0 1 K J j then 1 else 0
  change P.mean (fun j => (t j:ℝ)^(2*γ)*(1+M*mask j)^2)≤_ at raw
  have src : squareMean K A=P.mean (fun j => (A (t j))^2) := by
    rw [uniformMean]
    exact (phaseMean 0 1 K K kp kp dvd_rfl (Nat.coprime_one_left K) (fun t => (A t)^2)).symm
  rw [src]
  have upper := P.mono (f:=fun j => (A (t j))^2) (g:=fun j => (8*c)^2*((t j:ℝ)^(2*γ)*(1+M*mask j)^2)) (fun j _ => by
    have h := bounds _ (keymem j)
    have sq := mul_self_le_mul_self (az _ (keymem j)) h
    have id : (t j:ℝ)^(2*γ)=((t j:ℝ)^γ)^2 := by
      rw [show 2*γ=γ*(2:ℝ) by ring,Real.rpow_mul (Nat.cast_nonneg _)];norm_num
    change (A (t j))^2≤(8*c)^2*((t j:ℝ)^(2*γ)*(1+M*mask j)^2)
    rw [id]
    by_cases yes : ∃p∈J,p∣t j
    · have hit : mask j=1 := if_pos (show ForcedParentMoment.event 0 1 K J j from yes)
      rw [if_pos yes] at sq
      rw [hit];nlinarith only [sq]
    · have no : mask j=0 := if_neg (show ¬ForcedParentMoment.event 0 1 K J j from yes)
      rw [if_neg yes] at sq
      rw [no];nlinarith only [sq])
  rw [P.mean_scale] at upper
  apply upper.trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simpa only [price,show 2*(2*γ)=4*γ by ring] using raw

theorem ordinary (rh : RiemannHypothesis) : ∃v : ℝ,∀(e x len h K : ℕ) (γ : ℝ),
    64≤e → 0<x → 0<h → 0<K → h.Coprime K → 2*(h*K)≤len → 0<γ → γ≤1/2 →
    (∀t∈K.divisors, Sizes v γ e x len (cofactorModulus h K t) 1 t) →
    squareMean K (mean (cell x len h) (fun n => n.gcd K) (ScalarPopulations.ordinary (2^e)))≤
       (8*dens e x 1)^2*price K (2^e) γ 0 := by
  obtain ⟨v,point⟩ := RetainedScalarCharge.ordinary rh
  refine ⟨v,?_⟩
  intro e x len h K γ w xp hp kp hk wide gp gs par
  have cz : 0≤dens e x 1 := div_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  apply estimate K (2^e) ∅ _ _ γ 0 kp (pow_pos (by decide : (0:ℕ)<2) _) cz le_rfl (by simp)
  · intro t _
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply sum_nonneg
    intro n _;unfold ScalarPopulations.ordinary;split <;> norm_num
  · intro t tv
    have h := point e x len h K t γ w xp hp kp (Nat.mem_divisors.mp tv).1 hk wide gp gs (par t tv)
    simp only [ite_self,add_zero,mul_one]
    exact h.trans_eq (by ring)

theorem band (rh : RiemannHypothesis) : ∃v : ℝ,∀(e x len h K : ℕ) (J : Finset ℕ) (w : ℕ→ℝ)
    (γ M : ℝ),64≤e → 0<x → 0<h → 0<K → h.Coprime K → 2*(h*K)≤len → 0<γ → γ≤1/2 →
    let J₀ := J.filter (fun p => ¬p∣h)
    let c := ∑p∈J₀,w p*dens e x p/(p:ℝ)
    (∀p∈J,p.Prime ∧ 2^e<p ∧ 0≤w p) →
    (∀t∈K.divisors,∀p∈J₀,Sizes v γ e x len (cofactorModulus h K t) p (DividedMarkedCount.residual t p)) →
    (∀p∈J₀,w p*dens e x p≤M*c) → 0≤M →
    squareMean K (mean (cell x len h) (fun n => n.gcd K) (marked (2^e) J w))≤
       (8*c)^2*price K (2^e) γ M := by
  obtain ⟨v,point⟩ := RetainedScalarCharge.band rh
  refine ⟨v,?_⟩
  intro e x len h K J w γ M wide xp hp kp hk wd gp gs J₀ c pr par comp mz
  have dz (p : ℕ) : 0≤dens e x p := div_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have cz : 0≤c := sum_nonneg (fun p pj => div_nonneg (mul_nonneg (pr p (mem_filter.mp pj).1).2.2 (dz p)) (Nat.cast_nonneg _))
  apply estimate K (2^e) J₀ _ c γ M kp (pow_pos (by decide : (0:ℕ)<2) _) cz mz (fun p pj =>
    ⟨(pr p (mem_filter.mp pj).1).1,(pr p (mem_filter.mp pj).1).2.1.le⟩)
  · intro t _
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply sum_nonneg;intro n _
    apply sum_nonneg;intro p pj;split
    next => exact (pr p pj).2.2
    next => exact le_rfl
  · intro t tv
    exact point e x len h K t J w γ M wide xp hp kp (Nat.mem_divisors.mp tv).1 hk wd gp gs pr (par t tv) comp mz

end FibreMomentPrice
#print axioms FibreMomentPrice.ordinary
#print axioms FibreMomentPrice.band
