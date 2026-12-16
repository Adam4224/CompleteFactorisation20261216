module

public import ScalarPopulations

@[expose] public section

/-! Astra 6.2. A uniform full-content upper bound, including a determinant
content divisible by a large parent in a complete marked band. -/
namespace ScalarContentBounds
open Finset ContentProjection CellPeriods ScalarPopulations
open scoped BigOperators

noncomputable def reference (J : Finset ℕ) (w ρ : ℕ → ℝ) :=
  ∑ p∈J, w p*ρ p/(p:ℝ)

theorem referenceNonneg (J : Finset ℕ) (w ρ : ℕ → ℝ) (pos : ∀ p∈J, 0≤w p*ρ p) :
    0≤reference J w ρ :=
  sum_nonneg fun p hp => div_nonneg (pos p hp) (Nat.cast_nonneg p)

/-- A complete band of comparable weighted densities pays for a compulsory
parent, which has lost the reciprocal of its prime in this fibre. -/
theorem completeBand (J : Finset ℕ) (w ρ : ℕ → ℝ) (P : ℕ) (C : ℝ) (cp : 0≤C)
    (sizes : ∀ p∈J, 0<p ∧ p≤P) (pos : ∀ p∈J, 0≤w p*ρ p)
    (ratio : ∀ p∈J, ∀ q∈J, w p*ρ p≤C*(w q*ρ q)) {p : ℕ} (hp : p∈J) :
    w p*ρ p ≤ ((P:ℝ)*C/J.card)*reference J w ρ := by
  have cj : 0<(J.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨p,hp⟩
  have each (q) (hq : q∈J) : w p*ρ p≤((P:ℝ)*C)*(w q*ρ q/q) := by
    have qp : 0<(q:ℝ) := by exact_mod_cast (sizes q hq).1
    have top : (q:ℝ)≤P := by exact_mod_cast (sizes q hq).2
    apply (ratio p hp q hq).trans
    rw [← mul_div_assoc,le_div_iff₀ qp]
    nlinarith only [mul_le_mul_of_nonneg_right top (mul_nonneg cp (pos q hq))]
  have total := sum_le_sum each
  rw [sum_const,nsmul_eq_mul,← mul_sum] at total
  rw [div_mul_eq_mul_div,le_div_iff₀ cj]
  simpa only [reference,mul_comm (w p*ρ p) _] using total

theorem excluded (x len h K t : ℕ) (f : ℕ → ℝ) (miss : ¬ t∣K) :
    mean (cell x len h) (fun n => n.gcd K) f t=0 := by
  have empty : fibre x len h K t=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro n hn
    exact miss ((mem_filter.mp hn).2 ▸ Nat.gcd_dvd_right n K)
  change (∑ n∈fibre x len h K t, f n)/((fibre x len h K t).card:ℝ)=0
  simp [empty]

theorem normalized (x len h K t : ℕ) (f : ℕ → ℝ) (B : ℝ) (bz : 0≤B)
    (hp : 0<h) (kp : 0<K) (ht : t∣K) (hk : h.Coprime K) (wide : 2*(h*K)≤len)
    (count : (∑ n∈fibre x len h K t,f n)≤((len:ℝ)/t)*B) :
    mean (cell x len h) (fun n => n.gcd K) f t ≤ loss h K*B := by
  let F := fibre x len h K t
  change (∑ n∈F,f n)/(F.card:ℝ)≤_
  by_cases empty : F.card=0
  · rw [empty,Nat.cast_zero,div_zero]; exact mul_nonneg (by dsimp [loss]; positivity) bz
  · have fp : 0<(F.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero empty
    apply (div_le_iff₀ fp).mpr
    exact count.trans ((mul_le_mul_of_nonneg_right
      (fibreDenominator x len h K t hp kp ht hk wide) bz).trans (le_of_eq (by ring)))

theorem ordinaryContent (x len h K y : ℕ) (A ρ : ℝ) (apos : 0≤A*ρ)
    (hp : 0<h) (kp : 0<K) (hk : h.Coprime K) (wide : 2*(h*K)≤len)
    (intervals : ∀ t, t∣K → ((segment y x len t).card:ℝ)≤((len:ℝ)/t)*(A*ρ)) (t : ℕ) :
    mean (cell x len h) (fun n => n.gcd K) (ordinary y) t ≤ loss h K*(A*ρ) := by
  classical
  by_cases ht : t∣K
  · apply normalized _ _ _ _ _ _ _ apos hp kp ht hk wide
    unfold ordinary
    rw [sumInd,one_mul]
    have cnt : ((((fibre x len h K t).filter (fun n => SmoothIntervals.smooth y n)).card):ℝ) ≤
        (segment y x len t).card := by exact_mod_cast countedOrdinary y x len h K t (Nat.pos_of_dvd_of_pos ht kp)
    exact cnt.trans (intervals t ht)
  · rw [excluded _ _ _ _ _ _ ht]; exact mul_nonneg (by dsimp [loss]; positivity) apos

theorem weightedContent (x len h K y : ℕ) (J : Finset ℕ) (w ρ : ℕ → ℝ) (A B : ℝ)
    (az : 0≤A) (bz : 0≤B) (hp : 0<h) (kp : 0<K) (hk : h.Coprime K)
    (wide : 2*(h*K)≤len) (prime : ∀ p∈J, p.Prime)
    (weights : ∀ p∈J, 0≤w p) (density : ∀ p∈J, 0≤ρ p)
    (intervals : ∀ t, t∣K → ∀ p∈J, ((segment y x len (spacing t p)).card:ℝ) ≤
      (len:ℝ)/(spacing t p)*(A*ρ p))
    (parent : ∀ p∈J, w p*ρ p ≤ B*reference J w ρ) (t : ℕ) :
    mean (cell x len h) (fun n => n.gcd K) (marked y J w) t ≤
      loss h K*(A*((1+(K.size:ℝ)*B)*reference J w ρ)) := by
  classical
  let ref := reference J w ρ
  have rz : 0≤ref := referenceNonneg _ _ _ (fun p hp => mul_nonneg (weights p hp) (density p hp))
  have cz : 0≤A*((1+(K.size:ℝ)*B)*ref) := by positivity
  by_cases ht : t∣K
  · have tp := Nat.pos_of_dvd_of_pos ht kp
    let scale := (len:ℝ)/t*A
    have sz : 0≤scale := by dsimp [scale]; positivity
    let extra := J.filter (· ∣ t)
    have sub : extra⊆K.primeFactors := by
      intro p h'
      obtain ⟨pj,pt⟩ := mem_filter.mp h'
      exact Nat.mem_primeFactors.mpr ⟨prime p pj,pt.trans ht,kp.ne'⟩
    have card : (extra.card:ℝ)≤K.size := by
      exact_mod_cast (card_le_card sub).trans (TotientLoss.primeCount K kp).le
    have addend : (∑ p∈J, if p∣t then w p*ρ p else 0) ≤ (K.size:ℝ)*(B*ref) := by
      rw [← sum_filter]
      change (∑ p∈extra, w p*ρ p)≤_
      apply (sum_le_sum (fun p (h' : p∈extra) => parent p (mem_filter.mp h').1)).trans
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right card (mul_nonneg bz rz)
    have each (p) (pj : p∈J) :
        w p*((segment y x len (spacing t p)).card:ℝ) ≤
        scale*(w p*ρ p/p + if p∣t then w p*ρ p else 0) := by
      apply (mul_le_mul_of_nonneg_left (intervals t ht p pj) (weights p pj)).trans
      dsimp only [scale]
      by_cases d : p∣t
      · rw [spacing,if_pos d,if_pos d]
        have pn := mul_nonneg sz (div_nonneg (mul_nonneg (weights p pj) (density p pj)) (Nat.cast_nonneg p))
        dsimp only [scale] at pn
        nlinarith only [pn]
      · simp only [spacing,d,if_false,add_zero,Nat.cast_mul]
        exact le_of_eq (by ring)
    apply normalized _ _ _ _ _ _ _ cz hp kp ht hk wide
    apply (weightedNumerator _ _ _ _ _ _ _ _ tp prime weights).trans
    apply (sum_le_sum each).trans
    rw [← mul_sum,sum_add_distrib]
    have q : ref + (∑ p∈J,if p∣t then w p*ρ p else 0) ≤ (1+(K.size:ℝ)*B)*ref := by
      nlinarith only [addend]
    exact (mul_le_mul_of_nonneg_left q sz).trans (le_of_eq (by dsimp only [scale,ref];ring))
  · rw [excluded _ _ _ _ _ _ ht]
    exact mul_nonneg (by dsimp [loss]; positivity) cz

end ScalarContentBounds
#print axioms ScalarContentBounds.completeBand
#print axioms ScalarContentBounds.ordinaryContent
#print axioms ScalarContentBounds.weightedContent
