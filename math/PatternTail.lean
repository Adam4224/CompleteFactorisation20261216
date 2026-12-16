module

public import DeterminantExceptions
public import SmoothEuler
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. The actual small-content tail in a unit cell, on the
absolute scale required before conditioning a second coordinate. -/
open Finset Real ContentProjection DeterminantExceptions
open scoped BigOperators
namespace PatternTail

theorem crossing {z U S : ℕ} (hu : 0<U) (exceeds : U<S) (smooth : SmoothIntervals.smooth z S) :
    ∃ a, a ∣ S ∧ U<a ∧ a≤U*z := by
  classical
  have exist : ∃ a : ℕ, a∣S ∧ U<a := ⟨S,dvd_rfl,exceeds⟩
  let a := Nat.find exist
  obtain ⟨divides,large⟩ := Nat.find_spec exist
  change a∣S at divides; change U<a at large
  let p := a.minFac
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have dp : p∣a := Nat.minFac_dvd a
  have prev : a/p≤U := by
    by_contra! above
    have small : a/p<a := Nat.div_lt_self (hu.trans large) pp.one_lt
    exact Nat.find_min exist small ⟨(Nat.div_dvd_of_dvd dp).trans divides,above⟩
  have pz : p≤z := Nat.le_of_lt_succ (Nat.mem_smoothNumbers'.mp smooth p pp (dp.trans divides))
  exact ⟨a,divides,large,(Nat.div_mul_cancel dp).symm.le.trans (Nat.mul_le_mul prev pz)⟩

noncomputable def band (U z Q : ℕ) := (Ioc U (U*z)).filter (· ∣ Q)

theorem bandCard (U z Q : ℕ) : (band U z Q).card ≤ U*z := by
  apply (card_le_card (filter_subset _ _)).trans
  rw [Nat.card_Ioc]; exact Nat.sub_le _ _

theorem reciprocalTail (U z Q : ℕ) (up : 0<U) (smooth : SmoothIntervals.smooth z Q)
    {t : ℝ} (ht : 0<t) (small : t<1) :
    (∑ a ∈ band U z Q, (1:ℝ)/a) ≤ (U:ℝ)^(-t)*SmoothEuler.euler z (-1+t) := by
  have support (a) (ha : a ∈ band U z Q) : a∈(z+1).smoothNumbers :=
    Nat.mem_smoothNumbers_of_dvd smooth (mem_filter.mp ha).2
  have cu : 0 < (U:ℝ) := by exact_mod_cast up
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (SmoothEuler.finiteEuler _ _ support (by linarith : -1+t<0)) (Real.rpow_nonneg cu.le (-t)))
  rw [mul_sum]
  apply sum_le_sum
  intro a ha
  have ua := (mem_Ioc.mp (mem_filter.mp ha).1).1
  have au : (U:ℝ) ≤ a := by exact_mod_cast ua.le
  have pa : 0 < (a:ℝ) := cu.trans_le au
  calc
    _ = (a:ℝ)^(-t)*(a:ℝ)^(-1+t) := by
      rw [← Real.rpow_add pa,show -t+(-1+t) = (-1:ℝ) by ring, Real.rpow_neg_one,one_div]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos cu au (by linarith))
      (Real.rpow_nonneg pa.le _)

theorem physicalTail (x len h z U : ℕ) (hp : 0<h) (wide : 2*h≤len) (up : 0<U)
    {t : ℝ} (ht : 0<t) (small : t<1) :
    let s := cell x len h
    let Q := modulus z h
    (((s.filter (fun n => U < n.gcd Q)).card:ℝ)/s.card) ≤
      2*((U:ℝ)^(-t)*SmoothEuler.euler z (-1+t) + (U:ℝ)*z*((h:ℝ)/len)) := by
  classical
  intro s Q
  let bad := s.filter (fun n => U<n.gcd Q)
  let mult (a : ℕ) := s.filter (a ∣ ·)
  have support : bad ⊆ (band U z Q).biUnion mult := by
    intro n hn
    obtain ⟨ns,large⟩ := mem_filter.mp hn
    have sm := Nat.mem_smoothNumbers_of_dvd (modulusSmooth z h) (Nat.gcd_dvd_right n Q)
    obtain ⟨a,ag,ua,az⟩ := crossing up large sm
    exact mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨mem_Ioc.mpr ⟨ua,az⟩,ag.trans (Nat.gcd_dvd_right n Q)⟩,
      mem_filter.mpr ⟨ns,ag.trans (Nat.gcd_dvd_left n Q)⟩⟩
  have card := (card_le_card support).trans card_biUnion_le
  have rc : (bad.card:ℝ) ≤ ∑ a ∈ band U z Q, ((mult a).card:ℝ) := by exact_mod_cast card
  apply (div_le_div_of_nonneg_right rc (Nat.cast_nonneg s.card)).trans
  rw [sum_div]
  calc
    _ ≤ ∑ a ∈ band U z Q, 2*((1:ℝ)/a + (h:ℝ)/len) := by
      apply sum_le_sum; intro a ha
      have cop := Nat.Coprime.coprime_dvd_right (mem_filter.mp ha).2 (modulusCoprime z h)
      exact CellPeriods.multipleLaw x len h a hp (up.trans (mem_Ioc.mp (mem_filter.mp ha).1).1) cop wide
    _ = 2*((∑ a ∈ band U z Q,(1:ℝ)/a)+(band U z Q).card*((h:ℝ)/len)) := by
      rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      have bound : ((band U z Q).card:ℝ)≤(U:ℝ)*z := by exact_mod_cast bandCard U z Q
      exact mul_le_mul_of_nonneg_left (add_le_add (reciprocalTail U z Q up (modulusSmooth z h) ht small)
        (mul_le_mul_of_nonneg_right bound (by positivity))) (by norm_num)

theorem explicitPhysicalTail (x len h z U : ℕ) (hp : 0<h) (wide : 2*h≤len) (up : 0<U)
    {t L : ℝ} (ht : 0<t) (small : t≤1/2) (scale : t*Real.log (2*(z:ℝ))≤L) :
    let s := cell x len h
    (((s.filter (fun n => U<n.gcd (modulus z h))).card:ℝ)/s.card) ≤
      2*((U:ℝ)^(-t)*(1+1/t)^(SmoothEuler.tiltConstant L) + (U:ℝ)*z*((h:ℝ)/len)) := by
  intro s
  have e := physicalTail x len h z U hp wide up ht (by linarith : t<1)
  apply e.trans
  exact mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left
    (SmoothEuler.tilted z ht small scale) (Real.rpow_nonneg (Nat.cast_nonneg U) _)) _) (by norm_num)

end PatternTail
#print axioms PatternTail.explicitPhysicalTail
