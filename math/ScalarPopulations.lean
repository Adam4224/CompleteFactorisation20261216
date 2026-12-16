module

public import DeterminantTransfer
public import Mathlib.Data.Nat.Size
public import TotientLoss

@[expose] public section

/-! Astra 6.2. Ordinary and complete weighted scalar tests, counted on
the actual divided intervals, with all parent and content divisibility
conditions. -/
namespace ScalarPopulations
open Finset ContentProjection SmoothIntervals CellPeriods
open scoped BigOperators

instance (y n : ℕ) : Decidable (smooth y n) := by
  unfold smooth
  infer_instance

def hit (y p n : ℕ) := p∣n ∧ smooth y (n/p)

instance (y p n : ℕ) : Decidable (hit y p n) := by
  unfold hit smooth
  infer_instance

noncomputable def marked (y : ℕ) (J : Finset ℕ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ p∈J, if hit y p n then w p else 0

def ordinary (y n : ℕ) : ℝ := if smooth y n then 1 else 0

theorem uniqueParent {y p q n : ℕ} (pp : p.Prime) (qp : q.Prime) (above : y<p)
    (hp : hit y p n) (hq : hit y q n) : p=q := by
  by_contra distinct
  have cop : p.Coprime q := pp.coprime_iff_not_dvd.mpr (fun div =>
    (qp.eq_one_or_self_of_dvd p div).elim pp.ne_one distinct)
  have dvd : p∣q*(n/q) := by simpa [Nat.mul_div_cancel' hq.1] using hp.1
  have bad := Nat.mem_smoothNumbers'.mp hq.2 p pp (cop.dvd_of_dvd_mul_left dvd)
  omega

theorem markedUnit (y : ℕ) (J : Finset ℕ) (w : ℕ → ℝ) (n : ℕ)
    (parents : ∀ p∈J, p.Prime ∧ y<p) (weights : ∀ p∈J, 0≤w p ∧ w p≤1) :
    0 ≤ marked y J w n ∧ marked y J w n ≤ 1 := by
  classical
  by_cases e : ∃ p∈J, hit y p n
  · obtain ⟨p,hp,h⟩ := e
    have one : marked y J w n=w p := by
      unfold marked
      rw [sum_eq_single_of_mem p hp]
      · simp [h]
      · intro q hq ne
        exact if_neg (fun hh => ne (uniqueParent (parents q hq).1 (parents p hp).1 (parents q hq).2 hh h))
    rw [one]; exact weights p hp
  · have none : marked y J w n=0 := sum_eq_zero fun p hp => if_neg (fun hh => e ⟨p,hp,hh⟩)
    simp [none]

def segment (y x len a : ℕ) := (Ioc (x/a) ((x+len)/a)).filter (fun j => smooth y j)

theorem countCofactors (s : Finset ℕ) (y x len a p : ℕ) (ap : 0<a) (pa : p∣a)
    (divides : ∀ n∈s, hit y p n → a∣n) (interval : ∀ n∈s, n∈Ioc x (x+len)) :
    (s.filter (hit y p)).card ≤ (segment y x len a).card := by
  classical
  apply le_trans (b:=((segment y x len a).image (a*·)).card) _ card_image_le
  apply card_le_card
  intro n hn
  obtain ⟨ns,hh⟩ := mem_filter.mp hn
  obtain ⟨j,hj⟩ := divides n ns hh
  obtain ⟨lo,hi⟩ := mem_Ioc.mp (interval n ns)
  have dj : j∣n/p := Nat.dvd_div_of_mul_dvd (hj ▸ mul_dvd_mul_right pa j)
  have sm := Nat.mem_smoothNumbers_of_dvd hh.2 dj
  rw [hj] at lo hi
  exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_Ioc.mpr ⟨
    (Nat.div_lt_iff_lt_mul ap).mpr (by simpa [Nat.mul_comm] using lo),
    (Nat.le_div_iff_mul_le ap).mpr (by simpa [Nat.mul_comm] using hi)⟩,sm⟩,hj.symm⟩

def spacing (t p : ℕ) := if p∣t then t else t*p

theorem countedParent (y x len h K t p : ℕ) (tp : 0<t) (pp : p.Prime) :
    ((fibre x len h K t).filter (hit y p)).card ≤ (segment y x len (spacing t p)).card := by
  have intr (n) (hn : n∈fibre x len h K t) := (mem_filter.mp (mem_filter.mp hn).1).1
  have tn (n) (hn : n∈fibre x len h K t) : t∣n :=
    (mem_filter.mp hn).2 ▸ Nat.gcd_dvd_left n K
  by_cases d : p∣t
  · rw [spacing,if_pos d]
    exact countCofactors _ _ _ _ _ _ tp d (fun n hn _ => tn n hn) intr
  · rw [spacing,if_neg d]
    exact countCofactors _ _ _ _ _ _ (Nat.mul_pos tp pp.pos) (dvd_mul_left p t)
      (fun n hn hitn => (pp.coprime_iff_not_dvd.mpr d).symm.mul_dvd_of_dvd_of_dvd (tn n hn) hitn.1) intr

theorem countedOrdinary (y x len h K t : ℕ) (tp : 0<t) :
    ((fibre x len h K t).filter (fun n => smooth y n)).card ≤ (segment y x len t).card := by
  have eq : hit y 1 = fun n => smooth y n := funext fun n => propext (by simp [hit])
  simpa only [eq] using
    countCofactors (fibre x len h K t) y x len t 1 tp (one_dvd _) (fun n hn _ =>
      (mem_filter.mp hn).2 ▸ Nat.gcd_dvd_left n K) (fun n hn => (mem_filter.mp (mem_filter.mp hn).1).1)

theorem weightedNumerator (y x len h K t : ℕ) (J : Finset ℕ) (w : ℕ → ℝ)
    (tp : 0<t) (prime : ∀ p∈J, p.Prime) (pos : ∀ p∈J, 0≤w p) :
    (∑ n∈fibre x len h K t, marked y J w n) ≤
      ∑ p∈J, w p*((segment y x len (spacing t p)).card:ℝ) := by
  classical
  unfold marked
  rw [sum_comm]
  apply sum_le_sum
  intro p hp
  rw [sumInd]
  apply mul_le_mul_of_nonneg_left _ (pos p hp)
  exact_mod_cast countedParent y x len h K t p tp (prime p hp)

noncomputable def loss (h K : ℕ) : ℝ := 2*(h.size:ℝ)*K.size

theorem fibreDenominator (x len h K t : ℕ) (hp : 0<h) (kp : 0<K) (ht : t∣K)
    (hk : h.Coprime K) (wide : 2*(h*K)≤len) :
    (len:ℝ)/t ≤ loss h K * (fibre x len h K t).card := by
  let F := (fibre x len h K t).card
  let b := K/t
  have tp := Nat.pos_of_dvd_of_pos ht kp
  have bp : 0<b := Nat.div_pos (Nat.le_of_dvd kp ht) tp
  let H := h.totient*b.totient
  have lower := (actualContent x len hp kp hk ht).1
  change len*H ≤ h*K*F+h*K*H at lower
  have w := Nat.mul_le_mul_right H wide
  have bot : len*H ≤ 2*(h*K)*F := by nlinarith only [lower,w]
  have eb : t*b=K := Nat.mul_div_cancel' ht
  have eb' : (t:ℝ)*(b:ℝ)=K := by exact_mod_cast eb
  have bot' : (len:ℝ)*((h.totient:ℝ)*(b.totient:ℝ)) ≤ 2*((h:ℝ)*K)*F := by exact_mod_cast bot
  have hp' : 0<(h.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hp
  have bp' : 0<(b.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr bp
  have tp' : 0<(t:ℝ) := by exact_mod_cast tp
  have big : b.size ≤ K.size := Nat.size_le.mpr ((Nat.div_le_self K t).trans_lt (Nat.size_le.mp le_rfl))
  calc
    _ ≤ 2*((h:ℝ)/h.totient)*((b:ℝ)/b.totient)*F := by
      rw [div_le_iff₀ tp']
      rw [show 2*((h:ℝ)/h.totient)*((b:ℝ)/b.totient)*F*t =
        (2*((h:ℝ)*(t*b))*F)/((h.totient:ℝ)*b.totient) by ring]
      exact (le_div_iff₀ (mul_pos hp' bp')).mpr (eb' ▸ bot')
    _ ≤ _ := by
      have mb : (b:ℝ)/b.totient ≤ (K.size:ℝ) :=
        (TotientLoss.ratio b bp).trans (by exact_mod_cast big)
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      dsimp only [loss]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (TotientLoss.ratio h hp) (by norm_num))
        mb (by positivity) (by positivity)

end ScalarPopulations
#print axioms ScalarPopulations.markedUnit
#print axioms ScalarPopulations.countedParent
#print axioms ScalarPopulations.weightedNumerator
#print axioms ScalarPopulations.fibreDenominator
