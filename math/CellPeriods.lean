module

public import ContentProjection
public import Mathlib.Data.Nat.Totient
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. Actual finite-cell frequencies, including rare determinant
contents and divisibility in the unit progression. -/
open Finset
open scoped BigOperators
namespace CellPeriods

def count (p : ℕ → Prop) [DecidablePred p] (x len : ℕ) : ℕ :=
  ((Ico x (x+len)).filter p).card

theorem countMono (p : ℕ → Prop) [DecidablePred p] (x : ℕ) {a b : ℕ} (le : a ≤ b) :
    count p x a ≤ count p x b := by
  apply card_le_card
  intro n hn
  obtain ⟨hi,hp⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Ico.mp hi).1,(mem_Ico.mp hi).2.trans_le (Nat.add_le_add_left le x)⟩,hp⟩

theorem countAdd (p : ℕ → Prop) [DecidablePred p] (x a b : ℕ) :
    count p x (a+b) = count p x a + count p (x+a) b := by
  unfold count
  rw [← Nat.add_assoc, ← Ico_union_Ico_eq_Ico (show x≤x+a by omega) (show x+a≤x+a+b by omega), filter_union]
  apply card_union_of_disjoint
  refine disjoint_left.mpr ?_
  intro n hn1 hn2
  exact (Nat.not_lt_of_ge (mem_Ico.mp (mem_filter.mp hn2).1).1) (mem_Ico.mp (mem_filter.mp hn1).1).2

theorem cycles (p : ℕ → Prop) [DecidablePred p] (x m : ℕ)
    (period : Function.Periodic p m) (k : ℕ) : count p x (k*m) = k*(Nat.count p m) := by
  induction k with
  | zero => simp [count]
  | succ k ih =>
    rw [Nat.succ_mul, countAdd, ih, Nat.succ_mul]
    exact congrArg _ (Nat.filter_Ico_card_eq_of_periodic _ _ _ period)

theorem countBounds (p : ℕ → Prop) [DecidablePred p] (x len m : ℕ) (hm : 0<m)
    (period : Function.Periodic p m) :
    (len/m)*Nat.count p m ≤ count p x len ∧ count p x len ≤ (len/m+1)*Nat.count p m := by
  constructor
  · rw [← cycles p x m period]
    exact countMono p x (Nat.div_mul_le_self len m)
  · rw [← cycles p x m period, Nat.mul_comm (len/m+1) m]
    exact countMono p x (Nat.lt_mul_div_succ len hm).le

theorem scaledBounds (p : ℕ → Prop) [DecidablePred p] (x len m : ℕ) (hm : 0<m)
    (period : Function.Periodic p m) :
    len * Nat.count p m ≤ m * count p x len + m * Nat.count p m ∧
    m * count p x len ≤ len * Nat.count p m + m * Nat.count p m := by
  obtain ⟨lo,hi⟩ := countBounds p x len m hm period
  have h1 := Nat.mul_le_mul_left m lo
  have h2 := Nat.mul_le_mul_left m hi
  have h3 := Nat.mul_le_mul_right (Nat.count p m) (Nat.lt_mul_div_succ len hm).le
  have h4 := Nat.mul_le_mul_right (Nat.count p m) (Nat.div_mul_le_self len m)
  constructor <;> nlinarith

theorem cellIoc (x len h : ℕ) :
    ContentProjection.cell x len h = (Ico (x+1) ((x+1)+len)).filter (Nat.Coprime h) := by
  ext n
  simp only [ContentProjection.cell,mem_filter,mem_Ioc,mem_Ico]
  have c : n.Coprime h ↔ h.Coprime n := Nat.coprime_comm
  omega

theorem contentIff {h K t : ℕ} (hk : h.Coprime K) (ht : t∣K) (n : ℕ) :
    (h.Coprime n ∧ n.gcd K=t) ↔ (h*K).gcd n=t := by
  rw [Nat.gcd_comm (h*K),hk.gcd_mul]
  constructor
  · rintro ⟨h1,h2⟩
    rw [h1.symm.gcd_eq_one,one_mul,h2]
  · intro both
    have h1 : n.gcd h ∣ t := ⟨n.gcd K,both.symm⟩
    have h2 : n.gcd h ∣ h.gcd K := Nat.dvd_gcd (Nat.gcd_dvd_right _ _) (h1.trans ht)
    rw [hk.gcd_eq_one] at h2
    have one := Nat.eq_one_of_dvd_one h2
    rw [one,one_mul] at both
    exact ⟨(show n.Coprime h from one).symm,both⟩

theorem contentFrequency {h K t : ℕ} (hk : h.Coprime K) (ht : t∣K) :
    Nat.count (fun n => (h*K).gcd n=t) (h*K) = h.totient*(K/t).totient := by
  rw [Nat.count_eq_card_filter_range, ← Nat.totient_div_of_dvd (ht.trans (dvd_mul_left K h)),
    Nat.mul_div_assoc h ht, Nat.totient_mul]
  exact Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd ht) hk

noncomputable def fibre (x len h K t : ℕ) :=
  (ContentProjection.cell x len h).filter (fun n => n.gcd K=t)

theorem fibreCount (x len : ℕ) {h K t : ℕ} (hk : h.Coprime K) (ht : t∣K) :
    (fibre x len h K t).card = count (fun n => (h*K).gcd n=t) (x+1) len := by
  unfold fibre count
  rw [cellIoc]
  congr 1
  ext n
  simp only [mem_filter, and_assoc, contentIff hk ht]

theorem actualContent (x len : ℕ) {h K t : ℕ} (hpos : 0<h) (Kpos : 0<K)
    (hk : h.Coprime K) (ht : t∣K) :
    let F := (fibre x len h K t).card
    let H := h.totient*(K/t).totient
    len*H ≤ h*K*F + h*K*H ∧ h*K*F ≤ len*H + h*K*H := by
  intro F H
  have per : Function.Periodic (fun n => (h*K).gcd n=t) (h*K) :=
    fun n => congrArg (·=t) (Nat.periodic_gcd _ n)
  have b := scaledBounds (fun n => (h*K).gcd n=t) (x+1) len (h*K) (Nat.mul_pos hpos Kpos) per
  rw [contentFrequency hk ht, ← fibreCount x len hk ht] at b
  exact b

theorem unitFrequency (x len h : ℕ) (hp : 0<h) :
    let C := (ContentProjection.cell x len h).card
    len*h.totient ≤ h*C + h*h.totient ∧ h*C ≤ len*h.totient + h*h.totient := by
  intro C
  have cnt : Nat.count (Nat.Coprime h) h = h.totient := by
    rw [Nat.count_eq_card_filter_range,Nat.totient_eq_card_coprime]
  have b := scaledBounds (Nat.Coprime h) (x+1) len h hp (Nat.periodic_coprime h)
  rw [cnt] at b
  dsimp only [C]; rw [cellIoc]; exact b


/-- The denominator estimate remains relative on a fibre consisting of very
few phases. Its right side counts the actual integers in that fibre. -/
theorem relativeFrequency (x len : ℕ) {h K t : ℕ} (hp : 0<h) (kp : 0<K)
    (hk : h.Coprime K) (ht : t∣K) (wide : 2*(h*K)≤len) :
    (ContentProjection.cell x len h).card * (K/t).totient ≤
      4*K*(fibre x len h K t).card := by
  let F := (fibre x len h K t).card
  let C := (ContentProjection.cell x len h).card
  let H := h.totient*(K/t).totient
  have u := (unitFrequency x len h hp).2
  change h*C ≤ len*h.totient + h*h.totient at u
  have hu : h ≤ len := (Nat.le_mul_of_pos_right h kp).trans (by omega)
  have up : h*C ≤ 2*len*h.totient := by nlinarith [Nat.mul_le_mul_right h.totient hu]
  have low := (actualContent x len hp kp hk ht).1
  change len*H ≤ h*K*F+h*K*H at low
  have bot : len*H ≤ 2*(h*K)*F := by nlinarith [Nat.mul_le_mul_right H wide]
  have both := Nat.mul_le_mul_right (K/t).totient up
  dsimp only [H] at bot
  apply Nat.le_of_mul_le_mul_left (c:=h) _ hp
  change h*(C*(K/t).totient) ≤ h*(4*K*F)
  nlinarith only [both,bot]

/-- Probability of a coprime multiple. The endpoint term is h/len and has
no factor from the reciprocal totient of h. -/
theorem multipleLaw (x len h a : ℕ) (hp : 0<h) (ap : 0<a) (ha : h.Coprime a) (wide : 2*h≤len) :
    let s := ContentProjection.cell x len h
    (((s.filter (a ∣ ·)).card : ℝ) / s.card) ≤ 2*((1:ℝ)/a + (h:ℝ)/len) := by
  intro s
  have idF : s.filter (a ∣ ·) = fibre x len h a a := by
    ext n; simp only [s,fibre,mem_filter,Nat.gcd_eq_right_iff_dvd]
  rw [idF]
  let F := (fibre x len h a a).card
  let C := s.card
  have upper := (actualContent x len hp ap ha (dvd_refl a)).2
  rw [Nat.div_self ap,Nat.totient_one,mul_one] at upper
  change h*a*F ≤ len*h.totient+h*a*h.totient at upper
  have lower := (unitFrequency x len h hp).1
  change len*h.totient ≤ h*C+h*h.totient at lower
  have two : len*h.totient ≤ 2*h*C := by nlinarith [Nat.mul_le_mul_right h.totient wide]
  have lp : 0<len := by omega
  have hphi := Nat.totient_pos.mpr hp
  have cp : 0<C := by by_contra! hc; have := Nat.mul_pos lp hphi; nlinarith
  have lR : (0:ℝ)<len := by exact_mod_cast lp
  have aR : (0:ℝ)<a := by exact_mod_cast ap
  have cR : (0:ℝ)<C := by exact_mod_cast cp
  change (F:ℝ)/C ≤ _
  rw [div_le_iff₀ cR]
  field_simp [lR.ne',aR.ne']
  have e1 := Nat.mul_le_mul_right len upper
  have e2 := Nat.mul_le_mul_right (len+h*a) two
  have natBound : F*(a*len) ≤ 2*(len+h*a)*C := by
    apply Nat.le_of_mul_le_mul_left (c:=h) _ hp
    nlinarith only [e1,e2]
  have realBound : (F:ℝ)*((a:ℝ)*len) ≤ 2*((len:ℝ)+h*a)*C := by
    exact_mod_cast natBound
  nlinarith only [realBound]

theorem physicalToPeriod (x len : ℕ) {h K : ℕ} (hp : 0<h) (kp : 0<K)
    (hk : h.Coprime K) (wide : 2*(h*K)≤len) (A : ℕ → ℝ) :
    let s := ContentProjection.cell x len h
    (s.card : ℝ) * (∑ t ∈ K.divisors, ((K/t).totient:ℝ)*(A t)^2) ≤
      4*(K:ℝ)*(∑ n ∈ s,(A (n.gcd K))^2) := by
  intro s
  have maps : ∀ n ∈ s, n.gcd K ∈ K.divisors := fun n _ =>
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,kp.ne'⟩
  have hist : ∑ n ∈ s,(A (n.gcd K))^2 = ∑ t ∈ K.divisors, ((fibre x len h K t).card:ℝ)*(A t)^2 := by
    rw [← sum_fiberwise_of_maps_to maps (fun n => (A (n.gcd K))^2)]
    apply sum_congr rfl
    intro t _
    calc
      _ = ∑ _n ∈ s.filter (fun n => n.gcd K=t), (A t)^2 := by
        apply sum_congr rfl; intro n hn; rw [(mem_filter.mp hn).2]
      _ = _ := by rw [sum_const,nsmul_eq_mul]; rfl
  rw [hist,mul_sum,mul_sum]
  apply sum_le_sum
  intro t ht
  have b := relativeFrequency x len hp kp hk (Nat.mem_divisors.mp ht).1 wide
  have b' : (s.card:ℝ)*((K/t).totient:ℝ) ≤ 4*(K:ℝ)*((fibre x len h K t).card:ℝ) := by
    exact_mod_cast b
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right b' (sq_nonneg (A t))

end CellPeriods
#print axioms CellPeriods.actualContent
#print axioms CellPeriods.unitFrequency
#print axioms CellPeriods.relativeFrequency
#print axioms CellPeriods.multipleLaw
#print axioms CellPeriods.physicalToPeriod
