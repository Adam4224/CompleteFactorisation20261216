module

public import MainPrivatePrefixEnvelope
public import MainPrivateScreenRepresented
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-! Astra 6.2. An elementary binomial bound gives a uniform
reciprocal-prime sum on each of the five actual narrow windows. -/
noncomputable section
namespace MainPrivateWindowReciprocal
open Finset Real Filter MainRoutedSchedule FifthWindowCase MainPrivateScreenReports
open scoped Classical BigOperators Topology
set_option maxRecDepth 15000
set_option maxHeartbeats 2200000

theorem prime_prod_dvd {S : Finset ℕ} {m : ℕ}
    (hP : ∀p∈S,p.Prime) (hD : ∀p∈S,p∣m) : (∏ p∈S,p)∣m := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S out ih =>
    have hp := hP p (mem_insert_self ..)
    have cp : p.Coprime (∏ q∈S,q) := Nat.coprime_prod_right_iff.mpr (fun q hq =>
      (Nat.coprime_primes hp (hP q (mem_insert_of_mem hq))).mpr (fun e => out (e ▸ hq)))
    rw [Finset.prod_insert out]
    exact cp.mul_dvd_of_dvd_of_dvd (hD p (mem_insert_self ..))
      (ih (fun q hq => hP q (mem_insert_of_mem hq)) (fun q hq => hD q (mem_insert_of_mem hq)))

def octave (s : ℕ) : Finset ℕ := (Ioc (2^(s-1)) (2^s)).filter Nat.Prime

theorem octave_disjoint {s t : ℕ} (sp : 0<s) (tp : 0<t) (ne : s≠t) :
    Disjoint (octave s) (octave t) := by
  apply Finset.disjoint_left.mpr
  intro p hs ht
  have a := mem_Ioc.mp (mem_filter.mp hs).1
  have b := mem_Ioc.mp (mem_filter.mp ht).1
  rcases lt_or_gt_of_ne ne with less|more
  · exact (not_le_of_gt b.1)
      (a.2.trans (Nat.pow_le_pow_right (by decide) (show s≤t-1 by omega)))
  · exact (not_le_of_gt a.1)
      (b.2.trans (Nat.pow_le_pow_right (by decide) (show t≤s-1 by omega)))

theorem sum_octave {s : ℕ} (hs : 1<s) :
    (∑ p∈octave s,1/(p:ℝ)) ≤ 2/((s-1:ℕ):ℝ) := by
  let x := 2^(s-1)
  have xp : 0<x := by dsimp only [x]; positivity
  have endpoint : x+x=2^s := by
    have eq : s-1+1=s := by omega
    rw [←eq,pow_succ,Nat.mul_two]
  have each (p : ℕ) (hp : p∈octave s) : x<p ∧ p≤x+x ∧ p.Prime := by
    have h := mem_Ioc.mp (mem_filter.mp hp).1
    exact ⟨h.1,endpoint.symm ▸ h.2,(mem_filter.mp hp).2⟩
  have div : (∏ p∈octave s,p) ∣ (x+x).choose x :=
    prime_prod_dvd (fun p hp => (each p hp).2.2) (fun p hp =>
      (each p hp).2.2.dvd_choose_add (each p hp).1 (each p hp).1 (each p hp).2.1)
  have bound : (x+x).choose x≤2^(x+x) := by
    rw [←Nat.sum_range_choose]
    exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : x<x+x+1))
  have powers : 2^((s-1)*(octave s).card)≤2^(x+x) := by
    rw [pow_mul,←Finset.prod_const]
    exact ((prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun p hp => (each p hp).1.le)).trans
      (Nat.le_of_dvd (Nat.choose_pos (by omega)) div)).trans bound
  have card : (s-1)*(octave s).card≤x+x := (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp powers
  have hs0 : (0:ℝ) < ((s-1:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hx0 : (0:ℝ) < (x:ℝ) := Nat.cast_pos.mpr xp
  calc
    _ ≤ ∑ p∈octave s,1/(x:ℝ) := by
      apply sum_le_sum
      intro p hp
      exact one_div_le_one_div_of_le hx0 (by exact_mod_cast (each p hp).1.le)
    _ = ((octave s).card:ℝ)/(x:ℝ) := by
      simp only [sum_const,nsmul_eq_mul,mul_one_div]
    _ ≤ _ := by
      apply (div_le_div_iff₀ hx0 hs0).mpr
      have h : ((s-1:ℕ):ℝ)*((octave s).card:ℝ) ≤ (x:ℝ)+(x:ℝ) := by exact_mod_cast card
      linarith

def tagPrimes (N : ℕ) (j : Fin 5) : Finset ℕ :=
  ((range (cutoff N j+1)).filter (Tagged N j))

theorem mem_tagPrimes {N : ℕ} {j : Fin 5} {p : ℕ} :
    p∈tagPrimes N j ↔ p≤cutoff N j ∧ Tagged N j p := by simp [tagPrimes,Nat.lt_succ_iff]

theorem eventual_windows : ∀ᶠ N : ℕ in atTop,
    (∀ j : Fin 5, (∑ p∈tagPrimes N j,1/(p:ℝ)) ≤ 144) ∧
    (∀ j k : Fin 5,j≠k → Disjoint (tagPrimes N j) (tagPrimes N k)) ∧
    (∀ j p,p∈tagPrimes N j → 3<p ∧ p≤2^topBits N) := by
  filter_upwards [windowBounds,smallTime] with N geometry base
  have topP : (0:ℝ)<topBits N := Nat.cast_pos.mpr (by have := base.1; omega)
  have atLeast (j : Fin 5) (s : ℕ) (hs : Bands N j s) :
      (topBits N:ℝ)/72≤((s-1:ℕ):ℝ) := by
    have raw := (geometry j s hs).1
    have e := mul_le_mul_of_nonneg_right (xfracRange j).1 topP.le
    linarith
  have wide (j : Fin 5) (s : ℕ) (hs : Bands N j s) : 1<s := by
    have pos := lt_of_lt_of_le (div_pos topP (by norm_num : (0:ℝ)<72)) (atLeast j s hs)
    exact Nat.lt_of_sub_pos (Nat.cast_pos.mp pos)
  have maxBand (j : Fin 5) (s : ℕ) (hs : Bands N j s) : s≤topBits N := by
    have e := mul_le_mul_of_nonneg_right (xfracRange j).2 topP.le
    exact_mod_cast (show (s:ℝ)≤(topBits N:ℝ) by linarith only [e,(geometry j s hs).2,topP])
  constructor
  · intro j
    let bands := Icc (centre N j-radius N j) (centre N j+radius N j)
    have countBands : bands.card≤topBits N := by
      refine (card_le_card (t:=Icc 1 (topBits N)) (fun s hs => ?_)).trans_eq ?_
      · exact mem_Icc.mpr ⟨(wide j s hs).le.trans' (by decide),maxBand j s hs⟩
      · simp [Nat.card_Icc]
    have into : tagPrimes N j ⊆ bands.biUnion octave := by
      intro p h
      obtain ⟨prime,s,hb,hr⟩ := (mem_tagPrimes.mp h).2
      exact mem_biUnion.mpr ⟨s,hb,mem_filter.mpr ⟨hr,prime⟩⟩
    calc
      _ ≤ ∑ p ∈ bands.biUnion octave,1/(p:ℝ) := sum_le_sum_of_subset_of_nonneg into (fun _ _ _ => by positivity)
      _ = ∑ s∈bands,∑ p∈octave s,1/(p:ℝ) :=
        sum_biUnion (fun s hs t ht ne => octave_disjoint (Nat.zero_lt_of_lt (wide j s hs))
          (Nat.zero_lt_of_lt (wide j t ht)) ne)
      _ ≤ ∑ _s∈bands,144/(topBits N:ℝ) := by
        apply sum_le_sum
        intro s hs
        refine (sum_octave (wide j s hs)).trans ?_
        have pos : (0:ℝ)<((s-1:ℕ):ℝ) := (div_pos topP (by norm_num : (0:ℝ)<72)).trans_le (atLeast j s hs)
        exact (div_le_div_iff₀ pos topP).mpr (by linarith only [atLeast j s hs])
      _ ≤ 144 := by
        simp only [sum_const,nsmul_eq_mul,←mul_div_assoc]
        apply (div_le_iff₀ topP).mpr
        have h : (bands.card:ℝ)≤(topBits N:ℝ) := by exact_mod_cast countBands
        linarith
  constructor
  · intro j k ne
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨jp,s,sH,sP⟩ := (mem_tagPrimes.mp hp).2
    obtain ⟨kp,t,tH,tP⟩ := (mem_tagPrimes.mp hq).2
    have same : s=t := by
      by_contra sep
      exact (Finset.disjoint_left.mp (octave_disjoint (Nat.zero_lt_of_lt (wide j s sH))
        (Nat.zero_lt_of_lt (wide k t tH)) sep)) (mem_filter.mpr ⟨sP,jp⟩) (mem_filter.mpr ⟨tP,kp⟩)
    subst t
    have gap : xfrac j+1/1000000≤xfrac k ∨ xfrac k+1/1000000≤xfrac j := by
      fin_cases j <;> fin_cases k <;> norm_num [xfrac] at ne <;> norm_num [xfrac]
    rcases gap with g|g
    · have b := mul_le_mul_of_nonneg_right g topP.le
      have h := (geometry k s tH).1
      have h' := (geometry j s sH).2
      have strict : ((s-1:ℕ):ℝ)<(s:ℝ) := by exact_mod_cast (Nat.sub_lt (Nat.zero_lt_of_lt (wide j s sH)) (by decide : 0<1))
      linarith
    · have b := mul_le_mul_of_nonneg_right g topP.le
      have h := (geometry j s sH).1
      have h' := (geometry k s tH).2
      have strict : ((s-1:ℕ):ℝ)<(s:ℝ) := by exact_mod_cast (Nat.sub_lt (Nat.zero_lt_of_lt (wide j s sH)) (by decide : 0<1))
      linarith
  · intro j p h
    obtain ⟨_,s,sH,sP⟩ := (mem_tagPrimes.mp h).2
    have b : (100000000:ℝ)≤topBits N := by exact_mod_cast base.1
    have three : 2≤s-1 := by exact_mod_cast (show (2:ℝ)≤((s-1:ℕ):ℝ) by linarith only [b,atLeast j s sH])
    exact ⟨(lt_of_lt_of_le (by decide : 3<2^2) (Nat.pow_le_pow_right (by decide) three)).trans (mem_Ioc.mp sP).1,
      (mem_Ioc.mp sP).2.trans (Nat.pow_le_pow_right (by decide) (maxBand j s sH))⟩

end MainPrivateWindowReciprocal
