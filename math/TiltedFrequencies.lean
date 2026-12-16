module

public import TiltedDamping
public import TiltedMoments
public import TaylorWave

@[expose] public section

/-! Astra 6.2. Small and intermediate frequency damping of the actual
tilted smooth-integer law from the logarithmic prime band. -/
noncomputable section
namespace TiltedFrequencies
open Finset Set Real TiltedEuler TiltedDamping TiltedMoments PrimeIntervalSupply
open scoped Classical BigOperators

theorem sincPos {t : ℝ} (tp : 0<t) (t₂ : t≤2) :
    2*t^2/(3*Real.pi^2)≤1-PrimeIntervalSupply.sinc t := by
  let F := fun x : ℝ => x-Real.sin x-2*x^3/(3*Real.pi^2)
  let f := fun x : ℝ => 1-Real.cos x-2*x^2/Real.pi^2
  have hd (x : ℝ) : HasDerivAt F (f x) x := by
    have h := ((hasDerivAt_id x).sub (Real.hasDerivAt_sin x)).sub
      ((((hasDerivAt_pow 3 x).const_mul 2).div_const (3*Real.pi^2)))
    convert h using 1 <;> (try funext u) <;> (try dsimp [F, f, Pi.sub_apply, id]) <;> ring
  obtain ⟨ξ,hξ,der⟩ := exists_hasDerivAt_eq_slope F f tp (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
  have deficit := TaylorWave.cosine (t:=ξ) (by rw [abs_of_pos hξ.1];linarith only [hξ.2,t₂,Real.pi_gt_three])
  have sign : 0≤f ξ := by dsimp only [f];linarith only [deficit]
  have pos : 0≤F t := by
    rw [der,sub_zero] at sign
    have := mul_nonneg sign tp.le
    rw [div_mul_cancel₀ _ tp.ne'] at this
    simpa [F] using this
  rw [PrimeIntervalSupply.sinc,if_neg tp.ne']
  dsimp only [F] at pos
  have id : (2*t^2/(3*Real.pi^2))*t=2*t^3/(3*Real.pi^2) := by ring
  apply (mul_le_mul_iff_left₀ tp).mp
  rw [id,sub_mul,one_mul,div_mul_cancel₀ _ tp.ne'];linarith only [pos]

theorem sincGap {x q : ℝ} (qp : 0<q) (qo : q≤1) (qx : q≤|x|) : q^2/32≤1-|PrimeIntervalSupply.sinc x| := by
  have xp : 0 < |x| := qp.trans_le qx
  have xz := abs_pos.mp xp
  have sym : PrimeIntervalSupply.sinc |x|=PrimeIntervalSupply.sinc x := by
    rcases lt_or_gt_of_ne xz with h|h
    · simp [PrimeIntervalSupply.sinc,abs_of_neg h,xz]
    · rw [abs_of_pos h]
  by_cases big : 2≤|x|
  · have fall := sincFall x xz
    have half := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) big
    have sq := pow_le_pow_left₀ qp.le qo 2
    rw [one_pow] at sq;linarith only [fall,half,sq]
  · have two := (lt_of_not_ge big).le
    have non : 0≤PrimeIntervalSupply.sinc |x| := by
      rw [PrimeIntervalSupply.sinc,if_neg xp.ne'];exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi xp.le (by linarith only [two,Real.pi_gt_three])) xp.le
    rw [←sym,abs_of_nonneg non]
    apply le_trans _ (sincPos xp two)
    have sq := pow_le_pow_left₀ qp.le qx 2
    have π₂ := pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four 2
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left π₂ (sq_nonneg q),sq,sq_nonneg q]

theorem small (y : ℕ) {β v : ℝ} (bp : 1/2≤β) (range : |v| *Real.log y≤Real.pi) :
    ‖characteristic y β v‖≤Real.exp (-(v^2*DyadicSaddle.curvature y β)/(8*Real.pi^2)) := by
  have bpos : 0<β := by linarith
  apply (decay y bpos v).trans (Real.exp_le_exp.mpr ?_)
  suffices h : v^2/(8*Real.pi^2)*DyadicSaddle.curvature y β≤deficit y β v by
    convert neg_le_neg h using 1;ring
  rw [←(sumMoments y bpos).2,cumulant,mul_sum,deficit]
  apply sum_le_sum
  intro p hp
  have pp := Nat.prime_of_mem_primesBelow hp
  have py : p≤y := by have := Nat.lt_of_mem_primesBelow hp;omega
  have lp := Real.log_natCast_nonneg p
  have use := mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast pp.pos) (Nat.cast_le.mpr py : (p:ℝ)≤y)) (abs_nonneg v)
  have ht : |v*Real.log p|≤Real.pi := by rw [abs_mul,abs_of_nonneg lp];exact use.trans range
  have cos := mul_le_mul_of_nonneg_left (TaylorWave.cosine ht) (Real.exp_pos (-β*Real.log p)).le
  obtain ⟨a0,a1⟩ := atomSmall bpos pp
  rw [variance a0.le a1]
  have aq := atomCap bp pp
  have hi := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/4) (show 1/4≤1-atom β p by linarith only [aq]) 2
  have ratio : atom β p/(1-atom β p)^2≤16*atom β p := by
    apply (div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr a1))).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hi a0.le]
  have coeff : 0≤v^2/(8*Real.pi^2)*(Real.log p)^2 := by positivity
  apply le_trans _ cos
  calc
    _ = (v^2/(8*Real.pi^2)*(Real.log p)^2)*(atom β p/(1-atom β p)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ratio coeff
    _ = _ := by unfold atom;ring

theorem middle {a c y : ℕ} {β v w b k η q : ℝ} (bp : 0<β) (kz : 0≤k) (qp : 0<q)
    (qo : q≤1) (large : q≤|w*v|) (tiny : 128*η≤q^2)
    (sub : PrimeCharacteristic.primes a c⊆(y+1).primesBelow)
    (weight : ∀p : PrimeCharacteristic.primes a c,k*PrimeIntervalCount.logWeight w p≤atom β p)
    (atZero : ‖bandSum a c w b 0-1‖≤η)
    (atV : ‖bandSum a c w b v-(PrimeIntervalSupply.sinc (w*v):ℂ)‖≤η) :
    ‖characteristic y β v‖≤Real.exp (-(k*q^2)/64) := by
  have gap := sincGap qp qo large
  have d := (mul_le_mul_of_nonneg_left (show q^2/64≤1-|PrimeIntervalSupply.sinc (w*v)|-2*η by linarith only [tiny,gap]) kz).trans
    (extract kz sub weight atZero atV)
  apply (decay y bp v).trans (Real.exp_le_exp.mpr ?_)
  linarith only [d,show k*(q^2/64)=k*q^2/64 by ring]

end TiltedFrequencies
#print axioms TiltedFrequencies.small
#print axioms TiltedFrequencies.middle
