module

public import PrimePowerRemoval
public import PrimeLogTransform
public import PrimeIntervalCount

@[expose] public section

/-! Astra 6.2. Estimate (D2) for the actual prime set and the log-prime
weights. Its single distributional premise concerns the twisted von Mangoldt
prefix at the integer endpoints. -/
noncomputable section
namespace PrimeCharacteristic
open Finset Complex PrimePowerRemoval PrimeLogTransform RoundedPrimePhases PrimeIntervalCount PrimeIntervalSupply
open scoped Classical BigOperators

def primes (a c : ℕ) := (Ioc a c).filter Nat.Prime

theorem weightedSum (f : ℕ→ℂ) (a c : ℕ) (ac : a≤c) :
    PrimeAbel.weighted (partialSum f) a c=∑j∈Ioc a c,f j/(j:ℂ) := by
  induction c,ac using Nat.le_induction with
  | base => simp [PrimeAbel.weighted]
  | succ j aj ih =>
    unfold PrimeAbel.weighted at ih ⊢
    rw [sum_Ico_succ_top aj,sum_Ioc_succ_top aj,ih,step]

theorem normalized {a c : ℕ} (ac : a≤c) (ξ b w : ℝ) :
    (∑p : primes a c,(logWeight w p:ℂ)*wave (ξ*(Real.log (p:ℕ)-b)))=
    (wave (-ξ*b)/(2*w:ℝ))*PrimeAbel.weighted (partialSum (ordinary ξ)) a c := by
  rw [weightedSum _ _ _ ac,mul_sum]
  simp only [logWeight]
  rw [sum_coe_sort (primes a c) (fun p : ℕ =>
    ((Real.log (p:ℝ)/(2*w*p):ℝ):ℂ)*wave (ξ*(Real.log p-b))),primes,sum_filter]
  apply sum_congr rfl;intro p _
  by_cases pr : p.Prime
  · rw [if_pos pr,ordinary,if_pos pr,show ξ*(Real.log p-b)= -ξ*b+ξ*Real.log p by ring,waveAdd]
    push_cast;ring
  · simp [pr,ordinary]

theorem floorShift (ξ : ℝ) {a : ℕ} {U : ℝ} (ap : 0<a) (low : (a:ℝ)≤U) (high : U<(a:ℝ)+1) :
    ‖harmonic ξ U-harmonic ξ a‖≤1/(a:ℝ) := by
  have pos : (0:ℝ)<a := Nat.cast_pos.mpr ap
  apply (harmonicShift ξ pos low).trans
  exact (mul_le_mul_of_nonneg_left (by linarith only [high] : U-(a:ℝ)≤1)
    (one_div_nonneg.mpr pos.le)).trans_eq (mul_one _)

theorem characteristic (ξ b w : ℝ) (wp : 0<w) (W : ℝ) (wz : 0≤W) :
    let U := Real.exp (b-w)
    let V := Real.exp (b+w)
    let a := ⌊U⌋₊
    let c := ⌊V⌋₊
    let W' := W+(Nat.log 2 c:ℕ)*Real.log c
    0<a →
    (∀n∈Icc a c,‖partialSum (mangoldt ξ) n-main ξ n‖≤W*Real.sqrt n) →
    ‖(∑p : primes a c,(logWeight w p:ℂ)*wave (ξ*(Real.log (p:ℕ)-b)))-(sinc (w*ξ):ℂ)‖≤
       (4*W'*PrimeAbel.recip a+3/(a:ℝ))/(2*w) := by
  intro U V a c W' ap input
  have UV : U≤V := Real.exp_le_exp.mpr (by linarith)
  have ac : a≤c := Nat.floor_mono UV
  have ax : (0:ℝ)<a := Nat.cast_pos.mpr ap
  have side (n : ℕ) (an : a≤n) (nc : n≤c) :
      ‖partialSum (ordinary ξ) n-main ξ n‖≤W'*Real.sqrt n := by
    have np := ap.trans_le an
    have lpos : 0≤Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast np)
    have d := error ξ np
    rw [norm_sub_rev] at d
    have cm : ((Nat.log 2 n:ℕ):ℝ)≤(Nat.log 2 c:ℕ) := by exact_mod_cast Nat.log_mono_right nc
    have lm := Real.log_le_log (Nat.cast_pos.mpr np) (Nat.cast_le.mpr nc)
    have bound := mul_le_mul_of_nonneg_left (mul_le_mul cm lm lpos (Nat.cast_nonneg _)) (Real.sqrt_nonneg (n:ℝ))
    have s := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add d (input n (mem_Icc.mpr ⟨an,nc⟩)))
    dsimp only [W'];nlinarith only [bound,s]
  have pos' : 0≤W' := add_nonneg wz (mul_nonneg (Nat.cast_nonneg _)
    (Real.log_nonneg (by exact_mod_cast ap.trans_le ac)))
  have abel := PrimeAbel.intervalError _ _ ap ac pos' (fun n hn => side n (mem_Icc.mp hn).1 (mem_Icc.mp hn).2)
  have disc := discrete ξ ap ac
  have left := floorShift ξ ap (Nat.floor_le (Real.exp_pos _).le) (Nat.lt_floor_add_one U)
  have right := floorShift ξ (ap.trans_le ac) (Nat.floor_le (Real.exp_pos _).le) (Nat.lt_floor_add_one V)
  have delta : ‖(harmonic ξ c-harmonic ξ a)-(harmonic ξ V-harmonic ξ U)‖≤1/(c:ℝ)+1/(a:ℝ) := by
    rw [show (harmonic ξ c-harmonic ξ a)-(harmonic ξ V-harmonic ξ U)=
      -(harmonic ξ V-harmonic ξ c)+(harmonic ξ U-harmonic ξ a) by abel]
    apply (norm_add_le _ _).trans
    simpa only [norm_neg] using add_le_add right left
  have s₁ := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add abel disc)
  have s₂ := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add s₁ delta)
  let t := (2*w:ℝ)
  have tp : 0<t := by dsimp only [t];positivity
  have fact := centered ξ b w
  change wave (-ξ*b)*(harmonic ξ V-harmonic ξ U)=(t:ℂ)*(sinc (w*ξ):ℂ) at fact
  rw [normalized ac]
  have deform : wave (-ξ*b)/(t:ℂ)*PrimeAbel.weighted (partialSum (ordinary ξ)) a c-(sinc (w*ξ):ℂ)=
      wave (-ξ*b)*(PrimeAbel.weighted (partialSum (ordinary ξ)) a c-(harmonic ξ V-harmonic ξ U))/(t:ℂ) := by
    apply (eq_div_iff (Complex.ofReal_ne_zero.mpr tp.ne')).mpr
    rw [mul_sub,fact];field_simp [Complex.ofReal_ne_zero.mpr tp.ne']
  rw [deform,norm_div,norm_mul,waveNorm,one_mul,Complex.norm_real,Real.norm_eq_abs,_root_.abs_of_pos tp]
  apply div_le_div_of_nonneg_right _ tp.le
  apply s₂.trans
  rw [show (3:ℝ)/(a:ℝ)=1/(a:ℝ)+1/(a:ℝ)+1/(a:ℝ) by ring]
  linarith only [one_div_nonneg.mpr ax.le]

end PrimeCharacteristic
#print axioms PrimeCharacteristic.normalized
#print axioms PrimeCharacteristic.characteristic
