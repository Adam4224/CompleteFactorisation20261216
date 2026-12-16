module

public import PrimeFrequencyWeights
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! Astra 6.2. Real logarithms, integer rounding and the actual character
of the cyclic group in the short-interval argument. -/
noncomputable section
namespace RoundedPrimePhases
open Finset Complex CyclicPrimeWindow PrimeFrequencyWeights
open scoped BigOperators Classical

def wave (t : ℝ) := Complex.exp ((t:ℂ)*I)
theorem waveNorm (t : ℝ) : ‖wave t‖=1 := Complex.norm_exp_ofReal_mul_I t
theorem waveAdd (a b : ℝ) : wave (a+b)=wave a*wave b := by
  simp only [wave,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem absSin (x : ℝ) : |Real.sin x|≤|x| := by
  have pos (t : ℝ) (z : 0≤t) : |Real.sin t|≤t := by
    by_cases top : t≤1
    · rw [_root_.abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi z (top.trans (by linarith only [Real.pi_gt_three])))]
      exact Real.sin_le z
    · exact (Real.abs_sin_le_one _).trans (by linarith)
  by_cases v : 0≤x
  · simpa [_root_.abs_of_nonneg v] using pos x v
  · have m := pos (-x) (by linarith)
    simpa [Real.sin_neg,_root_.abs_of_neg (lt_of_not_ge v)] using m

theorem waveLipschitz (a b : ℝ) : ‖wave a-wave b‖≤|a-b| := by
  have eq : wave a-wave b=wave b*(wave (a-b)-1) := by
    rw [mul_sub,←waveAdd,mul_one];congr 2;ring
  rw [eq,norm_mul,waveNorm,one_mul]
  set x := (a-b)/2
  have twice : a-b=2*x := by dsimp [x];ring
  change ‖Complex.exp (((a-b:ℝ):ℂ)*I)-1‖≤_
  rw [twice,abelian,abs_mul,_root_.abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_left (absSin x) (by norm_num)

def rounded (δ t : ℝ) : ℤ := ⌊t/δ⌋
theorem rounding {δ : ℝ} (dp : 0<δ) (t : ℝ) :
    0≤t-δ*(rounded δ t:ℝ) ∧ t-δ*(rounded δ t:ℝ)<δ := by
  have left := (le_div_iff₀ dp).mp (Int.floor_le (t/δ))
  have right := (div_lt_iff₀ dp).mp (Int.lt_floor_add_one (t/δ))
  unfold rounded;constructor <;> nlinarith only [left,right]
theorem gap {δ : ℝ} (dp : 0<δ) (t ξ : ℝ) :
    ‖wave (ξ*δ*(rounded δ t:ℝ))-wave (ξ*t)‖≤|ξ| *δ := by
  apply (waveLipschitz _ _).trans
  rw [show ξ*δ*(rounded δ t:ℝ)-ξ*t= -(ξ*(t-δ*(rounded δ t:ℝ))) by ring,abs_neg,abs_mul,
    _root_.abs_of_nonneg (rounding dp t).1]
  exact mul_le_mul_of_nonneg_left (rounding dp t).2.le (_root_.abs_nonneg _)

theorem charInt (M : ℕ+) (q : ℤ) :
    char M (q:G M)=wave (2*Real.pi*(q:ℝ)/(M:ℕ)) := by
  have one : char M (1:G M)=Complex.exp (2*(Real.pi:ℂ)*I/(M:ℕ)) := by
    simpa only [char,Nat.cast_one,pow_one] using AddChar.zmodChar_apply'
      (n := M) (Complex.isPrimitiveRoot_exp (M:ℕ) M.pos.ne').pow_eq_one 1
  have shift := (char M).map_zsmul_eq_zpow q (1:G M)
  rw [zsmul_eq_mul,mul_one,one,←Complex.exp_int_mul] at shift
  apply shift.trans;unfold wave;congr 1;push_cast;ring

def frequency (q : ℤ) (L : ℝ) := 2*Real.pi*q/L
def stride (M : ℕ+) (L : ℝ) := L/(M:ℕ)
theorem characterRounded (M : ℕ+) {L : ℝ} (lp : 0<L) (q k : ℤ) :
    char M ((q:G M)*(k:G M))=wave (frequency q L*stride M L*(k:ℝ)) := by
  rw [←Int.cast_mul,charInt]
  unfold frequency stride;congr 1;push_cast;field_simp [lp.ne']

variable {ι : Type*} [Fintype ι]
theorem sumRounding (M : ℕ+) {L : ℝ} (lp : 0<L) (w t : ι→ℝ) (nz : ∀i,0≤w i) (q : ℤ) :
    let δ := stride M L
    let ξ := frequency q L
    let n := fun i => (rounded δ (t i):G M)
    ‖CyclicPrimeWindow.spectrum w n (q:G M)-(∑i,(w i:ℂ)*wave (ξ*t i))‖≤(|ξ| *δ)*(∑i,w i) := by
  intro δ ξ n
  have dp : 0<δ := div_pos lp (Nat.cast_pos.mpr M.pos)
  unfold CyclicPrimeWindow.spectrum
  rw [←sum_sub_distrib,mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum;intro i _
  rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,_root_.abs_of_nonneg (nz i)]
  dsimp only [n];rw [characterRounded M lp]
  simpa only [mul_comm (w i)] using mul_le_mul_of_nonneg_left (gap dp (t i) ξ) (nz i)

end RoundedPrimePhases
#print axioms RoundedPrimePhases.charInt
#print axioms RoundedPrimePhases.sumRounding
