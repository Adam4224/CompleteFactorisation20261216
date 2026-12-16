module

public import CyclicPrimeWindow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Field.GeomSum

@[expose] public section

/-! Astra 6.2. The squared Fourier transform of an actual interval of
residues, with the high-frequency inverse-square bound on both sides. -/
noncomputable section
namespace PrimeFrequencyWeights
open Finset CyclicPrimeWindow Complex
open scoped Classical BigOperators

def block (M : ℕ+) (m : ℕ) : Finset (G M) := (range m).image (fun a : ℕ => (a:G M))
theorem blockInj {M : ℕ+} {m : ℕ} (hm : m≤(M:ℕ)) : Set.InjOn (fun a : ℕ => (a:G M)) (range m) := by
  intro x hx y hy eq
  have xx := ZMod.val_natCast_of_lt (lt_of_lt_of_le (mem_range.mp hx) hm)
  have yy := ZMod.val_natCast_of_lt (lt_of_lt_of_le (mem_range.mp hy) hm)
  simpa only [xx,yy] using congrArg ZMod.val eq

theorem blockCard {M : ℕ+} {m : ℕ} (hm : m≤(M:ℕ)) : (block M m).card=m :=
  (card_image_of_injOn (blockInj hm)).trans (card_range m)

theorem series {M : ℕ+} {m : ℕ} (hm : m≤(M:ℕ)) (j : G M) :
    (∑a∈block M m,char M (j*a))=∑a∈range m,(char M j)^a := by
  rw [block,sum_image (blockInj hm)]
  apply sum_congr rfl;intro a _
  rw [←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_comm j]

theorem abelian (x : ℝ) : ‖Complex.exp (((2*x:ℝ):ℂ)*I)-1‖=2*|Real.sin x| := by
  let z : ℂ := (x:ℂ)*I
  have pair : Complex.exp z-Complex.exp (-z)=2*(Real.sin x:ℂ)*I := by
    have e₁ := Complex.exp_mul_I (x:ℂ)
    have e₂ := Complex.exp_mul_I (-(x:ℂ))
    rw [neg_mul] at e₂
    dsimp only [z]
    rw [e₁,e₂,Complex.cos_neg,Complex.sin_neg,Complex.ofReal_sin];ring
  have eq : Complex.exp (((2*x:ℝ):ℂ)*I)-1=Complex.exp z*(2*(Real.sin x:ℂ)*I) := by
    rw [←pair,mul_sub,←Complex.exp_add,←Complex.exp_add,add_neg_cancel,Complex.exp_zero]
    push_cast;dsimp [z];congr 2;ring
  rw [eq,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,norm_mul,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,Complex.norm_I,mul_one];norm_num

def distance {M : ℕ+} (j : G M) := min j.val ((M:ℕ)-j.val)

theorem angle {M : ℕ+} (j : G M) :
    4*(distance j:ℝ)/(M:ℕ)≤‖char M j-1‖ := by
  let m : ℝ := (M:ℕ)
  let a : ℝ := j.val
  let θ := Real.pi*a/m
  have mp : 0<m := Nat.cast_pos.mpr M.pos
  have ap : 0≤a := Nat.cast_nonneg _
  have am : a≤m := by dsimp only [a,m];exact_mod_cast (ZMod.val_lt j).le
  have eval : char M j=Complex.exp (((2*θ:ℝ):ℂ)*I) := by
    unfold char
    rw [AddChar.zmodChar_apply,←Complex.exp_nat_mul]
    congr 1
    dsimp only [θ,a,m];push_cast;ring
  rw [eval,abelian]
  have pp := Real.pi_pos
  have tt : 0≤θ := div_nonneg (mul_nonneg pp.le ap) mp.le
  have top : θ≤Real.pi := by
    apply (div_le_iff₀ mp).mpr;exact mul_le_mul_of_nonneg_left am pp.le
  rw [_root_.abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi tt top)]
  have lo : (distance j:ℝ)≤a := by dsimp only [a,distance];exact_mod_cast min_le_left j.val ((M:ℕ)-j.val)
  have hi : (distance j:ℝ)≤m-a := by
    dsimp only [m,a];rw [←Nat.cast_sub (ZMod.val_lt j).le];exact_mod_cast min_le_right j.val ((M:ℕ)-j.val)
  by_cases first : θ≤Real.pi/2
  · have x := Real.mul_le_sin tt first
    have coeff : 2/Real.pi*θ=2*a/m := by dsimp [θ]; field_simp <;> ring
    rw [coeff] at x
    apply (div_le_iff₀ mp).mpr
    linarith only [lo,(div_le_iff₀ mp).mp x]
  · have x := Real.mul_le_sin (sub_nonneg.mpr top) (by linarith only [first] : Real.pi-θ≤Real.pi/2)
    rw [Real.sin_pi_sub] at x
    have coeff : 2/Real.pi*(Real.pi-θ)=2*(m-a)/m := by dsimp [θ]; field_simp <;> ring
    rw [coeff] at x
    apply (div_le_iff₀ mp).mpr
    linarith only [hi,(div_le_iff₀ mp).mp x]

theorem inverseSquare {M : ℕ+} {m : ℕ} (mp : 0<m) (hm : m≤(M:ℕ)) (j : G M) (dp : 0<distance j) :
    coefficient (block M m) j≤(M:ℕ)/(4*(m:ℝ)*(distance j:ℝ)^2) := by
  let s := ∑a∈block M m,char M (j*a)
  have eq : ‖s‖*‖char M j-1‖=‖(char M j)^m-1‖ := by
    rw [←norm_mul,show s=∑a∈range m,(char M j)^a from series hm j,geom_sum_mul]
  have top : ‖(char M j)^m-1‖≤2 := (norm_sub_le _ _).trans_eq (by rw [norm_pow,normChar,one_pow,norm_one];norm_num)
  have mpos : (0:ℝ)<(M:ℕ) := Nat.cast_pos.mpr M.pos
  have dpos : (0:ℝ)<distance j := Nat.cast_pos.mpr dp
  have bound := (mul_le_mul_of_nonneg_left (angle j) (norm_nonneg s)).trans (eq.le.trans top)
  have b : ‖s‖≤(M:ℕ)/(2*(distance j:ℝ)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have y := (div_le_iff₀ mpos).mp (by simpa only [←mul_div_assoc] using bound)
    linarith only [y]
  have sq := pow_le_pow_left₀ (norm_nonneg _) b 2
  unfold coefficient
  rw [blockCard hm]
  apply (div_le_div_of_nonneg_right sq (show 0≤(m:ℝ)*(M:ℕ) by positivity)).trans_eq
  have mm : (m:ℝ)≠0 := (Nat.cast_pos.mpr mp).ne'
  field_simp [dpos.ne',mpos.ne',mm] <;> ring

end PrimeFrequencyWeights
#print axioms PrimeFrequencyWeights.series
#print axioms PrimeFrequencyWeights.angle
#print axioms PrimeFrequencyWeights.inverseSquare
