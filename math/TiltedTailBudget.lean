module

public import TiltedIntegral
public import TiltedCentralScale

@[expose] public section

/-! Astra 6.2. Explicit bounds on the integrated low, intermediate and high
frequency errors relative to the central Gaussian. -/
noncomputable section
namespace TiltedTailBudget
open Real TiltedFourier

theorem sqrtRatio {K x : ℝ} (kz : 0≤K) (xp : 0<x) :
    Real.sqrt (K/x^2)=Real.sqrt K/x := by rw [Real.sqrt_div kz,Real.sqrt_sq xp.le]

theorem prefactor {s : ℝ} (sp : 0<s) :
    Real.sqrt (Real.pi/(s^2/2))=Real.sqrt (2*Real.pi)/s := by
  rw [show Real.pi/(s^2/2)=(2*Real.pi)/s^2 by ring,sqrtRatio (by positivity) sp]

theorem prefTail {s : ℝ} (sp : 0<s) :
    Real.sqrt (Real.pi/((s^2/2)/2))≤4/s := by
  rw [show Real.pi/((s^2/2)/2)=(4*Real.pi)/s^2 by ring,sqrtRatio (by positivity) sp]
  apply div_le_div_of_nonneg_right _ sp.le
  exact (Real.sqrt_le_left (by norm_num : (0:ℝ)≤4)).mpr (by nlinarith only [Real.pi_le_four])

theorem prefInner {s : ℝ} (sp : 0<s) :
    Real.sqrt (Real.pi/((s^2/(8*Real.pi^2))/2))≤32/s := by
  rw [show Real.pi/((s^2/(8*Real.pi^2))/2)=(16*Real.pi^3)/s^2 by field_simp [Real.pi_ne_zero,sp.ne'] <;> ring,
    sqrtRatio (by positivity) sp]
  apply div_le_div_of_nonneg_right _ sp.le
  exact (Real.sqrt_le_left (by norm_num : (0:ℝ)≤32)).mpr
    (by nlinarith only [pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four 3])

theorem innerExp {u L s : ℝ} (up : 0<u) (sp : 0<s) (large : 256≤L) (logu : Real.log u≤L) :
    Real.exp (-(s^2/(8*Real.pi^2))*(L/s)^2/2)≤1/u ∧
    Real.exp (-(s^2/2)*(L/s)^2/2)≤1/u := by
  have lz : 0≤L := by linarith only [large]
  have p2 := pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four 2
  have low : L≤L^2/(16*Real.pi^2) := by
    apply (le_div_iff₀ (by positivity : 0<16*Real.pi^2)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right p2 lz,mul_le_mul_of_nonneg_right large lz]
  have low' : L≤L^2/4 := by nlinarith only [mul_le_mul_of_nonneg_right large lz,lz]
  rw [show -(s^2/(8*Real.pi^2))*(L/s)^2/2= -(L^2/(16*Real.pi^2)) by field_simp [sp.ne',Real.pi_ne_zero] <;> ring,
    show -(s^2/2)*(L/s)^2/2= -(L^2/4) by field_simp [sp.ne'] <;> ring,
    show 1/u=Real.exp (-Real.log u) by rw [Real.exp_neg,Real.exp_log up,one_div]]
  exact ⟨Real.exp_le_exp.mpr (neg_le_neg (logu.trans low)),Real.exp_le_exp.mpr (neg_le_neg (logu.trans low'))⟩

theorem major {u s a h M : ℝ} (up : 0<u) (sp : 0<s) (hp : 0<h) (ap : 32≤a)
    (scale : u*s≤Real.exp a) (height : Real.exp (-a/4)≤h) (middle : M≤Real.exp (-2*a)) :
    2*Real.exp a*M≤2/(u*s) ∧
    Real.exp (-(h^2/2)*(Real.exp a)^2/2)*Real.sqrt (Real.pi/((h^2/2)/2))≤4/(u*s) := by
  have inv : Real.exp (-a)≤1/(u*s) := by
    rw [Real.exp_neg,inv_eq_one_div];exact one_div_le_one_div_of_le (mul_pos up sp) scale
  have product : Real.exp a*Real.exp (-2*a)=Real.exp (-a) := by rw [←Real.exp_add];congr 1;ring
  constructor
  · have b := mul_le_mul_of_nonneg_left middle (Real.exp_pos a).le
    rw [product] at b
    linarith only [b,inv,show 2/(u*s)=2*(1/(u*s)) by ring]
  have H := mul_le_mul_of_nonneg_right height (Real.exp_pos a).le
  rw [←Real.exp_add,show -a/4+a=3*a/4 by ring] at H
  have base : 1+3*a/4≤h*Real.exp a := (by linarith only [Real.add_one_le_exp (3*a/4)] : 1+3*a/4≤Real.exp (3*a/4)).trans H
  have sq := pow_le_pow_left₀ (by linarith only [ap] : 0≤1+3*a/4) base 2
  rw [mul_pow h] at sq
  have a2 := mul_le_mul_of_nonneg_right ap (show 0≤a by linarith only [ap])
  have decay := Real.exp_le_exp.mpr (by nlinarith only [sq,a2,ap] : -(h^2/2)*(Real.exp a)^2/2≤ -2*a)
  have hInv : 1/h≤Real.exp (a/4) := by
    have i := one_div_le_one_div_of_le (Real.exp_pos _) height
    simpa only [one_div,←Real.exp_neg,show -(-a/4)=a/4 by ring] using i
  have cost := mul_le_mul decay (prefTail hp) (Real.sqrt_nonneg _) (Real.exp_pos _).le
  have hCap := mul_le_mul_of_nonneg_left hInv (Real.exp_pos (-2*a)).le
  rw [←Real.exp_add] at hCap
  have smaller := (Real.exp_le_exp.mpr (by linarith only [ap] : -2*a+a/4≤ -a)).trans inv
  nlinarith only [cost,hCap,smaller,show Real.exp (-2*a)*(4/h)=4*(Real.exp (-2*a)*(1/h)) by ring,
    show 4/(u*s)=4*(1/(u*s)) by ring]

theorem total {u s L h a M E : ℝ} (up : 0<u) (sp : 0<s) (hp : 0<h) (large : 256≤L)
    (logu : Real.log u≤L) (ap : 32≤a) (scale : u*s≤Real.exp a) (height : Real.exp (-a/4)≤h)
    (middle : M≤Real.exp (-2*a)) :
    let A := s^2/2
    let c := s^2/(8*Real.pi^2)
    let W := L/s
    let T := Real.exp a
    E*Real.sqrt (Real.pi/A)+Real.exp (-c*W^2/2)*Real.sqrt (Real.pi/(c/2))+
      2*T*M+Real.exp (-(h^2/2)*T^2/2)*Real.sqrt (Real.pi/((h^2/2)/2))+
      Real.exp (-A*W^2/2)*Real.sqrt (Real.pi/(A/2))≤
      Real.sqrt (Real.pi/A)*(E+42/u) := by
  intro A c W T
  have low := innerExp up sp large logu
  have l := mul_le_mul low.1 (prefInner sp) (Real.sqrt_nonneg _) (one_div_nonneg.mpr up.le)
  have r := mul_le_mul low.2 (prefTail sp) (Real.sqrt_nonneg _) (one_div_nonneg.mpr up.le)
  obtain ⟨mid,high⟩ := major up sp hp ap scale height middle
  have pref := prefactor sp
  change Real.sqrt (Real.pi/A)=_ at pref
  have root : 1≤Real.sqrt (2*Real.pi) := (Real.le_sqrt (by norm_num) (by positivity)).mpr
    (by linarith only [Real.pi_gt_three] : (1:ℝ)^2≤2*Real.pi)
  have price := mul_le_mul_of_nonneg_right root (show 0≤42/(u*s) by positivity)
  have ec : E*Real.sqrt (Real.pi/A)+42/(u*s)≤Real.sqrt (Real.pi/A)*(E+42/u) := by
    rw [pref];have id : Real.sqrt (2*Real.pi)/s*(42/u)=Real.sqrt (2*Real.pi)*(42/(u*s)) := by ring
    rw [mul_add,id];linarith only [price,mul_comm E (Real.sqrt (2*Real.pi)/s)]
  apply le_trans _ ec
  change Real.exp (-c*W^2/2)*Real.sqrt (Real.pi/(c/2))≤_ at l
  change Real.exp (-A*W^2/2)*Real.sqrt (Real.pi/(A/2))≤_ at r
  change 2*T*M≤_ at mid
  change Real.exp (-(h^2/2)*T^2/2)*Real.sqrt (Real.pi/((h^2/2)/2))≤_ at high
  have pl : 1/u*(32/s)=32/(u*s) := by ring
  have pr : 1/u*(4/s)=4/(u*s) := by ring
  rw [pl] at l;rw [pr] at r
  linarith only [l,r,mid,high,show 32/(u*s)+4/(u*s)+2/(u*s)+4/(u*s)=42/(u*s) by ring]

end TiltedTailBudget
#print axioms TiltedTailBudget.total
