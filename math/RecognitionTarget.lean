module

public import RecognitionDensity

@[expose] public section

/-! Astra 6.2. Specialization at X=p^2/2, r=1/(8 sqrt p) and
log y=sqrt(log p log log p), with every fixed positive exponent slack. -/
noncomputable section
namespace RecognitionTarget
open Real Filter RecognitionSchedule PrimeIntervalCount
open scoped Classical Topology

def V (s : ℝ) := 2*s-Real.log 2
def Y (s : ℝ) := Real.sqrt (s*Real.log s)
def r (s : ℝ) := Real.exp (-s/2)/8

theorem scalars {s : ℝ} (large : 64≤s) (lg : 1≤Real.log s) (cube : (Real.log s)^3≤s) :
    0<V s ∧ root (V s)≤Y s ∧ Y s≤(root (V s))^2 ∧
    Real.exp (-(V s)/3)≤r s ∧ r s≤1/10 ∧
    ((V s)/(Y s))*Real.log ((V s)/(Y s))≤Y s*(1+2*Real.log 2/Real.log s) := by
  have sp : 0<s := by linarith only [large]
  have zp : 0<Real.log s := by linarith only [lg]
  have l2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have l₂ := Real.log_nonneg (by norm_num : (1:ℝ)≤2)
  have vs : s≤V s := by dsimp only [V];linarith only [large,l2]
  have upper : V s≤2*s := by dsimp only [V];linarith only [l₂]
  have vp := sp.trans_le vs
  have tp : 0<Y s := Real.sqrt_pos.mpr (mul_pos sp zp)
  have t2 : (Y s)^2=s*Real.log s := Real.sq_sqrt (mul_nonneg sp.le zp.le)
  have tsq : s≤(Y s)^2 := by nlinarith only [t2,mul_le_mul_of_nonneg_left lg sp.le]
  have tTwo : 2≤Y s := by
    by_contra h
    have b := pow_lt_pow_left₀ (lt_of_not_ge h) tp.le (by decide : 2≠0)
    norm_num at b;linarith only [b,large,tsq]
  have rv : 0≤root (V s) := Real.rpow_nonneg vp.le _
  have cubeR := rootCube vp.le
  have lo : root (V s)≤Y s := by
    apply (pow_le_pow_iff_left₀ rv tp.le (by decide : 3≠0)).mp
    nlinarith only [cubeR,upper,mul_le_mul tsq tTwo (by norm_num) (sq_nonneg (Y s))]
  have hi : Y s≤(root (V s))^2 := by
    apply (pow_le_pow_iff_left₀ tp.le (sq_nonneg _) (by decide : 6≠0)).mp
    have eq : (Y s)^6=s^3*(Real.log s)^3 := by rw [show (6:ℕ)=2*3 by decide,pow_mul,t2,mul_pow]
    have endp : ((root (V s))^2)^6=(V s)^4 := by calc
      _ = ((root (V s))^3)^4 := by ring
      _ = _ := by rw [cubeR]
    rw [eq,endp]
    calc
      _ ≤ s^3*s := mul_le_mul_of_nonneg_left cube (pow_nonneg sp.le 3)
      _ = s^4 := by ring
      _ ≤ _ := pow_le_pow_left₀ sp.le vs 4
  have lowerRadius : Real.exp (-(V s)/3)≤r s := by
    have l8 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)
    change _≤Real.exp (-s/2)/8
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<8),←Real.exp_log (by norm_num : (0:ℝ)<8),←Real.exp_add,Real.exp_le_exp]
    dsimp only [V];linarith only [large,l8,l2]
  have maxRadius : r s≤1/10 := by
    dsimp only [r];rw [show -s/2= -(s/2) by ring,Real.exp_neg]
    have e := Real.add_one_le_exp (s/2)
    rw [inv_eq_one_div,div_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [large,e]
  have ucap : V s/Y s≤2*s/Y s := div_le_div_of_nonneg_right upper tp.le
  have ulog := Real.log_le_log (div_pos vp tp) ucap
  rw [Real.log_div (mul_pos (by norm_num) sp).ne' tp.ne',Real.log_mul (by norm_num) sp.ne',
    Y,Real.log_sqrt (mul_nonneg sp.le zp.le),Real.log_mul sp.ne' zp.ne'] at ulog
  have cut : Real.log (V s/Y s)≤Real.log s/2+Real.log 2 := by dsimp only [Y];linarith only [ulog,Real.log_nonneg lg]
  have mass := mul_le_mul_of_nonneg_left cut (div_pos vp tp).le
  have right := mul_le_mul_of_nonneg_right ucap (show 0≤Real.log s/2+Real.log 2 by linarith only [lg,l₂])
  have id : (2*s/Y s)*(Real.log s/2+Real.log 2)=Y s*(1+2*Real.log 2/Real.log s) := by
    field_simp [tp.ne',zp.ne'] <;> nlinarith only [t2,congrArg (fun x : ℝ => x*(Real.log s+2*Real.log 2)) t2]
  exact ⟨vp,lo,hi,lowerRadius,maxRadius,mass.trans (right.trans_eq id)⟩

theorem freqEventually : ∀ᶠ s : ℝ in atTop,(Real.log s)^3≤s := by
  have o := (isLittleO_pow_exp_pos_mul_atTop 3 (by norm_num : (0:ℝ)<1)).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [Real.tendsto_log_atTop.eventually o,eventually_ge_atTop (1:ℝ)] with s h s₁
  have sp : 0<s := zero_lt_one.trans_le s₁
  change ‖(Real.log s)^3‖≤1*‖Real.exp (1*Real.log s)‖ at h
  simpa only [one_mul,Real.exp_log sp,Real.norm_eq_abs,_root_.abs_of_nonneg (pow_nonneg (Real.log_nonneg s₁) _),_root_.abs_of_nonneg sp.le] using h

theorem height : Tendsto V atTop atTop := by
  apply tendsto_atTop.mpr
  intro z
  filter_upwards [eventually_ge_atTop ((z+Real.log 2)/2)] with s h
  change z≤2*s-Real.log 2
  linarith only [h]

theorem allInputs (rh : RiemannHypothesis) {eps : ℝ} (ep : 0<eps) :
    ∀ᶠ s : ℝ in atTop,
      Real.exp (3*s/2-(1+eps)*Y s)≤
      ((integers ⌊Real.exp (Y s)⌋₊ (Real.exp (V s)) (r s)).card:ℝ) := by
  let t := min 1 (eps/8)
  have tp : 0<t := lt_min (by norm_num) (by linarith only [ep])
  have t₁ : t≤1 := min_le_left _ _
  have tₑ : t≤eps/8 := min_le_right _ _
  filter_upwards [height.eventually (RecognitionDensity.centred rh tp),freqEventually,
    eventually_ge_atTop (64:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (16/t))] with s count cube large lg
  have l₁ := (le_max_left _ _).trans lg
  have zbig := (le_max_right _ _).trans lg
  obtain ⟨_,low,hi,rad,rad',loss⟩ := scalars large l₁ cube
  have physical := count (Y s) low hi (r s) rad rad'
  apply le_trans _ physical
  have sp : 0<s := by linarith only [large]
  have zp : 0<Real.log s := by linarith only [l₁]
  have ys : 0<Y s := Real.sqrt_pos.mpr (mul_pos sp zp)
  have ls := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have l₁₆ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)
  have scale : 2*Real.log 2/Real.log s≤t := (div_le_iff₀ zp).mpr (by linarith only [(div_le_iff₀ tp).mp zbig,ls])
  have tY : 16≤t*Y s := by
    have zle := Real.log_le_sub_one_of_pos sp
    have t2 : (Y s)^2=s*Real.log s := Real.sq_sqrt (mul_nonneg sp.le zp.le)
    have zz : Real.log s≤Y s := (pow_le_pow_iff_left₀ zp.le ys.le (by decide : 2≠0)).mp
      (by nlinarith only [mul_le_mul_of_nonneg_right (show Real.log s≤s by linarith only [zle]) zp.le,t2])
    linarith only [(div_le_iff₀ tp).mp zbig,mul_le_mul_of_nonneg_left zz tp.le]
  have total := (mul_le_mul_of_nonneg_left loss (show 0≤1+t by linarith)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add_right scale 1) ys.le) (by linarith only [tp]))
  have margin : (1+t)*(1+t)+t≤1+eps := by nlinarith only [mul_nonneg tp.le (sub_nonneg.mpr t₁),tₑ]
  have endp := mul_le_mul_of_nonneg_right margin ys.le
  have id : r s*Real.exp (V s)=Real.exp (3*s/2-Real.log 16) := by
    dsimp only [r,V];rw [Real.exp_sub,Real.exp_log (by norm_num : (0:ℝ)<2)]
    rw [Real.exp_sub,Real.exp_log (by norm_num : (0:ℝ)<16)]
    calc
      _ = (Real.exp (-s/2)*Real.exp (2*s))/16 := by ring
      _ = _ := by rw [←Real.exp_add];congr 2;ring
  rw [id,←Real.exp_add,Real.exp_le_exp]
  nlinarith only [total,tY,l₁₆,endp]

end RecognitionTarget
#print axioms RecognitionTarget.scalars
#print axioms RecognitionTarget.allInputs
