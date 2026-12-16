module

public import RecognitionIntervals

@[expose] public section

/-! Astra 6.2. Loss from the actual factorial, weights and polynomial prefactor,
uniform in the recognition smoothness envelope. -/
noncomputable section
namespace RecognitionEntropy
open Real Filter RecognitionSchedule RecognitionReady RecognitionIntervals
open scoped Topology Classical

theorem logScale {V Y : ℝ} (vp : 0<V) (r₁ : 1≤root V) (yl : root V≤Y) (yu : Y≤(root V)^2) :
    let u := V/Y
    1≤u ∧ root V≤u ∧ Real.log V≤3*Real.log u := by
  intro u
  have rp : 0<root V := zero_lt_one.trans_le r₁
  have yp : 0<Y := rp.trans_le yl
  have ru : root V≤u := (le_div_iff₀ yp).mpr (by nlinarith only [mul_le_mul_of_nonneg_left yu rp.le,rootCube vp.le])
  have l := Real.log_le_log rp ru
  rw [root,Real.log_rpow vp] at l
  exact ⟨r₁.trans ru,ru,by linarith only [l]⟩

theorem loglog (t : ℝ) (tp : 0<t) :
    ∀ᶠ V : ℝ in atTop,Real.log (1+Real.log V)≤t*(Real.log V)/3 ∧
      16/t≤root V ∧ 8/t≤Real.log V ∧ 8192≤Real.log V := by
  have o := Real.isLittleO_log_id_atTop.bound (show 0<t/6 by linarith)
  filter_upwards [Real.tendsto_log_atTop.eventually o,Real.tendsto_log_atTop.eventually_ge_atTop (8/t),
    rootEventually.eventually_ge_atTop (16/t),Real.tendsto_log_atTop.eventually_ge_atTop 8192] with V ll omega size lg
  let z := Real.log V
  have z₁ : 1≤z := by dsimp [z];linarith only [lg]
  have zp : 0<z := zero_lt_one.trans_le z₁
  have lp := Real.log_nonneg z₁
  change ‖Real.log z‖≤t/6*‖z‖ at ll
  rw [Real.norm_eq_abs,_root_.abs_of_nonneg lp,Real.norm_eq_abs,_root_.abs_of_nonneg zp.le] at ll
  have tl : 8≤z*t := (div_le_iff₀ tp).mp omega
  have u := Real.log_le_log (by linarith only [zp] : 0<1+z) (show 1+z≤2*z by linarith)
  rw [Real.log_mul (by norm_num) zp.ne'] at u
  exact ⟨by change Real.log (1+z)≤t*z/3; nlinarith only [u,ll,tl,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)],size,omega,lg⟩

theorem countLength {V Y t : ℝ} (vp : 0<V) (yp : 0<Y) (tp : 0<t) (ts : t≤1)
    (tlog : 8/t≤Real.log V) (tu : 16≤t*(V/Y))
    (bound : (length V Y:ℝ)≤V/((1-2*omega V)*Y)+2) :
    (length V Y:ℝ)≤(1+t)*(V/Y) := by
  have tl := (div_le_iff₀ tp).mp tlog
  have lpos : 0<Real.log V := (div_pos (by norm_num) tp).trans_le tlog
  have oms : 2*omega V≤t/4 := by
    dsimp only [omega];rw [mul_one_div,div_le_iff₀ lpos];nlinarith only [tl]
  have oz : 0≤2*omega V := by dsimp only [omega];positivity
  have half : 2*omega V≤1/2 := by linarith only [oms,ts]
  have dp : 0<1-2*omega V := by linarith
  have inv : 1/(1-2*omega V)≤1+2*(2*omega V) := by
    apply (div_le_iff₀ dp).mpr
    nlinarith only [mul_nonneg oz (show 0≤1-2*(2*omega V) by linarith only [half])]
  have vY : 0≤V/Y := (div_pos vp yp).le
  have m := mul_le_mul_of_nonneg_right (inv.trans (show 1+2*(2*omega V)≤1+t/2 by linarith only [oms])) vY
  have eq : (1/(1-2*omega V))*(V/Y)=V/((1-2*omega V)*Y) := by field_simp [dp.ne',yp.ne']
  rw [eq] at m
  linarith only [bound,m,tu]

theorem loss {V Y t : ℝ} (vp : 0<V) (yp : 0<Y) (tp : 0<t) (ts : t≤1)
    (lz : 8192≤Real.log V) (lvu : Real.log V≤3*Real.log (V/Y))
    (tu : 16≤t*(V/Y)) (ll : Real.log (1+Real.log V)≤t*Real.log V/3)
    (bnd : (length V Y:ℝ)≤(1+t)*(V/Y)) (two : 2≤length V Y)
    (upper : centre V Y+width V Y≤Y) (eps : ℝ) (te : 6*t≤eps) :
    (8192*V)*Real.exp 1*factor V Y≤Real.exp ((1+eps)*(V/Y)*Real.log (V/Y)) := by
  let u := V/Y
  let k := length V Y
  let W := (centre V Y+width V Y)/(2*width V Y)
  have up : 0<u := div_pos vp yp
  have logV : 0<Real.log V := by linarith only [lz]
  have logU : 1≤Real.log u := by dsimp only [u];linarith only [lz,lvu]
  have kp : 0<(k:ℝ) := Nat.cast_pos.mpr (by omega)
  have wf : 0<width V Y := mul_pos (one_div_pos.mpr logV) yp
  have bpos : 0<centre V Y := div_pos vp kp
  have wz : 0<W := div_pos (add_pos bpos wf) (by positivity)
  have price : W≤1+Real.log V := by
    have id : (2*width V Y)*Real.log V=2*Y := by dsimp only [width,omega];field_simp [logV.ne']
    apply (div_le_iff₀ (by positivity : 0<2*width V Y)).mpr
    linarith only [upper,id,wf,yp]
  have lprice := (Real.log_le_log wz price).trans (ll.trans
    (show t*Real.log V/3≤t*Real.log u by linarith only [mul_le_mul_of_nonneg_left lvu tp.le]))
  have lt := Real.log_le_sub_one_of_pos (by linarith only [tp] : 0<1+t)
  have lk := Real.log_le_log kp bnd
  rw [Real.log_mul (by linarith only [tp] : 0<1+t).ne' up.ne'] at lk
  have term : Real.log (k:ℝ)+Real.log W≤(1+2*t)*Real.log u := by
    nlinarith only [lprice,lk,lt,mul_nonneg tp.le (sub_nonneg.mpr logU)]
  have v := (mul_le_mul_of_nonneg_left term kp.le).trans
    (mul_le_mul_of_nonneg_right bnd (by nlinarith only [tp,logU,mul_nonneg tp.le (show 0≤Real.log u by linarith only [logU])] : 0≤(1+2*t)*Real.log u))
  have kfact : (k.factorial:ℝ)≤(k:ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
  have z : 0<8192*V := by positivity
  have lhead : Real.log (8192*V)+1≤t*u*Real.log u := by
    rw [Real.log_mul (by norm_num) vp.ne']
    have tbase := mul_le_mul_of_nonneg_right tu (by linarith only [logU] : 0≤Real.log u)
    dsimp only [u] at tbase ⊢
    linarith only [tbase,lvu,lz,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8192)]
  have max : t+(1+t)*(1+2*t)≤1+eps := by nlinarith only [mul_nonneg tp.le (sub_nonneg.mpr ts),te]
  have mulsum := mul_le_mul_of_nonneg_right max (mul_nonneg up.le (by linarith only [logU] : 0≤Real.log u))
  have total : Real.log (8192*V)+1+(k:ℝ)*(Real.log (k:ℝ)+Real.log W)≤(1+eps)*u*Real.log u := by
    nlinarith only [lhead,v,mulsum]
  have pr : (k:ℝ)^k*W^k=Real.exp ((k:ℝ)*(Real.log (k:ℝ)+Real.log W)) := by
    rw [mul_add,Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log kp,Real.exp_log wz]
  have ef : factor V Y≤Real.exp ((k:ℝ)*(Real.log (k:ℝ)+Real.log W)) :=
    (mul_le_mul_of_nonneg_right kfact (pow_nonneg wz.le k)).trans_eq pr
  apply (mul_le_mul_of_nonneg_left ef (show 0≤8192*V*Real.exp 1 by positivity)).trans
  rw [←Real.exp_log z,←Real.exp_add,←Real.exp_add]
  exact Real.exp_le_exp.mpr total

theorem eventualLoss {eps : ℝ} (ep : 0<eps) :
    ∀ᶠ V : ℝ in atTop,∀Y : ℝ,root V≤Y → Y≤(root V)^2 →
      (8192*V)*Real.exp 1*factor V Y≤Real.exp ((1+eps)*(V/Y)*Real.log (V/Y)) := by
  let t := min 1 (eps/8)
  have tp : 0<t := lt_min (by norm_num) (by linarith only [ep])
  have ts : t≤1 := min_le_left _ _
  have te : 6*t≤eps := by have h : t≤eps/8 := min_le_right _ _;linarith only [h,tp]
  filter_upwards [eventuallySetup,loglog t tp] with V base lim
  intro Y yl yu
  obtain ⟨v₁,logLarge,r₀,lr⟩ := base
  obtain ⟨ll,rlo,tlog,lz⟩ := lim
  have vp : 0<V := by linarith only [v₁]
  have yp : 0<Y := by linarith only [r₀,yl]
  obtain ⟨_,ru,lvu⟩ := logScale vp (by linarith only [r₀]) yl yu
  have tu : 16≤t*(V/Y) := by linarith only [(div_le_iff₀ tp).mp rlo,mul_le_mul_of_nonneg_left ru tp.le]
  obtain ⟨_,two,_,_,_,_,_,_,upper,bound⟩ := setup v₁ logLarge r₀ lr yl yu
  exact loss vp yp tp ts lz lvu tu ll (countLength vp yp tp ts tlog tu bound) two upper eps te

end RecognitionEntropy
#print axioms RecognitionEntropy.eventualLoss
