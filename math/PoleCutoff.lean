module

public import PerronPole

@[expose] public section

/-! Astra 6.2. Uniform principal-term error at the two consecutive
integer endpoints, including arbitrarily large continuous twists. -/
noncomputable section
namespace PoleCutoff
open Complex MeasureTheory Set Filter PerronPole PerronKernel
open scoped Classical

theorem cappedCont (c : ℂ) (a : ℝ) : Continuous (capped c a) := by unfold capped;fun_prop

theorem cut {a : ℝ} (az : 0≤a) {F : ℝ→ℂ} (cont : Continuous F) (vanish : ∀u,a<u → F u=0) :
    IntegrableOn F (Ioi 0) ∧ (∫u in Ioi 0,F u)=∫u in (0:ℝ)..a,F u := by
  have h := (intervalIntegrable_iff_integrableOn_Ioc_of_le az).mp (cont.intervalIntegrable (μ:=volume) 0 a)
  have end_ : EqOn F (fun _ => 0) (Ioi a) := fun u hu => vanish u hu
  have zeroInt : IntegrableOn (fun _ : ℝ => (0 : ℂ)) (Ioi a) := integrableOn_zero
  have ez := zeroInt.congr_fun end_.symm measurableSet_Ioi
  have dj : Disjoint (Ioc 0 a) (Ioi a) := Set.disjoint_left.mpr (fun _ hu hv => (not_lt_of_ge hu.2) hv)
  rw [←Ioc_union_Ioi_eq_Ioi az]
  constructor
  · exact h.union ez
  · rw [setIntegral_union dj measurableSet_Ioi h ez,setIntegral_congr_fun measurableSet_Ioi end_,integral_zero,add_zero,intervalIntegral.integral_of_le az]

theorem error {c : ℂ} (cr : c.re=1) {n : ℕ} (np : 0<n) :
    let a := Real.log ((n+1:ℕ):ℝ)
    let b := Real.log (n:ℝ)
    let h := a-b
    ‖(∫v,edge c a v-edge c b v)-(Complex.exp (c*(b:ℂ))/c)*(h:ℂ)‖≤3*h := by
  intro a b h
  have nx : 0<(n:ℝ) := Nat.cast_pos.mpr np
  have n₁ : 1≤(n:ℝ) := by exact_mod_cast np
  have qp : 0<((n+1:ℕ):ℝ) := by positivity
  have b₀ : 0≤b := Real.log_nonneg n₁
  have hp : 0<h := (one_div_pos.mpr qp).trans_le (SmoothPrefixTransfer.incLower np)
  have ab : b≤a := (sub_pos.mp hp).le
  have a₀ := b₀.trans ab
  have cc : c≠0 := PerronRamp.nonzero (by rw [cr];norm_num)
  have cn : 1≤‖c‖ := by simpa only [cr,_root_.abs_one] using Complex.abs_re_le_norm c
  let F := fun u => capped c a u-capped c b u
  have cont : Continuous F := (cappedCont c a).sub (cappedCont c b)
  have capInt (z : ℝ) (zz : 0≤z) := cut zz (cappedCont c z) (fun u hu => by simp [capped,max_eq_right (sub_nonpos.mpr hu.le)])
  have all := (cut a₀ cont (fun u hu => by simp [F,capped,max_eq_right (sub_nonpos.mpr hu.le),max_eq_right (sub_nonpos.mpr (ab.trans hu.le))])).2
  have value : (∫v,edge c a v-edge c b v)=(∫u in (0:ℝ)..b,F u)+(∫u in b..a,F u) := by
    rw [integral_sub (poleIntegrable cr a) (poleIntegrable cr b),poleIdentity cr,poleIdentity cr,
      ←integral_sub (capInt a a₀).1 (capInt b b₀).1]
    exact all.trans (intervalIntegral.integral_add_adjacent_intervals (cont.intervalIntegrable (μ:=volume) 0 b) (cont.intervalIntegrable b a)).symm
  have first (u : ℝ) (hu : u≤b) : F u=Complex.exp (c*(u:ℂ))*(h:ℂ) := by
    dsimp only [F,capped,h];rw [max_eq_left (sub_nonneg.mpr (hu.trans ab)),max_eq_left (sub_nonneg.mpr hu)]
    push_cast;ring
  have expInt : (∫u in (0:ℝ)..b,Complex.exp (c*(u:ℂ)))=(Complex.exp (c*(b:ℂ))-1)/c := by
    let H := fun u : ℝ => Complex.exp (c*(u:ℂ))/c
    have der (u : ℝ) : HasDerivAt H (Complex.exp (c*(u:ℂ))) u := by
      apply (((((hasDerivAt_id u).ofReal_comp.const_mul c).cexp).div_const c)).congr_deriv
      field_simp [cc] <;> simp
    have co : Continuous (fun u : ℝ => Complex.exp (c*(u:ℂ))) := by fun_prop
    have i := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => der u) (co.intervalIntegrable (μ:=volume) 0 b)
    rw [i];dsimp [H];simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,sub_div]
  have init : (∫u in (0:ℝ)..b,F u)=((Complex.exp (c*(b:ℂ))-1)/c)*(h:ℂ) := by
    rw [intervalIntegral.integral_of_le b₀,setIntegral_congr_fun measurableSet_Ioc (fun u hu => first u hu.2),
      integral_mul_const,←intervalIntegral.integral_of_le b₀,expInt]
  have tail : ‖∫u in b..a,F u‖≤(Real.exp a*h)*h := by
    have bound := intervalIntegral.norm_integral_le_of_norm_le_const (a:=b) (b:=a) (C:=Real.exp a*h) (f:=F) (by
      intro u hu;rw [uIoc_of_le ab] at hu
      dsimp only [F,capped]
      rw [max_eq_right (sub_nonpos.mpr hu.1.le),max_eq_left (sub_nonneg.mpr hu.2),Complex.ofReal_zero,mul_zero,sub_zero,
        norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        mul_zero,sub_zero,cr,one_mul,Complex.norm_real,Real.norm_eq_abs,_root_.abs_of_nonneg (sub_nonneg.mpr hu.2)]
      exact mul_le_mul (Real.exp_le_exp.mpr hu.2) (by dsimp only [h];linarith only [hu.1]) (sub_nonneg.mpr hu.2) (Real.exp_pos _).le)
    simpa only [←show h = a-b from rfl, _root_.abs_of_nonneg hp.le] using bound
  have nh : Real.exp a*h≤2 := by
    have z := Real.log_le_sub_one_of_pos (div_pos qp nx)
    rw [Real.log_div qp.ne' nx.ne'] at z
    change h≤((n+1:ℕ):ℝ)/(n:ℝ)-1 at z
    have small : h≤1/(n:ℝ) := z.trans_eq (by push_cast;field_simp <;> ring)
    have big := mul_le_mul_of_nonneg_left small qp.le
    change Real.exp (Real.log ((n+1:ℕ):ℝ))*h≤2;rw [Real.exp_log qp]
    apply big.trans;rw [mul_one_div,div_le_iff₀ nx];push_cast;linarith only [n₁]
  rw [value,init,show (Complex.exp (c*(b:ℂ))-1)/c*(h:ℂ)+(∫u in b..a,F u)-Complex.exp (c*(b:ℂ))/c*(h:ℂ)=
    (∫u in b..a,F u)-(h:ℂ)/c by ring]
  apply (norm_sub_le _ _).trans
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,_root_.abs_of_nonneg hp.le]
  exact (add_le_add (tail.trans (mul_le_mul_of_nonneg_right nh hp.le)) (div_le_self hp.le cn)).trans_eq (by ring)

end PoleCutoff
#print axioms PoleCutoff.error
