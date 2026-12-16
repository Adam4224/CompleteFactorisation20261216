module

public import MangoldtPerron
public import PerronStrip
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! Astra 6.2. The principal pole on the right Perron line is the
Mellin transform of ordinary interval length. The Fubini interchange
uses the original integrable two-dimensional envelope. -/
noncomputable section
namespace PerronPole
open Complex MeasureTheory Set Filter PerronRamp SmoothPerron
open scoped Topology Classical

theorem decInt {c : ℂ} (cp : 0<c.re) : IntegrableOn (decay c) (Ioi 0) := by
  have h : IntegrableOn (fun x : ℝ => Real.exp (-c.re*x)) (Ioi 0) := by
    simpa only [Real.rpow_zero,Real.rpow_one,one_mul] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (p:=1) (s:=0) (by norm_num) (by norm_num) cp
  have cont : Continuous (decay c) := by unfold decay;fun_prop
  exact h.mono' cont.aestronglyMeasurable (Filter.Eventually.of_forall (fun x => (normDecay c x).le))

theorem decValue {c : ℂ} (cp : 0<c.re) : (∫u in Ioi 0,decay c u)=c⁻¹ := by
  let f := fun u => decay c u/(-c)
  have deriv (u : ℝ) : HasDerivAt f (decay c u) u := by
    let base := (((hasDerivAt_id u).ofReal_comp.const_mul (-c)).cexp).div_const (-c)
    apply base.congr_deriv
    dsimp [decay];field_simp [nonzero cp]
  have lim := ((limits cp).1.div_const (-c))
  have val := integral_Ioi_of_hasDerivAt_of_tendsto' (a:=0) (fun x _ => deriv x) (decInt cp)
    (show Tendsto f atTop (𝓝 0) by simpa only [zero_div,f] using lim)
  simpa [f,decay,inv_neg] using val

theorem kernelCont (a : ℝ) : Continuous (kernel 2 a) := by
  have sc : Continuous (PerronRamp.slope 2) := by unfold PerronRamp.slope;fun_prop
  have fc := (sc.pow 2).inv₀ (fun v => pow_ne_zero _ (nonzero (by rw [slopeRe];norm_num)))
  change Continuous (frequency 2) at fc
  exact ((sc.mul (continuous_const (y:=(a:ℂ)))).cexp).mul fc

theorem kernelInt (a : ℝ) : Integrable (kernel 2 a) := by
  have eq : atom (1:CharacterPhases.Character 2) 2 a 1=kernel 2 a := by
    funext v;rw [atom,map_one,one_mul]
  exact eq ▸ atomInt (1:CharacterPhases.Character 2) (by norm_num) le_rfl a Nat.zero_lt_one
theorem kernelValue (a : ℝ) : (∫v,kernel 2 a v)=(max a 0:ℝ) := by
  have h := atomIntegral (1:CharacterPhases.Character 2) (by norm_num) le_rfl a Nat.zero_lt_one
  simpa [atom] using h

def capped (c : ℂ) (a u : ℝ) := Complex.exp (c*(u:ℂ))*((max (a-u) 0:ℝ):ℂ)
def edge (c : ℂ) (a v : ℝ) := kernel 2 a v/(PerronRamp.slope 2 v-c)

theorem poleIntegrable {c : ℂ} (cr : c.re=1) (a : ℝ) : Integrable (edge c a) := by
  have sep (v : ℝ) : 1≤‖PerronRamp.slope 2 v-c‖ := by
    have r := Complex.abs_re_le_norm (PerronRamp.slope 2 v-c)
    rw [Complex.sub_re,slopeRe,cr] at r;norm_num at r;exact r
  have cont : Continuous (edge c a) := by
    have nz (v) : PerronRamp.slope 2 v-c≠0 := norm_pos_iff.mp (zero_lt_one.trans_le (sep v))
    have sc : Continuous (PerronRamp.slope 2) := by unfold PerronRamp.slope;fun_prop
    exact (kernelCont a).div (sc.sub continuous_const) nz
  apply (kernelInt a).norm.mono' cont.aestronglyMeasurable
  filter_upwards with v
  rw [edge,norm_div];exact div_le_self (norm_nonneg _) (sep v)

theorem poleIdentity {c : ℂ} (cr : c.re=1) (a : ℝ) :
    (∫v,edge c a v)=∫u in Ioi 0,capped c a u := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let f := fun (v u : ℝ) => decay (PerronRamp.slope 2 v-c) u*kernel 2 a v
  have sr (v : ℝ) : (PerronRamp.slope 2 v-c).re=1 := by rw [Complex.sub_re,slopeRe,cr];norm_num
  have adj (v u : ℝ) : f v u=Complex.exp (c*(u:ℂ))*kernel 2 (a-u) v := by
    dsimp only [f,kernel,decay];rw [←mul_assoc,←Complex.exp_add,←mul_assoc,←Complex.exp_add]
    congr 2;push_cast;ring
  have hg : Integrable (fun u : ℝ => Real.exp (-1*u)) μ := by
    change IntegrableOn (fun u : ℝ => Real.exp (-1*u)) (Ioi 0)
    simpa only [Real.rpow_zero,Real.rpow_one,one_mul] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (p:=1) (s:=0) (b:=1) (by norm_num) (by norm_num) (by norm_num)
  have joint : Integrable (Function.uncurry f) (volume.prod μ) := by
    have sc : Continuous (PerronRamp.slope 2) := by unfold PerronRamp.slope;fun_prop
    have kc := kernelCont a
    have cont : Continuous (Function.uncurry f) := by
      dsimp only [Function.uncurry,f,decay];fun_prop
    apply ((kernelInt a).norm.mul_prod hg).mono' cont.aestronglyMeasurable
    apply Filter.Eventually.of_forall;intro z
    simp only [Function.uncurry,f,norm_mul,normDecay,sr];rw [mul_comm]
  have pair := integral_integral_swap joint
  have right (v) : (∫u,f v u ∂μ)=edge c a v := by
    rw [show (∫u,f v u ∂μ)=(∫u in Ioi 0,decay (PerronRamp.slope 2 v-c) u)*kernel 2 a v from integral_mul_const _ _,
      decValue (c:=PerronRamp.slope 2 v-c) (by rw [sr];norm_num),edge,div_eq_mul_inv,mul_comm]
  have inner (u) : (∫v,f v u)=capped c a u := by simp_rw [adj,integral_const_mul,kernelValue,capped]
  simpa only [right,inner] using pair

end PerronPole
#print axioms PerronPole.poleIdentity
#print axioms PerronPole.poleIntegrable
