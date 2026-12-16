module

public import ArithmeticStripSource

@[expose] public section

/-! Astra 6.2. A logarithmic lower bound at one for the actual primitive
nonprincipal character, using the existing formulation of GRH. -/

noncomputable section
namespace EllipticGRHValue
open Complex Set Metric CharacterPhases DiscStripSource
open scoped LSeries.notation ArithmeticFunction.Moebius Topology
set_option maxHeartbeats 2400000

private theorem zetaNorm (t : ℝ) (t0 : 0<t) (t1 : t≤1) :
    ‖riemannZeta ((1+t:ℝ):ℂ)‖≤3/t := by
  let s := ((1+t:ℝ):ℂ)
  have rs : s.re=1+t := by simp [s]
  have hs : 1<s.re := by rw [rs]; linarith
  have sp : 0<s.re := zero_lt_one.trans hs
  have sn : ‖s‖=1+t := by dsimp only [s]; rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
  have tn : ‖s-1‖=t := by
    rw [show s-1=(t:ℂ) by simp [s],Complex.norm_real,Real.norm_eq_abs,abs_of_pos t0]
  have g := AbelKernel.bound ZetaAbel.fracMeas ZetaAbel.fracNorm sp
  have z := norm_sub_le s (s*(s-1)*AbelKernel.transform ZetaAbel.frac s)
  change ‖ZetaAbel.continued s‖≤_ at z
  rw [ZetaAbel.right hs] at z
  simp only [norm_mul,sn,tn,rs] at z g
  have h : t*‖riemannZeta s‖≤3 := by
    calc
      _ ≤ 1+t+(1+t)*t*‖AbelKernel.transform ZetaAbel.frac s‖ := z
      _ ≤ 1+t+(1+t)*t*(1/(1+t)) := add_le_add_right
        (mul_le_mul_of_nonneg_left g (by positivity)) _
      _ = 1+2*t := by field_simp [show 1+t≠0 by linarith]; ring
      _ ≤ 3 := by linarith
  exact (le_div_iff₀ t0).mpr (by simpa only [mul_comm] using h)

private theorem reciprocalNorm {m : ℕ} (mp : 0<m) (χ : Character m) (t : ℝ) (t0 : 0<t)
    (t1 : t≤1) : t/3≤‖CharacterAbel.continued χ ((1+t:ℝ):ℂ)‖ := by
  let s := ((1+t:ℝ):ℂ)
  have hs : 1<s.re := by dsimp [s]; change 1<1+t; linarith
  let f : ℕ→ℂ := (fun n : ℕ=>χ (n:ZMod m))*(fun n : ℕ=>(μ n:ℂ))
  have fBound (n : ℕ) : ‖f n‖≤1 := by
    change ‖χ (n:ZMod m)*(μ n:ℂ)‖≤1
    rw [norm_mul]
    have mu : ‖(μ n:ℂ)‖≤1 := by
      rw [show (μ n:ℂ)=(((μ n:ℤ):ℝ):ℂ) by norm_cast,Complex.norm_real,Real.norm_eq_abs]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=n))
    simpa only [one_mul] using mul_le_mul (χ.norm_le_one _) mu (norm_nonneg _) (by norm_num : 0≤(1:ℝ))
  have fs : LSeriesSummable f s := LSeriesSummable_of_bounded_of_one_lt_re
    (m:=1) (fun n _=>fBound n) hs
  have zs : LSeriesSummable (1:ℕ→ℂ) s := LSeriesSummable_one_iff.mpr hs
  have front (n : ℕ) : (‖LSeries.term (1:ℕ→ℂ) s n‖:ℂ)=LSeries.term (1:ℕ→ℂ) s n := by
    by_cases n0 : n=0
    · subst n
      simp [LSeries.term_def]
    rw [LSeries.norm_term_eq,LSeries.term_def,if_neg n0,if_neg n0]
    simp only [Pi.one_apply,norm_one]
    change ((1/(n:ℝ)^(1+t):ℝ):ℂ)=1/(n:ℂ)^(((1+t:ℝ):ℂ))
    rw [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_cpow (Nat.cast_nonneg _),Complex.ofReal_natCast]
  have outer : (∑' n,‖LSeries.term (1:ℕ→ℂ) s n‖)=‖LSeries (1:ℕ→ℂ) s‖ := by
    have e : ((∑' n,‖LSeries.term (1:ℕ→ℂ) s n‖):ℂ)=LSeries (1:ℕ→ℂ) s := by
      exact tsum_congr front
    rw [←e,←Complex.ofReal_tsum,Complex.norm_real,Real.norm_eq_abs,
      _root_.abs_of_nonneg (tsum_nonneg (fun n=>norm_nonneg (LSeries.term (1:ℕ→ℂ) s n)))]
  have comparison (n : ℕ) : ‖LSeries.term f s n‖≤‖LSeries.term (1:ℕ→ℂ) s n‖ := by
    rw [LSeries.norm_term_eq,LSeries.norm_term_eq]
    split_ifs with n0
    · exact le_rfl
    simp only [Pi.one_apply,norm_one]
    exact div_le_div_of_nonneg_right (fBound n) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have invBound : ‖LSeries f s‖≤3/t := calc
    _ ≤ ∑'n,‖LSeries.term f s n‖ := norm_tsum_le_tsum_norm fs.norm
    _ ≤ ∑'n,‖LSeries.term (1:ℕ→ℂ) s n‖ := fs.norm.tsum_le_tsum comparison zs.norm
    _ = ‖riemannZeta s‖ := by rw [outer,LSeries_one_eq_riemannZeta hs]
    _ ≤ _ := zetaNorm t t0 t1
  have invEq : ‖LSeries (fun n : ℕ=>χ (n:ZMod m)) s‖*‖LSeries f s‖=1 := by
    rw [←norm_mul]
    change ‖LSeries (fun n : ℕ=>χ (n:ZMod m)) s*LSeries ((fun n : ℕ=>χ (n:ZMod m))*(fun n : ℕ=>(μ n:ℂ))) s‖=1
    rw [DirichletCharacter.LSeries.mul_mu_eq_one χ hs,norm_one]
  have e := mul_le_mul_of_nonneg_left invBound (norm_nonneg (LSeries (fun n : ℕ=>χ (n:ZMod m)) s))
  rw [invEq,←mul_div_assoc,(le_div_iff₀ t0)] at e
  rw [CharacterAbel.agrees mp χ hs]
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<3)).mpr (by simpa only [mul_comm,mul_one,one_mul] using e)

private theorem logAt {F g : ℂ→ℂ} {a s : ℂ} {R : ℝ}
    (gs : DifferentiableOn ℂ g (ball a R)) (hs : s∈ball a R) (f0 : F a≠0)
    (e : ∀w∈ball a R,F w=Complex.exp (g w)*F a) :
    deriv g s = deriv F s/F s := by
  have d := ((gs.differentiableAt (isOpen_ball.mem_nhds hs)).hasDerivAt.cexp).mul_const (F a)
  have near : F =ᶠ[nhds s] (fun w => Complex.exp (g w)*F a) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hs) e
  rw [(d.congr_of_eventuallyEq near).deriv,e _ hs]
  field_simp [Complex.exp_ne_zero,f0] <;> ring

def valueConstant : ℝ := Real.exp (-scale)/3

theorem valueConstant_pos : 0<valueConstant := by unfold valueConstant; positivity

theorem lower (grh : CharacterAbel.GRH) {m : ℕ} (mp : 0<m) (χ : Character m)
    (non : χ≠1) (prim : DirichletCharacter.IsPrimitive χ) :
    valueConstant/(1+Real.log (2*(m:ℝ)))≤‖CharacterAbel.continued χ 1‖ := by
  let F := CharacterAbel.continued χ
  let D := 1+Real.log (2*(m:ℝ))
  let step := D⁻¹
  have m1 : (1:ℝ)≤m := by exact_mod_cast mp
  have dl : 1≤D := by
    dsimp only [D]
    have h := Real.log_nonneg (show (1:ℝ)≤2*m by linarith)
    linarith
  have dp : 0<D := zero_lt_one.trans_le dl
  have t0 : 0<step := inv_pos.mpr dp
  have t1 : step≤1 := by rw [show step=1/D by simp [step],div_le_iff₀ dp,one_mul]; exact dl
  have u : 1+step≤2 := by linarith
  let a := centre 0
  obtain ⟨g,gg,_ga,fa,eq,_⟩ := ArithmeticStripSource.characters grh mp χ non prim 0
  have zone (x : ℝ) (hx : x∈Icc (1:ℝ) (1+step)) : (x:ℂ)∈ball a radius := by
    rw [mem_ball,dist_eq_norm,show (x:ℂ)-a=(((x-2:ℝ)):ℂ) by apply Complex.ext <;> simp [a,centre]]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (hx.2.trans u))]
    have r : 1<radius := by norm_num [radius,MangoldtStrip.d,SmoothPrefixTransfer.eta]
    linarith only [r,hx.1]
  have derivBound (x : ℝ) (hx : x∈Icc (1:ℝ) (1+step)) :
      ‖deriv g (x:ℂ)‖≤scale*Real.log (2*(m:ℝ)) := by
    have l : MangoldtStrip.left≤(1:ℝ) := by norm_num [MangoldtStrip.left,MangoldtStrip.d,SmoothPrefixTransfer.eta]
    have mb : ((x:ℝ):ℂ).re∈Icc MangoldtStrip.left 2 := by
      simpa only [Complex.ofReal_re,mem_Icc] using And.intro (l.trans hx.1) (hx.2.trans u)
    have b := (DiscStripSource.bounds mp (ArithmeticStripSource.characters grh mp χ non prim) (x:ℂ) mb).2
    rw [DiscStripSource.negativeLogDer,norm_neg,←logAt gg (zone x hx) fa eq] at b
    simpa only [Complex.ofReal_im,abs_zero,add_zero,mul_comm] using b
  have derivReal (x : ℝ) (hx : x∈Icc (1:ℝ) (1+step)) :
      HasDerivWithinAt (fun r : ℝ=>g (r:ℂ)) (deriv g (x:ℂ)) (Icc (1:ℝ) (1+step)) x :=
    (((gg.differentiableAt (isOpen_ball.mem_nhds (zone x hx))).hasDerivAt).comp_ofReal).hasDerivWithinAt
  have ePoint : 1+step∈Icc (1:ℝ) (1+step) := right_mem_Icc.mpr (by linarith)
  have zPoint : (1:ℝ)∈Icc (1:ℝ) (1+step) := left_mem_Icc.mpr (by linarith)
  have spread := norm_image_sub_le_of_norm_deriv_le_segment' derivReal
    (fun x hx=>derivBound x ⟨hx.1,hx.2.le⟩) _ ePoint
  have gap : ‖g ((1+step:ℝ):ℂ)-g ((1:ℝ):ℂ)‖≤scale := by
    apply spread.trans
    rw [show 1+step-1=step by ring, mul_assoc]
    apply mul_le_of_le_one_right scaleNonneg
    change Real.log (2*(m:ℝ))*D⁻¹≤1
    rw [←div_eq_mul_inv,div_le_iff₀ dp,one_mul]
    dsimp only [D]; linarith
  let w := g ((1+step:ℝ):ℂ)-g ((1:ℝ):ℂ)
  have reW : w.re≤scale := (Complex.re_le_norm _).trans gap
  have rank : F ((1+step:ℝ):ℂ)=Complex.exp w*F 1 := by
    have e0 : F 1=Complex.exp (g ((1:ℝ):ℂ))*F a := by
      simpa only [Complex.ofReal_one] using eq _ (zone _ zPoint)
    have e1 : F ((1+step:ℝ):ℂ)=Complex.exp (g ((1+step:ℝ):ℂ))*F a := eq _ (zone _ ePoint)
    rw [e1,e0]
    dsimp only [w]
    rw [Complex.exp_sub]
    field_simp [Complex.exp_ne_zero] <;> ring
  have price : step/3≤Real.exp scale*‖F 1‖ := calc
    _ ≤ ‖F ((1+step:ℝ):ℂ)‖ := reciprocalNorm mp χ step t0 t1
    _ = Real.exp w.re*‖F 1‖ := by rw [rank,norm_mul,Complex.norm_exp]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr reW) (norm_nonneg _)
  change valueConstant/D≤‖F 1‖
  calc
    _ = (step/3)/(Real.exp scale) := by
      simp only [valueConstant,Real.exp_neg,step,div_eq_mul_inv]; ring
    _ ≤ _ := (div_le_iff₀ (Real.exp_pos _)).mpr (by simpa only [mul_comm] using price)

end EllipticGRHValue
#print axioms EllipticGRHValue.lower
