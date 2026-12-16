module

public import FifthHighEndpoint

@[expose] public section

/-! Astra 6.2. The variation of integer outer radii at fixed degree,
noise, box width, and prescribed modulus. Two parents in the same
dyadic band may be compared across different rational environments. -/
noncomputable section
namespace PhysicalOuterSpan
open Real
set_option maxHeartbeats 600000

def axis (n : ℕ) (c h b t : ℝ) := c*h*b^(n-1)*‖EvaluationPlane.row n t‖

theorem axisGap {n : ℕ} {c h h' b b' t t' : ℝ}
    (np : 0<n) (cp : 0<c) (hp : 0<h) (hp' : 0<h') (bp : 0<b) (bp' : 0<b')
    (hU : h≤8*h') (bU : b≤2*b') (t0 : 0≤t) (t1 : t≤1) :
    log (axis n c h b t)-log (axis n c h' b' t')≤2*(n:ℝ)+7 := by
  have u0 := zero_lt_one.trans_le (FifthHighEndpoint.rowLower np t)
  have u0' := zero_lt_one.trans_le (FifthHighEndpoint.rowLower np t')
  have H := log_le_log hp hU
  have B := log_le_log bp bU
  rw [log_mul (by norm_num) hp'.ne'] at H
  rw [log_mul (by norm_num) bp'.ne'] at B
  have n0 : 0<(n:ℝ) := Nat.cast_pos.mpr np
  have u := (log_le_log u0 (FifthHighEndpoint.rowUpper np t0 t1)).trans (log_le_sub_one_of_pos n0)
  have v := log_nonneg (FifthHighEndpoint.rowLower np t')
  have nb := mul_le_mul_of_nonneg_left B (Nat.cast_nonneg (n-1) : (0:ℝ)≤_)
  have count : ((n-1:ℕ):ℝ)≤n := Nat.cast_le.mpr (Nat.sub_le _ _)
  have b1 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2))
    (Nat.cast_nonneg (n-1) : (0:ℝ)≤_)
  unfold axis
  rw [log_mul (mul_pos (mul_pos cp hp) (pow_pos bp _)).ne' u0.ne',
    log_mul (mul_pos (mul_pos cp hp') (pow_pos bp' _)).ne' u0'.ne',
    log_mul (mul_pos cp hp).ne' (pow_ne_zero _ bp.ne'),
    log_mul (mul_pos cp hp').ne' (pow_ne_zero _ bp'.ne'),
    log_mul cp.ne' hp.ne',log_mul cp.ne' hp'.ne',log_pow,log_pow]
  nlinarith only [H,nb,count,b1,u,v,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]

theorem floorGap {X Y C : ℝ} {p t : ℕ} (X0 : 0<X) (Y0 : 0<Y) (x1 : 0<⌊X⌋₊) (y1 : 0<⌊Y⌋₊)
    (pp : 0<p) (tp : 0<t) (oct : t≤2*p) (bound : log X-log Y≤C) :
    log (((⌊X⌋₊:ℝ)/p)/((⌊Y⌋₊:ℝ)/t))≤C+2 := by
  have xp : (0:ℝ)<⌊X⌋₊ := Nat.cast_pos.mpr x1
  have yp : (0:ℝ)<⌊Y⌋₊ := Nat.cast_pos.mpr y1
  have py : (1:ℝ)≤⌊Y⌋₊ := Nat.one_le_cast.mpr y1
  have pr : (0:ℝ)<p := Nat.cast_pos.mpr pp
  have tr : (0:ℝ)<t := Nat.cast_pos.mpr tp
  have lx := log_le_log xp (Nat.floor_le X0.le)
  have ly := log_le_log Y0 (show Y≤2*(⌊Y⌋₊:ℝ) by linarith only [Nat.lt_floor_add_one Y,py])
  have pt := log_le_log tr (show (t:ℝ)≤2*(p:ℝ) by exact_mod_cast oct)
  rw [log_mul (by norm_num) yp.ne'] at ly
  rw [log_mul (by norm_num) pr.ne'] at pt
  rw [log_div (div_pos xp pr).ne' (div_pos yp tr).ne',log_div xp.ne' pr.ne',log_div yp.ne' tr.ne']
  linarith only [lx,ly,pt,bound,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem box {n p p' : ℕ} {a c M V h h' b b' t t' : ℝ}
    (a1 : 1≤a) (np : 0<n) (degree : (n:ℝ)≤2048*a) (cp : 0<c) (Mp : 0<M) (Vp : 0<V)
    (hL : M*V/8≤h) (hU : h≤M*V) (hL' : M*V/8≤h') (hU' : h'≤M*V)
    (bL : V/2≤b) (bU : b≤V) (bL' : V/2≤b') (bU' : b'≤V)
    (t0 : 0≤t) (t1 : t≤1) (t0' : 0≤t') (t1' : t'≤1)
    (pp : 0<p) (pp' : 0<p') (oct : p≤2*p') (oct' : p'≤2*p)
    (x1 : 0<⌊axis n c h b t⌋₊) (x1' : 0<⌊axis n c h' b' t'⌋₊) :
    |log (((⌊axis n c h b t⌋₊:ℝ)/p)/((⌊axis n c h' b' t'⌋₊:ℝ)/p'))|≤8192*a := by
  have hp := (div_pos (mul_pos Mp Vp) (by norm_num : (0:ℝ)<8)).trans_le hL
  have hp' := (div_pos (mul_pos Mp Vp) (by norm_num : (0:ℝ)<8)).trans_le hL'
  have bp := (half_pos Vp).trans_le bL
  have bp' := (half_pos Vp).trans_le bL'
  have r := axisGap (t':=t') np cp hp hp' bp bp' (by linarith only [hU,hL']) (by linarith only [bU,bL']) t0 t1
  have s := axisGap (t':=t) np cp hp' hp bp' bp (by linarith only [hU',hL]) (by linarith only [bU',bL]) t0' t1'
  have pos : 0<axis n c h b t := mul_pos (mul_pos (mul_pos cp hp) (pow_pos bp _))
    (zero_lt_one.trans_le (FifthHighEndpoint.rowLower np t))
  have pos' : 0<axis n c h' b' t' := mul_pos (mul_pos (mul_pos cp hp') (pow_pos bp' _))
    (zero_lt_one.trans_le (FifthHighEndpoint.rowLower np t'))
  have f := floorGap pos pos' x1 x1' pp pp' oct' r
  have g := floorGap pos' pos x1' x1 pp' pp oct s
  have xp := div_pos (Nat.cast_pos.mpr x1 : (0:ℝ)<_) (Nat.cast_pos.mpr pp)
  have yp := div_pos (Nat.cast_pos.mpr x1' : (0:ℝ)<_) (Nat.cast_pos.mpr pp')
  rw [log_div xp.ne' yp.ne'] at f ⊢
  rw [log_div yp.ne' xp.ne'] at g
  exact abs_le.mpr ⟨by linarith only [degree,a1,g],by linarith only [degree,a1,f]⟩

end PhysicalOuterSpan
#print axioms PhysicalOuterSpan.box
