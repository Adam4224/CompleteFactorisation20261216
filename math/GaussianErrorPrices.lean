module

public import SignedPhysicalPlane

@[expose] public section

/-! Astra 6.2. Absolute tails for the two-point lattice and coefficient
projection, before dividing by either of the two smooth densities. -/
noncomputable section
namespace GaussianErrorPrices
open Real GaussianFibres GaussianSlice

theorem powerRatio (n : ℕ) {ε : ℝ} (ez : 0≤ε) (half : ε≤1/2) (small : (n:ℝ)*ε≤1/8) :
    (1+ε)^n/(1-ε)^n-1≤8*((n:ℝ)*ε) := by
  have op : 0<1-ε := by linarith only [half]
  have dif : (1+ε)/(1-ε)≤1+4*ε := by
    apply (div_le_iff₀ op).mpr;nlinarith only [mul_le_mul_of_nonneg_left half ez]
  have b := pow_le_pow_left₀ (div_nonneg (by linarith only [ez]) op.le) (dif.trans (by linarith only [add_one_le_exp (4*ε)] : 1+4*ε≤exp (4*ε))) n
  rw [div_pow,←Real.exp_nat_mul] at b
  let x := (n:ℝ)*(4*ε)
  have xp : 0≤x := mul_nonneg (Nat.cast_nonneg n) (by linarith only [ez])
  have xh : x≤1/2 := by dsimp [x];nlinarith only [small]
  have one : 0<1-x := by linarith only [xh]
  have lower : 1-x≤exp (-x) := by linarith only [add_one_le_exp (-x)]
  have invs := one_div_le_one_div_of_le one lower
  rw [exp_neg,one_div,inv_inv] at invs
  have as : 1/(1-x)≤1+2*x := (div_le_iff₀ one).mpr (by nlinarith only [mul_le_mul_of_nonneg_left xh xp])
  have endB := invs.trans as
  change _≤exp x at b
  change _-1≤8*((n:ℝ)*ε)
  dsimp only [x] at endB b
  nlinarith only [b,endB]

theorem tilted (n : ℕ) (s r : ℝ) (sz : 0<s) (rz : 0≤r)
    (price : r+log (1024*((n:ℝ)+1))≤Real.pi*s^2) :
    (1+thetaError s)^n/(1-thetaError s)^n-1≤exp (-r)/16 := by
  let Z := exp (-Real.pi*s^2)
  have priceP : 0<1024*((n:ℝ)+1) := by positivity
  have e1 := exp_le_one_iff.mpr (neg_nonpos.mpr rz)
  have Zp : 0<Z := exp_pos _
  have Zb : Z≤exp (-r)/(1024*((n:ℝ)+1)) := by
    rw [←exp_log priceP,←exp_sub];apply exp_le_exp.mpr;nlinarith only [price]
  have zs := (le_div_iff₀ priceP).mp Zb
  have zn := mul_nonneg Zp.le (Nat.cast_nonneg n)
  have half : Z≤1/2 := by nlinarith only [zs,zn,e1,Zp.le]
  have tp := thetaErrorNonneg sz
  have b : thetaError s≤4*Z := by
    change 2*(Z/(1-Z))≤4*Z
    rw [←mul_div_assoc];apply (div_le_iff₀ (by linarith only [half] : 0<1-Z)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left half Zp.le]
  have be := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg n : (0:ℝ)≤n)
  have t1 : thetaError s≤1/2 := by nlinarith only [b,zs,zn,e1,Zp.le]
  have t2 : (n:ℝ)*thetaError s≤1/8 := by nlinarith only [be,zs,e1,Zp.le]
  exact (powerRatio n tp t1 t2).trans (by nlinarith only [be,zs,Zp.le])

theorem total (n : ℕ) (s R xw yw xs ys l v r : ℝ) (sp : 0<s) (rz : 0≤r)
    (xp : 0<xw) (yp : 0<yw)
    (far : r+log 256≤Real.pi*R^2/2)
    (lmesh : (xs+2*l)*exp (r+log 64)≤xw) (rmesh : (ys+2*v)*exp (r+log 64)≤yw)
    (sigma : r+log (1024*((n:ℝ)+1))≤Real.pi*s^2) :
    64*tail R+8*(xs+2*l)/xw+8*(ys+2*v)/yw+((1+thetaError s)^n/(1-thetaError s)^n-1)≤exp (-r) := by
  have e := exp_pos (-r)
  have fr : tail R≤exp (-r)/256 := by
    rw [←exp_log (by norm_num : (0:ℝ)<256),←exp_sub]
    apply exp_le_exp.mpr;nlinarith only [far]
  have one (t x : ℝ) (xp : 0<x) (w : t*exp (r+log 64)≤x) : 8*t/x≤exp (-r)/8 := by
    rw [exp_add,exp_log (by norm_num : (0:ℝ)<64)] at w
    rw [exp_neg,←one_div,div_div]
    apply (div_le_div_iff₀ xp (mul_pos (exp_pos r) (by norm_num : (0:ℝ)<8))).mpr
    nlinarith only [w]
  have lB := one _ _ xp lmesh
  have rB := one _ _ yp rmesh
  have tilt := tilted n s r sp rz sigma
  linarith only [fr,lB,rB,tilt,e.le]

end GaussianErrorPrices
#print axioms GaussianErrorPrices.powerRatio
#print axioms GaussianErrorPrices.tilted
#print axioms GaussianErrorPrices.total
