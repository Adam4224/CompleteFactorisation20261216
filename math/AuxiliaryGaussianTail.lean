module

public import AuxiliarySignedScales

@[expose] public section

/-! Astra 6.2. Quantitative true Gaussian tail and determinant-lift
distortion at the smaller auxiliary dyadic noise. -/
noncomputable section
namespace AuxiliaryGaussianTail
open Filter Real IntegerInputScales ActualFieldDegree FifthIncoming FifthOwnRationalPopulation
open AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryPrintedEndpoint
open scoped Topology Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

theorem room (E : ℝ) (ep : 0<E) : ∀ᶠ N : ℕ in atTop,
    (N.size:ℝ)*sqrt 6*(alphabet d E N:ℝ)^2≤(noise N:ℝ) := by
  filter_upwards [AuxiliaryPhysicalPair.noiseDominates E (2*(E+1)+6) ep (by positivity),geometry,
    InputDegreeScale.logTop.eventually_ge_atTop 2,
    timeTop.eventually_ge_atTop 2,eventually_gt_atTop (0:ℕ)] with N h geo lbig Hbig np
  let V := alphabet d E N
  let t := (N.size:ℝ)
  have tp : 0<t := Nat.cast_pos.mpr (Nat.size_pos.mpr np)
  have vp : 0<(V:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have sp : 0<(noise N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have sq6 := sqrt_pos.mpr (by norm_num : (0:ℝ)<6)
  have l6 := (log_le_sub_one_of_pos sq6).trans (by nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤6),sq6] : sqrt (6:ℝ)-1≤2)
  have cap := logSize np
  have lt : t≤3*log (N:ℝ) := by linarith only [cap,lbig]
  have L := log_le_log tp lt
  rw [log_mul (by norm_num : (3:ℝ)≠0) (by linarith only [lbig] : log (N:ℝ)≠0)] at L
  have lm : lam N≤H N := le_mul_of_one_le_left (zero_le_one.trans geo.2.1)
    (one_le_rpow geo.1 (by norm_num : (0:ℝ)≤1/3))
  change log t≤log 3+lam N at L
  have l3 : log 3≤2 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  apply (log_le_log_iff (mul_pos (mul_pos tp sq6) (pow_pos vp 2)) sp).mp
  change log (t*sqrt 6*(V:ℝ)^2)≤_
  rw [log_mul (mul_pos tp sq6).ne' (pow_ne_zero _ vp.ne'),log_mul tp.ne' sq6.ne',log_pow]
  obtain ⟨sigma,capV⟩ := h
  change log (V:ℝ)≤(E+1)*H N at capV
  norm_num only [Nat.cast_ofNat]
  linarith only [sigma,capV,L,lm,l6,l3,Hbig]

theorem actual {R : Row} (row : R∈table) : ∀ᶠ N : ℕ in atTop,∀(g : BinaryCoefficientLaw.Geometry) (n : ℕ),
    n+2=degree d N → g.σ=(noise N:ℝ) → g.width=(alphabet d (value R.width) N:ℝ) →
    64*GaussianSlice.tail (N.size:ℝ)≤exp (-(100*H N))/2 ∧
    (1+BinaryCoefficientLaw.err g)^n/(1-BinaryCoefficientLaw.err g)^n-1≤exp (-(100*H N))/16 := by
  filter_upwards [room _ (realRow row).1,AuxiliaryActualRootLaw.wide 1 zero_lt_one,
    (ActualFieldDegree.scale constants.1).1.eventually (gt_mem_nhds (show d<2 by
      norm_num [d,delta,units,OneNorm.Auxiliary.scale,OneNorm.Auxiliary.degreeScale])),
    InputDegreeScale.sizeTop.eventually_ge_atTop 60000,geometry,scaleTop.eventually_gt_atTop 0] with N width wide deg big geo xp
  intro g n degEq noise box
  let t := (N.size:ℝ)
  let s := g.σ/(sqrt 6*g.width^2)
  have large : 60000≤t := by dsimp only [t];exact_mod_cast big
  have tp : 0<t := by linarith only [large]
  have Hp : 0≤H N := mul_nonneg xp.le (zero_le_one.trans geo.2.1)
  have t1 : 1≤t := by linarith only [large]
  have hsqrt : H N≤sqrt t := by simpa only [one_mul] using wide
  have ht : H N≤t := hsqrt.trans
    (sqrt_le_iff.mpr ⟨tp.le,le_self_pow₀ t1 (by decide : (2:ℕ)≠0)⟩)
  have xh : rootScale N≤H N := le_mul_of_one_le_right xp.le geo.2.1
  have nc : (n:ℝ)≤degree d N := by exact_mod_cast (show n≤degree d N by omega)
  have nt : (n:ℝ)≤2*t := nc.trans (((div_lt_iff₀ xp).mp deg).le.trans
    (mul_le_mul_of_nonneg_left (xh.trans ht) (by norm_num : (0:ℝ)≤2)))
  have σ : t≤s := (le_div_iff₀ (mul_pos (sqrt_pos.mpr (by norm_num : (0:ℝ)<6)) (pow_pos g.wp 2))).mpr (by
    rw [box,noise];simpa only [mul_assoc,t] using width)
  have sqt : 60000*t≤t^2 := by nlinarith only [mul_le_mul_of_nonneg_right large tp.le]
  have pi1 := (by norm_num : (1:ℝ)≤3).trans Real.pi_gt_three.le
  have ps := le_mul_of_one_le_left (sq_nonneg s) pi1
  have pt := le_mul_of_one_le_left (sq_nonneg t) pi1
  have sqs := pow_le_pow_left₀ tp.le σ 2
  have l := log_le_sub_one_of_pos (mul_pos (by norm_num : (0:ℝ)<1024) (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one))
  have lg : log (128:ℝ)≤127 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<128)]
  have far : 100*H N+log 128≤Real.pi*t^2/2 := by linarith only [ht,lg,large,sqt,pt]
  have paid : 100*H N+log (1024*((n:ℝ)+1))≤Real.pi*s^2 := by linarith only [ht,nt,l,large,sqt,sqs,ps]
  have z := GaussianErrorPrices.tilted n s (100*H N) (tp.trans_le σ) (by positivity) paid
  have tail : GaussianSlice.tail t≤exp (-(100*H N))/128 := by
    rw [←exp_log (by norm_num : (0:ℝ)<128),←exp_sub]
    exact exp_le_exp.mpr (by linarith only [far])
  exact ⟨by linarith only [tail],z⟩

end AuxiliaryGaussianTail
#print axioms AuxiliaryGaussianTail.actual
