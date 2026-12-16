module

public import AuxiliaryGaussianTail
public import Mathlib.Data.Nat.Size

@[expose] public section

/-! Astra 6.2. Determinant-lift distortion for the actual auxiliary noise throughout the limiting family. -/
noncomputable section
namespace PhysicalAuxiliaryLatticeTail
open Filter Real IntegerInputScales ActualFieldDegree FifthIncoming FifthOwnRationalPopulation
open AuxiliaryPrintedScales AuxiliaryPrintedEndpoint
open scoped Topology Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 14500
theorem noiseDominates (δ E S : ℝ) (dp : 0<δ) (ep : 0<E) (sp : 0<S) :
    ∀ᶠ N : ℕ in atTop, S*H N≤log (noise N:ℝ) ∧ log (alphabet δ E N:ℝ)≤(E+1)*H N := by
  filter_upwards [AuxiliaryActualRootLaw.wide (2*S) (by positivity),
    AuxiliaryPointDensity.cap δ E dp ep] with N wide cap
  have ceil := Nat.le_ceil (sqrt (N.size:ℝ))
  have l2 : (1/2:ℝ)≤log 2 := (by norm_num : (1/2:ℝ)≤0.6931471803).trans Real.log_two_gt_d9.le
  have z := mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg ⌈sqrt (N.size:ℝ)⌉₊ : (0:ℝ)≤_)
  refine ⟨?_,cap _ (Nat.pow_pos (by decide)) le_rfl⟩
  simp only [noise,Nat.cast_pow,log_pow,Nat.cast_ofNat]
  linarith only [wide,ceil,z]

theorem flat (δ E : ℝ) (dp : 0<δ) (ep : 0<E) :
    ∀ᶠ N : ℕ in atTop,1≤(noise N:ℝ) ∧
      GaussianFibres.thetaError ((noise N:ℝ)/(sqrt 6*(alphabet δ E N:ℝ)^2))<1 := by
  filter_upwards [noiseDominates δ E (2*(E+1)+1) dp ep (by positivity),timeTop.eventually_ge_atTop (log 3)]
    with N h room
  let V := alphabet δ E N
  let σ := (noise N:ℝ)
  have vr : 0<(V:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have sr : 0<σ := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have sp : 1≤σ := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
  have z6 := sqrt_pos.mpr (by norm_num : (0:ℝ)<6)
  have scale : 3*(V:ℝ)^2≤σ := by
    apply (log_le_log_iff (mul_pos (by norm_num) (pow_pos vr 2)) sr).mp
    rw [log_mul (by norm_num : (3:ℝ)≠0) (pow_ne_zero _ vr.ne'),log_pow]
    obtain ⟨high,low⟩ := h
    change (2*(E+1)+1)*H N≤log σ at high
    change log (V:ℝ)≤(E+1)*H N at low
    norm_num only [Nat.cast_ofNat]
    linarith only [high,low,room]
  have sqrt3 : sqrt (6:ℝ)≤3 := by nlinarith only [sq_sqrt (by norm_num : (0:ℝ)≤6),z6]
  have sc := (mul_le_mul_of_nonneg_right sqrt3 (sq_nonneg (V:ℝ))).trans scale
  have an := GaussianFibres.thetaErrorAntitone zero_lt_one ((one_le_div (mul_pos z6 (pow_pos vr 2))).mpr sc)
  have small : GaussianFibres.thetaError 1≤2/3 := by
    have b : exp (-Real.pi)≤1/4 := by
      rw [exp_neg,←one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith only [add_one_le_exp Real.pi,Real.pi_gt_three])
    unfold GaussianFibres.thetaError
    simp only [one_pow,mul_one]
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (by linarith only [b])).mpr
    linarith only [b]
  exact ⟨sp,(an.trans small).trans_lt (by norm_num)⟩

theorem room (δ E : ℝ) (dp : 0<δ) (ep : 0<E) : ∀ᶠ N : ℕ in atTop,
    (N.size:ℝ)*sqrt 6*(alphabet δ E N:ℝ)^2≤(noise N:ℝ) := by
  filter_upwards [noiseDominates δ E (2*(E+1)+6) dp ep (by positivity),geometry,
    InputDegreeScale.logTop.eventually_ge_atTop 2,
    timeTop.eventually_ge_atTop 2,eventually_gt_atTop (0:ℕ)] with N h geo lbig Hbig np
  let V := alphabet δ E N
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

theorem actual (δ E : ℝ) (dp : 0<δ) (du : δ<2) (ep : 0<E) : ∀ᶠ N : ℕ in atTop,∀(g : BinaryCoefficientLaw.Geometry) (n : ℕ),
    n+2=degree δ N → g.σ=(noise N:ℝ) → g.width=(alphabet δ E N:ℝ) →
    64*GaussianSlice.tail (N.size:ℝ)≤exp (-(100*H N))/2 ∧
    (1+BinaryCoefficientLaw.err g)^n/(1-BinaryCoefficientLaw.err g)^n-1≤exp (-(100*H N))/16 := by
  filter_upwards [room δ E dp ep,AuxiliaryActualRootLaw.wide 1 zero_lt_one,
    (ActualFieldDegree.scale dp).1.eventually (gt_mem_nhds du),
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
  have nc : (n:ℝ)≤degree δ N := by exact_mod_cast (show n≤degree δ N by omega)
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

end PhysicalAuxiliaryLatticeTail
#print axioms PhysicalAuxiliaryLatticeTail.actual
