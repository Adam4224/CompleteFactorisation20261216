module

public import NativeLateMainRootTape
public import PhysicalAuxiliaryLatticeTail

@[expose] public section

/-! Astra 6.2. The actual late main Gaussian is flat on every routed two-site lattice. -/
noncomputable section
namespace PhysicalLateMainGaussian
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open NativeLateMainSchedule
open MainRoutedSchedule (route Bands)
open FifthOwnRationalPopulation (rootScale workScale scaleTop workTop)
open ActualFieldDegree
open scoped Topology Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 11000
theorem ratio (δ : ℝ) (dp : 0<δ) (du : δ<2) : ∀ᶠ N : ℕ in atTop,∀(g : BinaryCoefficientLaw.Geometry) (n : ℕ),
    n+2=degree δ N → (N.size:ℝ)≤g.σ/(sqrt 6*g.width^2) →
    64*GaussianSlice.tail (N.size:ℝ)≤exp (-(100*H N))/2 ∧
    (1+BinaryCoefficientLaw.err g)^n/(1-BinaryCoefficientLaw.err g)^n-1≤exp (-(100*H N))/16 := by
  filter_upwards [AuxiliaryActualRootLaw.wide 1 zero_lt_one,
    (ActualFieldDegree.scale dp).1.eventually (gt_mem_nhds du),
    InputDegreeScale.sizeTop.eventually_ge_atTop 60000,geometry,scaleTop.eventually_gt_atTop 0] with N wide deg big geo xp
  intro g n degEq wideNoise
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
  have σ : t≤s:=wideNoise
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


theorem sourceTop {k : ℕ} (late : 15≤k) : ∀ᶠ N : ℕ in atTop,∀j : Fin 5,
    levelBits k N (route j)≤topBits N ∧ sourceWidth k N j≤width k N (topBits N):=by
  filter_upwards [levelsApprox late] with N lev
  intro j
  have cost : (route j)≤5 ∧ MainRoutedSchedule.slope^(route j)+(route j:ℝ)/1000000≤1:=by
    fin_cases j <;> norm_num [route,MainRoutedSchedule.slope,Matrix.cons_val_succ]
  have u:= (lev _ cost.1).2
  have w:=mul_le_mul_of_nonneg_right cost.2 (Nat.cast_nonneg (topBits N) : 0≤(topBits N:ℝ))
  have et : levelBits k N (route j)≤topBits N:=by exact_mod_cast (show (levelBits k N (route j):ℝ)≤topBits N by linarith only [w,u])
  refine ⟨et,Nat.pow_le_pow_right (by decide) ?_⟩
  unfold widthBits boxBits
  omega

theorem smoothing {k : ℕ} (late : 15≤k) : ∀ᶠ N : ℕ in atTop,∀j : Fin 5,
    1≤(sigma k N:ℝ) ∧ (N.size:ℝ)≤(sigma k N:ℝ)/(sqrt 6*(sourceWidth k N j:ℝ)^2) ∧
    GaussianFibres.thetaError ((sigma k N:ℝ)/(sqrt 6*(sourceWidth k N j:ℝ)^2))<1:=by
  filter_upwards [sourceTop late,InputDegreeScale.sizeTop.eventually_ge_atTop 64] with N top big
  intro j
  let V:=sourceWidth k N j
  let V₀:=width k N (topBits N)
  let T:=(N.size:ℝ)
  have big' : 64≤T:=Nat.cast_le.mpr big
  have t1 : 1≤T:=by linarith only [big']
  have vl : (V:ℝ)≤V₀:=Nat.cast_le.mpr (top j).2
  have vp : 0<(V:ℝ):=Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have sp : 1≤(sigma k N:ℝ):=Nat.one_le_cast.mpr (NativeLateMainRootTape.sigmaPos k big)
  have s6 : 0<sqrt (6:ℝ):=sqrt_pos.mpr (by norm_num)
  have su : sqrt (6:ℝ)≤3:=(sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  have cp : sqrt (6:ℝ)*T≤T^10:=by
    apply le_trans _ (pow_le_pow_right₀ t1 (by decide : 2≤10))
    nlinarith only [mul_le_mul_of_nonneg_right su (zero_le_one.trans t1),mul_le_mul_of_nonneg_right big' (zero_le_one.trans t1)]
  have inner : T≤(sigma k N:ℝ)/(sqrt 6*(V:ℝ)^2):=by
    apply (le_div_iff₀ (mul_pos s6 (sq_pos_of_pos vp))).mpr
    change T*(sqrt 6*(V:ℝ)^2)≤((V₀^2*N.size^10:ℕ):ℝ)
    push_cast
    calc _ = (sqrt 6*T)*(V:ℝ)^2:=by ring
         _ ≤ T^10*(V₀:ℝ)^2:=mul_le_mul cp (pow_le_pow_left₀ vp.le vl 2) (sq_nonneg _) (pow_nonneg (zero_le_one.trans t1) _)
         _ = _:=mul_comm _ _
  have small : GaussianFibres.thetaError 1≤2/3:=by
    have b : exp (-Real.pi)≤1/4:=by
      rw [exp_neg,←one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith only [add_one_le_exp Real.pi,Real.pi_gt_three])
    unfold GaussianFibres.thetaError
    simp only [one_pow,mul_one]
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (by linarith only [b])).mpr
    linarith only [b]
  exact ⟨sp,inner,((GaussianFibres.thetaErrorAntitone zero_lt_one (t1.trans inner)).trans small).trans_lt (by norm_num)⟩

theorem actual {k : ℕ} (late : 15≤k) : ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (g : BinaryCoefficientLaw.Geometry) (n : ℕ),
    n+2=mainDegree N → g.σ=(sigma k N:ℝ) → g.width=(sourceWidth k N j:ℝ) →
    64*GaussianSlice.tail (N.size:ℝ)≤exp (-(100*H N))/2 ∧
    (1+BinaryCoefficientLaw.err g)^n/(1-BinaryCoefficientLaw.err g)^n-1≤exp (-(100*H N))/16:=by
  filter_upwards [smoothing late,ratio (83/100) (by norm_num) (by norm_num)] with N smooth pay
  intro j g n deg draw w
  exact pay g n deg (by simpa only [draw,w] using (smooth j).2.1)

end PhysicalLateMainGaussian
#print axioms PhysicalLateMainGaussian.actual
