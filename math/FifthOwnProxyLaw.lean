module

public import FifthOwnProxy
public import FifthOwnSeparated
public import DyadicSearchLaw
public import PhysicalScalarException

@[expose] public section

/-! Astra 6.2. The exceptional one-point event for the fifth-source
scalar proxy under the field's coefficient distribution. -/
noncomputable section
namespace FifthOwnProxyLaw
open Filter Finset Real IntegerInputScales FifthWindowCase FifthRetainedPair
open ShortScoreDenominator GaussianFibres GaussianSlice
open scoped Topology Classical BigOperators

private theorem scales (C : ℝ) (Cp : 0<C) : ∀ᶠ N : ℕ in atTop,
    2000≤(N.size:ℝ) ∧ 20≤R N ∧ R N≤(N.size:ℝ) ∧
    32*(N.size:ℝ)^11≤exp (R N) ∧
    R N≤ShortDescent.meshCost N ∧
    100*R N≤C*log (childY N:ℝ) ∧ tail (N.size:ℝ)≤exp (-(80*R N)) := by
  have rate := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<13/100)).comp Dtop
  have grow := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  filter_upwards [geometry,ShortDescent.bitPrice,ShortDescent.firstRange,
    grow.eventually_ge_atTop (6400/C),rate.eventually_ge_atTop 20,
    InputDegreeScale.logTop.eventually_ge_atTop 2000,eventually_gt_atTop (0:ℕ)]
    with N geo bit range big r20 large np
  let j := (N.size:ℝ)
  have jp : 0<j := Nat.cast_pos.mpr (Nat.size_pos.mpr np)
  have dp := zero_lt_one.trans_le geo.1
  have lp := zero_lt_one.trans_le geo.2.1
  have cap := log_le_log (Nat.cast_pos.mpr np : (0:ℝ)<N)
    (show (N:ℝ)≤2^N.size by exact_mod_cast (Nat.lt_size_self N).le)
  rw [log_pow] at cap
  have lj : log (N:ℝ)≤j := cap.trans
    (mul_le_of_le_one_right jp.le (by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]))
  have j2 := large.trans lj
  have j1 : 1≤j := by linarith only [j2]
  have rD := rpow_le_rpow_of_exponent_le geo.1 (by norm_num : (13/100:ℝ)≤1)
  rw [rpow_one] at rD
  have dN := le_mul_of_one_le_right dp.le geo.2.1
  have identity : D N*lam N=log (N:ℝ) := div_mul_cancel₀ _ lp.ne'
  rw [identity] at dN
  have rj : R N≤j := rD.trans (dN.trans lj)
  have p := pow_le_pow_right₀ j1 (by decide : 11≤22)
  have mild : 32*j^11≤exp (R N) := by
    change 16000000*j^22≤exp (R N) at bit
    nlinarith only [bit,p,pow_nonneg jp.le 11]
  have degree : (3:ℝ)≤mainDegree N := by exact_mod_cast (ActualFieldDegree.rounding _).2.1
  have lg : 0≤log (100*(mainDegree N:ℝ)) := log_nonneg (by linarith only [degree])
  have thick := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) (rpow_nonneg dp.le (1/6:ℝ))) (sq_nonneg (lam N))
  have mesh : R N≤ShortDescent.meshCost N := by
    change R N≤1000*R N+_+_
    change 20≤R N at r20
    linarith only [r20,lg,thick]
  have ry := rpow_le_rpow_of_exponent_le geo.1 (by norm_num : (13/100:ℝ)≤1/3)
  have h := le_mul_of_one_le_right (rpow_nonneg dp.le (1/3:ℝ)) geo.2.1
  change _≤H N at h
  have h0 : 0≤H N := (rpow_nonneg dp.le _).trans h
  change 6400/C≤ShortDescent.scale N at big
  have magn := mul_le_mul_of_nonneg_right ((div_le_iff₀ Cp).mp big) h0
  have base := mul_le_mul_of_nonneg_right range.1 Cp.le
  have al : log (childY N:ℝ)=ShortDescent.smoothLog N := by simp [childY,ShortDescent.smoothLog,log_pow]
  have radial : 100*R N≤C*log (childY N:ℝ) := by
    rw [al]; unfold ShortDescent.work at base
    have ratio : R N≤H N := ry.trans h
    nlinarith only [base,magn,ratio]
  have square := mul_le_mul_of_nonneg_right j2 jp.le
  have pi := le_mul_of_one_le_left (sq_nonneg j) (by linarith only [Real.pi_gt_three] : 1≤Real.pi)
  have tails : tail j≤exp (-(80*R N)) := exp_le_exp.mpr (by nlinarith only [pi,square,rj,jp])
  exact ⟨j2,r20,rj,mild,mesh,radial,tails⟩

def threshold (N : ℕ) (X : ℝ) := X/exp (100*R N)

private theorem compareCut {N : ℕ} {C X : ℝ} (X0 : 0≤X)
    (cut : 100*R N≤C*log (childY N:ℝ)) : X/(childY N:ℝ)^C≤threshold N X := by
  have yp : 0<(childY N:ℝ) := by unfold childY; push_cast; positivity
  apply div_le_div_of_nonneg_left X0 (exp_pos _)
  rw [rpow_def_of_pos yp,mul_comm (log (childY N:ℝ))]
  exact exp_le_exp.mpr cut

/-- Compute the scalar Rankin and endpoint errors at the capital radius.
The period is the actual unit period at a single source observation. -/
theorem scalarPrice (C : ℝ) (Cp : 0<C) : ∀ᶠ N : ℕ in atTop,
    ∀ (h b : ℕ) (t T : ℝ),0<h → (parentV N:ℝ)/2≤b → b≤parentV N →
    0≤t → t≤1 → h≤ShortScorePhysicalWidth.fieldM N*parentV N → 0<T →
    let X := ShortScorePhysicalWidth.outer N 1 h b t
    X=FifthRadialDensity.outerWidth N T →
    let τ := ScaleUnitSieve.tau (z N)
    0<U N 2048 ∧ 0<τ ∧ τ<1 ∧ thetaError (T/h)≤1/2 ∧
    X/(childY N:ℝ)^C≤threshold N X ∧
    4*((U N 2048:ℝ)^(-τ)*SmoothEuler.euler (z N) (-1+τ)+2*((U N 2048:ℝ)*z N)*((h:ℝ)/T))+
      2*((h:ℝ)/T+2*threshold N X/T)+8*tail (N.size:ℝ)≤exp (-(75*R N)) := by
  filter_upwards [scales C Cp,geometry,
    ShortScorePhysicalWidth.fittedCells C 1 Cp.le zero_lt_one,
    FifthScoreTail.prices 2048 1 (by norm_num) zero_lt_one,
    FifthScoreTail.actual 2048 1 (by norm_num) zero_lt_one,
    ShortScoreDenominator.prices 2048 1 (by norm_num) zero_lt_one] with N costs geo fits prices raw laws
  intro h b t T hp strip box t0 t1 height Tp X scaleId τ
  obtain ⟨jl,r20,_rj,bits,rmesh,radial,tailBound⟩ := costs
  have hr : (0:ℝ)<h := Nat.cast_pos.mpr hp
  have jp : (0:ℝ)<N.size := by linarith only [jl]
  have Xp : 0<X := by rw [scaleId]; exact mul_pos (mul_pos (by norm_num) (pow_pos jp _)) Tp
  have yp : 1≤(childY N:ℝ) := by exact_mod_cast (show 1≤childY N by unfold childY;exact Nat.one_le_pow _ _ (by decide))
  have Vp : 1≤parentV N := by unfold parentV;exact Nat.one_le_pow _ _ (by decide)
  have det : 1*1≤2*childY N*(parentV N)^2 := by
    have y : 1≤childY N := by exact_mod_cast yp
    have v := Nat.one_le_pow 2 _ Vp
    nlinarith only [Nat.mul_le_mul y v]
  let η := exp (-(ShortDescent.meshCost N))
  let len := ShortScorePhysicalWidth.integerLength X η
  have posη : 0<η := exp_pos _
  have top : X/(2*(childY N:ℝ)^C)≤X :=
    div_le_self Xp.le (by linarith only [one_le_rpow yp Cp.le])
  obtain ⟨_,lp,_,_,_,ru,_,_,wb⟩ := fits 1 h b 1 t X η (by decide) hp (by decide) strip box det
    t0 t1 (ShortScorePhysicalWidth.fieldStrip N h height) top le_rfl (show η/3≤η by linarith only [posη]) le_rfl
  have x0 : (0:ℝ)<⌊X⌋₊ := by exact_mod_cast (fits 1 h b 1 t X η (by decide) hp (by decide) strip box det
    t0 t1 (ShortScorePhysicalWidth.fieldStrip N h height) top le_rfl (show η/3≤η by linarith only [posη]) le_rfl).1
  have sub : (len:ℝ)≤T := by
    have lenU := (div_le_iff₀ x0).mp ru
    have FF := mul_le_mul_of_nonneg_left (Nat.floor_le Xp.le) (show 0≤2*η by linarith only [posη])
    have rE : η≤1/exp (R N) := by simpa only [one_div,←exp_neg] using exp_le_exp.mpr (neg_le_neg rmesh)
    have bitCap := (le_div_iff₀ (exp_pos (R N))).mp rE
    have prod := mul_le_mul_of_nonneg_left bits posη.le
    change X=8*(N.size:ℝ)^11*T at scaleId
    change (len:ℝ)≤2*η*(⌊X⌋₊:ℝ) at lenU
    have insert : 2*η*(⌊X⌋₊:ℝ)≤2*η*X := FF
    have price : 16*η*(N.size:ℝ)^11≤1 := by nlinarith only [prod,bitCap,mul_nonneg posη.le (pow_nonneg jp.le 11)]
    have follow := lenU.trans insert
    rw [scaleId] at follow
    nlinarith only [follow,mul_le_mul_of_nonneg_right price Tp.le]
  obtain ⟨_zp,Up,τp,_zr,plain,_,_⟩ := prices h len hp lp wb
  have shape := laws h len hp lp wb
  have all := (raw h len hp lp wb).2.2
  let e := exp (-(80*R N))
  have en := (exp_pos (-(80*R N))).le
  have lrp := (Nat.cast_pos.mpr lp : (0:ℝ)<len)
  have flat := (div_le_div_of_nonneg_left hr.le lrp sub).trans plain
  have tiny : e≤1/2 := by
    dsimp [e];rw [exp_neg,←one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith only [Real.add_one_le_exp (80*R N),r20]
  have H0 : 0≤H N := mul_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) (zero_le_one.trans geo.2.1)
  have cost := exp_le_exp.mpr (show -(2*2048*H N+80*R N)≤ -(80*R N) by linarith only [H0])
  have u0 : 0≤(U N 2048:ℝ)^(-τ) := rpow_nonneg (Nat.cast_nonneg _) _
  have eu := mul_le_mul_of_nonneg_left (SmoothEuler.tilted (z N) τp shape.2.1 shape.2.2.1) u0
  have edge := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hr.le lrp sub)
    (mul_nonneg (Nat.cast_nonneg (U N 2048): (0:ℝ)≤U N 2048) (Nat.cast_nonneg (z N)))
  change 2*((U N 2048:ℝ)^(-τ)*(1+1/τ)^(SmoothEuler.tiltConstant 1)+(U N 2048:ℝ)*z N*((h:ℝ)/len))≤_ at all
  have rate : 0≤(U N 2048:ℝ)^(-τ)*SmoothEuler.euler (z N) (-1+τ) :=
    mul_nonneg u0 (SmoothEuler.eulerPos _ (by linarith only [shape.2.1] : -1+τ<0)).le
  change (U N 2048:ℝ)^(-τ)*SmoothEuler.euler (z N) (-1+τ)≤(U N 2048:ℝ)^(-τ)*(1+1/τ)^(SmoothEuler.tiltConstant 1) at eu
  have pair := all.trans cost
  have margin : 32*e≤exp (-(75*R N)) := by
    have gain : (32:ℝ)≤exp (5*R N) := by linarith only [Real.add_one_le_exp (5*R N),r20]
    exact (mul_le_mul_of_nonneg_right gain en).trans_eq (by rw [←exp_add];congr 1;ring)
  have cut : 2*threshold N X/T≤e := by
    change X=8*(N.size:ℝ)^11*T at scaleId
    unfold threshold
    rw [scaleId]
    have bt : 16*(N.size:ℝ)^11≤exp (20*R N) := by
      have g := exp_le_exp.mpr (show R N≤20*R N by linarith only [r20])
      nlinarith only [bits.trans g,pow_nonneg jp.le 11]
    have ee : exp (20*R N)=e*exp (100*R N) := by dsimp [e];rw [←exp_add];congr 1;ring
    rw [ee] at bt
    calc
      _ = (16*(N.size:ℝ)^11)/exp (100*R N) := by field_simp <;> ring
      _ ≤ e := (div_le_iff₀ (exp_pos _)).mpr bt
  have two : 2≤T/h := (le_div_iff₀ hr).mpr (by
    have z := (div_le_iff₀ Tp).mp (flat.trans tiny)
    linarith only [z])
  refine ⟨Up,τp,lt_of_le_of_lt shape.2.1 (by norm_num),
    (thetaErrorAntitone (by norm_num : (0:ℝ)<2) two).trans GaussianContent.flatTwo,
    compareCut Xp.le radial,?_⟩
  change _≤e at pair flat tailBound
  apply le_trans _ margin
  nlinarith only [pair,edge,eu,flat,cut,tailBound,rate,en]


def exceptional (N h : ℕ) (X : ℝ) (m : ℤ) : ℝ :=
  PhysicalScalarException.test h (z N) (U N 2048) (threshold N X) X m

def failedOr {d : ℕ} (f : (Fin d→ℤ)→ℝ) (xs : List (Option ℤ)) : ℝ :=
  if xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode d xs)
    then f (PhysicalFiniteSampler.decode d xs) else 1

theorem kernelFactor {n j : ℕ} (big : 2000≤(j:ℝ)) (small : n+2≤j)
    {a b σ : ℝ} (ap : 0≤a) (ab : a≤b) (bp : 0<b) (vb : b≤σ/(2*j)) :
    let s := σ/sqrt (a^2+b^2)
    thetaError s<1 ∧ (1+thetaError s)^(n+1)/(1-thetaError s)^(n+1)≤2 := by
  intro s
  have jp : (0:ℝ)<j := by linarith only [big]
  have rootPos := sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_pos bp))
  have bound : sqrt (a^2+b^2)≤2*b := by
    apply (sqrt_le_iff).mpr
    refine ⟨by linarith only [bp],?_⟩
    nlinarith only [pow_le_pow_left₀ ap ab 2,sq_nonneg b]
  have vb' := (le_div_iff₀ (by positivity : (0:ℝ)<2*j)).mp vb
  have sLow : (j:ℝ)≤s := (le_div_iff₀ rootPos).mpr (by
    nlinarith only [vb',mul_le_mul_of_nonneg_left bound jp.le])
  have fine := (thetaErrorAntitone (by norm_num : (0:ℝ)<2) ((by linarith only [big] : (2:ℝ)≤j).trans sLow)).trans GaussianContent.flatTwo
  have nn : (n:ℝ)+2≤j := by exact_mod_cast small
  have arg : 0<1024*((n+1:ℕ)+1:ℝ) := by positivity
  have lp := log_le_sub_one_of_pos arg
  have js := pow_le_pow_left₀ jp.le sLow 2
  have pi := le_mul_of_one_le_left (sq_nonneg s) (by linarith only [pi_gt_three] : 1≤Real.pi)
  have jp2 := mul_le_mul_of_nonneg_right big jp.le
  have price : 0+log (1024*((n+1:ℕ)+1:ℝ))≤Real.pi*s^2 := by
    push_cast at lp ⊢
    nlinarith only [nn,js,jp2,pi,lp,jp.le]
  have ratio := GaussianErrorPrices.tilted (n+1) s 0 (jp.trans_le sLow) le_rfl price
  rw [neg_zero,exp_zero] at ratio
  exact ⟨by linarith only [fine],by linarith only [ratio]⟩

theorem sigmaBound {N b : ℕ} (Vb : b≤parentV N) (jl : 2000≤(N.size:ℝ)) :
    (b:ℝ)≤(ShortScorePhysicalWidth.sigma N:ℝ)/(2*N.size) := by
  let j := (N.size:ℝ)
  let V := (parentV N:ℝ)
  have vp : 1≤V := by dsimp [V]; exact_mod_cast (show 1≤parentV N by unfold parentV;exact Nat.one_le_pow _ _ (by decide))
  have j2 : 2≤j := by linarith only [jl]
  have jp : 0<j := by linarith only [j2]
  have jj : 1≤j := by linarith only [j2]
  have v2 := le_self_pow₀ vp (by decide : (2:ℕ)≠0)
  have j10 := pow_le_pow_right₀ jj (by decide : 2≤10)
  have price := mul_le_mul_of_nonneg_right j2 jp.le
  have jpay : 2*j≤j^10 := by nlinarith only [price,j10]
  have bv : (b:ℝ)≤V := by dsimp [V]; exact_mod_cast Vb
  have q := mul_le_mul (bv.trans v2) jpay (mul_nonneg (by norm_num) jp.le) (sq_nonneg V)
  apply (le_div_iff₀ (by linarith only [jp] : 0<2*j)).mpr
  simpa only [ShortScorePhysicalWidth.sigma,Nat.cast_mul,Nat.cast_pow,V,j] using q

/-- A bad scalar score or radius is rare on the original finite field tape,
including coordinate exhaustion. The displayed centre is the fixed polynomial
at the point before the random perturbation. -/
theorem scalarActual (C : ℝ) (Cp : 0<C) : ∀ᶠ N : ℕ in atTop,
    ∀ (n a b : ℕ) (F k : ℤ), n+2=mainDegree N → n+2≤N.size →
    a.Coprime b → a≤b → 0<b → (parentV N:ℝ)/2≤b → b≤parentV N →
    k≠0 → k.natAbs≤ShortScorePhysicalWidth.fieldM N*parentV N →
    let X := ShortScorePhysicalWidth.outer N 1 k.natAbs b ((a:ℝ)/b)
    |(F:ℝ)|≤X/2 →
    let val := fun c => F+k*ScalarCoefficientPlane.target n a b c
    DyadicCoefficientDraw.tape (ShortScorePhysicalWidth.sigma N) N.size (n+2)
       (failedOr (fun c => exceptional N k.natAbs X (val c))) ≤exp (-(70*R N)) := by
  filter_upwards [scales C Cp,scalarPrice C Cp] with N costs price
  intro n a b F k deg dsmall prim ab bp bLow bV kn hV X center val
  let j := N.size
  let σ := ShortScorePhysicalWidth.sigma N
  have sr := sigmaBound bV costs.1
  have jr : 2000≤(j:ℝ) := costs.1
  have j1 : (1:ℝ)≤j := by linarith only [jr]
  have jpos : 0<j := by exact_mod_cast (show (0:ℝ)<j by linarith only [jr])
  have jl : 64≤j := by exact_mod_cast (show (64:ℝ)≤j by linarith only [jr])
  have b0 := (Nat.cast_pos.mpr bp : (0:ℝ)<b)
  have s0 : 0<σ := by
    dsimp only [σ,ShortScorePhysicalWidth.sigma]
    apply Nat.mul_pos
    · apply Nat.pow_pos; unfold parentV; exact Nat.pow_pos (by decide : 0<2)
    · exact Nat.pow_pos jpos
  have ss : (1:ℝ)≤σ := by exact_mod_cast s0
  let rt : ScalarConditioned.Root := ⟨F,k,1,0,F,by decide,kn,⟨1,0,by ring⟩,by ring⟩
  let t := (a:ℝ)/b
  let h := k.natAbs
  let S := (σ:ℝ)*((b:ℝ)^(n+1)*‖EvaluationPlane.row (n+2) t‖)
  let T := PhysicalScalarException.width rt S
  have hpos := Int.natAbs_pos.mpr kn
  have widthEq : T=S*(h:ℝ) := by simp only [T,PhysicalScalarException.width,rt,h,Int.cast_one,div_one,Nat.cast_natAbs,Int.cast_abs]
  have Tpos : 0<T := by
    rw [widthEq]
    exact mul_pos (mul_pos (zero_lt_one.trans_le ss) (mul_pos (pow_pos b0 _) (norm_pos_iff.mpr (EvaluationPlane.rowNonzero _ _)))) (Nat.cast_pos.mpr hpos)
  have Xeq : X=FifthRadialDensity.outerWidth N T := by
    rw [widthEq]
    dsimp only [X,ShortScorePhysicalWidth.outer,S,t,σ,FifthRadialDensity.outerWidth]
    rw [←deg]
    simp only [Nat.cast_one,div_one,show n+2-1=n+1 by omega,h]
    ring
  have t0 : 0≤t := div_nonneg (Nat.cast_nonneg _) b0.le
  have t1 : t≤1 := (div_le_one b0).mpr (Nat.cast_le.mpr ab)
  obtain ⟨Up,τp,τ1,flat,_radial,numeric⟩ := price h b t T hpos bLow bV t0 t1 hV Tpos Xeq
  have sBound := kernelFactor jr dsmall (Nat.cast_nonneg a) (Nat.cast_le.mpr ab) b0 sr
  obtain ⟨u,v,bez⟩ := prim.isCoprime
  have cover : |(rt.F:ℝ)/rt.q|+(j:ℝ)*T≤X := by
    simp only [rt,Int.cast_one,div_one]
    have J := le_self_pow₀ j1 (by decide : (11:ℕ)≠0)
    have pos := pow_nonneg (zero_le_one.trans j1) 11
    have scale := mul_le_mul_of_nonneg_right (show (j:ℝ)≤4*(j:ℝ)^11 by linarith only [J,pos]) Tpos.le
    rw [Xeq] at center ⊢
    dsimp only [FifthRadialDensity.outerWidth] at center ⊢
    change |(F:ℝ)|≤8*(j:ℝ)^11*T/2 at center
    linarith only [center,scale]
  have Xpos : 0≤X := by rw [Xeq]; exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) 11)) Tpos.le
  have x0 : 0≤threshold N X := div_nonneg Xpos (exp_pos _).le
  have mass := PhysicalScalarException.badMass rt n a b u v (Int.natCast_pos.mpr bp) bez ss (z N) (U N 2048) Up
    j (threshold N X) X (ScaleUnitSieve.tau (z N)) (Nat.cast_nonneg _) x0 τp τ1 sBound.1 flat cover
  let f := fun c => exceptional N h X (val c)
  have sup (z : ℤ) : z∈rt.allowed := by change (1:ℤ)∣_; exact one_dvd _
  have valid (c : Fin (n+2)→ℤ) : rt.divide (ScalarCoefficientPlane.target n a b c)=val c := by
    simp [rt,ScalarConditioned.Root.divide,val]
  unfold FibreWeights.conditioned at mass
  simp only [Set.indicator_of_mem (sup _),valid,mul_one] at mass
  have cash := (abs_le.mp mass).2
  simp only [Int.cast_natCast] at cash
  change FibreWeights.mean (CoefficientLaw.raw σ) f≤_ at cash
  have cap : FibreWeights.mean (CoefficientLaw.raw σ) f≤2*exp (-(75*R N)) :=
    cash.trans (by
      apply (mul_le_mul_of_nonneg_left numeric (by
        apply div_nonneg (pow_nonneg (by linarith only [thetaErrorNonneg (show 0<(σ:ℝ)/sqrt ((a:ℝ)^2+(b:ℝ)^2) by
          exact div_pos (zero_lt_one.trans_le ss) (sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos b0))))]) _)
          (pow_pos (sub_pos.mpr sBound.1) _).le)).trans
      exact mul_le_mul_of_nonneg_right sBound.2 (exp_pos _).le)
  have bound (c) : 0≤f c ∧ f c≤1 := by dsimp only [f,exceptional,PhysicalScalarException.test];split <;> norm_num
  have bounded (xs) : 0≤failedOr f xs ∧ failedOr f xs≤1 := by
    unfold failedOr
    split
    · exact bound _
    · norm_num
  have actual := DyadicCoefficientDraw.original j σ (n+2) jl s0 dsmall (failedOr f) bounded
  rw [VectorCoefficientLaw.physical ss _ _ bounded] at actual
  simp only [failedOr,PhysicalFiniteSampler.inverse,if_true] at actual
  change |DyadicCoefficientDraw.tape σ j (n+2) (failedOr f)-FibreWeights.mean (CoefficientLaw.raw σ) f|≤_ at actual
  have j2 := mul_le_mul_of_nonneg_right jr (zero_le_one.trans j1)
  have grow := pow_le_pow_right₀ j1 (by decide : 2≤10)
  have rj : R N≤(j:ℝ) := costs.2.2.1
  have δ := exp_le_exp.mpr (show -((j:ℝ)^10)≤ -(75*R N) by nlinarith only [j2,grow,rj,j1])
  have gain : (3:ℝ)≤exp (5*R N) := by linarith only [Real.add_one_le_exp (5*R N),costs.2.1]
  have pivot := mul_le_mul_of_nonneg_right gain (exp_pos (-(75*R N))).le
  rw [←exp_add,show 5*R N+ -(75*R N)= -(70*R N) by ring] at pivot
  change DyadicCoefficientDraw.tape σ j (n+2) (failedOr f)≤_
  linarith only [(abs_le.mp actual).2,cap,δ,pivot]


open FifthIncoming FifthSourcePairCase FifthOwnSeparated

/-- The proxy mass and the exceptional indicator use the same field tape
as the actual smoothness test. Both pointwise statements include exhaustion. -/
theorem ownControl (rh : RiemannHypothesis) (C : ℝ) (Cp : 0<C) :
    ∀ᶠ N : ℕ in atTop, ∀(n Q r P p y : ℕ) (c e : ℕ→ℤ),
    n+2=mainDegree N →
    let M := ShortScorePhysicalWidth.fieldM N
    let V := parentV N
    Q∈fieldPrimes M → r∈offsets M → p∈sourcePrimes P →
    FifthBaseCenter.homogeneous c (n+2) (r:ℤ) (Q:ℤ)=N →
    (∀j : ℕ,0<j → j≤n+2 → |(c j:ℝ)|≤(Q:ℝ)/2) →
    (∀j,0≤e j ∧ e j≤1) →
    let f := fixed n Q r c e
    ∀v : ℕ×ℕ, v∈ownPoints y M V p Q r →
    let X := ownRadius N n Q r v
    let d := FifthRadialDensity.ρ N ⌊X⌋₊
    let h := (FifthSourceUnit.step Q r v).natAbs
    let value := fun a : Fin (n+2)→ℤ => FieldIncidences.evaluation (FifthIncoming.sampledForm Q r f (VectorCoefficientLaw.listed a)) v
    let U := DyadicSearchLaw.completed (fun a => FifthOwnProxy.proxy N h X C (value a).natAbs)
    let B := failedOr (fun a => exceptional N h X (value a))
    let K := 2*(D N)^(64*(C+2)+1)
    DyadicCoefficientDraw.tape (ShortScorePhysicalWidth.sigma N) N.size (n+2) B≤exp (-(70*R N)) ∧
    0<d ∧ (∀xs, 0≤U xs ∧ U xs≤K*d ∧
      |U xs-d|≤d/64+(K+1)*d*B xs) := by
  filter_upwards [scalarActual C Cp,FifthOwnProxy.point rh C Cp,coefficientPrices,FifthBaseCenter.centerBound,
    ownDensityFloor rh,scales C Cp,geometry] with N actual proxyBound sizes centerBound positive costs geo
  intro n Q r P p y c e deg M V hQ hr hp anchor digits bits f v hv X d h value U B K
  with_reducible
    have pool := @ownMem y M V P p Q r hp v hv
    obtain ⟨_,ab,prim,_,vd,_⟩ := @sourcePointGeometry 1 y M V P Q r 0 hQ hr v pool
    obtain ⟨sta,staL,hcap⟩ := @pointSteps 1 y M V P Q r 0 v pool
    have pos := @FifthSourceUnit.stepPositive 1 y M V P Q r 0 v pool
    have dFloor := positive n P p Q r y deg hQ hr hp v hv
  let k := FifthSourceIdealPair.multiplier Q r v
  let F := FieldIncidences.evaluation f v
  let t := (v.1:ℝ)/v.2
  have kEq : k= -FifthSourceUnit.step Q r v := by simp [k,FifthSourceUnit.step]
  have hEq : k.natAbs=h := by rw [kEq];exact Int.natAbs_neg _
  have kn : k≠0 := by rw [kEq];exact neg_ne_zero.mpr pos.ne'
  have hPos : 0<h := Int.natAbs_pos.mpr pos.ne'
  have bp : 0<v.2 := (Nat.zero_le _).trans_lt ab
  have br : (0:ℝ)<v.2 := Nat.cast_pos.mpr bp
  have bV := denominatorLe vd
  have b2 : V≤2*v.2 := by have b := (denominatorData vd).2.1; omega
  have b2r : (V:ℝ)≤2*v.2 := by exact_mod_cast b2
  have lo : (V:ℝ)/2≤v.2 := by linarith only [b2r]
  have width : ShortScorePhysicalWidth.outer N 1 h v.2 t=X := by
    dsimp only [X,ShortScorePhysicalWidth.outer,ownRadius]
    rw [←deg]
    simp only [h,Nat.cast_natAbs,Int.cast_abs,abs_of_pos (Int.cast_pos.mpr pos : 0<(FifthSourceUnit.step Q r v:ℝ)),
      Nat.cast_one,div_one,show n+2-1=n+1 by omega,t,FifthRadialDensity.outerWidth]
    ring
  have ah : M*V≤8*h := by
    have sa : -((Q:ℝ)*v.1-(r:ℝ)*v.2)≤|((Q:ℝ)*v.1-(r:ℝ)*v.2)| := neg_le_abs _
    have sh' : (FifthSourceUnit.step Q r v:ℝ)=2*|((Q:ℝ)*v.1-(r:ℝ)*v.2)| := by exact_mod_cast sta
    have hv' : (h:ℝ)=(FifthSourceUnit.step Q r v:ℝ) := by
      simp only [h,Nat.cast_natAbs,Int.cast_abs,abs_of_pos (Int.cast_pos.mpr pos : 0<(FifthSourceUnit.step Q r v:ℝ))]
    have rr : (M:ℝ)*V≤8*(h:ℝ) := by linarith only [sa,staL,sh',hv']
    exact_mod_cast rr
  have field := fieldPrimeData hQ
  have f3 : 3*M<4*Q := by omega
  have fc := centerBound Q r v.1 v.2 1 h c e field.1.pos f3 field.2.2 (offsetLt hQ hr).le (by decide)
    bp ab.le bV ah (deg ▸ anchor) (deg ▸ digits) bits
  rw [Nat.cast_one,div_one,←deg,width] at fc
  have fc' : |(F:ℝ)|≤X/2 := by simpa only [F,f,FifthSourcePairCase.evaluate] using fc
  obtain ⟨_jl,degreeSize,_,_,_,_⟩ := sizes
  have nj : n+2≤N.size := by omega
  have zero (a : Fin (n+2)→ℤ) :
      value a=F+k*ScalarCoefficientPlane.target n v.1 v.2 a := FifthSourceIdealPair.listedObservation f v a
  have law := actual n v.1 v.2 F k deg nj prim ab.le bp lo bV kn (hEq.symm ▸ hcap)
  rw [hEq,width] at law
  specialize law fc'
  have success : DyadicCoefficientDraw.tape (ShortScorePhysicalWidth.sigma N) N.size (n+2) B≤
      exp (-(70*R N)) := by
    change DyadicCoefficientDraw.tape _ _ _ (failedOr (fun a => exceptional N h X (value a)))≤_
    simpa only [zero] using law
  have dp : 0<d := (exp_pos _).trans_le dFloor
  have K0 : 0≤K := mul_nonneg (by norm_num) (rpow_nonneg (zero_le_one.trans geo.1) _)
  have rad := compareCut (show 0≤X by
    dsimp only [X,ownRadius,FifthRadialDensity.outerWidth]
    apply mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) 11))
    apply mul_nonneg _ (norm_nonneg _)
    apply mul_nonneg _ (pow_nonneg (Nat.cast_nonneg _) _)
    exact mul_nonneg (Int.cast_pos.mpr pos).le (Nat.cast_nonneg _)) costs.2.2.2.2.2.1
  have guard := proxyBound h v.2 t hPos lo bV (div_nonneg (Nat.cast_nonneg _) br.le)
    ((div_le_one br).mpr (Nat.cast_le.mpr ab.le)) hcap
  rw [width] at guard
  refine ⟨success,dp,?_⟩
  intro xs
  by_cases hit : xs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode (n+2) xs)
  · let a := PhysicalFiniteSampler.decode (n+2) xs
    let w := value a
    have uEq : U xs=FifthOwnProxy.proxy N h X C w.natAbs := if_pos hit
    have bEq : B xs=exceptional N h X w := if_pos hit
    obtain ⟨un,um,typ⟩ := guard w.natAbs
    rw [uEq,bEq]
    refine ⟨un,um,?_⟩
    let unit := FifthOwnProxy.proxy N h X C w.natAbs
    change |unit-d|≤d/64+(K+1)*d*exceptional N h X w
    change unit≤K*d at um
    by_cases bad : PhysicalScalarException.event h (z N) (ShortScoreDenominator.U N 2048) (threshold N X) X w
    · have val : exceptional N h X w=1 := if_pos bad
      rw [val,mul_one,abs_le]
      constructor <;> nlinarith only [un,um,dp,mul_nonneg K0 dp.le]
    · have val : exceptional N h X w=0 := if_neg bad
      rw [val,mul_zero,add_zero]
      change ¬(_ ∨ _ ∨ _) at bad
      push_neg at bad
      have absW : (w.natAbs:ℝ)=|(w:ℝ)| := by simp only [Nat.cast_natAbs,Int.cast_abs]
      obtain ⟨score,bot,top⟩ := bad
      have approx := typ score (rad.trans_lt (absW.symm ▸ bot)) (absW.symm ▸ bot) (absW.symm ▸ top)
      change |unit/d-1|≤1/64 at approx
      rw [show unit/d-1=(unit-d)/d by field_simp,abs_div,abs_of_pos dp] at approx
      linarith only [(div_le_iff₀ dp).mp approx]
  · have uEq : U xs=0 := if_neg hit
    have bEq : B xs=1 := if_neg hit
    rw [uEq,bEq,zero_sub,abs_neg,abs_of_pos dp,mul_one]
    refine ⟨le_rfl,mul_nonneg K0 dp.le,?_⟩
    nlinarith only [dp,mul_nonneg K0 dp.le]

end FifthOwnProxyLaw
#print axioms FifthOwnProxyLaw.scalarPrice
#print axioms FifthOwnProxyLaw.scalarActual
#print axioms FifthOwnProxyLaw.ownControl
