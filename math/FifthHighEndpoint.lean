module

public import FifthHighBoxes

@[expose] public section

/-! Astra 6.2. Actual retained endpoints along the common high prefix.
The coefficient width remains the original field's width. -/
noncomputable section
namespace FifthHighEndpoint
open Filter Real Finset IntegerInputScales FifthWindowCase FifthChildAlgebra FifthHighBoxes
open scoped Topology Classical BigOperators
set_option maxRecDepth 5500
set_option maxHeartbeats 2000000

theorem rowLower {d : ℕ} (dp : 0<d) (t : ℝ) : 1≤‖EvaluationPlane.row d t‖ := by
  let i : Fin d := ⟨0,dp⟩
  simpa only [i,EvaluationPlane.row_apply,pow_zero,abs_one] using
    EvaluationPlane.coordinateBound (EvaluationPlane.row d t) i

theorem rowUpper {d : ℕ} (dp : 0<d) {t : ℝ} (t0 : 0≤t) (t1 : t≤1) :
    ‖EvaluationPlane.row d t‖≤d := by
  have w (i : Fin d) : ‖EvaluationPlane.row d t i‖^2≤1 := by
    rw [EvaluationPlane.row_apply,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg t0 _)]
    exact pow_le_one₀ (n := 2) (pow_nonneg t0 _) (pow_le_one₀ (n := _) t0 t1)
  have s : (∑i : Fin d, ‖EvaluationPlane.row d t i‖^2)≤(d:ℝ) := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using
      Finset.sum_le_sum (s:=Finset.univ) (fun i _ => w i)
  rw [PiLp.norm_eq_of_L2]
  have d1 : (1:ℝ)≤d := by exact_mod_cast dp
  exact (sqrt_le_sqrt s).trans ((sqrt_le_left (zero_le_one.trans d1)).mpr
    (le_self_pow₀ d1 (by decide : (2:ℕ)≠0)))

theorem outerLog {N q h b : ℕ} {t : ℝ} (np : 0<N) (qp : 0<q) (hp : 0<h) (bp : 0<b) :
    0<ShortScorePhysicalWidth.outer N q h b t ∧
    log (ShortScorePhysicalWidth.outer N q h b t)=
      log 8+21*log (N.size:ℝ)+2*log (parentV N:ℝ)+log (h:ℝ)+
        ((mainDegree N-1:ℕ):ℝ)*log (b:ℝ)+log ‖EvaluationPlane.row (mainDegree N) t‖-log (q:ℝ) := by
  let j := (N.size:ℝ)
  let V := (parentV N:ℝ)
  let row := ‖EvaluationPlane.row (mainDegree N) t‖
  let k := mainDegree N-1
  have dP : 0<mainDegree N := (by decide : 0<3).trans_le (ActualFieldDegree.rounding _).2.1
  have jr : 0<j := Nat.cast_pos.mpr (Nat.size_pos.mpr np)
  have vr : 0<V := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have hr : 0<(h:ℝ) := Nat.cast_pos.mpr hp
  have br : 0<(b:ℝ) := Nat.cast_pos.mpr bp
  have qr : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have rr := zero_lt_one.trans_le (rowLower dP t)
  have r1 := mul_pos (by norm_num : (0:ℝ)<8) (pow_pos jr 11)
  have r2 := mul_pos r1 (mul_pos (pow_pos vr 2) (pow_pos jr 10))
  have r3 := mul_pos r2 hr
  have r4 := mul_pos r3 (pow_pos br k)
  have r5 := mul_pos r4 rr
  have expand : ShortScorePhysicalWidth.outer N q h b t=8*j^11*(V^2*j^10)*h*(b:ℝ)^k*row/q := by
    dsimp only [ShortScorePhysicalWidth.outer,ShortScorePhysicalWidth.sigma,j,V,k,row]
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
  rw [expand]
  refine ⟨div_pos r5 qr,?_⟩
  rw [log_div r5.ne' qr.ne',log_mul r4.ne' rr.ne',log_mul r3.ne' (pow_ne_zero _ br.ne'),
    log_mul r2.ne' hr.ne',log_mul r1.ne' (mul_pos (pow_pos vr 2) (pow_pos jr 10)).ne',
    log_mul (by norm_num) (pow_ne_zero _ jr.ne'),log_mul (pow_ne_zero _ vr.ne') (pow_ne_zero _ jr.ne')]
  simp only [log_pow,Nat.cast_ofNat]
  dsimp only [j,V,row,k]
  ring

/-- Integer lower endpoints of every retained high-box cell, with the
actual original Gaussian and the incoming prime removed once. -/
theorem retained (C : ℝ) (C0 : 0≤C) : ∀ᶠ N : ℕ in atTop,
    ∀ (e q h b : ℕ) (t l : ℝ),high N e → e≤firstBits N → 0<q → q≤2^e → 0<h →
    h≤ShortScorePhysicalWidth.fieldM N*width N e → (width N e:ℝ)/2≤b → b≤width N e →
    0≤t → t≤1 →
    let X := ShortScorePhysicalWidth.outer N q h b t
    X/(2*(nextCutoff N e:ℝ)^C)≤l → l≤X →
    let x := ⌊l⌋₊
    let u := log (x:ℝ)/log (nextCutoff N e:ℝ)
    13≤x ∧ h≤N ∧ ((mainDegree N:ℝ)*E e)/4≤log (x:ℝ) ∧ log (x:ℝ)≤(mainDegree N:ℝ)*E e ∧
      slopeScale N/4≤u ∧ u≤3*slopeScale N := by
  have dL := (ActualFieldDegree.scale (by norm_num : (0:ℝ)<83/100)).1.eventually
    (lt_mem_nhds (by norm_num : (4/5:ℝ)<83/100))
  have dU := (ActualFieldDegree.scale (by norm_num : (0:ℝ)<83/100)).1.eventually
    (gt_mem_nhds (by norm_num : (83/100:ℝ)<1))
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  have roots := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/6)).comp Dtop
  filter_upwards [highRanges,highLower,FifthOwnRationalPopulation.mainRanges,FifthOwnSeparated.coefficientPrices,
    geometry,dL,dU,grows.eventually_ge_atTop (10000*(C+1)),roots.eventually_ge_atTop 1000,
    InputDegreeScale.logTop.eventually_ge_atTop 1,eventually_gt_atTop (0:ℕ)] with N ranges lower main coeff geo dL dU
      slopeBig rootBig logs np
  intro e q h b t l highE ele qp qTop hp hb bL bU t0 t1 X lo hi x u
  let a := slopeScale N
  let d := (mainDegree N:ℝ)
  let U := log (nextCutoff N e:ℝ)
  let M := ShortScorePhysicalWidth.fieldM N
  let J := (N.size:ℝ)
  have ev := ranges e highE ele
  have g := zero_lt_one.trans_le geo.1
  have aP : 0<a := rpow_pos_of_pos g _
  have A1 : 1≤a := one_le_rpow geo.1 (by norm_num)
  have H1 : 1≤H N := one_le_mul_of_one_le_of_one_le A1 geo.2.1
  have W1 : 1≤W N := one_le_mul_of_one_le_of_one_le A1 H1
  have Wp := zero_lt_one.trans_le W1
  have Ep : 0<E e := by linarith only [ev.muchLarger,H1]
  have dp : 0<d := Nat.cast_pos.mpr ((by decide : 0<3).trans_le (ActualFieldDegree.rounding _).2.1)
  have dl : (4/5:ℝ)*a≤d := ((lt_div_iff₀ aP).mp (show (4/5:ℝ)<d/a from dL)).le
  have du : d≤a := ((div_lt_one aP).mp (show d/a<1 from dU)).le
  have dBig : 100*(C+1)≤d := by linarith only [dl,show 10000*(C+1)≤a from slopeBig,C0]
  have aBig : 10000≤a := by linarith only [show 10000*(C+1)≤a from slopeBig,C0]
  have eBig : 3000≤E e := by linarith only [ev.muchLarger,H1]
  have d100 : 100≤d := by linarith only [dBig,C0]
  have prodBig : (300000:ℝ)≤d*E e := by
    have z := mul_le_mul d100 eBig (by norm_num : (0:ℝ)≤3000) dp.le
    linarith only [z]
  have up : 0<U := (mul_pos (by norm_num) Ep).trans_le ev.smoothLow
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have h0 : 0<(h:ℝ) := Nat.cast_pos.mpr hp
  have widthP : 0<(width N e:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have br : 0<(b:ℝ) := (half_pos widthP).trans_le bL
  have bp := Nat.cast_pos.mp br
  have yP : 0<(nextCutoff N e:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have jP : 0<J := Nat.cast_pos.mpr (Nat.size_pos.mpr np)
  have l2u : log 2≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have Jlog : log J≤3*lam N := by
    have l := IntegerInputScales.logSize np
    have w : J≤3*log (N:ℝ) := by dsimp only [J];linarith only [logs,l]
    have z := log_le_log jP w
    rw [log_mul (by norm_num) (zero_lt_one.trans_le logs).ne'] at z
    change log J≤log 3+lam N at z
    linarith only [z,geo.2.1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  change log (N.size:ℝ)≤3*lam N at Jlog
  change h≤M*width N e at hb
  have M0 : 0<(M:ℝ) := by
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (fun hz => by rw [hz,zero_mul] at hb;omega))
  have hl : log (h:ℝ)≤(5/4:ℝ)*W N+(3/5:ℝ)*E e := by
    have z := log_le_log h0 (show (h:ℝ)≤(M:ℝ)*(width N e:ℝ) by exact_mod_cast hb)
    rw [log_mul M0.ne' widthP.ne'] at z
    have mU : log (M:ℝ)≤(5/4:ℝ)*W N := main.2.2.2.2.2.1
    linarith only [z,mU,ev.widthHigh]
  have bl : E e/2-1≤log (b:ℝ) := by
    have z := log_le_log (half_pos widthP) bL
    rw [log_div widthP.ne' (by norm_num)] at z
    linarith only [z,ev.widthLow,l2u]
  have bu := (log_le_log br (Nat.cast_le.mpr bU)).trans ev.widthHigh
  have ql : log (q:ℝ)≤E e := by
    have z := log_le_log q0 (Nat.cast_le.mpr qTop)
    simpa only [Nat.cast_pow,Nat.cast_ofNat,log_pow,E] using z
  have dsize : mainDegree N≤N.size := (Nat.le_mul_of_pos_left _ (by decide : 0<8)).trans coeff.2.1
  have dlog := (log_le_log dp (Nat.cast_le.mpr dsize)).trans Jlog
  have pEq : ((mainDegree N-1:ℕ):ℝ)=d-1 := by
    dsimp only [d]
    have one : 1 ≤ mainDegree N := by
      have three : 3 ≤ mainDegree N := (ActualFieldDegree.rounding _).2.1
      exact (by decide : 1 ≤ 3).trans three
    rw [Nat.cast_sub one,Nat.cast_one]
  have d1 : 1≤d := by linarith only [dBig,C0]
  have m0 : 0≤d-1 := sub_nonneg.mpr d1
  obtain ⟨Xp,z⟩ := outerLog np qp hp bp (t:=t)
  rw [pEq] at z
  have low : d*E e/3≤log X := by
    have noise : 0≤log 8+21*log J+2*log (parentV N:ℝ)+log (h:ℝ)+log ‖EvaluationPlane.row (mainDegree N) t‖ := by
      exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (log_nonneg (by norm_num))
        (mul_nonneg (by norm_num) (log_nonneg (Nat.one_le_cast.mpr (Nat.size_pos.mpr np)))))
        (mul_nonneg (by norm_num) (log_nonneg (Nat.one_le_cast.mpr (Nat.pow_pos (by decide))))))
        (log_nonneg (Nat.one_le_cast.mpr hp))) (log_nonneg (rowLower ((by decide : 0<3).trans_le (ActualFieldDegree.rounding _).2.1) t))
    have cost := mul_le_mul_of_nonneg_left bl m0
    have p := mul_le_mul_of_nonneg_right d100 Ep.le
    have payD := mul_le_mul_of_nonneg_left (show 100≤E e by linarith only [eBig]) dp.le
    change _≤log (ShortScorePhysicalWidth.outer N q h b t)
    nlinarith only [z,noise,cost,ql,p,payD]
  have big := lower e highE
  have de : 100*W N≤d*E e := by
    let s := (D N)^(1/6:ℝ)
    have s0 : 0≤s := rpow_nonneg g.le _
    have p := mul_le_mul dl big (div_nonneg (mul_nonneg s0 (zero_le_one.trans H1)) (by norm_num)) dp.le
    have t := mul_le_mul_of_nonneg_right (show 1000≤s from rootBig) Wp.le
    change _≤ d*E e at p
    change (4/5:ℝ)*a*(s*H N/2)≤d*E e at p
    change 1000*(a*H N)≤s*(a*H N) at t
    change 100*(a*H N)≤_
    nlinarith only [p,t,aP.le,H1,s0]
  have upper : log X≤d*E e := by
    have rowU := (log_le_log (zero_lt_one.trans_le (rowLower ((by decide : 0<3).trans_le (ActualFieldDegree.rounding _).2.1) t))
      (rowUpper ((by decide : 0<3).trans_le (ActualFieldDegree.rounding _).2.1) t0 t1)).trans dlog
    change log ‖EvaluationPlane.row (mainDegree N) t‖≤3*lam N at rowU
    have hV : log (parentV N:ℝ)≤(9/20:ℝ)*W N := main.2.2.2.1
    have lamW : 100*lam N≤W N := by
      have lam0 := zero_le_one.trans geo.2.1
      change _≤a*(a*lam N)
      exact (mul_le_mul_of_nonneg_right (show 100≤a by linarith only [aBig]) lam0).trans
        (le_mul_of_one_le_left (mul_nonneg aP.le lam0) A1)
    have qz := log_nonneg (Nat.one_le_cast.mpr qp : (1:ℝ)≤q)
    have p := mul_le_mul_of_nonneg_left bu m0
    change log (ShortScorePhysicalWidth.outer N q h b t)≤_
    nlinarith only [z,rowU,hV,lamW,qz,p,hl,Jlog,de,ev.bounded,W1,
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8),Ep.le]
  have lP : 0<l := (div_pos Xp (mul_pos (by norm_num) (rpow_pos_of_pos yP C))).trans_le lo
  have logl := log_le_log (div_pos Xp (mul_pos (by norm_num) (rpow_pos_of_pos yP C))) lo
  rw [log_div Xp.ne' (mul_pos (by norm_num) (rpow_pos_of_pos yP C)).ne',
    log_mul (by norm_num) (rpow_pos_of_pos yP C).ne',log_rpow yP] at logl
  have cut := mul_le_mul_of_nonneg_left ev.smoothHigh C0
  have margin := mul_le_mul_of_nonneg_right dBig Ep.le
  have ll : (3/10:ℝ)*d*E e≤log l := by nlinarith only [logl,cut,margin,eBig,l2u,low,mul_nonneg C0 Ep.le]
  have ltwo : 2≤l := (log_le_log_iff (by norm_num) lP).mp (by linarith only [ll,prodBig,l2u])
  have realx : l/2≤(x:ℝ) := by
    have a := Nat.lt_floor_add_one l
    change l<(x:ℝ)+1 at a
    linarith only [a,ltwo]
  have xP : 0<(x:ℝ) := (half_pos lP).trans_le realx
  have boundLog := log_le_log (half_pos lP) realx
  rw [log_div lP.ne' (by norm_num)] at boundLog
  have xlo : d*E e/4≤log (x:ℝ) := by linarith only [boundLog,ll,l2u,prodBig]
  have xhi := (log_le_log xP ((Nat.floor_le lP.le).trans hi)).trans upper
  have x13 : (13:ℝ)≤x := (log_le_log_iff (by norm_num) xP).mp (by
    linarith only [xlo,prodBig,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<13)])
  have hN : h≤N := (Nat.cast_le (α:=ℝ)).mp ((log_le_log_iff h0 (Nat.cast_pos.mpr np)).mp (by
    have id := ShortDescent.workIdentity N g (zero_lt_one.trans_le geo.2.1)
    have dx := mul_le_mul_of_nonneg_right aBig Wp.le
    change 10000*W N≤a*W N at dx
    change a*W N=log (N:ℝ) at id
    linarith only [hl,ev.bounded,dx,id,W1]))
  have ui : a/4≤u := (le_div_iff₀ up).mpr (by
    have p := mul_le_mul_of_nonneg_left ev.smoothHigh (div_nonneg aP.le (by norm_num : (0:ℝ)≤4))
    have l := mul_le_mul_of_nonneg_right dl Ep.le
    nlinarith only [p,l,xlo,mul_nonneg aP.le Ep.le])
  have uj : u≤3*a := (div_le_iff₀ up).mpr (by
    have p := mul_le_mul_of_nonneg_left ev.smoothLow (mul_nonneg (by norm_num : (0:ℝ)≤3) aP.le)
    have l := mul_le_mul_of_nonneg_right du Ep.le
    nlinarith only [p,l,xhi,mul_nonneg aP.le Ep.le])
  exact ⟨by exact_mod_cast x13,hN,xlo,xhi,ui,uj⟩

end FifthHighEndpoint
