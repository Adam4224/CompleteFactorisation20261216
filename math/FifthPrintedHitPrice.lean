module

public import FifthSharpDensity
public import FifthIncomingNormalization
public import FifthChildAlgebra

@[expose] public section

/-! Astra 6.2. Leading scarcity at the fifth-source raw and algebraic gates. -/
noncomputable section
namespace FifthPrintedHitPrice
open Filter Real Finset IntegerInputScales FifthWindowCase FifthOwnRationalPopulation FifthIncoming
open scoped Classical BigOperators Topology
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

private theorem evalRowBound (n : ℕ) (np : 0<n) {t : ℝ} (t0 : 0≤t) (t1 : t≤1) :
    ‖EvaluationPlane.row n t‖≤n := by
  have point (i : Fin n) : ‖EvaluationPlane.row n t i‖^2≤(1:ℝ) := by
    rw [EvaluationPlane.row_apply,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg t0 _)]
    exact pow_le_one₀ (n := 2) (pow_nonneg t0 _) (pow_le_one₀ (n := _) t0 t1)
  have s : (∑ i : Fin n,‖EvaluationPlane.row n t i‖^2)≤(n:ℝ) := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using
      Finset.sum_le_sum (s:=Finset.univ) (fun i _ => point i)
  rw [PiLp.norm_eq_of_L2]
  have n1 : (1:ℝ)≤n := by exact_mod_cast np
  exact (sqrt_le_sqrt s).trans ((sqrt_le_left (zero_le_one.trans n1)).mpr
    (le_self_pow₀ n1 (by decide : (2:ℕ)≠0)))

theorem rawRational (rh : RiemannHypothesis) (ε : ℝ) (ep : 0<ε) : ∀ᶠ N : ℕ in atTop,
    ∀p : ℕ,printedWindow N p →
    exp (-((1/2400+ε)*H N))≤SmoothRatios.Ψ (rationalCutoff N) (cofactorTop N p)/(cofactorTop N p:ℝ) := by
  obtain ⟨U,sharp⟩ := FifthSharpDensity.fromIndex rh (1/800) ε (by norm_num) ep
  filter_upwards [sharp,FifthIncomingNormalization.printedOctaveGuards,actualRanges,actualWindowCap,mainRanges,
    scaleTop.eventually_ge_atTop (4096*U),timeTop.eventually_ge_atTop 1,geometry] with N price guards ranges cap main big H1 geo
  intro p hp
  obtain ⟨s,hs,hp'⟩ := hp.2
  have d := mem_Ioc.mp hp'
  have s0 : 0<s := by
    by_contra! no
    have eq : s=0 := by omega
    rw [eq] at d
    norm_num at d
    omega
  let M := fieldHeight N
  let V := parentV N
  let X := cofactorTop N p
  let u := cofactorIndex N p
  have Vp := ((guards (2^(s-1)) ⟨s,hs,s0,rfl⟩).2.1).trans d.1.le
  have tr := ranges p hp.1 (cap p hp)
  obtain ⟨_,_,e64,_,X1,_,_,_,ul,_,uy,yu,eq,_,_⟩ := tr
  have XP : 0<(X:ℝ) := Nat.cast_pos.mpr X1
  have XM : X≤M := by
    change M*V/(8*p)≤M
    have pp := hp.1.pos
    have v : V≤8*p := by change parentV N≤p at Vp;change parentV N≤8*p;omega
    exact (Nat.div_le_div_right (Nat.mul_le_mul_left M v)).trans (Nat.mul_div_cancel M (by omega : 0<8*p)).le
  have logX := (log_le_log XP (Nat.cast_le.mpr XM)).trans main.2.2.2.2.2.1
  have y : 1000*H N≤log (rationalCutoff N:ℝ) := main.2.2.2.2.2.2.1
  have Yp : 0<log (rationalCutoff N:ℝ) := by linarith only [H1,y]
  have scaleZ : 0≤rootScale N := rpow_nonneg (zero_le_one.trans geo.1) _
  have bound : u≤(1/800)*rootScale N := (div_le_iff₀ Yp).mpr (by
    have ratio := mul_le_mul_of_nonneg_left y scaleZ
    change log (X:ℝ)≤(1/800)*rootScale N*log (rationalCutoff N:ℝ)
    change log (X:ℝ)≤5/4*(rootScale N*H N) at logX
    nlinarith only [ratio,logX])
  have u0 : U≤u := by linarith only [big,ul]
  have hit := price u (rationalBits N) u0 bound e64 uy yu
  change exp (-(((1/800:ℝ)/3+ε)*H N))≤
    SmoothRatios.Ψ (rationalCutoff N) (exp (u*log (rationalCutoff N:ℝ)))/exp (u*log (rationalCutoff N:ℝ)) at hit
  rw [←eq] at hit
  convert hit using 2;ring

theorem childWidth : ∀ᶠ N : ℕ in atTop,log (parentV N:ℝ)≤(61/50)*ShortDescent.smoothLog N := by
  filter_upwards [FifthChildAlgebra.actualRanges,InputDegreeScale.sizeTop.eventually_ge_atTop 2] with N ranges size
  have th : thetaTop N=61/50 := if_pos ranges.originalTop
  let e := topBits N
  let b := baseBits N
  let t := timeBits N
  have ti : 1≤t := by
    have small : 1≤mainDegree N := (by decide : 1≤3).trans (ActualFieldDegree.rounding _).2.1
    change 1≤mainDegree N*N.size.size
    exact Nat.mul_pos small (Nat.size_pos.mpr (by omega))
  have ilo : (1:ℝ)≤FifthWindowCase.interior := by norm_num [FifthWindowCase.interior]
  have rti : (1:ℝ)≤t := by exact_mod_cast ti
  have cost : 1≤FifthWindowCase.interior*t := one_le_mul_of_one_le_of_one_le ilo rti
  let a := (5001/10000:ℝ)*e+(5099/10000:ℝ)*b
  have rhs : (a+FifthWindowCase.interior*t)/(61/50)≤(firstBits N:ℝ) := by
    unfold firstBits;rw [th]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have prod := (div_le_iff₀ (by norm_num : (0:ℝ)<61/50)).mp rhs
  have rounded : 10000*boxBits e b≤5001*e+5099*b+9999 := by
    unfold boxBits;rw [mul_comm];exact Nat.div_mul_le_self _ _
  have real : (10000:ℝ)*(boxBits e b:ℝ)≤5001*(e:ℝ)+5099*(b:ℝ)+9999 := by exact_mod_cast rounded
  have rel : (boxBits e b:ℝ)≤(61/50)*(firstBits N:ℝ) := by dsimp only [a] at prod;linarith only [real,prod,cost]
  have l2 := log_pos (by norm_num : (1:ℝ)<2)
  rw [parentV,Nat.cast_pow,log_pow]
  change (boxBits e b:ℝ)*log 2≤(61/50)*((firstBits N:ℝ)*log 2)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right rel l2.le

theorem outerIndex (ε : ℝ) (ep : 0<ε) : ∀ᶠ N : ℕ in atTop,
    ∀ (h b : ℕ) (t : ℝ),h≤fieldHeight N*parentV N → b≤parentV N → 0≤t → t≤1 →
    let X := ⌊ShortScorePhysicalWidth.outer N 1 h b t⌋₊
    0<X → ShortDescent.index N X≤(5063/5000+ε)*rootScale N := by
  have degL := (ActualFieldDegree.scale (by norm_num : (0:ℝ)<83/100)).1.eventually
    (gt_mem_nhds (by linarith only [ep] : (83/100:ℝ)<83/100+ε/4))
  have bitsL := InputDegreeScale.secondLog.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2))
  filter_upwards [mainRanges,geometry,degL,bitsL,childWidth,ShortDescent.firstRange,
    FifthOwnSeparated.coefficientPrices,scaleTop.eventually_ge_atTop (max 2 (4096/ε)),workTop.eventually_ge_atTop 32,
    fieldAndWidthTop.1.eventually_ge_atTop 2] with N main geo dlim bits width first size large W32 M2
  intro h b t hM bV t0 t1 X Xp
  let j := (N.size:ℝ)
  let V := (parentV N:ℝ)
  let M := (fieldHeight N:ℝ)
  let d := mainDegree N
  let Y := ShortDescent.smoothLog N
  let z := rootScale N
  let W := workScale N
  have zp : 0<z := rpow_pos_of_pos (zero_lt_one.trans_le geo.1) _
  have jp : 0<j := Nat.cast_pos.mpr ((by decide : 0<64).trans_le size.1)
  have vp : 0<V := Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0<2))
  have v1 : 1≤V := by change 1≤(parentV N:ℝ);exact_mod_cast (Nat.one_le_pow _ _ (by decide : 0<2))
  have mp : 0<M := Nat.cast_pos.mpr ((by decide : 0<2).trans_le M2)
  have dp : 0<d := (by decide : 0<3).trans_le (ActualFieldDegree.rounding _).2.1
  have yl : W/64≤Y := first.1
  have Yp : 0<Y := by change 32≤W at W32;linarith only [yl,W32]
  have dj : (d:ℝ)≤j := by
    change (mainDegree N:ℝ)≤(N.size:ℝ)
    exact_mod_cast (show mainDegree N≤N.size by omega)
  let a := ShortScorePhysicalWidth.outer N 1 h b t
  have az : 0≤a := by
    dsimp only [a,ShortScorePhysicalWidth.outer]
    apply div_nonneg _ (Nat.cast_nonneg _)
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) 11)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) _)) (norm_nonneg _)
  have hmul : (h:ℝ)≤M*V := by dsimp only [M,V];exact_mod_cast hM
  have bpow : (b:ℝ)^(d-1)≤V^d :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr bV) _).trans
      (pow_le_pow_right₀ v1 (Nat.sub_le d 1))
  have row := (evalRowBound d dp t0 t1).trans dj
  have eqσ : (ShortScorePhysicalWidth.sigma N:ℝ)=V^2*j^10 := by
    unfold ShortScorePhysicalWidth.sigma;push_cast;rfl
  have upper : (X:ℝ)≤8*j^22*M*V^(d+3) := calc
    _ ≤ a := Nat.floor_le az
    _ ≤ 8*j^11*(V^2*j^10)*(M*V)*(V^d)*j := by
      dsimp only [a,ShortScorePhysicalWidth.outer]
      rw [Nat.cast_one,div_one,eqσ]
      have z0 : 0≤8*j^11*(V^2*j^10) := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg jp.le _))
        (mul_nonneg (sq_nonneg V) (pow_nonneg jp.le _))
      have z1 := mul_nonneg z0 (mul_nonneg mp.le vp.le)
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hmul z0) bpow
        (pow_nonneg (Nat.cast_nonneg _) _) z1) row (norm_nonneg _) (mul_nonneg z1 (pow_nonneg vp.le _))
    _ = _ := by rw [pow_add];ring
  have logX := log_le_log (Nat.cast_pos.mpr Xp : (0:ℝ)<X) upper
  have eightJ := mul_pos (by norm_num : 0<(8:ℝ)) (pow_pos jp 22)
  rw [log_mul (mul_pos eightJ mp).ne' (pow_pos vp _).ne',log_mul eightJ.ne' mp.ne',
    log_mul (by norm_num) (pow_pos jp _).ne',log_pow,log_pow,Nat.cast_add,Nat.cast_ofNat] at logX
  have bj : log j≤2*lam N := ((div_lt_iff₀ (zero_lt_one.trans_le geo.2.1)).mp bits).le
  have big2 := (le_max_left _ _).trans large
  have lamW : 2*lam N≤W := by
    change 2≤z at big2
    change 2*lam N≤z*(z*lam N)
    exact (mul_le_mul_of_nonneg_right big2 (zero_le_one.trans geo.2.1)).trans
      (le_mul_of_one_le_left (mul_nonneg zp.le (zero_le_one.trans geo.2.1)) ((by norm_num : (1:ℝ)≤2).trans big2))
  have dwidth := mul_le_mul_of_nonneg_left width (Nat.cast_nonneg d : 0≤(d:ℝ))
  have mlog : log M≤(5/4)*W := main.2.2.2.2.2.1
  have vlog : log V≤(9/20)*W := main.2.2.2.1
  have lx : log (X:ℝ)≤(d:ℝ)*(61/50)*Y+26*W := by
    change (d:ℝ)*log V≤(d:ℝ)*((61/50)*Y) at dwidth
    norm_num only [Nat.cast_ofNat] at logX
    change log (X:ℝ)≤log 8+22*log j+log M+((d:ℝ)+3)*log V at logX
    change 32≤W at W32
    nlinarith only [logX,mlog,vlog,(bj.trans lamW),dwidth,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8),W32]
  have de : (d:ℝ)≤(83/100+ε/4)*z := ((div_lt_iff₀ zp).mp dlim).le
  have more := (div_le_iff₀ ep).mp ((le_max_right _ _).trans large)
  change 4096≤z*ε at more
  change log (X:ℝ)/Y≤_
  apply (div_le_iff₀ Yp).mpr
  have up := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right de (by norm_num : (0:ℝ)≤61/50)) Yp.le
  have extra := mul_le_mul_of_nonneg_right more Yp.le
  change log (X:ℝ)≤(5063/5000+ε)*z*Y
  have ample : 26*W≤(139/200)*z*ε*Y := by nlinarith only [yl,extra,Yp]
  nlinarith only [lx,up,ample]
theorem sharpAxis (rh : RiemannHypothesis) (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀(h b : ℕ) (t : ℝ),0<h → (parentV N:ℝ)/2≤b → b≤parentV N →
      0≤t → t≤1 → h≤ShortScorePhysicalWidth.fieldM N*parentV N →
      exp (-((5063/15000+ε)*H N))≤
        FifthRadialDensity.ρ N ⌊ShortScorePhysicalWidth.outer N 1 h b t⌋₊ := by
  have cp : 0<(5063/5000:ℝ)+ε := by linarith only [ep]
  obtain ⟨U,sharp⟩ := FifthSharpDensity.fromIndex rh (5063/5000+ε) (2*ε/3) cp (by linarith only [ep])
  filter_upwards [sharp,outerIndex ε ep,FifthSourcePositiveRows.axisMargins rh,ShortDescent.inputIndex,
    scaleTop.eventually_ge_atTop (4096*U),ShortDescent.firstRange,
    workTop.eventually_ge_atTop 4096] with N price upper axis index big low W
  intro h b t hp strip bv t0 t1 hV
  have one : 1*1≤2*childY N*(parentV N)^2 := Nat.mul_pos (Nat.mul_pos (by decide)
    (Nat.pow_pos (by decide : 0<2))) (Nat.pow_pos (Nat.pow_pos (by decide : 0<2)))
  obtain ⟨xp,xl,xh,_⟩ := axis 1 h b 1 t Nat.one_pos hp Nat.one_pos strip bv one t0 t1 hV
  let X := ⌊ShortScorePhysicalWidth.outer N 1 h b t⌋₊
  let u := ShortDescent.index N X
  let Y := ShortDescent.smoothLog N
  have Xp : 0<X := (by decide : 0<13).trans_le xp
  have xr : 0<(X:ℝ) := Nat.cast_pos.mpr Xp
  obtain ⟨ul,_,uy,yu,eq⟩ := index X xl xh
  have u0 : U≤u := by change rootScale N≤4096*u at ul;linarith only [big,ul]
  have top : 64≤firstBits N := by
    have lo : workScale N/64≤(firstBits N:ℝ)*log 2 := low.1
    have l2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    have p := mul_le_mul_of_nonneg_left (by linarith only [l2] : log 2≤1) (Nat.cast_nonneg (firstBits N) : 0≤(firstBits N:ℝ))
    exact_mod_cast (show (64:ℝ)≤firstBits N by linarith only [p,lo,W])
  have eqY : log (childY N:ℝ)=Y := by simp [childY,Y,ShortDescent.smoothLog,log_pow]
  have cap := upper h b t hV bv t0 t1 Xp
  have raw := price u (firstBits N) u0 cap top (by change u≤log (childY N:ℝ);rwa [eqY])
    (by change log (childY N:ℝ)≤u^4;rwa [eqY])
  change exp (-(((5063/5000+ε)/3+2*ε/3)*H N))≤SmoothRatios.Ψ (childY N) (exp (u*log (childY N:ℝ)))/exp (u*log (childY N:ℝ)) at raw
  rw [eqY,show u*Y=log (X:ℝ) from eq,exp_log xr,show ((5063/5000+ε)/3+2*ε/3)=(5063/15000+ε) by ring] at raw
  exact raw

open FifthSourcePairCase FifthSourceUnit FifthIncoming
theorem ownPointFloor (rh : RiemannHypothesis) (ε : ℝ) (ep : 0<ε) : ∀ᶠ N : ℕ in atTop,
    ∀ (n P p Q r y : ℕ), n+2=mainDegree N →
      let M := ShortScorePhysicalWidth.fieldM N
      let V := parentV N
      Q∈fieldPrimes M → r∈offsets M → p∈sourcePrimes P →
      ∀ v, v∈ownPoints y M V p Q r →
        exp (-((5063/15000+ε)*H N))≤FifthRadialDensity.ρ N ⌊ownRadius N n Q r v⌋₊ := by
  filter_upwards [sharpAxis rh ε ep] with N floor
  intro n P p Q r y degree M V hQ hr hp v hv
  with_reducible
    have hpool := @ownMem y M V P p Q r hp v hv
    obtain ⟨_,vb,_,_,vd,_⟩ := @sourcePointGeometry 1 y M V P Q r 0 hQ hr v hpool
    obtain ⟨_,_,hcap⟩ := @pointSteps 1 y M V P Q r 0 v hpool
    have step := @FifthSourceUnit.stepPositive 1 y M V P Q r 0 v hpool
  let h := (FifthSourceUnit.step Q r v).natAbs
  let t := (v.1:ℝ)/v.2
  have b2 : V≤2*v.2 := by have b := (denominatorData vd).2.1; omega
  have b2r : (V:ℝ)≤2*(v.2:ℝ) := by exact_mod_cast b2
  have bLo : (V:ℝ)/2≤v.2 := by linarith only [b2r]
  have bV := denominatorLe vd
  have vz : 0<(v.2:ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt vb)
  have t0 : 0≤t := div_nonneg (Nat.cast_nonneg _) vz.le
  have t1 : t≤1 := (div_le_one vz).mpr (by exact_mod_cast vb.le)
  have width : ShortScorePhysicalWidth.outer N 1 h v.2 t=ownRadius N n Q r v := by
    unfold ShortScorePhysicalWidth.outer ownRadius
    rw [←degree]
    simp only [h,Nat.cast_natAbs,Int.cast_abs,abs_of_pos (Int.cast_pos.mpr step : 0<(FifthSourceUnit.step Q r v:ℝ)),
      Nat.cast_one,div_one,show n+2-1=n+1 by omega,t,FifthRadialDensity.outerWidth]
    ring
  rw [←width]
  with_reducible
    exact floor h v.2 t (Int.natAbs_pos.mpr step.ne') bLo bV t0 t1 hcap

end FifthPrintedHitPrice
#print axioms FifthPrintedHitPrice.rawRational
#print axioms FifthPrintedHitPrice.outerIndex
#print axioms FifthPrintedHitPrice.ownPointFloor
