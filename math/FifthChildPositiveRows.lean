module

public import FifthChildAlgebra
public import FifthSourcePositiveRows

@[expose] public section

/-! Astra 6.2. Positive all-angle bounds for actual smooth observations
at the first untagged child, with the original shared coefficient width. -/
noncomputable section
namespace FifthChildPositiveRows
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000
open Real Filter Finset IntegerInputScales FifthWindowCase FifthIncoming FifthSourceInnerWidth
open GaussianMarginals GaussianPair GaussianSlice GaussianFibres PhysicalCoefficientGrid
open BinaryCoefficientLaw CoefficientPhaseLattice PhysicalCentralRows PhysicalPhases
open FifthChildAlgebra FifthSourcePositiveRows
open scoped Classical Topology BigOperators

theorem calibrated (T : ℝ) : ∀ᶠ N : ℕ in atTop,∀ (X : ℕ) (G : ℝ),
    log (N:ℝ)/64≤log (X:ℝ) → log (X:ℝ)≤4*log (N:ℝ) →
    0<G → log G≤40*secondLog N →
    let e := secondBits N
    let u := FifthChildAlgebra.index N X
    let γ := (1-SmoothRatios.saddle (secondBits N) (log (X:ℝ)))
    AllAnglePointCount.Parameters T G γ e X 1 ∧
      0≤γ ∧ G^γ≤(8*u)^1280 := by
  obtain ⟨umin,shape⟩ := eventually_atTop.mp TiltedPhysicalBand.parameters
  let u₀ := max T (max umin (exp 81))
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  filter_upwards [FifthChildAlgebra.saddleIndex,FifthChildAlgebra.childScoreShifts,grows.eventually_ge_atTop (4096*u₀)] with N ix shift big
  intro X G xl xh Gp shiftG e u γ
  obtain ⟨low,_high,uY,Yu,id⟩ := ix X xl xh
  change 4096*u₀≤ShortDescent.scale N at big
  change ShortDescent.scale N≤4096*u at low
  have base : u₀≤u := by linarith only [low,big]
  have uT : T≤u := (le_max_left _ _).trans base
  have um : umin≤u := (le_max_left _ _).trans ((le_max_right _ _).trans base)
  have large : exp 81≤u := (le_max_right _ _).trans ((le_max_right _ _).trans base)
  obtain ⟨u2,L1,slow⟩ := shape u um
  have up := (exp_pos _).trans_le large
  have cut : log (cutoff N:ℝ)=secondLog N := cutoffLog N
  have exactI : FixedContentBand.index e X 1=u := by
    change log ((X:ℝ)/((1:ℕ):ℝ))/log (cutoff N:ℝ)=_
    simp only [Nat.cast_one,div_one,cut]
    rfl
  have betaI : FixedContentBand.beta e X 1=SmoothRatios.saddle e (log (X:ℝ)) := by simp [FixedContentBand.beta]
  have exactY : u*log (cutoff N:ℝ)=log (X:ℝ) := by rw [cut];exact id
  obtain ⟨bL,bU,pressure⟩ := TiltedPhysicalPrefix.saddleAt e shift.2.2.2 u2 slow (cut.symm ▸ uY)
  let β := SmoothRatios.saddle e (log (X:ℝ))
  change 3/4≤SmoothRatios.saddle e (u*log (cutoff N:ℝ)) at bL
  change SmoothRatios.saddle e (u*log (cutoff N:ℝ))≤1 at bU
  change DyadicSaddle.pressure (cutoff N) (SmoothRatios.saddle e (u*log (cutoff N:ℝ)))=u*log (cutoff N:ℝ) at pressure
  rw [exactY] at bL bU
  have pr : DyadicSaddle.pressure (cutoff N) β=u*log (cutoff N:ℝ) := by
    symm;simpa only [exactY,β] using (show u*log (cutoff N:ℝ)=_ from pressure.symm)
  have steep := (DyadicSaddle.steep e shift.2.2.2 u β u2 (by linarith only [bL]) bU pr).1
  change γ*log (cutoff N:ℝ)≤32*TiltedPrimeBand.L u at steep
  rw [cut] at steep
  have γ0 : 0≤γ := sub_nonneg.mpr bU
  have ll := log_le_log (exp_pos 81) (large.trans (le_mul_of_one_le_left up.le (by norm_num : (1:ℝ)≤8)))
  rw [log_exp] at ll
  change 81≤TiltedPrimeBand.L u at ll
  have growth := le_self_pow₀ L1 (by decide : 5≠0)
  have Yp : 0<secondLog N := up.trans_le uY
  have ceil := mul_le_mul_of_nonneg_left (show 80≤(TiltedPrimeBand.L u)^5 by linarith only [ll,growth]) Yp.le
  constructor
  · constructor
    · rw [exactI];exact uT
    · rw [exactI];change u≤log (cutoff N:ℝ);rwa [cut]
    · rw [exactI];change log (cutoff N:ℝ)≤u^4;rwa [cut]
    · rw [exactI];change log G≤log (cutoff N:ℝ)*(TiltedPrimeBand.L u)^5/2
      rw [cut];linarith only [ceil,shiftG]
    · rw [betaI]
  · refine ⟨γ0,?_⟩
    have tilt := mul_le_mul_of_nonneg_left shiftG γ0
    have expPow : exp ((1280:ℕ)*log (8*u)) = (8*u)^1280 := by
      rw [exp_nat_mul,exp_log (mul_pos (by norm_num : (0:ℝ)<8) up)]
    rw [rpow_def_of_pos Gp,←expPow,exp_le_exp]
    push_cast
    change γ*secondLog N≤32*log (8*u) at steep
    nlinarith only [tilt,steep]

theorem actualBudget : ∀ᶠ N : ℕ in atTop,
    let A := (N.size:ℝ)
    let V := (childV N:ℝ)
    let y := (cutoff N:ℝ)
    0<256*A^10*y*V^2 ∧ log (256*A^10*y*V^2)≤40*secondLog N := by
  filter_upwards [FifthChildAlgebra.childDeterminantSize,FifthChildAlgebra.childScoreShifts,eventually_gt_atTop (0:ℕ)] with N det shift np
  intro A V y
  have dp : 1≤mainDegree N := (by decide : 1≤3).trans (ActualFieldDegree.rounding _).2.1
  have sn := Nat.size_pos.mpr np
  have st : N.size.size≤timeBits N := by
    simpa only [timeBits,one_mul] using Nat.mul_le_mul_right N.size.size dp
  have tn := (Nat.size_pos.mpr sn).trans_le st
  have br := (ShortDescent.baseRange N tn).1
  have fb : (baseBits N:ℝ)≤secondBits N := by exact_mod_cast (le_max_left (baseBits N) _)
  have sz : N.size.size≤secondBits N := by
    exact_mod_cast (show (N.size.size:ℝ)≤(secondBits N:ℝ) by
      linarith only [br,fb,(Nat.cast_le.mpr st : (N.size.size:ℝ)≤timeBits N),(Nat.cast_nonneg (timeBits N) : (0:ℝ)≤timeBits N)])
  have aa : N.size≤cutoff N := (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide : 0<2) sz)
  have byte : 256≤cutoff N := (show 256=2^8 by decide) ▸ Nat.pow_le_pow_right (by decide : 0<2) (show 8≤secondBits N by linarith only [shift.2.2.2])
  have vp : 0<childV N := Nat.pow_pos (by decide : 0<2)
  have ap : 0<A := Nat.cast_pos.mpr sn
  have yp : 0<y := Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0<2))
  have vv : 0<V := Nat.cast_pos.mpr vp
  have dd := (det ((childV N)^2) (pow_pos vp 2) (by omega)).1
  rw [Nat.cast_pow] at dd
  have da := log_le_log ap (Nat.cast_le.mpr aa)
  have byte' : (256:ℝ)≤y := by change (256:ℝ)≤(cutoff N:ℝ);exact_mod_cast byte
  have dc := log_le_log (by norm_num : (0:ℝ)<256) byte'
  have ye : log y=secondLog N := cutoffLog N
  change log A≤log y at da
  rw [ye] at da dc
  have nonneg := log_nonneg ((by norm_num : (1:ℝ)≤256).trans byte')
  rw [ye] at nonneg
  have pos := mul_pos (by norm_num : 0<(256:ℝ)) (pow_pos ap 10)
  refine ⟨mul_pos (mul_pos pos yp) (pow_pos vv 2),?_⟩
  rw [log_mul (mul_pos pos yp).ne' (pow_pos vv 2).ne',
    log_mul pos.ne' yp.ne',log_mul (by norm_num) (pow_pos ap 10).ne',log_pow,ye]
  norm_num only [Nat.cast_ofNat]
  change log (V^2)≤22*secondLog N at dd
  linarith only [dd,da,dc,nonneg]

/-- The polynomial saddle loss for the actual upper bound from both
arbitrary-angle counting intervals. -/
theorem physical (T : ℝ) : ∀ᶠ N : ℕ in atTop, ∀ X : ℕ,
    log (N:ℝ)/64≤log (X:ℝ) → log (X:ℝ)≤4*log (N:ℝ) →
    let G := 256*(N.size:ℝ)^10*(cutoff N:ℝ)*(childV N:ℝ)^2
    let γ := (1-SmoothRatios.saddle (secondBits N) (log (X:ℝ)))
    AllAnglePointCount.Parameters T G γ (secondBits N) X 1 ∧
    G^γ≤(2048*ShortDescent.scale N)^1280 := by
  filter_upwards [calibrated T,actualBudget,FifthChildAlgebra.saddleIndex,geometry] with N cal bud ix geo
  intro X lo hi G γ
  obtain ⟨par,_,price⟩ := cal X G lo hi bud.1 bud.2
  have limits := ix X lo hi
  dsimp only [slopeScale] at limits
  have p : 0≤ShortDescent.scale N := rpow_nonneg (zero_le_one.trans geo.1) _
  have low : 0≤8*FifthChildAlgebra.index N X := by linarith only [p,limits.1]
  have hi' : 8*FifthChildAlgebra.index N X≤2048*ShortDescent.scale N := by linarith only [limits.2.1]
  exact ⟨par,price.trans (pow_le_pow_left₀ low hi' _)⟩


/-- A common upper bound for the three integer sizes needed on a
central Gaussian row, applied at the actual child endpoint. -/
theorem envelope : ∀ᶠ N : ℕ in atTop,∀(h k X : ℕ),0<h → 0<k → 0<X →
    h≤ShortScorePhysicalWidth.fieldM N*childV N → k≤2*(childV N)^2 →
    log (N:ℝ)/64≤log (X:ℝ) →
    ((h*k:ℕ):ℝ)≤(X:ℝ)^(1/8:ℝ) ∧ (childV N:ℝ)^2≤(X:ℝ)^(1/8:ℝ) ∧
    (cutoff N:ℝ)≤(X:ℝ)^(1/8:ℝ) := by
  filter_upwards [actualRanges,FifthOwnRationalPopulation.mainRanges,geometry,
    FifthOwnRationalPopulation.scaleTop.eventually_ge_atTop 4096] with N ran main geo large
  intro h k X hp kp xp hB kB lower
  let V := (childV N:ℝ)
  let W := FifthChildAlgebra.W N
  have vp : 0<V := Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0<2))
  have hpos : 0<(h:ℝ) := Nat.cast_pos.mpr hp
  have kpos : 0<(k:ℝ) := Nat.cast_pos.mpr kp
  have vr := log_le_log vp (Nat.cast_le.mpr ran.widthHigh)
  have vb : log V≤(9/20:ℝ)*W := vr.trans main.2.2.2.1
  have Mpos : 0<ShortScorePhysicalWidth.fieldM N := by
    by_contra! z; have eq := Nat.eq_zero_of_le_zero z
    rw [eq,zero_mul] at hB;omega
  have hb := log_le_log (hpos : (0:ℝ)<h) (Nat.cast_le.mpr hB)
  have kb := log_le_log (kpos : (0:ℝ)<k) (Nat.cast_le.mpr kB)
  rw [Nat.cast_mul,log_mul (Nat.cast_pos.mpr Mpos).ne' vp.ne'] at hb
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,log_mul (by norm_num) (pow_ne_zero _ vp.ne'),log_pow] at kb
  change log (h:ℝ)≤log (ShortScorePhysicalWidth.fieldM N:ℝ)+log V at hb
  change log (k:ℝ)≤log 2+2*log V at kb
  have mb : log (ShortScorePhysicalWidth.fieldM N:ℝ)≤(5/4:ℝ)*W := main.2.2.2.2.2.1
  have w1 : 1≤W := one_le_mul_of_one_le_of_one_le (one_le_rpow geo.1 (by norm_num))
    (one_le_mul_of_one_le_of_one_le (one_le_rpow geo.1 (by norm_num)) geo.2.1)
  have prod := mul_le_mul_of_nonneg_right large (zero_le_one.trans w1)
  have id := ShortDescent.workIdentity N (zero_lt_one.trans_le geo.1) (zero_lt_one.trans_le geo.2.1)
  change 4096*W≤ShortDescent.scale N*W at prod
  rw [id] at prod
  have high : 8*W≤(1/8:ℝ)*log (X:ℝ) := by linarith only [lower,prod]
  have l2 : log (2:ℝ)≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have yPos : 0<(cutoff N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0<2))
  have xPos : 0<(X:ℝ)^(1/8:ℝ) := rpow_pos_of_pos (Nat.cast_pos.mpr xp) _
  have xlog := log_rpow (Nat.cast_pos.mpr xp : (0:ℝ)<X) (1/8:ℝ)
  constructor
  · apply (log_le_log_iff (Nat.cast_pos.mpr (Nat.mul_pos hp kp)) xPos).mp
    rw [Nat.cast_mul,log_mul hpos.ne' kpos.ne',xlog]
    linarith only [hb,kb,vb,mb,w1,high,l2]
  · constructor
    · apply (log_le_log_iff (pow_pos vp _) xPos).mp
      rw [log_pow,xlog]
      change 2*log V≤_ ; linarith only [vb,high,w1]
    · apply (log_le_log_iff yPos xPos).mp
      rw [cutoffLog,xlog]
      linarith only [ran.nextHigh,high,w1]


theorem axisData (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    ∀ (q h b k : ℕ) (t : ℝ),0<q → 0<h → 0<k → q≤childY N →
    (childV N:ℝ)/2≤b → b≤childV N → q*k≤2*(childV N)^2 →
    0≤t → t≤1 → h≤ShortScorePhysicalWidth.fieldM N*childV N →
    let X := ⌊ShortScorePhysicalWidth.outer N q h b t⌋₊
    13≤X ∧ log (N:ℝ)/64≤log (X:ℝ) ∧ log (X:ℝ)≤4*log (N:ℝ) ∧
    ((h*k:ℕ):ℝ)≤(X:ℝ)^(1/8:ℝ) ∧ (childV N:ℝ)^2≤(X:ℝ)^(1/8:ℝ) ∧
    (cutoff N:ℝ)≤(X:ℝ)^(1/8:ℝ) ∧ exp (-(2048*H N))≤FifthChildAlgebra.density N X := by
  filter_upwards [retainedEndpoint 0 le_rfl,envelope,densityFloor rh] with N endpoint bounds floor
  intro q h b k t qp hp kp qY strip box det t0 t1 height X
  let A := ShortScorePhysicalWidth.outer N q h b t
  have A0 : 0≤A := by
    dsimp only [A,ShortScorePhysicalWidth.outer]
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply mul_nonneg _ (norm_nonneg _)
    apply mul_nonneg _ (pow_nonneg (Nat.cast_nonneg _) _)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) 11)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have lo : A/(2*(cutoff N:ℝ)^(0:ℝ))≤A := by rw [rpow_zero,mul_one];exact div_le_self A0 (by norm_num)
  obtain ⟨_,_,_,large,lower,upper⟩ := endpoint q h b t A qp hp qY strip box t0 t1 height lo le_rfl
  have xp : 0<X := (by decide : 0<13).trans_le large
  obtain ⟨hX,vX,yX⟩ := bounds h k X hp kp xp height ((Nat.le_mul_of_pos_left k qp).trans det) lower
  exact ⟨large,lower,upper,hX,vX,yX,floor X xp lower upper⟩

theorem childRow (rh : RiemannHypothesis) (T₀ C : ℝ) (Cz : 0≤C) (P₀ : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀(q h b k : ℕ) (t W τ f : ℝ),
      0<q → 0<h → 0<k → q≤childY N → (childV N:ℝ)/2≤b → b≤childV N →
      q*k≤2*(childV N)^2 → 0≤t → t≤1 → h≤ShortScorePhysicalWidth.fieldM N*childV N →
      0<τ → τ≤f → f≤1 → (k:ℝ)/τ≤8*(childV N:ℝ)^2/q → 16*(childV N:ℝ)^2≤W →
      let R := (N.size:ℝ)
      let T := W*(h:ℝ)/q
      let X := ⌊8*R^11*T⌋₊
      8*R^11*T=ShortScorePhysicalWidth.outer N q h b t →
      ∀ (M : Mesh) (c : ℝ) (u a j : ℤ), M.width=f*T → M.step=((h*k:ℕ):ℝ) →
      a.natAbs=h → h.Coprime u.natAbs → |c|≤((X:ℝ)+1)/2+R*T →
      Nonempty (AllAngleGaussianField.Setup (PhysicalPointTest.Request.ordinary (e:=secondBits N)) T₀ C P₀
        h k (u-a*j) M c R (allowance R (R^15370) (FifthChildAlgebra.density N X))) := by
  filter_upwards [axisData rh,sizeReserve,densityReserve C Cz,FifthChildPositiveRows.physical T₀,
    IntegerInputScales.geometry,InputDegreeScale.sizeTop.eventually_ge_atTop 2,
    eventually_gt_atTop (0:ℕ)] with N axis reserve density saddle geo size np
  intro q h b k t W τ f qp hp kp qY strip box det t0 t1 height τp tf f1 period noise R T X
    outer M c u a j mw ms astep unit cen
  have Mpx : 0<childV N := Nat.pow_pos (by decide)
  have R2 : (2:ℝ)≤R := by dsimp only [R];exact_mod_cast size
  have R0 : 0≤R := Nat.cast_nonneg _
  have Vreal : 0<(childV N:ℝ) := Nat.cast_pos.mpr Mpx
  have noisePos : 0<16*(childV N:ℝ)^2 := mul_pos (by norm_num) (pow_pos Vreal _)
  have Tx : 0<T := div_pos (mul_pos (noisePos.trans_le noise)
    (Nat.cast_pos.mpr hp)) (Nat.cast_pos.mpr qp)
  have Xcap : (X:ℝ)≤8*R^11*T := Nat.floor_le (by positivity)
  have qfit := Nat.lt_floor_add_one (8*R^11*T)
  have nz : (0:ℝ)<f := τp.trans_le tf
  have etc := axis q h b k t qp hp kp qY strip box det t0 t1 height
  rw [←outer] at etc
  obtain ⟨large,xl,xh,mX,vX,yX,positive⟩ := etc
  have xp : 0<X := (by decide : 0<13).trans_le large
  have nd := belowInput xp np xh
  have mN : h*k≤N := by exact_mod_cast mX.trans nd
  have hN := (Nat.le_mul_of_pos_right h kp).trans mN
  have kN := (Nat.le_mul_of_pos_left k hp).trans mN
  have yN : cutoff N≤N := by exact_mod_cast yX.trans nd
  obtain ⟨K,d,sh,cop,sup⟩ := PhysicalPhases.split h k kp
  have Kp : 0<K := Nat.pos_of_ne_zero (fun z => kp.ne' (by simpa only [z,Nat.zero_mul] using sh))
  have dp : 0<d := Nat.pos_of_ne_zero (fun z => kp.ne' (by simpa only [z,Nat.mul_zero] using sh))
  have Kk : K≤k := sh ▸ Nat.le_mul_of_pos_right K dp
  have K_N := Kk.trans kN
  obtain ⟨S1,lsize,_,lLower,budget⟩ := meshNumbers qp Mpx hp kp Kk τp tf R2 period noise X xp
    vX (reserve X xl) Xcap
  have fit := centralFit R2 (mul_pos nz Tx) (by simpa only [one_mul] using mul_le_mul_of_nonneg_right f1 Tx.le)
    large qfit.le cen
  have exactReady := saddle X xl xh
  have Gz : 0≤256*R^10*(cutoff N:ℝ)*(childV N:ℝ)^2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg R0 _)) (Nat.cast_nonneg _)) (sq_nonneg _)
  have cap := capForBits (e:=secondBits N) (X:=X) Gz geo.1 geo.2.1 np size hN K_N yN exactReady.2
  let ρ := FifthChildAlgebra.density N X
  have ρ0 : 0≤ρ := (exp_pos _).le.trans positive
  have debt := (density X xp xl).trans positive
  refine ⟨
    { K := K, b := d, X := X, G := 256*R^10*(cutoff N:ℝ)*(childV N:ℝ)^2
      γ := (1-SmoothRatios.saddle (secondBits N) (log (X:ℝ)))
      hp := hp, kp := Kp, mp := Nat.mul_pos hp kp, split := sh, cop := cop, supported := sup
      size := ?_, positive := xp, fits := ?_, budget := ?_, parameters := exactReady.1
      unit := residueUnit hp kp unit astep
      price := ?_ }⟩
  · rw [mw]; exact lsize
  · rw [mw]; exact fit.1
  · rw [mw]; exact budget (cutoff N)
  · change _≤M.scale*allowance R (R^15370) ρ
    rw [GaussianPair.Mesh.scale,mw,ms]
    simpa only [mw,T,PhysicalPointTest.test] using fullPrice Cz R0 S1 (pow_nonneg R0 _) ρ0 hp kp xp mX debt cap
      lsize lLower fit.2.1 fit.2.2

theorem childPhysicalPair (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) : ∀ᶠ N : ℕ in atTop,
    ∀(g : Geometry) (n : ℕ) (root : Root g n) (a : Input g n root),
    n+2=mainDegree N → root.q.natAbs≤childY N → g.width=(childV N:ℝ) → g.σ=(ShortScorePhysicalWidth.sigma N:ℝ) →
    (childV N:ℝ)/2≤(g.b:ℝ) → (childV N:ℝ)/2≤(g.B:ℝ) →
    0≤(g.a:ℝ)/g.b → (g.a:ℝ)/g.b≤1 → 0≤(g.A:ℝ)/g.B → (g.A:ℝ)/g.B≤1 →
    a.h.natAbs≤ShortScorePhysicalWidth.fieldM N*childV N →
    a.h'.natAbs≤ShortScorePhysicalWidth.fieldM N*childV N →
    a.h.natAbs.Coprime a.x.natAbs → a.h'.natAbs.Coprime a.y.natAbs →
    (root.k.natAbs:ℝ)/sinAngle g n≤8*(childV N:ℝ)^2/root.q.natAbs →
    let z := PhysicalPairOmission.zeroTag g n root
    let x := X g n root a z
    let y := Y g n root a z
    let R := (N.size:ℝ)
    |x.center|≤8*R^11*x.width/2 → |y.center|≤8*R^11*y.width/2 →
    |FibreWeights.conditioned (CoefficientLaw.raw g.σ) (BinaryCoefficientLaw.target (n:=n) g)
      (allowed g n root) (CoefficientCellLaw.tests g n root a
        (ScalarPopulations.ordinary (cutoff N)) (ScalarPopulations.ordinary (cutoff N)))|
      ≤ R^30760*FifthChildAlgebra.density N (radiusFloor N x)*FifthChildAlgebra.density N (radiusFloor N y) := by
  obtain ⟨T₀,C,P₀,Cz,positive⟩ := AllAngleGaussianField.fromRH rh grh
  filter_upwards [childRow rh T₀ C Cz P₀,axisData rh,sizeReserve,childScoreShifts,
    FifthRetainedPair.gaussianDebtsNarrow,actualRanges,InputDegreeScale.sizeTop.eventually_ge_atTop 2,IntegerInputScales.geometry]
    with N rows margins reserve bits tail ranges size geo
  intro g n root a degree qY wid draw strip strip' t0 t1 t0' t1' hN hN' u u' period z x y R cx cy
  let τ := sinAngle g n
  let q := root.q.natAbs
  let k := root.k.natAbs
  let h := a.h.natAbs
  let h' := a.h'.natAbs
  let W := PhysicalCoefficientGrid.width g n g.b ((g.a:ℝ)/g.b)
  let W' := PhysicalCoefficientGrid.width g n g.B ((g.A:ℝ)/g.B)
  let X₀ := radiusFloor N x
  let Y₀ := radiusFloor N y
  have qp : 0<q := Int.natAbs_pos.mpr root.qpos.ne'
  have kp : 0<k := Int.natAbs_pos.mpr (kNonzero g n root)
  have hp : 0<h := Int.natAbs_pos.mpr a.hpos.ne'
  have hp' : 0<h' := Int.natAbs_pos.mpr a.h'pos.ne'
  have Vp : 0<childV N := Nat.pow_pos (by decide)
  have R2 : 2≤R := by dsimp only [R]; exact_mod_cast size
  have Rz : 0≤R := Nat.cast_nonneg _
  obtain ⟨τp,cosine⟩ := PhysicalPairOmission.angles g n
  have τ1 : τ≤1 := by change sinAngle g n≤1; nlinarith only [cosine,τp,sq_nonneg (corr g n)]
  have cos1 : |corr g n|≤1 := by rw [abs_le];constructor <;> nlinarith only [cosine,sq_nonneg (sinAngle g n)]
  have det := fullDeterminantSize g n root (childV N) wid.le
  have strip₁ : (childV N:ℝ)/2≤(g.b.natAbs:ℝ) := strip.trans_eq (absCast a.bpos).symm
  have strip₂ : (childV N:ℝ)/2≤(g.B.natAbs:ℝ) := strip'.trans_eq (absCast a.Bpos).symm
  have b₁ : g.b.natAbs≤childV N := by
    exact_mod_cast (show (g.b.natAbs:ℝ)≤childV N by rw [Nat.cast_natAbs,Int.cast_abs,←wid]; exact g.bb)
  have b₂ : g.B.natAbs≤childV N := by
    exact_mod_cast (show (g.B.natAbs:ℝ)≤childV N by rw [Nat.cast_natAbs,Int.cast_abs,←wid]; exact g.bB)
  have noise : 16*(childV N:ℝ)^2≤g.σ := by
    rw [draw]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr ranges.widthHigh) 2) (by norm_num : (0:ℝ)≤16)).trans (noiseAt size)
  have Wn := noise.trans (widthNoise g n g.b a.bpos ((g.a:ℝ)/g.b))
  have Wn' := noise.trans (widthNoise g n g.B a.Bpos ((g.A:ℝ)/g.B))
  have wx : x.width=W*(h:ℝ)/q := by
    change (a.h:ℝ)*W/(root.q:ℝ)=_; rw [absCast a.hpos,absCast root.qpos];ring
  have wy : y.width=W'*(h':ℝ)/q := by
    change (a.h':ℝ)*W'/(root.q:ℝ)=_; rw [absCast a.h'pos,absCast root.qpos];ring
  obtain ⟨eX,sX⟩ := ShortScorePhysicalWidth.leftAxisRadius N n g root a z degree draw
  obtain ⟨eY,sY⟩ := rightAxisRadius N n g root a z degree draw
  have mx0 := margins q h g.b.natAbs k ((g.a:ℝ)/g.b) qp hp kp qY strip₁ b₁ det t0 t1 hN
  have my0 := margins q h' g.B.natAbs k ((g.A:ℝ)/g.B) qp hp' kp qY strip₂ b₂ det t0' t1' hN'
  rw [eX] at mx0
  rw [eY] at my0
  obtain ⟨xl,xh,_,_,vx,_,dx⟩ := mx0
  obtain ⟨yl,yh,_,_,vy,_,dy⟩ := my0
  change 13≤X₀ at xl
  change 13≤Y₀ at yl
  have xp : 0<X₀ := (by decide : 0<13).trans_le xl
  have yp : 0<Y₀ := (by decide : 0<13).trans_le yl
  have fitx : (X₀:ℝ)≤8*R^11*(W*(h:ℝ)/q) := by
    rw [←wx]; exact Nat.floor_le (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg Rz _)) x.wp.le)
  have fity : (Y₀:ℝ)≤8*R^11*(W'*(h':ℝ)/q) := by
    rw [←wy]; exact Nat.floor_le (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg Rz _)) y.wp.le)
  have fx : X₀=⌊8*R^11*(W*(h:ℝ)/q)⌋₊ := by rw [←wx];rfl
  have fy : Y₀=⌊8*R^11*(W'*(h':ℝ)/q)⌋₊ := by rw [←wy];rfl
  have meshx := meshNumbers qp Vp hp kp (Nat.zero_le k) τp τ1 R2 period Wn X₀ xp vx (reserve X₀ xh) fitx
  have meshy := meshNumbers qp Vp hp' kp (Nat.zero_le k) τp le_rfl R2 period Wn' Y₀ yp vy (reserve Y₀ yh) fity
  have ax : thetaError (1*x.width/x.step)≤1/2 := by rw [wx,sX];exact meshx.2.2.1
  have ay : thetaError (τ*y.width/y.step)≤1/2 := by rw [wy,sY];exact meshy.2.2.1
  have outer (j : Fin root.k.natAbs) :
      AllAngleGaussianField.Setup (PhysicalPointTest.Request.ordinary (e:=secondBits N)) T₀ C P₀ h k
        (a.x-a.h*(j.val:ℤ)) ((X g n root a j).mesh 1 zero_lt_one ax) (X g n root a j).center R
        (allowance R (R^15370) (FifthChildAlgebra.density N X₀)) := by
    have c : |(X g n root a j).center|≤((X₀:ℝ)+1)/2+R*(W*(h:ℝ)/q) := by
      have f := Nat.lt_floor_add_one (8*R^11*x.width)
      change 8*R^11*x.width<(X₀:ℝ)+1 at f
      rw [←wx]
      change |x.center|≤_
      linarith only [cx,f,mul_nonneg Rz x.wp.le]
    have H := rows q h g.b.natAbs k ((g.a:ℝ)/g.b) W τ 1 qp hp kp qY strip₁ b₁ det t0 t1 hN
      τp τ1 le_rfl period Wn (by rw [←wx];exact eX.symm) ((X g n root a j).mesh 1 zero_lt_one ax)
      (X g n root a j).center a.x a.h j.val
      (by change 1*x.width=1*(W*(h:ℝ)/q);rw [wx]) sX rfl u (by simpa only [←wx,X₀,radiusFloor,R] using c)
    rw [fx]
    exact Classical.choice H
  have inner (j : Fin root.k.natAbs) (i : ℤ) (hi : i∈((X g n root a j).mesh 1 zero_lt_one ax).central (X g n root a j).center R) :
      AllAngleGaussianField.Setup (PhysicalPointTest.Request.ordinary (e:=secondBits N)) T₀ C P₀ h' k
        (a.y-a.h'*(slopePower g n*(j.val:ℤ))) ((Y g n root a j).mesh τ τp ay)
        (GaussianMarginals.centre (X g n root a j) (Y g n root a j) (corr g n) i) R
        (allowance R (R^15370) (FifthChildAlgebra.density N Y₀)) := by
    have bound := centreOfMember (X g n root a j) (Y g n root a j) i cos1 ax hi
    have c : |GaussianMarginals.centre (X g n root a j) (Y g n root a j) (corr g n) i|≤
        ((Y₀:ℝ)+1)/2+R*(W'*(h':ℝ)/q) := by
      have f := Nat.lt_floor_add_one (8*R^11*y.width)
      change 8*R^11*y.width<(Y₀:ℝ)+1 at f
      change |GaussianMarginals.centre (X g n root a j) (Y g n root a j) (corr g n) i|≤|y.center|+R*y.width at bound
      rw [←wy]
      linarith only [cy,f,bound]
    have H := rows q h' g.B.natAbs k ((g.A:ℝ)/g.B) W' τ τ qp hp' kp qY strip₂ b₂ det t0' t1' hN'
      τp le_rfl τ1 period Wn' (by rw [←wy];exact eY.symm) ((Y g n root a j).mesh τ τp ay)
      (GaussianMarginals.centre (X g n root a j) (Y g n root a j) (corr g n) i) a.y a.h' (slopePower g n*j.val)
      (by change τ*y.width=τ*(W'*(h':ℝ)/q);rw [wy]) sY rfl u' (by simpa only [←wy,Y₀,radiusFloor,R] using c)
    rw [fy]
    exact Classical.choice H
  let d := FifthChildAlgebra.density N X₀
  let e := FifthChildAlgebra.density N Y₀
  have dz : 0≤d := (exp_pos _).le.trans dx
  have ez : 0≤e := (exp_pos _).le.trans dy
  have raw := positive g n root a (secondBits N) (secondBits N) .ordinary .ordinary R
    (allowance R (R^15370) d) (allowance R (R^15370) e) bits.2.2.2 bits.2.2.2 Rz
    (by unfold allowance; positivity) (by unfold allowance; positivity) ax ay outer inner
  obtain ⟨far,tilt⟩ := tail g n degree (wid.le.trans (Nat.cast_le.mpr ranges.widthHigh)) draw
  have D0 : 0≤D N := zero_le_one.trans geo.1
  have H0 : 0≤H N := mul_nonneg (rpow_nonneg D0 _) (zero_le_one.trans geo.2.1)
  have tn : 0≤ShortScoreDenominator.R N := rpow_nonneg D0 _
  have tprod : exp (-(FifthRadialDensity.stripDebt N+H N))≤d*e := by
    have cost : exp (-(FifthRadialDensity.stripDebt N+H N))≤exp (-(2048*H N))*exp (-(2048*H N)) := by
      rw [←exp_add,exp_le_exp,FifthRadialDensity.stripDebt];linarith only [tn,H0]
    exact cost.trans (mul_le_mul dx dy (exp_pos _).le dz)
  have tsmall : exp (-(FifthRadialDensity.stripDebt N+H N))≤exp (-(2048*H N)) := by
    rw [exp_le_exp,FifthRadialDensity.stripDebt];linarith only [tn,H0]
  have γ2 : (1+BinaryCoefficientLaw.err g)^n/(1-BinaryCoefficientLaw.err g)^n≤2 := by
    have b : exp (-(FifthRadialDensity.stripDebt N+H N))≤1 :=
      (tsmall.trans (exp_le_one_iff.mpr (by linarith only [H0])))
    linarith only [tilt,b]
  let t := GaussianSlice.tail R
  have tz : 0≤t := (exp_pos _).le
  change 64*t≤exp (-(FifthRadialDensity.stripDebt N+H N))/2 at far
  have tx : exp (-(FifthRadialDensity.stripDebt N+H N))≤d := tsmall.trans dx
  have ty : exp (-(FifthRadialDensity.stripDebt N+H N))≤e := tsmall.trans dy
  have result := pairPrice R2 dz ez tz (by linarith only [far,tx,tz])
    (by linarith only [far,ty,tz]) (by linarith only [far,tprod,tz]) γ2
  dsimp only [PhysicalPointTest.test,PhysicalSignedPhase.Test.read] at raw
  exact raw.trans result

end FifthChildPositiveRows
#print axioms FifthChildPositiveRows.physical

#print axioms FifthChildPositiveRows.childPhysicalPair
