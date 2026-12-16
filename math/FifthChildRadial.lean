module

public import FifthChildAlgebra

@[expose] public section

/-! Astra 6.2. Integer radial densities at the actual first untagged child. -/
noncomputable section
namespace FifthChildRadial
open Filter Real IntegerInputScales FifthWindowCase FifthChildAlgebra
open ShortDescent (rate logarithmBudget meshCost)
open scoped Topology
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

def ρ (N x : ℕ) : ℝ := PhysicalSmoothProjection.density (cutoff N) x
abbrev gap := FifthRadialDensity.gap
def γ (N X : ℕ) : ℝ := 1-SmoothRatios.saddle (secondBits N) (log (X:ℝ))

private theorem logFour : log 4≤2 := by
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
    show log 4=2*log 2 by rw [show (4:ℝ)=2^2 by norm_num,log_pow];norm_num]

private theorem positiveDensity (N x : ℕ) (xp : 0<x) : 0<ρ N x :=
  div_pos (SmoothRatios.positive (by exact_mod_cast xp : (1:ℝ)≤x)) (Nat.cast_pos.mpr xp)

theorem toleranceSmall (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ u : ℝ in atTop,8*TiltedPrefix.tolerance u≤ε := by
  let K := TiltedCentralScale.errorConst+42
  have poly := TiltedLimits.polylog (16*K/ε) 12 (by norm_num : (0:ℝ)<1)
  filter_upwards [poly,eventually_ge_atTop (max 1 (192/ε))] with u pol uLow
  have up : 0<u := zero_lt_one.trans_le ((le_max_left _ _).trans uLow)
  have q := (div_le_iff₀ ep).mp ((le_max_right _ _).trans uLow)
  have main := mul_le_mul_of_nonneg_right pol ep.le
  rw [rpow_one] at main
  have id : (16*K/ε)*(TiltedPrimeBand.L u)^12*ε=16*(K*(TiltedPrimeBand.L u)^12) := by
    field_simp [ep.ne']
  rw [id] at main
  change 8*(K*(TiltedPrimeBand.L u)^12/u+9/u+3/u)≤ε
  rw [←add_div,←add_div,←mul_div_assoc]
  exact (div_le_iff₀ up).mpr (by linarith only [main,q])

private theorem logCompare (rh : RiemannHypothesis) (C : ℝ) (C0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀ X x : ℕ,0<x → x≤X → log (N:ℝ)/64≤log (X:ℝ) →
      log (X:ℝ)≤4*log (N:ℝ) → gap X x≤C*secondLog N+log 4 →
      0≤γ N X ∧ γ N X*secondLog N≤32*L N ∧
      |log (ρ N x/ρ N X)-γ N X*gap X x|≤8*TiltedPrefix.tolerance (index N X) := by
  obtain ⟨umin,law⟩ := eventually_atTop.mp ((PhysicalSmoothShift.logRatio rh).and TiltedPhysicalBand.parameters)
  let u₀ := max umin (max 2048 (exp (2*(C+2)+2)))
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  have power := Dtop.eventually (TiltedLimits.powers 1024 (1/3) 1 (by norm_num))
  filter_upwards [saddleIndex,childScoreShifts,power,grows.eventually_ge_atTop (4096*u₀)] with N ix shifts power large
  intro X x xp chrom low high radial
  obtain ⟨ul,uh,uY,Yu,scaleId⟩ := ix X low high
  let u := index N X
  let Y := secondLog N
  let J := gap X x
  have largeU : u₀≤u := by change 4096*u₀≤slopeScale N at large;linarith only [large,ul]
  have largeMain : umin≤u := (le_max_left _ _).trans largeU
  obtain ⟨main,par⟩ := law u largeMain
  obtain ⟨u2048,_lp,slow⟩ := par
  have up : 0<u := (by norm_num : (0:ℝ)<2048).trans_le u2048
  have Yp : 0<Y := up.trans_le uY
  have Jz : 0≤J := log_nonneg ((one_le_div (Nat.cast_pos.mpr xp : (0:ℝ)<x)).mpr (Nat.cast_le.mpr chrom))
  have xPos : 0<(x:ℝ) := Nat.cast_pos.mpr xp
  have XPos : 0<(X:ℝ) := Nat.cast_pos.mpr (xp.trans_le chrom)
  have Y1 : 1≤Y := (by linarith only [u2048] : 1≤u).trans uY
  have tiltY : C*Y+log 4≤(C+2)*Y := by linarith only [logFour,Y1,show (C+2)*Y=C*Y+2*Y by ring]
  have peak : 2*(C+2)+2≤TiltedPrimeBand.L u := by
    have m : exp (2*(C+2)+2)≤u := (le_max_right _ _).trans ((le_max_right _ _).trans largeU)
    have h := log_le_log (exp_pos _) (m.trans (le_mul_of_one_le_left up.le (by norm_num : (1:ℝ)≤8)))
    rwa [log_exp] at h
  have pay : C+2≤(TiltedPrimeBand.L u)^5/2 := by
    have one : 1≤TiltedPrimeBand.L u := by linarith only [peak,C0]
    linarith only [peak,le_self_pow₀ one (by decide : (5:ℕ)≠0)]
  have admissible : |J|≤Y*(TiltedPrimeBand.L u)^5/2 := by
    rw [abs_of_nonneg Jz]
    have q := mul_le_mul_of_nonneg_left pay Yp.le
    linarith only [radial,tiltY,q]
  have frame := TiltedPhysicalPrefix.saddleAt (secondBits N) shifts.2.2.2 u2048 slow ((cutoffLog N).symm ▸ uY)
  obtain ⟨bL,bU,pressure⟩ := frame
  have anchor : u*log (cutoff N:ℝ)=log (X:ℝ) := by rw [cutoffLog];exact scaleId
  change 3/4≤SmoothRatios.saddle (secondBits N) (u*log (cutoff N:ℝ)) at bL
  change SmoothRatios.saddle (secondBits N) (u*log (cutoff N:ℝ))≤1 at bU
  change DyadicSaddle.pressure (cutoff N) (SmoothRatios.saddle (secondBits N) (u*log (cutoff N:ℝ)))
    =u*log (cutoff N:ℝ) at pressure
  rw [anchor] at bL bU
  let β := SmoothRatios.saddle (secondBits N) (log (X:ℝ))
  have pr : DyadicSaddle.pressure (cutoff N) β=u*log (cutoff N:ℝ) := by
    symm
    simpa only [anchor,β] using (show u*log (cutoff N:ℝ)=_ from pressure.symm)
  have tilted := (DyadicSaddle.steep (secondBits N) shifts.2.2.2 u β u2048
    (by linarith only [bL]) bU pr).1
  change (1-β)*log (cutoff N:ℝ)≤_ at tilted
  rw [cutoffLog] at tilted
  have lt := main (secondBits N) J shifts.2.2.2 ((cutoffLog N).symm ▸ uY) ((cutoffLog N).symm ▸ Yu)
    ((cutoffLog N).symm ▸ admissible)
  change |log (PhysicalSmoothProjection.density (cutoff N) (exp (u*log (cutoff N:ℝ)-J))/
      PhysicalSmoothProjection.density (cutoff N) (exp (u*log (cutoff N:ℝ))))-
      (1-SmoothRatios.saddle (secondBits N) (u*log (cutoff N:ℝ)))*J|
    ≤8*TiltedPrefix.tolerance u at lt
  have e1 : exp (u*log (cutoff N:ℝ))=(X:ℝ) := by rw [anchor,exp_log XPos]
  have e2 : exp (u*log (cutoff N:ℝ)-J)=(x:ℝ) := by
    rw [exp_sub,e1,show exp J=(X:ℝ)/x from exp_log (div_pos XPos xPos)]
    field_simp [XPos.ne',xPos.ne']
  rw [e1,e2,anchor] at lt
  have Lbound : TiltedPrimeBand.L u≤L N := by
    change log (8*u)≤log (2*D N)
    apply log_le_log (mul_pos (by norm_num) up)
    rw [rpow_one] at power
    change 1024*slopeScale N≤D N at power
    linarith only [uh,power]
  change 0≤1-β ∧ (1-β)*Y≤32*L N ∧ _
  exact ⟨sub_nonneg.mpr bU,tilted.trans (mul_le_mul_of_nonneg_left Lbound (by norm_num)),lt⟩

/-- The saddle comparison for two explicitly floored endpoints. -/
theorem saddleLogCompare (rh : RiemannHypothesis) (C : ℝ) (C0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀ X x : ℕ,0<x → x≤X → log (N:ℝ)/64≤log (X:ℝ) →
      log (X:ℝ)≤4*log (N:ℝ) → gap X x≤C*secondLog N+log 4 →
      0≤γ N X ∧ γ N X*secondLog N≤32*L N ∧
      |log (ρ N x/ρ N X)-γ N X*gap X x|≤8*TiltedPrefix.tolerance (index N X) :=
  logCompare rh C C0

/-- Uniform comparison for the full logarithmic variation in a fifth source box. -/
theorem saddleLogNearScale (rh : RiemannHypothesis) (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀ X x : ℕ,0<x → x≤X → log (N:ℝ)/64≤log (X:ℝ) →
      log (X:ℝ)≤4*log (N:ℝ) → gap X x≤8*slopeScale N →
      |log (ρ N x/ρ N X)|≤ε := by
  obtain ⟨u₀,small⟩ := eventually_atTop.mp (toleranceSmall (ε/2) (half_pos ep))
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  have poly := Dtop.eventually (TiltedLimits.polylog (32768/ε) 1 (by norm_num : (0:ℝ)<1/3))
  filter_upwards [logCompare rh 1 zero_le_one,actualRanges,saddleIndex,geometry,poly,
    grows.eventually_ge_atTop (max 512 (4096*u₀))] with N saddle ranges indices geo room big
  intro X x xp xX low high gapSmall
  let S := slopeScale N
  let Y := secondLog N
  let g := γ N X
  let J := gap X x
  have S512 : (512:ℝ)≤S := (le_max_left _ _).trans big
  have Sp : 0<S := (by norm_num : (0:ℝ)<512).trans_le S512
  have Yge : S*S/64≤Y := by
    apply le_trans _ ranges.nextLow
    change S*S/64≤S*(S*lam N)/64
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right Sp.le geo.2.1) Sp.le) (by norm_num)
  have JY : J≤Y := gapSmall.trans ((by nlinarith only [mul_le_mul_of_nonneg_right S512 Sp.le] :
    8*S≤S*S/64).trans Yge)
  have radial : gap X x≤1*secondLog N+log 4 := by
    rw [one_mul];exact JY.trans (le_add_of_nonneg_right (log_nonneg (by norm_num)))
  obtain ⟨gz,gY,err⟩ := saddle X x xp xX low high radial
  have Jz : 0≤J := log_nonneg ((one_le_div (Nat.cast_pos.mpr xp)).mpr (Nat.cast_le.mpr xX))
  have gS : g*S≤2048*L N/S := (le_div_iff₀ Sp).mpr (by
    have b := (mul_le_mul_of_nonneg_left Yge gz).trans gY
    nlinarith only [b])
  have Lp : L N≤TiltedPrimeBand.L (D N) := log_le_log
    (mul_pos (by norm_num) (zero_lt_one.trans_le geo.1)) (by
      change 2*D N≤8*D N
      linarith only [geo.1])
  rw [pow_one] at room
  have room' : (32768/ε)*L N≤S :=
    (mul_le_mul_of_nonneg_left Lp (div_nonneg (by norm_num) ep.le)).trans room
  have Lbudget : 16384*L N/S≤ε/2 := (div_le_iff₀ Sp).mpr (by
    have b := mul_le_mul_of_nonneg_right room' ep.le
    rw [show (32768/ε)*L N*ε=32768*L N by field_simp [ep.ne']] at b
    linarith only [b])
  have drift : g*J≤ε/2 := 
    (mul_le_mul_of_nonneg_left gapSmall gz).trans (by
      calc
        _ = 8*(g*S) := by ring
        _ ≤ 8*(2048*L N/S) := mul_le_mul_of_nonneg_left gS (by norm_num)
        _ = 16384*L N/S := by ring
        _ ≤ _ := Lbudget)
  have large : u₀≤ index N X := by
    have b := (le_max_right (512:ℝ) (4096*u₀)).trans big
    have sc := (indices X low high).1
    change 4096*u₀≤slopeScale N at b
    linarith only [b,sc]
  have tol := (err.trans (small _ large))
  rw [abs_le] at tol ⊢
  change _ ≤ log (ρ N x/ρ N X)-g*J ∧ _ at tol
  constructor <;> linarith only [tol.1,tol.2,drift,mul_nonneg gz Jz]

/-- The original integer density ratio is bounded by a fixed power of
the input parameter throughout the retained radial range. -/
theorem polynomial (rh : RiemannHypothesis) (C : ℝ) (C0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀ X x : ℕ,0<x → x≤X → log (N:ℝ)/64≤log (X:ℝ) →
      log (X:ℝ)≤4*log (N:ℝ) → gap X x≤C*secondLog N+log 4 →
      ρ N x/ρ N X≤(D N)^(64*(C+2)+1) := by
  obtain ⟨u₀,tol⟩ := eventually_atTop.mp (toleranceSmall 1 (by norm_num))
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  filter_upwards [logCompare rh C C0,saddleIndex,geometry,grows.eventually_ge_atTop (4096*max 1 u₀),
    Dtop.eventually_ge_atTop (exp 1*2)] with N comp ix geo large logLarge
  intro X x xp chrom low high radial
  obtain ⟨ul,_uh,uY,_Yu,_eq⟩ := ix X low high
  have uv : max 1 u₀≤ index N X := by change 4096*max 1 u₀≤slopeScale N at large;linarith only [ul,large]
  have up : u₀≤ index N X := (le_max_right _ _).trans uv
  obtain ⟨g0,gY,gb⟩ := comp X x xp chrom low high radial
  have Dp := zero_lt_one.trans_le geo.1
  have lD : 1≤log (D N) := by
    rw [←log_exp (1:ℝ)]
    exact log_le_log (exp_pos _) ((le_mul_of_one_le_right (exp_pos _).le (by norm_num)).trans logLarge)
  have l2 : log 2≤log (D N) := by linarith only [lD,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have lN : L N≤2*log (D N) := by
    rw [L,log_mul (by norm_num) Dp.ne']
    linarith only [l2]
  have YC : 1≤secondLog N := ((le_max_left _ _).trans uv).trans uY
  have rad : gap X x≤(C+2)*secondLog N := by
    linarith only [radial,logFour,YC,show (C+2)*secondLog N=C*secondLog N+2*secondLog N by ring]
  have g := mul_le_mul_of_nonneg_left rad g0
  have b := mul_le_mul_of_nonneg_right gY (by linarith only [C0] : 0≤C+2)
  have l := mul_le_mul_of_nonneg_left lN (by linarith only [C0] : 0≤32*(C+2))
  have r : log (ρ N x/ρ N X)≤(64*(C+2)+1)*log (D N) := by
    linarith only [(abs_le.mp gb).2,g,b,l,tol _ up,lD]
  have pos := div_pos (positiveDensity N x xp) (positiveDensity N X (xp.trans_le chrom))
  rw [rpow_def_of_pos Dp,mul_comm (log (D N)) _]
  exact (log_le_iff_le_exp pos).mp r

private theorem expNear {δ a : ℝ} (δ0 : 0≤δ) (δh : δ≤1/2) (small : |a|≤δ) :
    |exp a-1|≤2*δ := by
  have la := exp_le_exp.mpr (abs_le.mp small).1
  have ua := exp_le_exp.mpr (abs_le.mp small).2
  have head := add_one_le_exp (-δ)
  have dp : 0<1-δ := by linarith only [δh]
  have reciprocal := one_div_le_one_div_of_le dp (show 1-δ≤exp (-δ) by linarith only [head])
  rw [exp_neg,one_div,inv_inv] at reciprocal
  have add : 1/(1-δ)≤1+2*δ := (div_le_iff₀ dp).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_left δh δ0])
  apply abs_le.mpr
  constructor <;> linarith only [la,ua,head,reciprocal,add,δ0]


/-- The typical radial window gives a relative error tending uniformly
to zero, also when the radial threshold has a fixed additive reserve. -/
theorem near (rh : RiemannHypothesis) (A ε : ℝ) (A0 : 0≤A) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀ X x : ℕ,0<x → x≤X → log (N:ℝ)/64≤log (X:ℝ) →
      log (X:ℝ)≤4*log (N:ℝ) → gap X x≤100*ShortScoreDenominator.R N+A →
      |ρ N x/ρ N X-1|≤ε := by
  let δ := min (ε/2) (1/2)
  have δp : 0<δ := lt_min (half_pos ep) (by norm_num)
  have δh : δ≤1/2 := min_le_right _ _
  obtain ⟨u₀,tol⟩ := eventually_atTop.mp (toleranceSmall (δ/2) (half_pos δp))
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  have rapid := Dtop.eventually (TiltedLimits.powers (4096*(100+A)/δ) (139/300) (2/3) (by norm_num))
  filter_upwards [logCompare rh 1 (by norm_num),saddleIndex,actualRanges,geometry,IntegerInputScales.powers 1,
    grows.eventually_ge_atTop (max (4096*u₀) (64*(100+A))),rapid] with N cmp ix range geo logPower large rapid
  intro X x xp chrom low high radial
  obtain ⟨uL,_uU,_uY,_Yhi,_id⟩ := ix X low high
  have d0 := zero_lt_one.trans_le geo.1
  have l0 := zero_lt_one.trans_le geo.2.1
  have wEq := workEqDenominator N d0
  have yLow := range.nextLow
  rw [wEq] at yLow
  have s1 : 1≤ShortScoreDenominator.R N := one_le_rpow geo.1 (by norm_num)
  have sH : ShortScoreDenominator.R N≤H N := (rpow_le_rpow_of_exponent_le geo.1 (by norm_num : (13/100:ℝ)≤1/3)).trans
    (show (D N)^(1/3:ℝ)≤H N from le_mul_of_one_le_right (rpow_nonneg d0.le _) geo.2.1)
  have price : gap X x≤(100+A)*ShortScoreDenominator.R N := by
    have term := mul_le_mul_of_nonneg_left s1 A0
    linarith only [radial,term]
  have S2 : (100+A)*ShortScoreDenominator.R N≤secondLog N := by
    have up : 64*(100+A)≤slopeScale N := (le_max_right _ _).trans large
    have h := mul_le_mul_of_nonneg_right up (show 0≤H N by unfold H;positivity)
    change _≤W N at h
    rw [wEq] at h
    have h' := mul_le_mul_of_nonneg_left sH (by linarith only [A0] : 0≤100+A)
    exact h'.trans (by linarith only [h,yLow])
  have radialBudget : gap X x≤(1:ℝ)*secondLog N+log 4 := by
    have l4 := log_nonneg (by norm_num : (1:ℝ)≤4)
    linarith only [price,S2,l4]
  obtain ⟨g0,gY,model⟩ := cmp X x xp chrom low high radialBudget
  have j0 : 0≤gap X x := log_nonneg ((one_le_div (Nat.cast_pos.mpr xp : (0:ℝ)<x)).mpr (Nat.cast_le.mpr chrom))
  have gs := mul_le_mul_of_nonneg_left price g0
  have logD : L N≤(D N)^(1/3:ℝ) := by simpa only [pow_one] using logPower
  have C0 : 0≤100+A := by linarith only [A0]
  have gy := mul_le_mul_of_nonneg_right gY (mul_nonneg C0 (zero_le_one.trans s1))
  have gscale := mul_le_mul_of_nonneg_right logD (zero_le_one.trans s1)
  dsimp only [ShortScoreDenominator.R] at gscale
  rw [←rpow_add d0,show (1/3:ℝ)+13/100=139/300 by norm_num] at gscale
  have gPrice := mul_le_mul_of_nonneg_left gscale (mul_nonneg (by norm_num : (0:ℝ)≤32) C0)
  have m := mul_le_mul_of_nonneg_right rapid (show 0≤δ/128 by positivity)
  have mulEq : 4096*(100+A)/δ*(D N)^(139/300:ℝ)*(δ/128)=32*(100+A)*(D N)^(139/300:ℝ) := by
    field_simp [δp.ne'] <;> ring
  rw [mulEq] at m
  have hY : (D N)^(2/3:ℝ)≤64*secondLog N := by
    have w := le_mul_of_one_le_right (rpow_nonneg d0.le (2/3:ℝ)) geo.2.1
    change _≤ShortScoreDenominator.W N at w
    linarith only [w,yLow]
  have mY := mul_le_mul_of_nonneg_right hY (show 0≤δ/128 by positivity)
  have Yp : 0<secondLog N := (div_pos (lt_of_lt_of_le zero_lt_one (show 1≤ShortScoreDenominator.W N by
    unfold ShortScoreDenominator.W;exact one_le_mul_of_one_le_of_one_le (one_le_rpow geo.1 (by norm_num)) geo.2.1))
    (by norm_num)).trans_le yLow
  have tilt : γ N X*gap X x≤δ/2 := by
    apply le_of_mul_le_mul_right _ Yp
    have bound := mul_le_mul_of_nonneg_right gs Yp.le
    dsimp only [ShortScoreDenominator.R] at gy bound
    nlinarith only [bound,gy,gPrice,m,mY]
  have up : u₀≤ index N X := by
    have h := (le_max_left _ _).trans large
    change 4096*u₀≤slopeScale N at h
    linarith only [uL,h]
  have epsModel := tol _ up
  let v := ρ N x/ρ N X
  have vp : 0<v := div_pos (positiveDensity N x xp) (positiveDensity N X (xp.trans_le chrom))
  have pair := abs_sub_le (log v) (γ N X*gap X x) 0
  rw [sub_zero,sub_zero,abs_of_nonneg (mul_nonneg g0 j0)] at pair
  have close : |log v|≤δ := by
    change |log v-γ N X*gap X x|≤_ at model
    linarith only [pair,model,epsModel,tilt]
  have e := expNear δp.le δh close
  rw [exp_log vp] at e
  have cap : 2*δ≤ε := by have b : δ≤ε/2 := min_le_left _ _;linarith only [b]
  exact e.trans cap

theorem integerGap {Z l : ℝ} {N : ℕ} {C : ℝ} (Z0 : 0<Z) (l2 : 2≤l) (lZ : l≤Z)
    (bottom : Z/(2*(cutoff N:ℝ)^C)≤l) :
    gap ⌊Z⌋₊ ⌊l⌋₊≤C*secondLog N+log 4 := by
  have floorL := Nat.lt_floor_add_one l
  have half : l/2≤(⌊l⌋₊:ℝ) := by linarith only [floorL,l2]
  have x0 : 0<(⌊l⌋₊:ℝ) := (by linarith only [l2] : 0<l/2).trans_le half
  have X0 : 0<(⌊Z⌋₊:ℝ) := x0.trans_le (Nat.cast_le.mpr (Nat.floor_mono lZ))
  have y0 : 0<(cutoff N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have yC := rpow_pos_of_pos y0 C
  have product := (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) yC)).mp bottom
  have b := mul_le_mul_of_nonneg_left half (mul_nonneg (by norm_num : (0:ℝ)≤4) yC.le)
  have price : ((⌊Z⌋₊:ℕ):ℝ)/(⌊l⌋₊:ℝ)≤4*(cutoff N:ℝ)^C := by
    apply (div_le_iff₀ x0).mpr
    nlinarith only [Nat.floor_le Z0.le,product,b]
  have p := log_le_log (div_pos X0 x0) price
  rw [log_mul (by norm_num) yC.ne',log_rpow y0,cutoffLog] at p
  change gap ⌊Z⌋₊ ⌊l⌋₊≤log 4+C*secondLog N at p
  linarith only [p]

/-- Transfer at the exact floored endpoints of a retained fifth-window
cell, with a uniform relative estimate throughout its typical subrange. -/
theorem fittedDensity (rh : RiemannHypothesis) (C A ε : ℝ) (C0 : 0≤C) (A0 : 0≤A) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀ (q h b k : ℕ) (t l r : ℝ),
    0<q → 0<h → 0<k → q≤childY N → (childV N:ℝ)/2≤b → b≤childV N →
    q*k≤2*(childV N)^2 → 0≤t → t≤1 →
    h≤ShortScorePhysicalWidth.fieldM N*childV N →
    let X := ShortScorePhysicalWidth.outer N q h b t
    X/(2*(cutoff N:ℝ)^C)≤l → l≤X →
    let η := exp (-(meshCost N))
    η/3≤r → r≤η →
    let X₀ := ⌊X⌋₊
    let x := ⌊l⌋₊
    ρ N x/ρ N X₀≤(D N)^(64*(C+2)+1) ∧
      (gap X₀ x≤100*ShortScoreDenominator.R N+A → |ρ N x/ρ N X₀-1|≤ε) := by
  filter_upwards [retainedCell C 1 C0 zero_lt_one,ShortScorePhysicalWidth.upperHeight,actualRanges,
    polynomial rh C C0,near rh A ε A0 ep,InputDegreeScale.logTop.eventually_ge_atTop 64] with N fitted top ranges bound nclose large
  intro q h b k t l r qp hp kp qY strip bU det t0 t1 height X lower upper η step stepU X₀ x
  obtain ⟨xp,_lp,_hn,xlo,_xhi,_meshlo,_meshhi,_m,_L,_s,_w,_period,_unit⟩ :=
    fitted q h b k t l r qp hp kp qY strip bU t0 t1 height det lower upper step stepU
  have xx : x≤X₀ := Nat.floor_mono upper
  have Xp : 0<X₀ := xp.trans_le xx
  have Xr : 0<(X₀:ℝ) := Nat.cast_pos.mpr Xp
  have xr : 0<(x:ℝ) := Nat.cast_pos.mpr xp
  have lp : 0<l := by
    by_contra! missing
    have zero : x=0 := Nat.floor_of_nonpos missing
    exact xp.ne' zero
  have X0 : 0<X := lp.trans_le upper
  have anchorLow := xlo.trans (log_le_log xr (Nat.cast_le.mpr xx))
  have b0 : 0<(childV N:ℝ)/2 := half_pos (Nat.cast_pos.mpr (Nat.pow_pos (by decide)))
  have bp := Nat.cast_pos.mp (b0.trans_le strip)
  have maxHeight := (top q h b t qp hp bp (bU.trans ranges.widthHigh) t0 t1
    (ShortScorePhysicalWidth.fieldStrip N h (height.trans (Nat.mul_le_mul_left _ ranges.widthHigh)))).2
  have anchorHigh := (log_le_log Xr (Nat.floor_le X0.le)).trans maxHeight
  have two : (2:ℝ)≤x := (log_le_log_iff (by norm_num) xr).mp (by
    linarith only [xlo,large,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  have rad := integerGap X0 (two.trans (Nat.floor_le lp.le)) upper lower
  exact ⟨bound X₀ x xp xx anchorLow anchorHigh rad,nclose X₀ x xp xx anchorLow anchorHigh⟩

def stripDebt (N : ℕ) : ℝ := 4096*H N+80*ShortScoreDenominator.R N
def outerWidth (N : ℕ) (T : ℝ) : ℝ := 8*(N.size:ℝ)^11*T
def lowRadius (N : ℕ) (C T : ℝ) : ℝ := 2*outerWidth N T/(cutoff N:ℝ)^C

private theorem bitWidthCost : ∀ᶠ N : ℕ in atTop,
    log (8*(N.size:ℝ)^11)≤40*H N ∧ log (32*(N.size:ℝ)^11)≤64*H N := by
  filter_upwards [geometry,InputDegreeScale.logTop.eventually_ge_atTop 1,eventually_gt_atTop (0:ℕ)] with N geo ln1 np
  have Hlam : lam N≤H N := le_mul_of_one_le_left (zero_le_one.trans geo.2.1) (one_le_rpow geo.1 (by norm_num))
  have sz := IntegerInputScales.logSize np
  have logs := log_le_log (Nat.cast_pos.mpr (Nat.size_pos.mpr np))
    (show (N.size:ℝ)≤3*log (N:ℝ) by linarith only [sz,ln1])
  rw [log_mul (by norm_num) (zero_lt_one.trans_le ln1).ne'] at logs
  have nCost : log (N.size:ℝ)≤3*lam N := by
    change _≤log 3+lam N at logs
    linarith only [logs,geo.2.1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have npow := pow_pos (Nat.cast_pos.mpr (Nat.size_pos.mpr np) : (0:ℝ)<N.size) 11
  constructor
  · rw [log_mul (by norm_num) npow.ne',log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [nCost,Hlam,geo.2.1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
  · rw [log_mul (by norm_num) npow.ne',log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [nCost,Hlam,geo.2.1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32)]

/-- The `m/T` term includes the discreteness of the progression. At the
fifth window every fixed positive radial power pays the prescribed debt. -/
theorem stripPrice (C : ℝ) (Cp : 0<C) : ∀ᶠ N : ℕ in atTop,
    ∀ (x : ℕ) (m T : ℝ), 0<x → 0<m → 0<T → log (N:ℝ)/64≤log (x:ℝ) →
    m≤(x:ℝ)^(1/8:ℝ) → (x:ℝ)≤outerWidth N T →
    m/T≤exp (-2048*ShortScoreDenominator.W N) ∧
      8*(m+2*lowRadius N C T)/T≤exp (-(stripDebt N+H N))/2 := by
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  filter_upwards [geometry,actualRanges,bitWidthCost,grows.eventually_ge_atTop (max 500000 (64*6000/C)),
    eventually_gt_atTop (0:ℕ)] with N geo range cost big np
  intro x m T xp mp Tp xl mx xX
  have d0 := zero_lt_one.trans_le geo.1
  have l0 := zero_lt_one.trans_le geo.2.1
  have a0 : 0≤slopeScale N := rpow_nonneg d0.le _
  have a1 : 1≤slopeScale N := one_le_rpow geo.1 (by norm_num)
  have H0 : 0≤H N := mul_nonneg a0 l0.le
  have H1 : 1≤H N := one_le_mul_of_one_le_of_one_le a1 geo.2.1
  have Hw : H N≤W N := le_mul_of_one_le_left H0 a1
  have wEq := workEqDenominator N d0
  have h100 : 500000*ShortScoreDenominator.W N≤log (N:ℝ) := by
    rw [←wEq,←ShortDescent.workIdentity N d0 l0]
    have large : 500000≤slopeScale N := (le_max_left _ _).trans big
    exact mul_le_mul_of_nonneg_right large (mul_nonneg a0 H0)
  have h6000 : 6000*H N≤C*secondLog N := by
    have large : 64*6000/C≤slopeScale N := (le_max_right _ _).trans big
    have price := mul_le_mul_of_nonneg_right ((div_le_iff₀ Cp).mp large) H0
    have ratio := mul_le_mul_of_nonneg_left range.nextLow Cp.le
    change _≤(slopeScale N*C)*H N at price
    change C*(slopeScale N*H N/64)≤C*secondLog N at ratio
    linarith only [price,ratio]
  have xr : 0<(x:ℝ) := Nat.cast_pos.mpr xp
  have nr : 0<(N.size:ℝ) := Nat.cast_pos.mpr (Nat.size_pos.mpr np)
  have σp := mul_pos (by norm_num : (0:ℝ)<8) (pow_pos nr 11)
  have xBound := log_le_log xr xX
  rw [outerWidth,log_mul σp.ne' Tp.ne'] at xBound
  have mBound := log_le_log mp mx
  rw [log_rpow xr] at mBound
  have mt : log (m/T)≤40*H N-(7/8)*log (x:ℝ) := by
    rw [log_div mp.ne' Tp.ne']
    linarith only [xBound,mBound,cost.1]
  have mW : m/T≤exp (-2048*ShortScoreDenominator.W N) := by
    apply (log_le_iff_le_exp (div_pos mp Tp)).mp
    rw [wEq] at Hw
    linarith only [mt,xl,h100,Hw,H0]
  have mH : m/T≤exp (-5000*H N) := by
    apply (log_le_iff_le_exp (div_pos mp Tp)).mp
    rw [wEq] at Hw
    linarith only [mt,xl,h100,Hw,H0]
  have yp : 0<(cutoff N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have yC := rpow_pos_of_pos yp C
  have tp : 0<32*(N.size:ℝ)^11 := mul_pos (by norm_num) (pow_pos nr 11)
  have trim : 2*lowRadius N C T/T≤exp (-5000*H N) := by
    rw [show 2*lowRadius N C T/T=32*(N.size:ℝ)^11/(cutoff N:ℝ)^C by
      dsimp only [lowRadius,outerWidth];field_simp [Tp.ne',yC.ne'] <;> ring]
    apply (log_le_iff_le_exp (div_pos tp yC)).mp
    rw [log_div tp.ne' yC.ne',log_rpow yp,cutoffLog]
    linarith only [h6000,cost.2,H0]
  have rH : ShortScoreDenominator.R N≤H N :=
    (rpow_le_rpow_of_exponent_le geo.1 (by norm_num : (13/100:ℝ)≤1/3)).trans
      (le_mul_of_one_le_right a0 geo.2.1)
  have reserve : 16*exp (-5000*H N)≤exp (-(stripDebt N+H N))/2 := by
    rw [←log_le_log_iff (mul_pos (by norm_num) (exp_pos _)) (half_pos (exp_pos _)),
      log_mul (by norm_num) (exp_pos _).ne',log_div (exp_pos _).ne' (by norm_num),log_exp,log_exp]
    dsimp only [stripDebt]
    linarith only [rH,H1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)]
  refine ⟨mW,?_⟩
  have expand : 8*(m+2*lowRadius N C T)/T=8*(m/T+2*lowRadius N C T/T) := by ring
  linarith only [expand,mH,trim,reserve]

private theorem angleCost : ∀ᶠ N : ℕ in atTop,
    log (8*(childV N:ℝ)^2)≤1410*ShortScoreDenominator.W N ∧ 1≤ShortScoreDenominator.W N := by
  filter_upwards [geometry,actualRanges,childDeterminantSize] with N geo range det
  let K := 2*(childV N)^2
  have Kp : 0<K := Nat.mul_pos (by decide) (Nat.pow_pos (Nat.pow_pos (by decide : 0<2)))
  have charge := (det K Kp le_rfl).1
  have mix : 8*(childV N:ℝ)^2=(K:ℝ)*4 := by dsimp only [K];push_cast;ring
  have eq : log (8*(childV N:ℝ)^2)=log (K:ℝ)+log 4 := by
    rw [mix,log_mul (Nat.cast_pos.mpr Kp).ne' (by norm_num : (4:ℝ)≠0)]
  have W1 : 1≤ShortScoreDenominator.W N := one_le_mul_of_one_le_of_one_le (one_le_rpow geo.1 (by norm_num)) geo.2.1
  have hi := range.nextHigh
  rw [workEqDenominator N (zero_lt_one.trans_le geo.1)] at hi
  exact ⟨by linarith only [eq,charge,logFour,hi,W1],W1⟩

private theorem thetaTwo : GaussianFibres.thetaError 2≤1/2 := by
  let v := exp (-Real.pi*(2:ℝ)^2)
  have piOne : 1≤Real.pi := by linarith only [Real.pi_gt_three]
  have v4 : v≤exp (-4) := exp_le_exp.mpr (by norm_num;linarith only [piOne])
  have five : (5:ℝ)≤exp 4 := by linarith only [add_one_le_exp (4:ℝ)]
  have s : v≤1/5 := by
    have p := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<5) five
    rw [one_div,←exp_neg] at p
    exact v4.trans p
  change 2*(v/(1-v))≤1/2
  rw [←mul_div_assoc]
  apply (div_le_iff₀ (by linarith only [s] : 0<1-v)).mpr
  linarith only [s]

private theorem flat {N : ℕ} {m T τ : ℝ} (mp : 0<m) (Tp : 0<T) (τp : 0<τ)
    (τ1 : τ≤1) (angle : τ⁻¹≤8*(childV N:ℝ)^2)
    (cost : log (8*(childV N:ℝ)^2)≤1410*ShortScoreDenominator.W N)
    (W1 : 1≤ShortScoreDenominator.W N) (step : m/T≤exp (-2048*ShortScoreDenominator.W N)) :
    GaussianFibres.thetaError (1*T/m)≤1/2 ∧ GaussianFibres.thetaError (τ*T/m)≤1/2 := by
  have vp : 0<(childV N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have vExp := (log_le_iff_le_exp (mul_pos (by norm_num) (sq_pos_of_pos vp))).mp cost
  have a := mul_le_mul (angle.trans vExp) step (div_nonneg mp.le Tp.le) (exp_pos _).le
  rw [←exp_add] at a
  have rearrange : τ⁻¹*(m/T)=m/(τ*T) := by field_simp [τp.ne',Tp.ne']
  rw [rearrange] at a
  have p := exp_le_exp.mpr (show 1410*ShortScoreDenominator.W N + -2048*ShortScoreDenominator.W N≤ -log 2 by
    linarith only [W1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  rw [exp_neg (log 2),exp_log (by norm_num : (0:ℝ)<2),←one_div] at p
  have b := (div_le_iff₀ (mul_pos τp Tp)).mp (a.trans p)
  have step2 : 2≤τ*T/m := (le_div_iff₀ mp).mpr (by linarith only [b])
  have step1 : 2≤1*T/m := step2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right τ1 Tp.le) mp.le)
  exact ⟨(GaussianFibres.thetaErrorAntitone (by norm_num : (0:ℝ)<2) step1).trans thetaTwo,
    (GaussianFibres.thetaErrorAntitone (by norm_num : (0:ℝ)<2) step2).trans thetaTwo⟩

/-- A retained anchor supplies the actual step-to-width estimate on one
Gaussian coordinate. The anchor is an integer lower endpoint from the
fifth-source cell. -/
def Anchor (N : ℕ) (a : GaussianMarginals.Axis) : Prop := ∃ x : ℕ,0<x ∧
    log (N:ℝ)/64≤log (x:ℝ) ∧ a.step≤(x:ℝ)^(1/8:ℝ) ∧ (x:ℝ)≤outerWidth N a.width

open BinaryCoefficientLaw CoefficientPhaseLattice CoefficientRectangles PhysicalCoefficientGrid

private theorem anchorFromBox (C : ℝ) (Cp : 0<C) : ∀ᶠ N : ℕ in atTop,
    ∀ (q h b k : ℕ) (t : ℝ) (a : GaussianMarginals.Axis), 0<q → 0<h → 0<k → q≤childY N →
    (childV N:ℝ)/2≤b → b≤childV N → q*k≤2*(childV N)^2 →
    0≤t → t≤1 → h≤ShortScorePhysicalWidth.fieldM N*childV N →
    outerWidth N a.width=ShortScorePhysicalWidth.outer N q h b t → a.step=(h*k:ℕ) → Anchor N a := by
  filter_upwards [retainedCell C 1 Cp.le zero_lt_one,
    eventually_gt_atTop (0:ℕ)] with N fitted np
  intro q h b k t a qp hp kp qY strip bU det z0 z1 hU radius period
  let X := outerWidth N a.width
  let l := X/2
  let η := exp (-(meshCost N))
  have X0 : 0<X := mul_pos (mul_pos (by norm_num)
    (pow_pos (Nat.cast_pos.mpr (Nat.size_pos.mpr np)) 11)) a.wp
  have ETA : 0<η := exp_pos _
  have y1 : (1:ℝ)≤cutoff N := by
    exact_mod_cast (show 1≤cutoff N by unfold cutoff;exact Nat.one_le_pow _ _ (by decide))
  have yp := one_le_rpow y1 Cp.le
  have lo : ShortScorePhysicalWidth.outer N q h b t/(2*(cutoff N:ℝ)^C)≤l := by
    rw [←radius]
    change X/(2*(cutoff N:ℝ)^C)≤X/2
    exact div_le_div_of_nonneg_left X0.le (by norm_num)
      (le_mul_of_one_le_right (by norm_num : (0:ℝ)≤2) yp)
  have hi : l≤ShortScorePhysicalWidth.outer N q h b t := by
    rw [←radius]
    change X/2≤X
    exact div_le_self X0.le (by norm_num)
  have half : η/3≤η := div_le_self ETA.le (by norm_num)
  obtain ⟨xp,_,_,height,_,_,_,mBound,_,_,_,_,_⟩ :=
    fitted q h b k t l η qp hp kp qY strip bU z0 z1 hU det lo hi half le_rfl
  have xhi : ((⌊l⌋₊:ℕ):ℝ)≤X := (Nat.floor_le (half_pos X0).le).trans (div_le_self X0.le (by norm_num))
  refine ⟨⌊l⌋₊,xp,height,?_,xhi⟩
  rw [period];exact mBound

private theorem positiveAbs {i : ℤ} (p : 0< i) : (i.natAbs:ℝ)=(i:ℝ) := by
  rw [Nat.cast_natAbs,Int.cast_abs,abs_of_pos (Int.cast_pos.mpr p)]

private theorem rightRadius (N n : ℕ) (g : Geometry) (root : Root g n) (a : Input g n root)
    (j : Fin root.k.natAbs) (degree : n+2=mainDegree N) (draw : g.σ=(ShortScorePhysicalWidth.sigma N:ℝ)) :
    outerWidth N (Y g n root a j).width=ShortScorePhysicalWidth.outer N root.q.natAbs a.h'.natAbs g.B.natAbs ((g.A:ℝ)/g.B) ∧
      (Y g n root a j).step=((a.h'.natAbs*root.k.natAbs:ℕ):ℝ) := by
  have pow : mainDegree N-1=n+1 := by omega
  constructor
  · dsimp only [outerWidth,ShortScorePhysicalWidth.outer,PhysicalCoefficientGrid.Y,PhysicalCoefficientGrid.axis,PhysicalCoefficientGrid.width]
    rw [pow,←degree,positiveAbs root.qpos,positiveAbs a.h'pos,positiveAbs a.Bpos,draw]
    ring
  · dsimp only [PhysicalCoefficientGrid.Y,PhysicalCoefficientGrid.axis]
    rw [Nat.cast_mul,positiveAbs a.h'pos]

private theorem fittedAnchors (C : ℝ) (Cp : 0<C) : ∀ᶠ N : ℕ in atTop,
    ∀ (g : Geometry) (n : ℕ) (root : Root g n) (a : Input g n root),
    n+2=mainDegree N → root.q.natAbs≤childY N → g.width=(childV N:ℝ) → g.σ=(ShortScorePhysicalWidth.sigma N:ℝ) →
    (childV N:ℝ)/2≤(g.b:ℝ) → (childV N:ℝ)/2≤(g.B:ℝ) →
    0≤(g.a:ℝ)/g.b → (g.a:ℝ)/g.b≤11/12 → 0≤(g.A:ℝ)/g.B → (g.A:ℝ)/g.B≤11/12 →
    a.h.natAbs≤ShortScorePhysicalWidth.fieldM N*childV N →
    a.h'.natAbs≤ShortScorePhysicalWidth.fieldM N*childV N →
    (sinAngle g n)⁻¹≤8*(childV N:ℝ)^2 ∧
    Anchor N (X g n root a (PhysicalPairOmission.zeroTag g n root)) ∧
    Anchor N (Y g n root a (PhysicalPairOmission.zeroTag g n root)) := by
  filter_upwards [anchorFromBox C Cp] with N findAnchor
  intro g n root a degree qY V σ lower lower' t0 t1 t0' t1' hRange hRange'
  have recip := FifthRadialDensity.reciprocalBound g n a.bpos a.Bpos (by rwa [abs_of_nonneg t0]) (by rwa [abs_of_nonneg t0'])
  rw [V] at recip
  let j := PhysicalPairOmission.zeroTag g n root
  have q := Int.natAbs_pos.mpr root.qpos.ne'
  have k := Int.natAbs_pos.mpr (CoefficientPhaseLattice.kNonzero g n root)
  have h := Int.natAbs_pos.mpr a.hpos.ne'
  have h' := Int.natAbs_pos.mpr a.h'pos.ne'
  have left : (g.b.natAbs:ℝ)≤childV N := by rw [Nat.cast_natAbs,Int.cast_abs,←V];exact g.bb
  have right : (g.B.natAbs:ℝ)≤childV N := by rw [Nat.cast_natAbs,Int.cast_abs,←V];exact g.bB
  have lowerL : (childV N:ℝ)/2≤g.b.natAbs := by rw [positiveAbs a.bpos];exact lower
  have lowerR : (childV N:ℝ)/2≤g.B.natAbs := by rw [positiveAbs a.Bpos];exact lower'
  have det := fullDeterminantSize g n root (childV N) V.le
  obtain ⟨Xr,stepX⟩ := ShortScorePhysicalWidth.leftAxisRadius N n g root a j degree σ
  obtain ⟨Yr,stepY⟩ := rightRadius N n g root a j degree σ
  have ax := findAnchor root.q.natAbs a.h.natAbs g.b.natAbs root.k.natAbs _ (X g n root a j)
    q h k qY lowerL (by exact_mod_cast left) det t0 (t1.trans (by norm_num))
    hRange Xr.symm stepX
  have ay := findAnchor root.q.natAbs a.h'.natAbs g.B.natAbs root.k.natAbs _ (Y g n root a j)
    q h' k qY lowerR (by exact_mod_cast right) det t0' (t1'.trans (by norm_num))
    hRange' Yr stepY
  exact ⟨recip,ax,ay⟩

/-- All four Gaussian omissions, with the discrete lower-radius error
priced on the actual determinant phases. -/
theorem actualOmitted (C : ℝ) (Cp : 0<C) : ∀ᶠ N : ℕ in atTop,
    ∀ (g : Geometry) (n : ℕ) (root : Root g n) (a : Input g n root),
    n+2=mainDegree N → root.q.natAbs≤childY N → g.width=(childV N:ℝ) → g.σ=(ShortScorePhysicalWidth.sigma N:ℝ) →
    (childV N:ℝ)/2≤(g.b:ℝ) → (childV N:ℝ)/2≤(g.B:ℝ) →
    0≤(g.a:ℝ)/g.b → (g.a:ℝ)/g.b≤11/12 → 0≤(g.A:ℝ)/g.B → (g.A:ℝ)/g.B≤11/12 →
    a.h.natAbs≤ShortScorePhysicalWidth.fieldM N*childV N →
    a.h'.natAbs≤ShortScorePhysicalWidth.fieldM N*childV N →
    let j := PhysicalPairOmission.zeroTag g n root
    let x := X g n root a j
    let y := Y g n root a j
    PhysicalGaussianTails.odds (weight g n root a)
      (PhysicalPairOmission.outside g n root a (N.size:ℝ) (lowRadius N C x.width) (lowRadius N C y.width))
        ≤64*GaussianSlice.tail (N.size:ℝ)+exp (-(stripDebt N+H N)) := by
  filter_upwards [fittedAnchors C Cp,stripPrice C Cp,angleCost] with N fitted price angle
  intro g n root a degree qY V σ lower lower' t0 t1 t0' t1' hRange hRange' j x y
  obtain ⟨recip,ax,ay⟩ := fitted g n root a degree qY V σ lower lower' t0 t1 t0' t1' hRange hRange'
  obtain ⟨l,lp,llo,lstep,lhi⟩ := ax
  obtain ⟨r,rp,rlo,rstep,rhi⟩ := ay
  have angles := PhysicalPairOmission.angles g n
  let τ := sinAngle g n
  have τ1 : τ≤1 := by dsimp only [τ];nlinarith only [angles.1,angles.2,sq_nonneg (corr g n)]
  obtain ⟨xstep,xprice⟩ := price l x.step x.width lp x.sp x.wp llo lstep lhi
  obtain ⟨ystep,yprice⟩ := price r y.step y.width rp y.sp y.wp rlo rstep rhi
  obtain ⟨xFull,xRow⟩ := flat x.sp x.wp angles.1 τ1 recip angle.1 angle.2 xstep
  obtain ⟨yFull,yRow⟩ := flat y.sp y.wp angles.1 τ1 recip angle.1 angle.2 ystep
  have radius (T : ℝ) (T0 : 0≤T) : 0≤lowRadius N C T := by
    dsimp only [lowRadius,outerWidth]
    exact div_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg N.size) 11)) T0))
      (rpow_nonneg (Nat.cast_nonneg _) _)
  have o := PhysicalPairOmission.omitted g n root a (N.size:ℝ) (lowRadius N C x.width)
    (lowRadius N C y.width) (Nat.cast_nonneg _) (radius _ x.wp.le) (radius _ y.wp.le) xFull yRow xRow yFull
  exact o.trans (by linarith only [xprice,yprice])

end FifthChildRadial
