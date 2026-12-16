module

public import FifthTopSignedOriginal
public import FifthTopProxyOriginal
public import PhysicalTopRationalCentre
public import PhysicalUnmarkedMainGuard

@[expose] public section

/-! Astra 6.2. The actual tagged high-source counts, normalized by one
deterministic reference, converge in square to the sampled prime centre. -/
noncomputable section
namespace PhysicalTopPrimeLimit

open Filter Finset Real FifthWindowCase FifthIncoming FifthOwnRationalPopulation FifthOwnFieldCount
open FifthSourcePairCase FifthIncomingPublic MainRoutedSchedule IntegerInputScales
open PhysicalSourceRationalCentre FifthTopProxyOriginal
open scoped Classical Topology BigOperators
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000


private theorem combine {Z U S b v : ℝ} :
    (Z/v-b)^2≤(3/v^2)*(Z-U)^2+(3/v^2)*(U-S)^2+3*(S/v-b)^2 := by
  let x := (Z-U)/v
  let y := (U-S)/v
  let z := S/v-b
  have eq : Z/v-b=x+y+z := by dsimp only [x,y,z];ring
  have eqx : (3/v^2)*(Z-U)^2=3*x^2 := by rw [show x^2=(Z-U)^2/v^2 by simp only [x,div_pow]];ring
  have eqy : (3/v^2)*(U-S)^2=3*y^2 := by rw [show y^2=(U-S)^2/v^2 by simp only [y,div_pow]];ring
  rw [eq,eqx,eqy]
  change _≤3*x^2+3*y^2+3*z^2
  nlinarith only [sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (y-z)]

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀ n : ℕ,n+2=mainDegree N → MainPrivateGenusLimit.Rough N →
    ∀ {F : Polynomial (ZMod 2)},F.Monic → Irreducible F → F.natDegree=n+2 →
    ∀ base : BaseFamily N n (fieldHeight N) F,∀ (j : Fin 5) p,route j=0 → Tagged N j p →
    let v:=reference N p
    let σ:=ShortScorePhysicalWidth.sigma N
    let Z:=fun Q r xs=>((MainRoutedRaw.ordinaryPoints N n j p Q r (base.form Q r) xs).card:ℝ)
    0<v ∧ originalMean (fieldHeight N) (fun Q r=>DyadicCoefficientDraw.tape σ N.size (n+2)
      (fun xs=>(Z Q r xs/v-scale (fieldHeight N) Q)^2))≤ε := by
  let h:=min 1 (ε/480)
  have hp : 0<h := lt_min zero_lt_one (by positivity)
  have hh : 60*h^2≤ε/8 := by
    have t := mul_le_of_le_one_left hp.le (min_le_left 1 (ε/480))
    rw [←sq] at t
    linarith only [t,(min_le_right 1 (ε/480) : h≤ε/480)]
  have rTop : Tendsto ShortDescent.rate atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<13/100)).comp Dtop
  have er : Tendsto (fun N=>exp (-(64*ShortDescent.rate N))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (rTop.const_mul_atTop (by norm_num : (0:ℝ)<64)))
  have ew : Tendsto (fun N=>exp (-workScale N/12000)) atTop (𝓝 0) := by
    have t:=tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (workTop.const_mul_atTop (by norm_num : (0:ℝ)<1/12000)))
    convert t using 1
    funext N
    dsimp only [Function.comp_def]
    congr 1
    ring
  filter_upwards [FifthTopSignedOriginal.original rh grh,FifthTopProxyOriginal.original rh (ε/12) (by positivity),
    rational rh h hp,er.eventually (gt_mem_nhds (show 0<ε/600 by positivity)),
    ew.eventually (gt_mem_nhds (show 0<ε/48 by positivity)),FifthOwnSeparated.coefficientPrices]
    with N signed scalar ref smallR smallW size
  intro n dn rough F mon irr fd base j p top tag v σ Z
  obtain ⟨mp,dp,sg⟩:=signed n dn rough mon irr fd base j p top tag
  let m := actualReference N p
  let c := common N
  let d := FifthOwnGlobalMoment.commonDensity N
  have dp' : 0<exp (-(log 2/2))*c := dp
  have cp : 0<c := by
    by_contra! nc
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le nc)) dp'
  have dd : d≤c := mul_le_of_le_one_left cp.le (exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (log_nonneg (by norm_num)) (by norm_num))))
  have vp : 0<v := mul_pos mp cp
  let M:=fieldHeight N
  let U:=fun Q r xs=>summedProxy N n j p Q r (base.form Q r) xs
  let S:=siteMass N n j p
  let E₁:=fun Q r=>DyadicCoefficientDraw.tape σ N.size (n+2) (fun xs=>(Z Q r xs-U Q r xs)^2)
  let E₂:=fun Q r=>DyadicCoefficientDraw.tape σ N.size (n+2) (fun xs=>(U Q r xs-S Q r)^2)
  let E₃:=fun Q r=>(S Q r/v-scale M Q)^2
  let k:=3/v^2
  have k0 : 0≤k := by dsimp only [k];positivity
  let jp : 0<N.size := (by decide : 0<64).trans_le size.1
  let sp : 0<σ := size.2.2.1
  let P := OriginalFiniteCoefficientLaw.vectors σ N.size sp jp (n+2)
  have read (u : List (Option ℤ)→ℝ) : P.mean u=DyadicCoefficientDraw.tape σ N.size (n+2) u :=
    OriginalFiniteCoefficientLaw.original σ N.size sp jp (n+2) u
  let J := fun Q r=>DyadicCoefficientDraw.tape σ N.size (n+2) (fun xs=>(Z Q r xs/v-scale M Q)^2)
  have hlocal (Q r : ℕ) :
      J Q r≤k*E₁ Q r+k*E₂ Q r+3*E₃ Q r := by
    dsimp only [J]
    have bound := P.mono (f:=fun xs=>(Z Q r xs/v-scale M Q)^2)
      (g:=fun xs=>k*(Z Q r xs-U Q r xs)^2+k*(U Q r xs-S Q r)^2+3*E₃ Q r) (fun _ _=>combine)
    rw [P.mean_add,P.mean_add,P.mean_scale,P.mean_scale,P.mean_const] at bound
    simp_rw [read] at bound
    exact bound
  have q := originalMono M J _ (fun Q _ r _=>hlocal Q r)
  rw [SamplingPrimeL1.meanAdd,SamplingPrimeL1.meanAdd,originalScale,originalScale,originalScale] at q
  have ss : (m*d)^2≤v^2 := pow_le_pow_left₀ (mul_nonneg mp.le dp.le) (mul_le_mul_of_nonneg_left dd mp.le) 2
  have a := sg.trans (mul_le_mul_of_nonneg_left ss (by positivity : 0≤50*exp (-(64*ShortDescent.rate N))))
  have b := (scalar n dn base j p top tag).trans (mul_le_mul_of_nonneg_left ss (by positivity : 0≤ε/12))
  have pr := ref n dn j p top tag cp
  have mul (x : ℝ) : k*(x*v^2)=3*x := by dsimp only [k];field_simp [vp.ne']
  have A := mul_le_mul_of_nonneg_left a k0
  have B := mul_le_mul_of_nonneg_left b k0
  rw [mul] at A B
  change k*originalMean M E₁≤_ at A
  change k*originalMean M E₂≤_ at B
  change originalMean M E₃≤_ at pr
  refine ⟨vp,q.trans ?_⟩
  linarith only [A,B,pr,hh,smallR,smallW,ep]


theorem zeroOnSetupFailure (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → MainPrivateGenusLimit.Rough N →
    ∀ n : ℕ,n+2=mainDegree N → ∀ {F : Polynomial (ZMod 2)},F.Monic → Irreducible F → F.natDegree=n+2 →
    ∀ base : BaseFamily N n (fieldHeight N) F,∀ (j : Fin 5) p,route j=0 → Tagged N j p →
    let v:=reference N p
    let σ:=ShortScorePhysicalWidth.sigma N
    let Z:=fun Q r xs=>if PhysicalAcceptedMoments.accept (N:=N) Q r (base.form Q r) xs
      then ((MainRoutedRaw.ordinaryPoints N n j p Q r (base.form Q r) xs).card:ℝ) else 0
    0<v ∧ originalMean (fieldHeight N) (fun Q r=>DyadicCoefficientDraw.tape σ N.size (n+2)
      (fun xs=>(Z Q r xs/v-scale (fieldHeight N) Q)^2))≤ε := by
  have exp0 : Tendsto (fun N=>exp (-H N)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp timeTop)
  filter_upwards [original rh grh (ε/2) (half_pos ep),PhysicalUnmarkedMainGuard.original rh 1 zero_lt_one,
    FifthOwnSeparated.coefficientPrices,FifthIncomingPooledBudget.parentDenominatorLower rh,
    fieldAndWidthTop.1.eventually_ge_atTop 2000,exp0.eventually (gt_mem_nhds (show 0<ε/24 by positivity))]
    with N raw guard size env big cost
  intro nz odd rough n dn F mon irr fd base j p top tag v σ Z
  obtain ⟨vp,err⟩ := raw n dn rough mon irr fd base j p top tag
  let M := fieldHeight N
  let sp : 0<σ := size.2.2.1
  let jp : 0<N.size := (by decide : 0<64).trans_le size.1
  let C := OriginalFiniteCoefficientLaw.vectors σ N.size sp jp (n+2)
  let A := fun Q r=>PhysicalAcceptedMoments.accept (N:=N) Q r (base.form Q r)
  let X := fun Q r xs=>((MainRoutedRaw.ordinaryPoints N n j p Q r (base.form Q r) xs).card:ℝ)
  let B := fun Q r=>C.prob (fun xs=>¬A Q r xs)
  have h := guard odd rough dn base sp jp
  rw [one_mul] at h
  have Bpc : originalMean M B≤3*exp (-H N) := by
    have complement (Q r) : B Q r=1-C.prob (A Q r) := by
      have z:=AcceptedCountTransfer.complement C (A Q r)
      change C.prob (A Q r)+B Q r=1 at z
      linarith only [z]
    rw [show B=(fun Q r=>1-C.prob (A Q r)) from funext (fun Q=>funext (complement Q))]
    rw [SamplingPrimeL1.meanSub,SamplingPrimeTilt.constant _ env.2.2.1]
    exact h
  have per (Q : ℕ) (hQ : Q∈fieldPrimes M) (r : ℕ) :
      C.mean (fun xs=>(Z Q r xs/v-scale M Q)^2)≤C.mean (fun xs=>(X Q r xs/v-scale M Q)^2)+4*B Q r := by
    have w := PhysicalSourceRationalCentre.bounds big hQ
    have f (xs : List (Option ℤ)) :
        (Z Q r xs/v-scale M Q)^2≤(X Q r xs/v-scale M Q)^2+4*(if ¬A Q r xs then (1:ℝ) else 0) := by
      by_cases ok : A Q r xs
      · have yes : Z Q r xs=X Q r xs := if_pos ok
        rw [yes,if_neg (not_not.mpr ok),mul_zero,add_zero]
      · have zz : Z Q r xs=0 := if_neg ok
        rw [zz,if_pos ok,mul_one,zero_div,zero_sub,neg_sq]
        have sq := pow_le_pow_left₀ (zero_le_one.trans w.1) w.2 2
        nlinarith only [sq,sq_nonneg (X Q r xs/v-scale M Q)]
    have l := C.mono (fun xs _=>f xs)
    rw [C.mean_add,C.mean_scale] at l
    have bp : C.mean (fun xs=>if ¬A Q r xs then (1:ℝ) else 0)=B Q r := by
      dsimp only [B,FiniteExpectation.Law.prob]
      apply C.congr
      intro xs _
      by_cases ok : A Q r xs <;> simp [ok]
    rw [bp] at l
    exact l
  have a := originalMono M (fun Q r=>C.mean (fun xs=>(Z Q r xs/v-scale M Q)^2))
      (fun Q r=>C.mean (fun xs=>(X Q r xs/v-scale M Q)^2)+4*B Q r) (fun Q hQ r _=>per Q hQ r)
  rw [SamplingPrimeL1.meanAdd,originalScale] at a
  have read (u : List (Option ℤ)→ℝ) : C.mean u=DyadicCoefficientDraw.tape σ N.size (n+2) u :=
    OriginalFiniteCoefficientLaw.original σ N.size sp jp (n+2) u
  simp_rw [read] at a
  have bound := a.trans (add_le_add err (mul_le_mul_of_nonneg_left Bpc (by norm_num)))
  exact ⟨vp,bound.trans (by linarith only [cost])⟩

end PhysicalTopPrimeLimit
#print axioms PhysicalTopPrimeLimit.original
#print axioms PhysicalTopPrimeLimit.zeroOnSetupFailure
