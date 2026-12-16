module

public import PhysicalEarlyPrimeCentre

@[expose] public section

/-! Astra 6.2. The normalized tagged count approaches the sampled rational-prime centre in mean square. -/
noncomputable section
namespace PhysicalEarlyPrimeLimit
open Filter Real IntegerInputScales FifthWindowCase FifthIncoming MainRoutedSchedule
open OriginalMainLocalCount FifthOwnRationalPopulation PhysicalEarlyPrimeCentre
open scoped Classical Topology
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000

theorem shrinking : Tendsto PhysicalEarlyPrimeCentre.debit atTop (𝓝 0) := by
  let t:=fun N=> (D N)^(-(1/2:ℝ))
  have T : Tendsto t atTop (𝓝 0):=(tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)).comp Dtop
  have z : ∀ᶠ N : ℕ in atTop,0≤PhysicalEarlyPrimeCentre.debit N ∧ PhysicalEarlyPrimeCentre.debit N≤19*(t N):=by
    filter_upwards [geometry,OriginalWeightedExcess.reserveTop.eventually_ge_atTop 17002] with N geo fat
    have dp:=zero_lt_one.trans_le geo.1
    let θ:=(D N)^(-(1/4:ℝ))
    let C:=MainRoutedOwnCenter.cap N
    let η:=MainRoutedOwnTail.price N
    have th : θ^2=t N:=by dsimp only [θ,t];rw [sq,←rpow_add dp];norm_num
    have ct : C*η≤t N:=by
      dsimp only [C,η,t,MainRoutedOwnCenter.cap,MainRoutedOwnTail.price]
      rw [←rpow_add dp]
      exact rpow_le_rpow_of_exponent_le geo.1 (by linarith only [fat])
    have et : η≤t N:=rpow_le_rpow_of_exponent_le geo.1 (by linarith only [fat])
    have cp : 0≤C:=rpow_nonneg dp.le _
    have ep : 0≤η:=rpow_nonneg dp.le _
    change 0≤4*θ^2+4*(C+1)*η+7*η ∧ 4*θ^2+4*(C+1)*η+7*η≤19*t N
    exact ⟨by positivity,by nlinarith only [th,ct,et]⟩
  have top : Tendsto (fun N=>19*t N) atTop (𝓝 0):=by
    have tt : Tendsto (fun N=>19*t N) atTop (𝓝 ((19:ℝ)*0)):=T.const_mul 19
    rwa [mul_zero] at tt
  exact squeeze_zero' (z.mono fun _ v=>v.1) (z.mono fun _ v=>v.2) top

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀(n : ℕ) (j : Fin 5) (p : ℕ),n+2=mainDegree N → j.val<3 → Tagged N j p →
    MainPrivateGenusLimit.Rough N → ∀ A : BaseFamily N n,
    let M:=fieldHeight N
    let σ:=ShortScorePhysicalWidth.sigma N
    let m:=reference (rationalCutoff N) M (sourceWidth N j) p
    let c:=MainRoutedEarlyNormalization.density N j 1
    let Z:=fun Q r xs=>((MainRoutedRaw.ordinaryPoints N n j p Q r (fieldForm A Q r) xs).card:ℝ)
    let b:=PhysicalSourceRationalCentre.scale M
    0<m*c ∧ originalMean M (fun Q r=>DyadicCoefficientDraw.tape σ N.size (n+2)
      (fun xs=>(Z Q r xs/(m*c)-b Q)^2))≤ε := by
  let h:=min 1 (ε/120)
  have hp : 0<h:=lt_min zero_lt_one (div_pos ep (by norm_num))
  have hu : h≤1:=min_le_left _ _
  have price : 30*h^2≤ε/4:=by
    have z:=mul_le_mul_of_nonneg_right hu hp.le
    nlinarith only [z,(min_le_right 1 (ε/120) : h≤ε/120)]
  have et : Tendsto (fun N=>exp (-H N)) atTop (𝓝 0):=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp timeTop)
  have vt : Tendsto (fun N=>exp (-workScale N/12000)) atTop (𝓝 0):=by
    have tu:=tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (workTop.const_mul_atTop (by norm_num : (0:ℝ)<1/12000)))
    convert tu using 1;funext n;dsimp;congr 1;ring
  filter_upwards [PhysicalEarlyPrimeCentre.original rh grh h hp hu,
    shrinking.eventually (gt_mem_nhds (show 0<ε/480 by positivity)),
    vt.eventually (gt_mem_nhds (show 0<ε/12 by positivity)),
    et.eventually (gt_mem_nhds (show 0<ε/24 by positivity))] with N core debt small rare
  intro n j p dn early tag rough A
  obtain ⟨mp,fit⟩:=core n j p dn early tag rough A
  exact ⟨mp,fit.trans (by linarith only [price,debt,small,rare])⟩

end PhysicalEarlyPrimeLimit
#print axioms PhysicalEarlyPrimeLimit.original
