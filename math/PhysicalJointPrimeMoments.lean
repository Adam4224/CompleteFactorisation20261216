module

public import PhysicalPrimeSetupTransfer
public import SamplingPrimeMoments
public import PhysicalSourceRationalCentre

@[expose] public section

/-! Astra 6.2. First and second moments of the rational factor of the true joint main-field law, before and after setup. -/
noncomputable section
namespace PhysicalJointPrimeMoments
open Filter Real Finset FifthIncoming FifthWindowCase IntegerInputScales FifthOwnRationalPopulation
open OriginalFieldLaw PhysicalAcceptedMoments FiniteExpectation
open scoped Classical Topology

def first : ℝ:=4*log (4/3)
def second : ℝ:=4/3

theorem firstPos : 0<first:=mul_pos (by norm_num) (log_pos (by norm_num))

private theorem value {M Q : ℕ} (h : Q∈fieldPrimes M) :
    PhysicalSourceRationalCentre.scale M Q=SamplingPrimeThetaMoment.value M Q:=by
  unfold PhysicalSourceRationalCentre.scale SamplingPrimeThetaMoment.value
  rw [Nat.cast_sub (Nat.one_le_of_lt (fieldPrimeData h).1.pos),Nat.cast_one]

theorem original (rh : RiemannHypothesis) (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀{Ω : Type} (P : Law Ω) (mp : 0<envSize (fieldHeight N)),
    let M:=fieldHeight N
    let J:=joint (PhysicalUnmarkedLaw.rational M mp) (fun _=>P)
    let b:=fun z : Tape (ℕ×ℕ) Ω=>PhysicalSourceRationalCentre.scale M z.1.1
    (∀z∈J.support,0≤b z ∧ b z≤2) ∧
      |J.mean b-first|≤ε ∧ |J.mean (fun z=>(b z)^2)-second|≤ε:=by
  obtain ⟨A,B⟩:=SamplingPrimeMoments.actual rh
  filter_upwards [Metric.tendsto_nhds.mp (A.comp fieldAndWidthTop.1) ε ep,
    Metric.tendsto_nhds.mp (B.comp fieldAndWidthTop.1) ε ep,
    fieldAndWidthTop.1.eventually_ge_atTop 2000] with N one two large
  intro Ω P mp M J b
  have point (z) (hz : z∈J.support) : z.1.1∈fieldPrimes M:=by
    have pair:= (mem_sigma.mp hz).1
    exact (mem_product.mp pair).1
  have same (z) (hz : z∈J.support) : b z=SamplingPrimeThetaMoment.value M z.1.1:=value (point z hz)
  have flat (f : ℕ→ℝ) : J.mean (fun z=>f z.1.1)=originalMean M (fun Q _=>f Q):=by
    have a:=PhysicalUnmarkedLaw.integrate P M mp (fun Q _ (_ : Ω)=>f Q)
    simpa only [P.mean_const] using a
  have e1:=J.congr same
  have e2:=J.congr (fun z hz=>congrArg (fun t : ℝ=>t^2) (same z hz))
  change J.mean (fun z=>(b z)^2)=J.mean (fun z=>(SamplingPrimeThetaMoment.value M z.1.1)^2) at e2
  have raw1:=e1.trans (flat (SamplingPrimeThetaMoment.value M))
  have raw2:=e2.trans (flat (fun q=>(SamplingPrimeThetaMoment.value M q)^2))
  refine ⟨fun z hz=>?_,by rw [raw1];exact one.le,by rw [raw2];exact two.le⟩
  have bd:=PhysicalSourceRationalCentre.bounds large (point z hz)
  exact ⟨zero_le_one.trans bd.1,bd.2.trans (by norm_num)⟩

theorem guarded (rh : RiemannHypothesis) (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → MainPrivateGenusLimit.Rough N →
    ∀{n : ℕ},n+2=mainDegree N → ∀{F : Polynomial (ZMod 2)}
      (base : FifthIncomingPublic.BaseFamily N n (fieldHeight N) F) (sp : 0<ShortScorePhysicalWidth.sigma N)
      (jp : 0<N.size) (mp : 0<envSize (fieldHeight N)),
    let M:=fieldHeight N
    let P:=OriginalFiniteCoefficientLaw.vectors (ShortScorePhysicalWidth.sigma N) N.size sp jp (n+2)
    let J:=joint (PhysicalUnmarkedLaw.rational M mp) (fun _=>P)
    let b:=fun z : Tape (ℕ×ℕ) (List (Option ℤ))=>PhysicalSourceRationalCentre.scale M z.1.1
    let pass:=fun z : Tape (ℕ×ℕ) (List (Option ℤ))=>accept (N:=N) z.1.1 z.1.2 (base.form z.1.1 z.1.2) z.2
    let L:=conditioned J pass
    1/2≤J.prob pass ∧ (∀z∈L.support,|b z|≤2) ∧
      |L.mean b-first|≤ε ∧ |L.mean (fun z=>(b z)^2)-second|≤ε:=by
  have et : Tendsto (fun N=>exp (-H N)) atTop (𝓝 0):=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp timeTop)
  filter_upwards [original rh (ε/2) (half_pos ep),PhysicalUnmarkedMainGuard.original rh 1 zero_lt_one,
    et.eventually (gt_mem_nhds (show 0<min (1/6:ℝ) (ε/48) from lt_min (by norm_num) (by positivity)))]
    with N prime guards small
  intro nz odd rough n dn F base sp jp mp M P J b pass L
  obtain ⟨bounds,one,two⟩:=prime P mp
  have mass:=PhysicalUnmarkedLaw.integrate P M mp (fun Q r xs=>if accept (N:=N) Q r (base.form Q r) xs then (1:ℝ) else 0)
  change J.prob pass=originalMean M _ at mass
  have g:=guards odd rough dn base sp jp
  have debt : 1-J.prob pass≤3*exp (-H N):=by rw [mass];simpa only [one_mul] using! g
  have a:=lt_min_iff.mp small
  have half : 1/2≤J.prob pass:=by linarith only [a.1,debt]
  have m:=PhysicalPrimeSetupTransfer.bounded J pass b 2 bounds half
  have m2:=PhysicalPrimeSetupTransfer.bounded J pass (fun z=>(b z)^2) 4 (fun z hz=>
    ⟨sq_nonneg _,(pow_le_pow_left₀ (bounds z hz).1 (bounds z hz).2 2).trans_eq (by norm_num)⟩) half
  have u1:=abs_sub_le (L.mean b) (J.mean b) first
  have u2:=abs_sub_le (L.mean (fun z=>(b z)^2)) (J.mean (fun z=>(b z)^2)) second
  refine ⟨half,fun z hz=>?_,u1.trans ?_,u2.trans ?_⟩
  · have h:=bounds z (PhysicalPrimeSetupTransfer.supported J pass hz)
    exact (abs_of_nonneg h.1).le.trans h.2
  · exact (add_le_add m one).trans (by linarith only [a.2,debt,ep])
  · exact (add_le_add m2 two).trans (by linarith only [a.2,debt,ep])

end PhysicalJointPrimeMoments
#print axioms PhysicalJointPrimeMoments.original
#print axioms PhysicalJointPrimeMoments.guarded
