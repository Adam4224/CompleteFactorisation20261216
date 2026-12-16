module

public import PrintedMainPhysicalCentre
public import PhysicalRationalNonunit
public import PhysicalMarkedMainMarginal

@[expose] public section

/-! Astra 6.2. The observed count on the full displayed internal mark,
including setup's terminal denominator branch in the original law. -/
noncomputable section
namespace PrintedMainOriginalCountLimit

open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint OriginalMainRootedResidual OriginalMainCalibration
open OriginalMainLocalCount PhysicalPointTest FifthIncomingPublic
open FifthIncomingAllPrimes (Incoming incomingRootGuard)
open PrintedMainReferenceBudget (scale K Kpos)
open PrintedMainSignedAndProxy (siteSum)
open NativeWeightedPooledCentre (primeBias)
open OriginalMainProxyConcentration (error)
open FifthOwnRationalPopulation (timeTop)
open scoped Classical Topology BigOperators
set_option maxHeartbeats 8500000
set_option maxRecDepth 21000

def observed {N e n q : ℕ} (θ : ℝ) (A : OriginalMainLocalCount.BaseFamily N n)
    (o : Request (next N e θ)) (Q r : ℕ) (s : ZMod q) (xs : List (Option ℤ)) : ℝ :=
  if IsUnit (Q:ZMod N) ∧ none∉xs then
    MainOriginalFibreMoment.hits (e:=e) N θ A o Q r s (PhysicalFiniteSampler.decode (n+2) xs)
  else 0

theorem slopeMarginal (q M : ℕ) [NeZero q] (F : ℕ→ℝ) (nn : ∀Q,0≤F Q) :
    FifthChildRationalGrid.markedMean q M (fun Q _ _=>F Q)≤originalMean M (fun Q _=>F Q) := by
  unfold FifthChildRationalGrid.markedMean
  apply (div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos q))).mpr
  rw [mul_comm,←originalScale]
  apply originalMono
  intro Q _ r _
  have h := sum_le_sum (s:=univ) (fun s (_ : s∈(univ : Finset (ZMod q))) =>
      show (if admissible q Q r s then F Q else 0)≤F Q by split <;> first | rfl | exact nn Q)
  simpa only [sum_const,card_univ,ZMod.card,nsmul_eq_mul] using h

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ω ε : ℝ) (ω0 : 0<ω) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀ (n e q : ℕ),n+2=mainDegree N → baseBits N≤e → e≤firstBits N →
    (pr : q.Prime) → 2^baseBits N<q → q≤2^e → (∀p : ℕ,p.Prime → p≤y N → ¬p∣N) →
    let θ:=printedTheta N e
    ∀o : Mode e (next N e θ) ω ω0,∀A : OriginalMainLocalCount.BaseFamily N n,
    ∀(large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
    letI : Fact q.Prime := ⟨pr⟩
    let a:=scale (q:=q) o.ask
    0<a ∧ markedMean (originalSampler N large sp) (M N) (fieldForm A)
      (fun Q r (s : ZMod q) xs=>(observed θ A o.ask Q r s xs/a-primeBias (M N) Q)^2)≤ε := by
  let J:=K ω
  let β:=fun N : ℕ=>4*(D N)^(-7*B N)+264*(error N)^2
  obtain ⟨err,small,_⟩:=PhysicalLateAuxiliaryErrors.decay 12
  have zβ : Tendsto (fun N=>β N*J^4) atTop (𝓝 0) := by
    simpa only [β,mul_zero,zero_add,zero_mul] using ((small.const_mul 4).add (err.const_mul 264)).mul_const (J^4)
  have eβ := zβ.eventually (gt_mem_nhds (show (0:ℝ)<ε/8 by positivity))
  have zh : Tendsto (fun N=>24*exp (-H N)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using!
      (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp timeTop)).const_mul 24
  have sh:=zh.eventually (gt_mem_nhds (show (0:ℝ)<ε/2 by positivity))
  filter_upwards [PrintedMainSignedAndProxy.countError rh grh ω ω0,
    PrintedMainPhysicalCentre.paid rh grh ω (ε/48) ω0 (div_pos ep (by norm_num)),
    PrintedMainReferenceBudget.all rh grh ω ω0,
    printedStep,incomingRootGuard,PhysicalRationalNonunit.original rh 1 zero_lt_one,
    FifthIncomingPooledBudget.parentDenominatorLower rh,geometry,eβ,sh]
    with N signed centre budget steps root nonunit many geom smallβ smallh
  intro n e q dn elo ehi pr qlo qhi rough θ o A large sp a
  letI : Fact q.Prime := ⟨pr⟩
  let I : Incoming N := ⟨q,mem_filter.mpr ⟨mem_Ioc.mpr ⟨qlo,
    qhi.trans (Nat.pow_le_pow_right (by decide) ehi)⟩,pr⟩⟩
  obtain ⟨q2,qσ,qsmall⟩:=root I
  let V:=internalWidth N e
  let m:=childReference q (y N) (M N) V
  let b:=envelope N q V o.ask
  let ν := markedMean (originalSampler N large sp) (M N) (fieldForm A) (q:=q)
  let Z:=fun Q r (s : ZMod q) xs=>
    MainOriginalFibreMoment.hits (e:=e) N θ A o.ask Q r s (PhysicalFiniteSampler.decode (n+2) xs)
  let R:=fun Q r (s : ZMod q) xs=>(Z Q r s xs-siteSum o.ask Q r s)^2
  let F:=fun Q r (s : ZMod q) xs=>(Z Q r s xs/a-primeBias (M N) Q)^2
  let S:=fun Q r (s : ZMod q)=>(siteSum o.ask Q r s/a-primeBias (M N) Q)^2
  let bad:=fun Q : ℕ=>if IsUnit (Q:ZMod N) then (0:ℝ) else 1
  have T:=steps e elo ehi
  obtain ⟨_,ap,relation,_⟩:=budget e q θ o elo ehi T.1 T.2.1 T.2.2.1 pr qlo.le qhi sp
  have T0 : 0≤m*b := mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) ((exp_pos _).le.trans (floorEnvelope N q V o.ask))
  have ts : (m*b)/a≤J^2 := (div_le_iff₀ ap).mpr relation
  have rs : ν R≤β N*(m*b)^2 := signed n e q dn elo ehi pr qlo qhi rough o A large sp
  have β0 : 0≤β N := add_nonneg (mul_nonneg (by norm_num) (rpow_nonneg (zero_le_one.trans geom.1) _))
    (mul_nonneg (by norm_num) (sq_nonneg _))
  have rpay : ν (fun Q r s xs=>(1/a^2)*R Q r s xs)≤β N*J^4 := by
    have eq := scaleOnMarks (originalSampler N large sp) (M N) (fieldForm A) (1/a^2) R
    change ν (fun Q r s xs=>(1/a^2)*R Q r s xs)=(1/a^2)*ν R at eq
    rw [eq]
    calc
      _ ≤ (1/a^2)*(β N*(m*b)^2) := mul_le_mul_of_nonneg_left rs (div_nonneg zero_le_one (sq_nonneg _))
      _ = β N*((m*b)/a)^2 := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg T0 ap.le) ts 2) β0).trans_eq (by ring)
  have sc := (centre e q θ o elo ehi T.1 T.2.1 T.2.2.1 pr qlo.le qhi sp).2
  have spay : ν (fun Q r s _=>S Q r s)≤ε/8 :=
    (MainInternalMarked.weighted (originalSampler N large sp) (M N) (fieldForm A) q2 qσ qsmall S
      (fun _ _ _ _ _ _=>sq_nonneg _)).trans ((mul_le_mul_of_nonneg_left sc (by norm_num)).trans_eq (by ring))
  have cp := orderedOnMarks (originalSampler N large sp) (M N) (fieldForm A) F
    (fun Q r s xs=>2*((1/a^2)*R Q r s xs+S Q r s)) (by
      intro Q _ r _ s xs _
      let x:=Z Q r s xs/a
      let w:=siteSum o.ask Q r s/a
      let d:=primeBias (M N) Q
      have p : (x-d)^2≤2*((x-w)^2+(w-d)^2) := by nlinarith only [sq_nonneg ((x-w)-(w-d))]
      have div : (x-w)^2=(1/a^2)*R Q r s xs := by dsimp only [x,w,R];ring
      rw [div] at p
      exact p)
  rw [scaleOnMarks,addOnMarks] at cp
  have h0 (Q : ℕ) : 0≤bad Q := by dsimp only [bad];split <;> norm_num
  have hm : ν (fun Q _ _ _=>bad Q)≤6*exp (-H N) :=
    (MainInternalMarked.weighted (originalSampler N large sp) (M N) (fieldForm A) q2 qσ qsmall
      (fun Q _ _=>bad Q) (fun Q _ _ _ _ _=>h0 Q)).trans
      (mul_le_mul_of_nonneg_left ((slopeMarginal q (M N) bad h0).trans
        (by simpa only [one_mul] using nonunit)) (by norm_num))
  have hd := orderedOnMarks (originalSampler N large sp) (M N) (fieldForm A)
    (fun Q r (s : ZMod q) xs=>(observed θ A o.ask Q r s xs/a-primeBias (M N) Q)^2)
    (fun Q r s xs=>F Q r s xs+4*bad Q) (by
      intro Q hQ r _ s xs Mark
      change (observed θ A o.ask Q r s xs/a-primeBias (M N) Q)^2≤F Q r s xs+4*bad Q
      by_cases u : IsUnit (Q:ZMod N)
      · unfold observed
        rw [if_pos ⟨u,Mark.2.1⟩]
        simp only [bad,if_pos u,F,Z,mul_zero,add_zero,le_refl]
      · unfold observed
        rw [if_neg (fun h=>u h.1)]
        simp only [bad,if_neg u,zero_div,mul_one,zero_sub,neg_sq]
        have bd := LateAuxiliaryWeightedProjection.biasCap many.1 hQ
        have p := pow_le_pow_left₀ bd.1 bd.2 2
        have f0 : 0≤F Q r s xs := sq_nonneg _
        exact p.trans (by simpa only [show (2:ℝ)^2=4 by norm_num] using
          (le_add_of_nonneg_left f0 : (4:ℝ)≤F Q r s xs+4)))
  rw [addOnMarks,scaleOnMarks] at hd
  change β N*J^4<ε/8 at smallβ
  change 24*exp (-H N)<ε/2 at smallh
  exact ⟨ap,hd.trans (by linarith only [cp,rpay,spay,hm,smallβ,smallh])⟩

end PrintedMainOriginalCountLimit
#print axioms PrintedMainOriginalCountLimit.original
