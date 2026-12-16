module

public import MainGlobalCountMoment
public import OriginalMainProxyConcentration
public import PhysicalLateAuxiliaryErrors

@[expose] public section

/-! Astra 6.2. The actual displayed main count approaches the sum of its
outer densities on the same original finite marked coefficient tape. -/
noncomputable section
namespace PrintedMainSignedAndProxy

open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational MainInternalPhysicalEndpoint OriginalMainRootedResidual OriginalMainCalibration
open OriginalSignedRootTape OriginalMainLocalCount PhysicalPointTest FifthIncomingPublic
open OriginalMainProxyConcentration (error order)
open scoped Classical Topology BigOperators
set_option maxHeartbeats 8100000
set_option maxRecDepth 21000

def siteSum {N e q : ℕ} {θ : ℝ} (o : Request (next N e θ)) (Q r : ℕ) (s : ZMod q) :=
  ∑v∈childBox q (y N) (M N) (internalWidth N e) Q r s,density N q Q r o v

def proxySum {N e n q : ℕ} (θ : ℝ) (A : BaseFamily N n) (o : Request (next N e θ))
    (Q r : ℕ) (s : ZMod q) (x : Fin (n+2)→ℤ) :=
  ∑v∈childBox q (y N) (M N) (internalWidth N e) Q r s,
    OriginalMainProxyRadial.read N (FifthSourceUnit.step Q r v).natAbs o
      (FifthChildPairAtSearch.radius N q Q r v) (FifthChildPointCase.value q Q r (fieldForm A Q r) v x)

def signedSum {N e n q : ℕ} (θ : ℝ) (A : BaseFamily N n) (o : Request (next N e θ))
    (Q r : ℕ) (s : ZMod q) (x : Fin (n+2)→ℤ) :=
  ∑v∈childBox q (y N) (M N) (internalWidth N e) Q r s,
    residual N (FifthSourceUnit.step Q r v).natAbs o
      (FifthChildPairAtSearch.radius N q Q r v) (FifthChildPointCase.value q Q r (fieldForm A Q r) v x)

theorem exactParts {N e n q : ℕ} (θ : ℝ) (A : BaseFamily N n) (o : Request (next N e θ))
    (Q r : ℕ) (s : ZMod q) (x : Fin (n+2)→ℤ) :
    MainOriginalFibreMoment.hits (e:=e) N θ A o Q r s x=
      signedSum θ A o Q r s x+proxySum θ A o Q r s x := by
  unfold MainOriginalFibreMoment.hits signedSum proxySum OriginalMainProxyRadial.read
  rw [←sum_add_distrib]
  exact sum_congr rfl (fun v _=>by ring)

theorem proxyError (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀ (n e q : ℕ),n+2=mainDegree N → baseBits N≤e → e≤firstBits N →
    (pr : q.Prime) → 2^baseBits N<q → q≤2^e →
    let θ:=printedTheta N e
    ∀o : Mode e (next N e θ) ω ω0,∀A : BaseFamily N n,
    ∀(large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
    letI : Fact q.Prime := ⟨pr⟩
    let V:=internalWidth N e
    let m:=childReference q (y N) (M N) V
    let b:=envelope N q V o.ask
    markedMean (originalSampler N large sp) (M N) (fieldForm A) (fun Q r (s : ZMod q) xs=>
      (proxySum θ A o.ask Q r s (PhysicalFiniteSampler.decode (n+2) xs)-siteSum o.ask Q r s)^2)≤
        132*(error N)^2*(m*b)^2 := by
  filter_upwards [OriginalMainProxyConcentration.field rh grh ω ω0,
    MainInternalMarked.original rh grh,printedStep,OriginalMainNearTape.transfer,
    baseTop.eventually_ge_atTop 3] with N point rat steps tape base3
  intro n e q dn elo ehi pr qlo qhi θ o A large sp V m b
  letI : Fact q.Prime := ⟨pr⟩
  let E:=fun Q r (s : ZMod q)=>FifthChildRootLaw.event (Q:=Q) (r:=r) (fieldForm A Q r) s
  let J:=fun Q r (s : ZMod q)=>childBox q (y N) (M N) V Q r s
  let ξ:=2*(error N)^2
  have ξ0 : 0≤ξ := mul_nonneg (by norm_num) (sq_nonneg _)
  have T:=steps e elo ehi
  have q2 : 2<q := (by decide : 2<3).trans_le (base3.trans qlo.le)
  have qY : q≤childY N := qhi.trans (Nat.pow_le_pow_right (by decide) ehi)
  have k : 2≤order N := by
    unfold order B
    have ceil := Nat.le_ceil (1000*(10+(N.size.size:ℝ))^3)
    have b0 : (0:ℝ)≤N.size.size := Nat.cast_nonneg _
    have a := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤10)
      (by linarith only [b0] : (10:ℝ)≤10+(N.size.size:ℝ)) 3
    norm_num at a
    have lower : (2:ℝ)≤(⌈1000*(10+(N.size.size:ℝ))^3⌉₊:ℝ) := by linarith only [a,ceil]
    exact_mod_cast lower
  have per (Q : ℕ) (hQ : Q∈fieldPrimes (M N)) (r : ℕ) (hr : r∈offsets (M N))
      (s : ZMod q) (hs : admissible q Q r s) :
      0<finiteMass N.size (ShortScorePhysicalWidth.sigma N) (E Q r s) ∧
      finiteMean N.size (ShortScorePhysicalWidth.sigma N) (E Q r s) (fun x=>
        (proxySum θ A o.ask Q r s x-siteSum o.ask Q r s)^2)≤
      finiteMean N.size (ShortScorePhysicalWidth.sigma N) (E Q r s)
        (fun _=>ξ*b^2*((J Q r s).card:ℝ)^2) := by
    have mass : 0<finiteMass N.size (ShortScorePhysicalWidth.sigma N) (E Q r s) :=
      (div_pos zero_lt_one (mul_pos (by norm_num) (Nat.cast_pos.mpr pr.pos))).trans_le
        (tape n q Q r dn q2 qY (fieldForm A Q r) s hs (fun _=>0) (by simp)).1
    refine ⟨mass,?_⟩
    rw [OriginalUniformBandMix.rootMeanConst _ mass]
    by_cases emp : (J Q r s).Nonempty
    · obtain ⟨_,S0,accuracy⟩:=point n e q (y N) dn elo ehi q2 qhi θ T.1 T.2.1 T.2.2.1
        A Q hQ r hr s hs o 2 k emp
      let S:=siteSum o.ask Q r s
      change 0<S at S0
      have ae :
          finiteMean N.size (ShortScorePhysicalWidth.sigma N) (E Q r s) (fun x=>
            |proxySum θ A o.ask Q r s x/S-1|^2)≤ξ := accuracy
      have eq (x : Fin (n+2)→ℤ) :
          (proxySum θ A o.ask Q r s x-S)^2=S^2*|proxySum θ A o.ask Q r s x/S-1|^2 := by
        rw [sq_abs]
        field_simp [S0.ne']
      have Sb : S≤b*((J Q r s).card:ℝ) := by
        calc
          _ ≤ ∑_v∈J Q r s,b := sum_le_sum (fun v hv=>boundEnvelope N q V o.ask Q r s hQ hr v hv)
          _ = _ := by simp [mul_comm]
      change finiteMean _ _ _ (fun x=>(proxySum θ A o.ask Q r s x-S)^2)≤_
      simp_rw [eq]
      rw [OriginalMainProxyMoment.rootMeanScale]
      calc
        _ ≤ S^2*ξ := mul_le_mul_of_nonneg_left ae (sq_nonneg _)
        _ ≤ _ := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ S0.le Sb 2) ξ0).trans_eq (by ring)
    · have blank : J Q r s=∅ := Finset.not_nonempty_iff_eq_empty.mp emp
      have empty : childBox q (y N) (M N) (internalWidth N e) Q r s=∅ := blank
      simp only [proxySum,siteSum,empty,sum_empty,sub_zero,zero_pow (by decide : 2≠0)]
      rw [OriginalUniformBandMix.rootMeanConst _ mass]
      simp only [blank,card_empty,Nat.cast_zero,zero_pow (by decide : 2≠0),mul_zero,le_refl]
  have all :=
    MainMarkedFibreIntegration.compare large sp (fieldForm A)
      (fun Q r s x=>(proxySum θ A o.ask Q r s x-siteSum o.ask Q r s)^2)
      (fun Q r s _=>ξ*b^2*((J Q r s).card:ℝ)^2) per
  rw [scaleOnMarks] at all
  have total := rat e q elo ehi pr qlo qhi large sp n (fieldForm A)
  exact all.trans ((mul_le_mul_of_nonneg_left total (mul_nonneg ξ0 (sq_nonneg b))).trans_eq (by dsimp only [ξ];ring))

theorem countError (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀ (n e q : ℕ),n+2=mainDegree N → baseBits N≤e → e≤firstBits N →
    (pr : q.Prime) → 2^baseBits N<q → q≤2^e → (∀p : ℕ,p.Prime → p≤y N → ¬p∣N) →
    let θ:=printedTheta N e
    ∀o : Mode e (next N e θ) ω ω0,∀A : BaseFamily N n,
    ∀(large : 64≤N.size) (sp : 0<ShortScorePhysicalWidth.sigma N),
    letI : Fact q.Prime := ⟨pr⟩
    let V:=internalWidth N e
    let m:=childReference q (y N) (M N) V
    let b:=envelope N q V o.ask
    markedMean (originalSampler N large sp) (M N) (fieldForm A) (fun Q r (s : ZMod q) xs=>
      (MainOriginalFibreMoment.hits (e:=e) N θ A o.ask Q r s (PhysicalFiniteSampler.decode (n+2) xs)-
        siteSum o.ask Q r s)^2)≤
        (4*(D N)^(-7*B N)+264*(error N)^2)*(m*b)^2 := by
  filter_upwards [proxyError rh grh ω ω0,OriginalMainCountAtPrintedStep.original rh grh ω ω0]
    with N proxy signed
  intro n e q dn elo ehi pr qlo qhi rough θ o A large sp V m b
  letI : Fact q.Prime := ⟨pr⟩
  let dec:=PhysicalFiniteSampler.decode (n+2)
  let Z:=fun Q r (s : ZMod q) xs=>MainOriginalFibreMoment.hits (e:=e) N θ A o.ask Q r s (dec xs)-siteSum o.ask Q r s
  let U:=fun Q r (s : ZMod q) xs=>proxySum θ A o.ask Q r s (dec xs)-siteSum o.ask Q r s
  let R:=fun Q r (s : ZMod q) xs=>signedSum θ A o.ask Q r s (dec xs)
  have law : ∀Q r (s : ZMod q) xs,Z Q r s xs=R Q r s xs+U Q r s xs := by
    intro Q r s xs
    simp only [Z,U,R,exactParts]
    ring
  have bnd:=MainGlobalCountMoment.assemble (M:=M N) (originalSampler N large sp) (fieldForm A) Z R U law
  have fe:=proxy n e q dn elo ehi pr qlo qhi o A large sp
  have re:=(signed n e q dn elo ehi pr qlo.le qhi rough o A large sp).2.2
  apply bnd.trans
  calc
    _ ≤ 2*(2*(D N)^(-7*B N)*(m*b)^2+132*(error N)^2*(m*b)^2) :=
      mul_le_mul_of_nonneg_left (add_le_add re fe) (by norm_num)
    _ = _ := by ring

end PrintedMainSignedAndProxy
#print axioms PrintedMainSignedAndProxy.proxyError
#print axioms PrintedMainSignedAndProxy.countError
