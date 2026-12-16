module

public import LateAuxiliaryPhysicalLaw
public import PhysicalPrimeSetupTransfer

@[expose] public section

/-! Astra 6.2. The physical marked and unmarked denominator moments
before setup, after setup, and at the exact setup acceptance fraction. -/
noncomputable section
namespace LateAuxiliaryPhysicalPrimeMoments

open Filter Finset Real FiniteExpectation OriginalFieldLaw
open FifthIncoming IntegerInputScales LateAuxiliarySchedule LateAuxiliaryDensity
open LateAuxiliaryPrimeMoments NativeAuxiliaryAcceptedCount
open NativeAuxiliaryAcceptedMeasure NativeAuxiliarySamplerLaw
open PhysicalAuxiliaryCountLaw SamplingPrimeThetaMoment SamplingPrimeTilt
open FifthOwnRationalPopulation (timeTop)
open scoped Classical BigOperators Topology
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

namespace Raw
variable {N : ℕ} (S : LateAuxiliaryRationalTape.Setup N)
open LateAuxiliaryPhysicalLaw

def weight (Q r : ℕ) : ℝ :=
  ∑ a : ZMod S.q,if IsUnit ((r:ZMod S.q)-(Q:ZMod S.q)*a) then
    (coeff S.n N S.jp).prob (rootTest S.f ⟨Q,(r,a)⟩) else 0

def normalized (Q r : ℕ) := S.scale*weight S Q r

theorem one (q1 : S.q=1) (Q r : ℕ) : normalized S Q r=1 := by
  have allUnit (a : ZMod S.q) : IsUnit ((r:ZMod S.q)-(Q:ZMod S.q)*a) :=
    (unmarked S q1 ⟨(Q,r),[]⟩ a).1
  have total (a : ZMod S.q) :
      (coeff S.n N S.jp).prob (rootTest S.f ⟨Q,(r,a)⟩)=1 := by
    simp only [Law.prob,rootTest,q1,true_or,if_true,Law.mean_const]
  simp only [normalized,weight,LateAuxiliaryRationalTape.Setup.scale,if_pos q1,one_mul,allUnit,
    if_true,total,sum_const,card_univ,ZMod.card,q1,one_nsmul]

theorem integral (G : ℕ→ℕ→ℝ) :
    PhysicalRootedLaw.count (raw S) (mark S) (fun z=>G z.1.1.1 z.1.1.2)=
      originalMean S.height (fun Q r=>weight S Q r*G Q r) := by
  let C:=coeff S.n N S.jp
  let V:=fun Q r (a : ZMod S.q) xs=>if mark S ⟨(Q,r),xs⟩ a then G Q r else 0
  unfold PhysicalRootedLaw.count raw
  have e := PhysicalUnmarkedLaw.integrate C S.height S.env (fun Q r xs=>∑a : ZMod S.q,V Q r a xs)
  change ((joint (PhysicalUnmarkedLaw.rational S.height S.env) (fun _=>C)).mean
    (fun z=>∑a : ZMod S.q,V z.1.1 z.1.2 a z.2))=_
  rw [e]
  apply congrArg (originalMean S.height)
  funext Q r
  have swap : C.mean (fun xs=>∑a : ZMod S.q,V Q r a xs)=
      ∑a : ZMod S.q,C.mean (V Q r a) := by
    simp only [Law.mean,mul_sum]
    exact sum_comm
  rw [swap,weight,sum_mul]
  apply sum_congr rfl
  intro a _
  by_cases h : IsUnit ((r:ZMod S.q)-(Q:ZMod S.q)*a)
  · rw [if_pos h]
    have e' : V Q r a=fun xs=>(G Q r)*(if rootTest S.f ⟨Q,(r,a)⟩ xs then 1 else 0) := by
      funext xs
      simp only [V,mark,h,true_and]
      split <;> simp
    rw [e',C.mean_scale,mul_comm]
    rfl
  · rw [if_neg h,zero_mul,←C.mean_const 0]
    apply C.congr
    intro xs _
    simp only [V,mark,h,false_and,if_false]

theorem rawNorm :
    originalMean S.height (normalized S)=
      S.scale*PhysicalRootedLaw.count (raw S) (mark S) (fun _=>1) := by
  rw [integral S (fun _ _=>1)]
  simp only [mul_one]
  exact originalScale _ _ _

theorem acceptedNorm :
    originalMean S.height S.normalized=
      S.scale*PhysicalRootedLaw.count (raw S) (mark S) (fun z=>if setup S z.1 then 1 else 0) := by
  have h:=S.trialIntegral (fun _ _=>1)
  change S.proposal.prob S.accepts=_ at h
  rw [acceptedMass] at h
  simp only [mul_one] at h
  have a := (div_left_inj' (Nat.cast_ne_zero.mpr S.qp.ne' : (S.q:ℝ)≠0)).mp h
  change originalMean S.height (fun Q r=>S.scale*S.weight Q r)=_
  rw [originalScale]
  rw [a]

end Raw

theorem rawPoint {j : ℕ} (late : 12≤j) (K : ℝ) (kp : 0<K) :
    ∀ᶠ N : ℕ in atTop,∀ (S : Setup j N) Q r,Q∈fieldPrimes (fieldHeight j N) →
      |Raw.normalized S.data Q r-1|≤exp (-(K*H N)) := by
  have basePos := (scalePos late (first j)).1
  have baseLarge := (AuxiliaryRationalReference.alphTop mainD (base j) (by norm_num [mainD]) basePos).eventually_gt_atTop 2
  filter_upwards [allCaps late, LateAuxiliaryLinks.modulusBelowField late,
    LateAuxiliaryPrimePrices.finiteFlat late K kp,baseLarge] with N caps sep root baseBig
  intro S Q r hQ
  let T:=S.data
  let C:=coeff S.n N T.jp
  rcases S.kind with one|⟨pr,qlo⟩
  · rw [Raw.one T one,sub_self,abs_zero]
    positivity
  · letI : Fact S.q.Prime := ⟨pr⟩
    have odd := baseBig.trans_le qlo
    have ne : S.q≠1 := pr.ne_one
    have qQ : S.q<Q := by
      have c := caps S
      have b := (fieldPrimeData hQ).2.1
      omega
    have qu : (Q:ZMod S.q)≠0 := fun hz => qQ.ne
      ((Nat.prime_dvd_prime_iff_eq pr (fieldPrimeData hQ).1).mp
        ((ZMod.natCast_eq_zero_iff Q S.q).mp hz))
    let w := fun a : ZMod S.q=>C.prob (rootTest S.base.form ⟨Q,(r,a)⟩)
    have each (a : ZMod S.q) (ad : admissible S.q Q r a) : |(S.q:ℝ)*w a-1|≤exp (-(K*H N)) := by
      have eq : rootTest S.base.form (⟨Q,(r,a)⟩ : Address S.q)=
          PhysicalFiniteSampler.accepts id (FifthChildRootLaw.event (Q:=Q) (r:=r) (S.base.form Q r) a) := by
        funext xs
        simp only [rootTest,ne,false_or]
      change |(S.q:ℝ)*C.prob (rootTest S.base.form ⟨Q,(r,a)⟩)-1|≤_
      rw [eq,show C.prob _=_ from PhysicalMarkedGuardMeasure.mass _ _ _ _ _]
      exact root S.n S.q Q r S.degree odd (caps S) _ a ad
    unfold Raw.normalized Raw.weight LateAuxiliaryRationalTape.Setup.scale
    rw [if_neg (show T.q≠1 from ne)]
    have eq (a : ZMod S.q) :
        (if IsUnit ((r:ZMod S.q)-(Q:ZMod S.q)*a) then w a else 0)=
          if admissible S.q Q r a then w a else 0 := by
      have h : IsUnit ((r:ZMod S.q)-(Q:ZMod S.q)*a)↔admissible S.q Q r a := by
        rw [isUnit_iff_ne_zero,sub_ne_zero]
        rfl
      exact if_congr h rfl rfl
    change |((S.q:ℝ)/((S.q-1:ℕ):ℝ))*
        (∑a : ZMod S.q,if IsUnit ((r:ZMod S.q)-(Q:ZMod S.q)*a) then w a else 0)-1|≤_
    simp_rw [eq]
    exact SamplingPrimeMarkedMain.sumBound qu _ _ each

theorem rawError {j : ℕ} (late : 12≤j) (K : ℝ) (kp : 0<K) :
    ∀ᶠ N : ℕ in atTop,∀ S : Setup j N,
      |originalMean (fieldHeight j N) (Raw.normalized S.data)-1|≤exp (-(K*H N)) := by
  filter_upwards [rawPoint late K kp] with N near
  intro S
  have m := SamplingPrimeL1.massError _ S.env (Raw.normalized S.data)
  have s := originalMono (fieldHeight j N) (fun Q r=>|Raw.normalized S.data Q r-1|)
    (fun _ _=>exp (-(K*H N))) (fun Q hQ r _=>near S Q r hQ)
  simpa only [constant _ S.env] using m.trans s

open LateAuxiliaryPhysicalLaw (raw mark setup place acceptedMean)

theorem setupRate (rh : RiemannHypothesis) {j : ℕ} (late : 12≤j) (K : ℝ) (kp : 0<K) :
    ∀ᶠ N : ℕ in atTop,∀ S : Setup j N,
    let T := S.data
    let m := PhysicalRootedLaw.count (raw T) (mark T) (fun _=>1)
    0<m ∧ 0<T.proposal.prob T.accepts ∧ ∀ (mp : 0<m),
      let J := PhysicalRootedLaw.rooted (raw T) (mark T) mp
      1/2≤J.prob (fun z=>setup T z.1) ∧
        1-J.prob (fun z=>setup T z.1)≤16*exp (-(K*H N)) := by
  have small : ∀ᶠ N : ℕ in atTop,exp (-(K*H N))≤1/32 := by
    filter_upwards [timeTop.eventually_ge_atTop (32/K)] with N h
    rw [exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num : (0:ℝ)<32)
      (by have m := (div_le_iff₀ kp).mp h; linarith only [m,add_one_le_exp (K*H N)])
  filter_upwards [rawError late K kp,averagedError rh late K kp,positive rh late,small] with N er ea pos sm
  intro S T m
  let A:=fun z : PhysicalRootedLaw.Tape×ZMod S.q=>setup T z.1
  let δ:=exp (-(K*H N))
  let a:=originalMean (fieldHeight j N) T.normalized
  let b:=originalMean (fieldHeight j N) (Raw.normalized T)
  have ae : |a-1|≤7*δ := (SamplingPrimeL1.massError _ S.env _).trans (ea S)
  have be : |b-1|≤δ := er S
  have half : (1:ℝ)/2≤b := by linarith only [(abs_le.mp be).1,sm]
  have bp : 0<b := (by norm_num : (0:ℝ)<1/2).trans_le half
  have bm : b=T.scale*m := Raw.rawNorm T
  have mp : 0<m := by
    by_contra! h
    rw [bm] at bp
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos T.scalePos.le h)) bp
  refine ⟨mp,pos S,?_⟩
  intro hm J
  have am : a=T.scale*PhysicalRootedLaw.count (raw T) (mark T) (fun z=>if A z then 1 else 0) :=
    Raw.acceptedNorm T
  have eq : J.prob A=a/b := by
    change J.mean (fun z=>if A z then 1 else 0)=_
    rw [PhysicalRootedLaw.mean,am,bm,mul_div_mul_left _ _ T.scalePos.ne']
  have db : b-a≤8*δ := by linarith only [(abs_le.mp ae).1,(abs_le.mp be).2]
  have rate : 1-J.prob A≤16*δ := by
    rw [eq,←div_self bp.ne',←sub_div]
    apply (div_le_iff₀ bp).mpr
    exact db.trans (by have d0 : 0≤δ := (exp_pos _).le; nlinarith only [mul_nonneg d0 (sub_nonneg.mpr half)])
  change δ≤1/32 at sm
  change 1/2≤J.prob A ∧ 1-J.prob A≤16*δ
  exact ⟨by linarith only [rate,sm],rate⟩

theorem both (rh : RiemannHypothesis) {j : ℕ} (late : 12≤j) (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀ S : Setup j N,
    let T := S.data
    let m := PhysicalRootedLaw.count (raw T) (mark T) (fun _=>1)
    0<m ∧ ∀ (mp : 0<m),
      let J := PhysicalRootedLaw.rooted (raw T) (mark T) mp
      let K := conditioned J (fun z=>setup T z.1)
      let b := fun z : PhysicalRootedLaw.Tape×ZMod S.q=>value (fieldHeight j N) z.1.1.1
      1/2≤J.prob (fun z=>setup T z.1) ∧
      |J.mean b-4*log (4/3)|<ε ∧ |J.mean (fun z=>(b z)^2)-(4/3:ℝ)|<ε ∧
      |K.mean b-4*log (4/3)|<ε ∧ |K.mean (fun z=>(b z)^2)-(4/3:ℝ)|<ε := by
  have et : Tendsto (fun N=>exp (-H N)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp timeTop)
  have ev := et.eventually (gt_mem_nhds (show 0<ε/256 by positivity))
  have ht := AuxiliaryFieldGeometry.heightTop (du j) (scalePos late (first j)).2.1
  filter_upwards [LateAuxiliaryPrimeUniform.allRows rh late (ε/2) (half_pos ep),
    setupRate rh late 1 (by norm_num),ev,ht.eventually_ge_atTop 8] with N near rate δ big
  intro S T m
  obtain ⟨mp,ap,g⟩ := rate S
  refine ⟨mp,?_⟩
  intro hm J K b
  obtain ⟨half,loss⟩:=g hm
  rw [one_mul] at loss
  have hq (z : PhysicalRootedLaw.Tape×ZMod S.q) (hz : z∈J.support) : z.1.1.1∈fieldPrimes (fieldHeight j N) :=
    (mem_product.mp (mem_sigma.mp (mem_product.mp hz).1).1).1
  have eq (k : ℕ) : K.mean (fun z=>(b z)^k)=S.moment k :=
    (acceptedMean T hm ap (fun z=>(value (fieldHeight j N) z.1.1)^k)).symm
  obtain ⟨e₁,e₂⟩ := near S
  have first : |K.mean b-4*log (4/3)|<ε/2 := by simpa only [←eq 1,pow_one] using e₁
  have second : |K.mean (fun z=>(b z)^2)-(4/3:ℝ)|<ε/2 := by simpa only [←eq 2] using e₂
  have debt (k : ℕ) (k2 : k≤2) :
      |K.mean (fun z=>(b z)^k)-J.mean (fun z=>(b z)^k)|<ε/2 := by
    have h := PhysicalPrimeSetupTransfer.bounded J (fun z=>setup T z.1) (fun z=>(b z)^k) 4
      (fun z hz=>(SamplingPrimeMoments.weightBounds _ _ k k2 big (hq z hz)).2.2) half
    exact h.trans_lt (by linarith only [loss,δ])
  have d₁ : |J.mean b-K.mean b|<ε/2 := by
    simpa only [abs_sub_comm,pow_one] using debt 1 (by decide)
  have d₂ : |J.mean (fun z=>(b z)^2)-K.mean (fun z=>(b z)^2)|<ε/2 := by
    simpa only [abs_sub_comm] using debt 2 (by decide)
  exact ⟨half,(abs_sub_le _ (K.mean b) _).trans_lt (by linarith only [d₁,first]),
    (abs_sub_le _ (K.mean (fun z=>(b z)^2)) _).trans_lt (by linarith only [d₂,second]),
    first.trans (half_lt_self ep),second.trans (half_lt_self ep)⟩

end LateAuxiliaryPhysicalPrimeMoments
#print axioms LateAuxiliaryPhysicalPrimeMoments.setupRate
#print axioms LateAuxiliaryPhysicalPrimeMoments.both
