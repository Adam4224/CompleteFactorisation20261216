module

public import LateAuxiliaryPhysicalPrimeMoments
public import SamplingPrimeAcceptedAux

@[expose] public section

/-! Astra 6.2. The exact unmarked and marked prime marginals of all
displayed auxiliary requests, both original and after physical setup. -/
noncomputable section
namespace PrintedAuxiliaryPrimeLaw
open Filter Finset Real FiniteExpectation OriginalFieldLaw
open FifthIncoming IntegerInputScales AuxiliaryPrintedScales AuxiliaryPrintedProfile
open SamplingPrimeAcceptedAux (Setup)
open NativeAuxiliaryAcceptedCount NativeAuxiliaryAcceptedMeasure NativeAuxiliarySamplerLaw
open PhysicalAuxiliaryCountLaw SamplingPrimeThetaMoment SamplingPrimeTilt
open LateAuxiliaryPhysicalLaw
open LateAuxiliaryPhysicalPrimeMoments
open FifthOwnRationalPopulation (timeTop)
open scoped Classical BigOperators Topology
set_option maxHeartbeats 5800000
set_option maxRecDepth 18500

def data {N : ℕ} (S : Setup N) : LateAuxiliaryRationalTape.Setup N :=
  ⟨S.pos,S.n,height d N,S.base.form,S.q,S.qp,S.env⟩
theorem rawPoint (K : ℝ) (kp : 0<K) :
    ∀ᶠ N : ℕ in atTop,∀ (S : Setup N) Q r,Q∈fieldPrimes (height d N) →
      |Raw.normalized (data S) Q r-1|≤exp (-(K*H N)) := by
  filter_upwards [SamplingPrimeAcceptedAux.denominatorSeparated,
    SamplingPrimeAuxRootFlat.actual K kp.le] with N sep root
  intro S Q r hQ
  let T:=(data S)
  let C:=coeff S.n N T.jp
  rcases S.kind with one|⟨pr,odd⟩
  · rw [Raw.one T one,sub_self,abs_zero]
    positivity
  · letI : Fact S.q.Prime := ⟨pr⟩
    have ne : S.q≠1 := pr.ne_one
    have qQ : S.q<Q := sep S.q Q S.qp S.cutoff hQ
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
      exact root S.n S.q Q r S.degree odd S.cutoff _ a ad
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

theorem rawError (K : ℝ) (kp : 0<K) :
    ∀ᶠ N : ℕ in atTop,∀ S : Setup N,
      |originalMean (height d N) (Raw.normalized (data S))-1|≤exp (-(K*H N)) := by
  filter_upwards [rawPoint K kp] with N near
  intro S
  have m := SamplingPrimeL1.massError _ S.env (Raw.normalized (data S))
  have s := originalMono (height d N) (fun Q r=>|Raw.normalized (data S) Q r-1|)
    (fun _ _=>exp (-(K*H N))) (fun Q hQ r _=>near S Q r hQ)
  simpa only [constant _ S.env] using m.trans s

open LateAuxiliaryPhysicalLaw (raw mark setup place acceptedMean)


theorem setupRate (rh : RiemannHypothesis) (K : ℝ) (kp : 0<K) :
    ∀ᶠ N : ℕ in atTop,∀ S : Setup N,
    let T := (data S)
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
  filter_upwards [rawError K kp,SamplingPrimeAcceptedAux.averagedError rh K kp,SamplingPrimeAcceptedAux.positive rh,small] with N er ea pos sm
  intro S T m
  let A:=fun z : PhysicalRootedLaw.Tape×ZMod S.q=>setup T z.1
  let δ:=exp (-(K*H N))
  let a:=originalMean (height d N) T.normalized
  let b:=originalMean (height d N) (Raw.normalized T)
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


theorem nativeDebit (rh : RiemannHypothesis) (K : ℝ) (kp : 0<K) :
    ∀ᶠ N : ℕ in atTop,∀ (S : Setup N) (k : ℕ),k≤2 →
      |S.moment k-originalMean (height d N) (fun Q _=>(value (height d N) Q)^k)|≤
        112*exp (-(K*H N)) := by
  have Hbig := (AuxiliaryFieldGeometry.heightTop d constants.1).eventually_ge_atTop 8
  have Htime : ∀ᶠ N : ℕ in atTop,7*exp (-(K*H N))≤(1:ℝ)/2 := by
    filter_upwards [timeTop.eventually_ge_atTop (14/K)] with N h
    have m := (div_le_iff₀ kp).mp h
    rw [exp_neg,←div_eq_mul_inv]
    exact (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤7) (by norm_num : (0:ℝ)<14)
      (by linarith only [add_one_le_exp (K*H N),m])).trans_eq (by norm_num)
  filter_upwards [Hbig,Htime,SamplingPrimeAcceptedAux.averagedError rh K kp,SamplingPrimeAcceptedAux.positive rh] with N big small err pos
  intro S k k2
  change |(data S).moment k-_|≤_
  rw [(data S).momentEq _ (pos S)]
  exact (LateAuxiliaryPrimeUniform.momentError _ _ big k2 S.env _ _ (err S) small).trans_eq (by ring)

theorem acceptedLimits (rh : RiemannHypothesis) (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀ S : Setup N,
      |S.moment 1-4*log (4/3)|<ε ∧ |S.moment 2-(4/3:ℝ)|<ε := by
  have ht := AuxiliaryFieldGeometry.heightTop d constants.1
  have m := SamplingPrimeMoments.actual rh
  have first := Metric.tendsto_nhds.mp (m.1.comp ht) (ε/2) (half_pos ep)
  have second := Metric.tendsto_nhds.mp (m.2.comp ht) (ε/2) (half_pos ep)
  have z : Tendsto (fun N=>112*exp (-H N)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using! (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp timeTop)).const_mul 112
  have debt := Metric.tendsto_nhds.mp z (ε/2) (half_pos ep)
  filter_upwards [first,second,debt,nativeDebit rh 1 (by norm_num)] with N f s δ h
  rw [Real.dist_eq,sub_zero,abs_of_pos (by positivity)] at δ
  rw [Real.dist_eq] at f s
  intro S
  have bound (k : ℕ) (k2 : k≤2) (L : ℝ)
      (b : |originalMean (height d N) (fun Q _=>(value (height d N) Q)^k)-L|<ε/2) :
      |S.moment k-L|<ε := by
    let v := originalMean (height d N) (fun Q _=>(value (height d N) Q)^k)
    have h' := h S k k2
    rw [one_mul] at h'
    rw [show S.moment k-L=(S.moment k-v)+(v-L) by ring]
    exact (abs_add_le _ _).trans_lt (by linarith only [h',b,δ])
  exact ⟨bound 1 (by decide) _ (by simpa only [pow_one,Function.comp_def] using! f),bound 2 (by decide) _ s⟩


theorem both (rh : RiemannHypothesis) (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀ S : Setup N,
    let T := (data S)
    let m := PhysicalRootedLaw.count (raw T) (mark T) (fun _=>1)
    0<m ∧ ∀ (mp : 0<m),
      let J := PhysicalRootedLaw.rooted (raw T) (mark T) mp
      let K := conditioned J (fun z=>setup T z.1)
      let b := fun z : PhysicalRootedLaw.Tape×ZMod S.q=>value (height d N) z.1.1.1
      1/2≤J.prob (fun z=>setup T z.1) ∧
      |J.mean b-4*log (4/3)|<ε ∧ |J.mean (fun z=>(b z)^2)-(4/3:ℝ)|<ε ∧
      |K.mean b-4*log (4/3)|<ε ∧ |K.mean (fun z=>(b z)^2)-(4/3:ℝ)|<ε := by
  have et : Tendsto (fun N=>exp (-H N)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp timeTop)
  have ev := et.eventually (gt_mem_nhds (show 0<ε/256 by positivity))
  have ht := AuxiliaryFieldGeometry.heightTop d constants.1
  filter_upwards [acceptedLimits rh (ε/2) (half_pos ep),
    setupRate rh 1 (by norm_num),ev,ht.eventually_ge_atTop 8] with N near rate δ big
  intro S T m
  obtain ⟨mp,ap,g⟩ := rate S
  refine ⟨mp,?_⟩
  intro hm J K b
  obtain ⟨half,loss⟩:=g hm
  rw [one_mul] at loss
  have hq (z : PhysicalRootedLaw.Tape×ZMod S.q) (hz : z∈J.support) : z.1.1.1∈fieldPrimes (height d N) :=
    (mem_product.mp (mem_sigma.mp (mem_product.mp hz).1).1).1
  have eq (k : ℕ) : K.mean (fun z=>(b z)^k)=S.moment k :=
    (acceptedMean T hm ap (fun z=>(value (height d N) z.1.1)^k)).symm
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


end PrintedAuxiliaryPrimeLaw
#print axioms PrintedAuxiliaryPrimeLaw.both
