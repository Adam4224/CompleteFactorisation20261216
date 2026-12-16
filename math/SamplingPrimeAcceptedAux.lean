module

public import SamplingPrimeMarkedMain
public import Mathlib.Data.Nat.Size
public import SamplingPrimeAuxRootFlat
public import NativeAuxiliarySamplerLaw

@[expose] public section

/-! Astra 6.2. Sampling-prime moments of the accepted auxiliary
field, under its original joint denominator, offset and root draw. -/
noncomputable section
namespace SamplingPrimeAcceptedAux

open Filter Finset Real FiniteExpectation OriginalFieldLaw
open FifthIncoming FifthIncomingPublic FifthOwnRationalPopulation IntegerInputScales
open AuxiliaryPrintedScales AuxiliaryPrintedProfile AuxiliaryTaggedEnergy
open NativeAuxiliaryAcceptedMeasure NativeAuxiliarySamplerLaw
open PhysicalAuxiliaryCountLaw PhysicalFiniteSampler PhysicalAcceptedMoments
open SamplingPrimeThetaMoment SamplingPrimeTilt OriginalSignedRootTape
open scoped Classical BigOperators Topology
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000

structure Setup (N : ℕ) where
  pos : 0<N
  odd : Odd N
  rough : MainPrivateGenusLimit.Rough N
  n : ℕ
  degree : n+2=ActualFieldDegree.degree d N
  binary : Polynomial (ZMod 2)
  base : BaseFamily N n (height d N) binary
  row : Row
  registered : row∈table
  q : ℕ
  kind : q=1 ∨ q.Prime ∧ 2<q
  cutoff : q≤alphabet mainD 2048 N
  env : 0<envSize (height d N)

namespace Setup
variable {N : ℕ} (S : Setup N)

theorem qp : 0<S.q := S.kind.elim (fun h=>h.symm ▸ Nat.one_pos) (fun h=>h.1.pos)
instance : NeZero S.q := ⟨S.qp.ne'⟩
def jp : 0<N.size := Nat.size_pos.mpr S.pos

def proposal : Law (Joint (q:=S.q) NativeAuxiliaryAcceptedCount.Word) :=
  joint (uniformAddresses (q:=S.q) S.env) (fun _=>coeff S.n N S.jp)

def markedOnly (z : Joint (q:=S.q) NativeAuxiliaryAcceptedCount.Word) : Prop :=
  restriction (M:=height d N) S.base.form z.1 z.2

def acceptedOnly (z : Joint (q:=S.q) NativeAuxiliaryAcceptedCount.Word) : Prop :=
  letI : NeZero N := ⟨S.pos.ne'⟩
  accept (N:=N) z.1.1 z.1.2.1 (S.base.form z.1.1 z.1.2.1) z.2

def accepts (z : Joint (q:=S.q) NativeAuxiliaryAcceptedCount.Word) : Prop :=
  S.markedOnly z ∧ S.acceptedOnly z

def law : Law (Joint (q:=S.q) NativeAuxiliaryAcceptedCount.Word) := conditioned S.proposal S.accepts

def moment (j : ℕ) : ℝ := S.law.mean (fun z=>(value (height d N) z.1.1)^j)

def baseWeight (Q r : ℕ) (a : ZMod S.q) : ℝ :=
  letI : NeZero N := ⟨S.pos.ne'⟩
  let z : Address S.q := ⟨Q, (r,a)⟩
  (coeff S.n N S.jp).prob (fun xs=>rootTest S.base.form z xs ∧ accept (N:=N) Q r (S.base.form Q r) xs)

def weight (Q r : ℕ) : ℝ :=
  ∑ a : ZMod S.q, if IsUnit ((r:ZMod S.q)-(Q:ZMod S.q)*a) then S.baseWeight Q r a else 0

def scale : ℝ := if S.q=1 then 1 else (S.q:ℝ)/((S.q-1:ℕ):ℝ)
def normalized (Q r : ℕ) := S.scale*S.weight Q r

theorem scalePos : 0<S.scale := by
  unfold scale
  by_cases h : S.q=1
  · simp only [if_pos h,zero_lt_one]
  · rw [if_neg h]
    exact div_pos (Nat.cast_pos.mpr S.qp) (Nat.cast_pos.mpr (by have p:=S.qp;omega))

theorem weightNonunit (Q r : ℕ) (h : ¬IsUnit (Q:ZMod N)) : S.weight Q r=0 := by
  letI : NeZero N := ⟨S.pos.ne'⟩
  have no (xs) : ¬accept (N:=N) Q r (S.base.form Q r) xs :=
    NativeAuxiliaryAcceptedCount.forbidden (S.base.form Q r) h xs
  simp only [weight,baseWeight,Law.prob,no,and_false,if_false,Law.mean_const,ite_self,sum_const_zero]

theorem trialIntegral (u : ℕ→ℕ→ℝ) :
    S.proposal.mean (keep S.accepts (fun z=>u z.1.1 z.1.2.1))=
      originalMean (height d N) (fun Q r=>S.weight Q r*u Q r)/S.q := by
  let M:=height d N
  let C:=coeff S.n N S.jp
  letI : NeZero N := ⟨S.pos.ne'⟩
  unfold proposal
  rw [OriginalFieldLaw.jointMean]
  have eqlaw : (uniformAddresses (q:=S.q) S.env).mean
      (fun z=>C.mean (fun x=>keep S.accepts (fun v=>u v.1.1 v.1.2.1) ⟨z,x⟩))=
      (uniformAddresses (q:=S.q) S.env).mean (fun z=>
        if IsUnit ((z.2.1:ZMod S.q)-(z.1:ZMod S.q)*z.2.2)
          then S.baseWeight z.1 z.2.1 z.2.2*u z.1 z.2.1 else 0) := by
    apply Law.congr
    intro z hz
    obtain ⟨Q, r, a⟩:=z
    have hm : (⟨Q,(r,a)⟩ : Address S.q) ∈ rawAddresses S.q M := hz
    obtain ⟨hQ,ht⟩:=mem_sigma.mp hm
    have hr := (mem_product.mp ht).1
    have mark (xs : List (Option ℤ)) : S.accepts ⟨⟨Q,(r,a)⟩,xs⟩ ↔
        IsUnit ((r:ZMod S.q)-(Q:ZMod S.q)*a) ∧
          (rootTest S.base.form (⟨Q,(r,a)⟩ : Address S.q) xs ∧ accept (N:=N) Q r (S.base.form Q r) xs) := by
      simp only [accepts,markedOnly,acceptedOnly,restriction,addresses_mem,labels,mem_filter,mem_product,mem_univ,
        hQ,hr,and_true,true_and]
      tauto
    by_cases valid : IsUnit ((r:ZMod S.q)-(Q:ZMod S.q)*a)
    · rw [if_pos valid]
      have F (xs) : keep S.accepts (fun v=>u v.1.1 v.1.2.1) ⟨⟨Q,(r,a)⟩,xs⟩ =
          u Q r*(if rootTest S.base.form ⟨Q,(r,a)⟩ xs ∧ accept (N:=N) Q r (S.base.form Q r) xs then 1 else 0) := by
        simp only [keep,mark,valid,true_and]
        split <;> simp
      simp_rw [F,Law.mean_scale]
      rw [mul_comm,baseWeight,Law.prob]
      apply congrArg (fun z : ℝ=>z*u Q r)
      apply C.congr
      intro xs _
      split_ifs <;> rfl
    · rw [if_neg valid,←C.mean_const 0]
      apply C.congr
      intro xs _
      unfold keep
      exact if_neg (fun h=>valid ((mark xs).mp h).1)
  rw [eqlaw,uniformMean,rawAddresses,sum_sigma]
  simp only [sum_product,weight,sum_mul]
  unfold originalMean
  rw [div_div]
  congr 2
  funext Q
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro s _
  split <;> simp

theorem momentEq (j : ℕ) (p : 0<S.proposal.prob S.accepts) :
    S.moment j=weighted (height d N) j S.normalized := by
  have a := conditionalIntegral S.proposal S.accepts (fun z=>(value (height d N) z.1.1)^j)
  have b := S.trialIntegral (fun _ _=>1)
  change S.proposal.prob S.accepts=_ at b
  simp only [mul_one] at b
  rw [S.trialIntegral (fun Q _=>(value (height d N) Q)^j)] at a
  have ratio : S.moment j=
      (originalMean (height d N) (fun Q r=>S.weight Q r*(value (height d N) Q)^j)/S.q)/
        (S.proposal.prob S.accepts) :=
    (eq_div_iff p.ne').mpr ((mul_comm _ _).trans a)
  rw [ratio,b,div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr S.qp.ne')]
  exact (SamplingPrimeL1.weightedScale _ _ _ S.scalePos.ne' _).symm


theorem weightOne (h : S.q=1) (Q r : ℕ) :
    S.normalized Q r=(coeff S.n N S.jp).prob (fun xs=>S.acceptedOnly ⟨⟨Q,(r,0)⟩,xs⟩) := by
  have allUnit (a : ZMod S.q) : IsUnit ((r:ZMod S.q)-(Q:ZMod S.q)*a) := by
    have eq : (r:ZMod S.q)-(Q:ZMod S.q)*a=1 := by
      haveI : Subsingleton (ZMod S.q) := h.symm ▸ (inferInstance : Subsingleton (ZMod 1))
      exact Subsingleton.elim _ _
    rw [eq]
    exact isUnit_one
  simp only [normalized,scale,if_pos h,one_mul,weight,baseWeight,allUnit,if_true,rootTest,
    true_or,true_and,acceptedOnly,sum_const,card_univ,ZMod.card,h,Nat.cast_one,nsmul_eq_mul,one_mul]

theorem baseWeightSplit (h : S.q≠1) (Q r : ℕ) (a : ZMod S.q) :
    letI : NeZero N := ⟨S.pos.ne'⟩
    finiteMass N.size (noise N) (FifthChildRootLaw.event (Q:=Q) (r:=r) (S.base.form Q r) a)*
      (tape (Q:=Q) (r:=r) N S.jp (S.base.form Q r) a).prob (accept (N:=N) Q r (S.base.form Q r))=
    S.baseWeight Q r a := by
  letI : NeZero N := ⟨S.pos.ne'⟩
  let C := coeff S.n N S.jp
  let R := FifthChildRootLaw.event (Q:=Q) (r:=r) (S.base.form Q r) a
  let E := PhysicalFiniteSampler.accepts id R
  let A := accept (N:=N) Q r (S.base.form Q r)
  have test : rootTest S.base.form (⟨Q,(r,a)⟩ : Address S.q)=E := by
    funext xs
    simp only [rootTest,h,false_or,E,R]
  have pEq : C.prob E=finiteMass N.size (noise N) R := PhysicalMarkedGuardMeasure.mass _ _ _ _ _
  rw [←pEq]
  unfold baseWeight
  simp only [test,tape,if_neg h]
  change C.prob E*(conditioned C E).prob A=C.prob (fun xs=>E xs ∧ A xs)
  change C.prob E*(conditioned C E).mean (fun xs=>if A xs then 1 else 0)=_
  rw [conditionalIntegral,Law.prob]
  apply C.congr
  intro xs _
  by_cases e : E xs <;> by_cases a : A xs <;> simp [keep,e,a]

end Setup

theorem denominatorSeparated : ∀ᶠ N : ℕ in atTop,
    ∀ q Q : ℕ,0<q → q≤alphabet mainD 2048 N → Q∈fieldPrimes (height d N) → q<Q := by
  filter_upwards [AuxiliaryFieldGeometry.logHeightBound d constants.1,
    (AuxiliaryFieldGeometry.heightTop d constants.1).eventually_ge_atTop 8,
    (alphabetScale mainD 2048 constants.2.2.1 (by norm_num)).eventually
      (gt_mem_nhds (by norm_num : (2048:ℝ)<2049)),
    scaleTop.eventually_ge_atTop (4100*d),timeTop.eventually_ge_atTop 1] with N hg height8 b sc time
  intro q Q qp qc hQ
  have h0 := zero_lt_one.trans_le time
  have qr : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have hp : 0<(height d N:ℝ) := hg.1
  have qlog := (log_le_log qr (Nat.cast_le.mpr qc)).trans ((div_lt_iff₀ h0).mp b).le
  have work : (4100*d)*H N≤workScale N := mul_le_mul_of_nonneg_right sc h0.le
  have div := mul_le_mul_of_nonneg_left work (by have t:=constants.1;positivity : (0:ℝ)≤1/(2*d))
  have bound : 2050*H N≤log (height d N:ℝ) := by
    have eq : (1/(2*d))*((4100*d)*H N)=2050*H N := by field_simp [constants.1.ne'] <;> ring
    rw [eq] at div
    exact div.trans hg.2.1
  have closer : (2:ℝ)*q≤height d N := (log_le_log_iff (mul_pos (by norm_num) qr) hp).mp (by
    rw [log_mul (by norm_num) qr.ne']
    linarith only [qlog,bound,time,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  have nat : 2*q≤height d N := by exact_mod_cast closer
  have Qlow := (fieldPrimeData hQ).2.1
  omega

theorem pointError (K : ℝ) (kp : 0<K) : ∀ᶠ N : ℕ in atTop,
    ∀ (S : Setup N) Q r,Q∈fieldPrimes (height d N) → r∈offsets (height d N) →
      |S.normalized Q r-1|≤6*exp (-(K*H N))+(if IsUnit (Q:ZMod N) then 0 else 1) := by
  have safety : ∀ᶠ N : ℕ in atTop,∀ R : Row,(rp : R∈table) →
      ∀[NeZero N],Odd N → MainPrivateGenusLimit.Rough N →
      ∀ {n M Q r q : ℕ},n+2=ActualFieldDegree.degree d N →
      ∀ {b : Polynomial (ZMod 2)} (base : BaseFamily N n M b),
      Q∈fieldPrimes M → r∈offsets M → IsUnit (Q:ZMod N) → q≤alphabet mainD 2048 N →
      (s : ZMod q) → (q=1 ∨ q.Prime ∧ 2<q ∧ admissible q Q r s) → ∀ jp : 0<N.size,
      1-(tape (Q:=Q) (r:=r) N jp (base.form Q r) s).prob
        (accept (N:=N) Q r (base.form Q r))≤2*exp (-(K*H N)) := by
    have each : ∀ _ : {r : Row // r∈table},
      ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → MainPrivateGenusLimit.Rough N →
      ∀ {n M Q r q : ℕ},n+2=ActualFieldDegree.degree d N →
      ∀ {b : Polynomial (ZMod 2)} (base : BaseFamily N n M b),
      Q∈fieldPrimes M → r∈offsets M → IsUnit (Q:ZMod N) → q≤alphabet mainD 2048 N →
      (s : ZMod q) → (q=1 ∨ q.Prime ∧ 2<q ∧ admissible q Q r s) → ∀ jp : 0<N.size,
      1-(tape (Q:=Q) (r:=r) N jp (base.form Q r) s).prob
        (accept (N:=N) Q r (base.form Q r))≤2*exp (-(K*H N)) :=
      fun R=>NativeAuxiliaryAcceptedGuards.fibreLoss R.property K kp
    filter_upwards [eventually_all.mpr each] with N all
    intro R hr
    exact all ⟨R,hr⟩
  filter_upwards [safety,denominatorSeparated,SamplingPrimeAuxRootFlat.actual K kp.le,
    timeTop.eventually_ge_atTop (1/K)] with N safe sep root late
  intro S Q r hQ hr
  letI : NeZero N := ⟨S.pos.ne'⟩
  let δ := exp (-(K*H N))
  have δ0 : 0≤δ := (exp_pos _).le
  have δ1 : 2*δ≤1 := by
    change 2*exp (-(K*H N))≤1
    rw [exp_neg,←div_eq_mul_inv]
    apply (div_le_one (exp_pos _)).mpr
    have m := (div_le_iff₀ kp).mp late
    linarith only [m,add_one_le_exp (K*H N)]
  by_cases unit : IsUnit (Q:ZMod N)
  · rw [if_pos unit,add_zero]
    have cube (a : ZMod S.q) (h : S.q=1 ∨ S.q.Prime ∧ 2<S.q ∧ admissible S.q Q r a) :=
      safe S.row S.registered S.odd S.rough S.degree S.base hQ hr unit S.cutoff a h S.jp
    rcases S.kind with one|⟨pr,odd⟩
    · rw [S.weightOne one Q r]
      let C := coeff S.n N S.jp
      let A := accept (N:=N) Q r (S.base.form Q r)
      have ap : C.prob A≤1 := (C.mono (g:=fun _=>1) (fun xs _=>by split <;> norm_num)).trans_eq (C.mean_const 1)
      have ma := cube 0 (Or.inl one)
      change 1-(if S.q=1 then C else _).prob A≤2*δ at ma
      rw [if_pos one] at ma
      change |C.prob A-1|≤6*δ
      rw [abs_of_nonpos (sub_nonpos.mpr ap)]
      linarith only [ma,δ0]
    · letI : Fact S.q.Prime := ⟨pr⟩
      have ne : S.q≠1 := by omega
      have qQ := sep S.q Q S.qp S.cutoff hQ
      have qUnit : (Q:ZMod S.q)≠0 := fun hz => qQ.ne
        ((Nat.prime_dvd_prime_iff_eq pr (fieldPrimeData hQ).1).mp
          ((ZMod.natCast_eq_zero_iff Q S.q).mp hz))
      have each (a : ZMod S.q) (ad : admissible S.q Q r a) :
          |(S.q:ℝ)*S.baseWeight Q r a-1|≤6*δ := by
        let B := tape (Q:=Q) (r:=r) N S.jp (S.base.form Q r) a
        let A := accept (N:=N) Q r (S.base.form Q r)
        have mass := root S.n S.q Q r S.degree odd S.cutoff (S.base.form Q r) a ad
        have top : B.prob A≤1 := (B.mono (g:=fun _=>1) (fun xs _=>by split <;> norm_num)).trans_eq (B.mean_const 1)
        have ma := cube a (Or.inr ⟨pr,odd,ad⟩)
        rw [←S.baseWeightSplit ne Q r a,←mul_assoc]
        have b := SamplingPrimeMarkedMain.productBound (by positivity : 0≤2*δ) δ1
          (mass.trans (by linarith only [δ0] : δ≤2*δ)) ma top
        exact b.trans_eq (by ring)
      unfold Setup.normalized Setup.scale Setup.weight
      rw [if_neg ne]
      have eq (a : ZMod S.q) :
          (if IsUnit ((r:ZMod S.q)-(Q:ZMod S.q)*a) then S.baseWeight Q r a else 0)=
            if admissible S.q Q r a then S.baseWeight Q r a else 0 := by
        have h : IsUnit ((r:ZMod S.q)-(Q:ZMod S.q)*a) ↔ admissible S.q Q r a := by
          rw [isUnit_iff_ne_zero,sub_ne_zero]
          rfl
        by_cases hit : admissible S.q Q r a
        · rw [if_pos (h.mpr hit),if_pos hit]
        · rw [if_neg (mt h.mp hit),if_neg hit]
      simp_rw [eq]
      exact SamplingPrimeMarkedMain.sumBound qUnit (S.baseWeight Q r) (6*δ) each
  · rw [if_neg unit,Setup.normalized,S.weightNonunit Q r unit,mul_zero,zero_sub,abs_neg,abs_one]
    linarith only [δ0]


theorem averagedError (rh : RiemannHypothesis) (K : ℝ) (kp : 0<K) :
    ∀ᶠ N : ℕ in atTop,∀ S : Setup N,
    originalMean (height d N) (fun Q r=>|S.normalized Q r-1|)≤7*exp (-(K*H N)) := by
  filter_upwards [pointError K kp,NativeAuxiliaryAcceptedGuards.nonunits rh K kp] with N point bad
  intro S
  have h:=originalMono (height d N) (fun Q r=>|S.normalized Q r-1|)
    (fun Q _=>6*exp (-(K*H N))+(if IsUnit (Q:ZMod N) then 0 else 1))
    (fun Q hQ r hr=>point S Q r hQ hr)
  rw [SamplingPrimeL1.meanAdd,constant _ S.env] at h
  exact h.trans (by linarith only [bad])

theorem positive (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    ∀S : Setup N,0<S.proposal.prob S.accepts := by
  filter_upwards [averagedError rh 1 (by norm_num),timeTop.eventually_ge_atTop 20] with N err late
  intro S
  have h:=(SamplingPrimeL1.massError _ S.env S.normalized).trans (err S)
  have small : 7*exp (-(1*H N))≤(1:ℝ)/2 := by
    rw [one_mul,exp_neg,←div_eq_mul_inv]
    exact (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤7) (by norm_num : (0:ℝ)<14)
      (by linarith only [add_one_le_exp (H N),late])).trans_eq (by norm_num)
  have p : 0<originalMean (height d N) S.normalized := by
    linarith only [(abs_le.mp h).1,small]
  have eq : originalMean (height d N) S.normalized=S.scale*originalMean (height d N) S.weight :=
    originalScale _ _ _
  rw [eq] at p
  have raw : 0<originalMean (height d N) S.weight := by
    by_contra! nh
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos S.scalePos.le nh)) p
  have tally := S.trialIntegral (fun _ _=>1)
  change S.proposal.prob S.accepts=_ at tally
  rw [tally]
  simp only [mul_one]
  exact div_pos raw (Nat.cast_pos.mpr S.qp)

theorem sequential {N : ℕ} (S : Setup N) (pos : 0<S.proposal.prob S.accepts) (F : Joint (q:=S.q) NativeAuxiliaryAcceptedCount.Word→ℝ) :
    (conditioned (marked (uniformAddresses (q:=S.q) S.env) (fun _=>coeff S.n N S.jp)
      (restriction (M:=height d N) S.base.form)) S.acceptedOnly).mean F=S.law.mean F := by
  let P:=S.proposal
  let A:=S.markedOnly
  let B:=S.acceptedOnly
  let P' := conditioned P A
  let U := fun x=>A x ∧ B x
  have ab : P.prob A*P'.prob B=P.prob U := by
    change P.prob A*(conditioned P A).mean (fun x=>if B x then 1 else 0)=_
    rw [conditionalIntegral,Law.prob]
    apply P.congr
    intro x _
    by_cases s : A x <;> by_cases t : B x <;> simp [keep,U,s,t]
  have abF : P.prob A*P'.mean (keep B F)=P.mean (keep U F) := by
    rw [conditionalIntegral]
    apply P.congr
    intro x _
    by_cases s : A x <;> by_cases t : B x <;> simp [keep,U,s,t]
  have f := conditionalIntegral P' B F
  have g := conditionalIntegral P U F
  change (conditioned P' B).mean F=(conditioned P U).mean F
  apply mul_left_cancel₀ (show P.prob U≠0 from pos.ne')
  rw [g,←abF,←f,←ab,mul_assoc]

theorem along (rh : RiemannHypothesis) (input : ℕ→ℕ) (inputTop : Tendsto input atTop atTop)
    (S : ∀i,Setup (input i)) :
    Tendsto (fun i=>(S i).moment 1) atTop (𝓝 (4*log (4/3))) ∧
    Tendsto (fun i=>(S i).moment 2) atTop (𝓝 (4/3)) := by
  let M := fun i=>height d (input i)
  let w := fun i=>(S i).normalized
  have top : Tendsto M atTop atTop := (AuxiliaryFieldGeometry.heightTop d constants.1).comp inputTop
  have zero : Tendsto (fun i=>7*exp (-H (input i))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using! (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (timeTop.comp inputTop))).const_mul 7
  have err : Tendsto (fun i=>originalMean (M i) (fun Q r=>|w i Q r-1|)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ zero
    filter_upwards [inputTop.eventually (averagedError rh 1 (by norm_num))] with i price
    have nonneg : 0≤originalMean (M i) (fun Q r=>|w i Q r-1|) :=
      (constant _ (S i).env 0) ▸ originalMono _ _ _ (fun _ _ _ _=>abs_nonneg _)
    simpa only [Real.norm_eq_abs,abs_of_nonneg nonneg,one_mul,M,w] using price (S i)
  have m := SamplingPrimeMoments.actual rh
  have first := SamplingPrimeL1.fromL1 rh M top 1 (by decide) _ w err
    (by simpa only [pow_one,Function.comp_def] using! m.1.comp top)
  have second := SamplingPrimeL1.fromL1 rh M top 2 (by decide) _ w err (m.2.comp top)
  have eq (j : ℕ) : (fun i=>weighted (M i) j (w i))=ᶠ[atTop] fun i=>(S i).moment j := by
    filter_upwards [inputTop.eventually (positive rh)] with i p
    exact ((S i).momentEq j (p (S i))).symm
  exact ⟨first.congr' (eq 1),second.congr' (eq 2)⟩

end SamplingPrimeAcceptedAux
#print axioms SamplingPrimeAcceptedAux.Setup.trialIntegral
#print axioms SamplingPrimeAcceptedAux.pointError
#print axioms SamplingPrimeAcceptedAux.along
#print axioms SamplingPrimeAcceptedAux.sequential
