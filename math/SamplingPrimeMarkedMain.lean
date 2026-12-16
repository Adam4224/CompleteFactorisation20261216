module

public import SamplingPrimeRootFlat
public import SamplingPrimeL1
public import OriginalMainMeanNormalization

@[expose] public section

/-! Astra 6.2. The actual finite accepted field law at a single prescribed
descendant prime. The marginal retains the original bias by root count. -/
noncomputable section
namespace SamplingPrimeMarkedMain

open Filter Finset Real FiniteExpectation OriginalFieldLaw
open FifthWindowCase FifthIncoming FifthIncomingPublic FifthOwnRationalPopulation
open PhysicalAcceptedMoments OriginalFiniteCoefficientLaw PhysicalFiniteSampler
open OriginalSignedRootTape CompatibleFiniteRoots IntegerInputScales
open SamplingPrimeThetaMoment SamplingPrimeTilt
open scoped Classical BigOperators Topology
set_option maxHeartbeats 3600000
set_option maxRecDepth 14000

def rawWeight {N n q : ℕ} [NeZero N] [NeZero q]
    (f : FieldIncidences.Form (n+2)) (Q r : ℕ) (sp : 0<ShortScorePhysicalWidth.sigma N)
    (jp : 0<N.size) : ℝ :=
  let C := vectors (ShortScorePhysicalWidth.sigma N) N.size sp jp (n+2)
  ∑ s : ZMod q,if admissible q Q r s then
    let R := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
    finiteMass N.size (ShortScorePhysicalWidth.sigma N) R*
      (conditioned C (accepts id R)).prob (accept (N:=N) Q r f)
    else 0

theorem nonunit {N n q Q r : ℕ} [NeZero N] [NeZero q]
    (f : FieldIncidences.Form (n+2)) (sp : 0<ShortScorePhysicalWidth.sigma N) (jp : 0<N.size)
    (bad : ¬IsUnit (Q:ZMod N)) :
    rawWeight (q:=q) f Q r sp jp=0 := by
  have impossible (xs : List (Option ℤ)) : ¬accept (N:=N) Q r f xs := by
    intro h
    exact bad (PhysicalFieldSetup.returned Q r f xs _ h).qUnit
  unfold rawWeight
  simp only [Law.prob,impossible,if_false,Law.mean_const,mul_zero,ite_self,sum_const_zero]

theorem rootMoment {N n q M : ℕ} [NeZero N] [Fact q.Prime] (large : 64≤N.size)
    (sp : 0<ShortScorePhysicalWidth.sigma N) (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (u : ℕ→ℕ→ℝ) :
    FifthIncomingPublic.markedMean (originalSampler N large sp) M f
      (fun Q r (_ : ZMod q) xs=>if accept (N:=N) Q r (f Q r) xs then u Q r else 0)=
    originalMean M (fun Q r=>rawWeight (q:=q) (f Q r) Q r sp (by omega)*u Q r) := by
  rw [PhysicalMarkedGuardMeasure.disintegrate]
  congr 1
  funext Q r
  unfold rawWeight
  rw [sum_mul]
  apply sum_congr rfl
  intro a _
  split_ifs with h
  · let R:=FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) a
    let P:=conditioned (vectors (ShortScorePhysicalWidth.sigma N) N.size sp (by omega) (n+2)) (accepts id R)
    let A:=accept (N:=N) Q r (f Q r)
    have F : (fun xs=>if A xs then u Q r else 0)=(fun xs=>u Q r*(if A xs then (1:ℝ) else 0)) := by
      funext xs; split_ifs <;> simp
    have b := congrArg (fun a=>finiteMass N.size (ShortScorePhysicalWidth.sigma N) R*a) (P.mean_scale (u Q r) (fun xs=>if A xs then 1 else 0))
    rw [←F] at b
    change finiteMass N.size (ShortScorePhysicalWidth.sigma N) R*P.mean (fun xs=>if A xs then u Q r else 0)=
      (finiteMass N.size (ShortScorePhysicalWidth.sigma N) R*P.prob A)*u Q r
    exact b.trans (by unfold Law.prob;ring)
  · rw [zero_mul]

theorem productBound {δ W A : ℝ} (d0 : 0≤δ) (d1 : δ≤1) (root : |W-1|≤δ)
    (loss : 1-A≤δ) (p : A≤1) : |W*A-1|≤3*δ := by
  have a : |A-1|≤δ := by rw [abs_of_nonpos (sub_nonpos.mpr p)];linarith
  have u : |W|≤2 := by
    have wt := abs_add_le (W-1) 1
    rw [sub_add_cancel,abs_one] at wt
    linarith only [wt,root,d1]
  have m := mul_le_mul u a (abs_nonneg _) (by norm_num : (0:ℝ)≤2)
  rw [show W*A-1=(W-1)+W*(A-1) by ring]
  exact (abs_add_le _ _).trans (by rw [abs_mul];linarith only [root,m,d0])

theorem sumBound {q Q r : ℕ} [Fact q.Prime] (qu : (Q:ZMod q)≠0) (a : ZMod q→ℝ)
    (z : ℝ) (charge : ∀s,admissible q Q r s → |(q:ℝ)*a s-1|≤z) :
    |((q:ℝ)/((q-1:ℕ):ℝ))*(∑s : ZMod q,if admissible q Q r s then a s else 0)-1|≤z := by
  let T := (univ : Finset (ZMod q)).filter (admissible q Q r)
  have ct : (T.card:ℝ)=((q-1:ℕ):ℝ) := by
    have n := OriginalMainMeanNormalization.allowedCount (r:=r) qu
    rw [←sum_filter] at n
    simpa only [sum_const,nsmul_eq_mul,mul_one] using n
  have rp : 0<((q-1:ℕ):ℝ) := Nat.cast_pos.mpr (by have p:=(Fact.out : q.Prime).two_le;omega)
  have sumEq : (∑s∈T,((q:ℝ)*a s-1)) =
      ((q:ℝ)/((q-1:ℕ):ℝ)*(∑s∈T,a s)-1)*((q-1:ℕ):ℝ) := by
    rw [sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,mul_one,ct]
    field_simp [rp.ne']
  rw [←sum_filter]
  apply (mul_le_mul_iff_of_pos_right rp).mp
  have t := abs_sum_le_sum_abs (f:=fun s => (q:ℝ)*a s-1) T
  rw [sumEq,abs_mul,abs_of_pos rp] at t
  have b := sum_le_sum (s:=T) (fun s hs=>charge s (mem_filter.mp hs).2)
  rw [sum_const,nsmul_eq_mul,ct] at b
  rw [mul_comm z]
  exact t.trans b

structure Setup (N : ℕ) where
  pos : 0<N
  odd : Odd N
  rough : MainPrivateGenusLimit.Rough N
  n : ℕ
  degree : n+2=mainDegree N
  parity : Polynomial (ZMod 2)
  base : BaseFamily N n (fieldHeight N) parity
  q : ℕ
  prime : q.Prime
  q2 : 2<q
  cutoff : q≤PhysicalRootIndexRoom.cap N
  large : 64≤N.size
  noise : 0<ShortScorePhysicalWidth.sigma N

namespace Setup
variable {N : ℕ} (S : Setup N)

def weight (Q r : ℕ) : ℝ :=
  letI : NeZero N := ⟨S.pos.ne'⟩
  letI : Fact S.q.Prime := ⟨S.prime⟩
  rawWeight (q:=S.q) (S.base.form Q r) Q r S.noise (by have h:=S.large;omega)

def scale : ℝ := (S.q:ℝ)/((S.q-1:ℕ):ℝ)
def normalized (Q r : ℕ) : ℝ := S.scale*S.weight Q r

def moment (j : ℕ) : ℝ :=
  letI : NeZero N := ⟨S.pos.ne'⟩
  letI : Fact S.q.Prime := ⟨S.prime⟩
  let numerator := FifthIncomingPublic.markedMean (originalSampler N S.large S.noise) (fieldHeight N) S.base.form
    (fun Q r (_ : ZMod S.q) xs=>if accept (N:=N) Q r (S.base.form Q r) xs then (value (fieldHeight N) Q)^j else 0)
  let denominator := FifthIncomingPublic.markedMean (originalSampler N S.large S.noise) (fieldHeight N) S.base.form
    (fun Q r (_ : ZMod S.q) xs=>if accept (N:=N) Q r (S.base.form Q r) xs then 1 else 0)
  numerator/denominator

theorem scalePos : 0<S.scale := by
  unfold scale
  exact div_pos (Nat.cast_pos.mpr S.prime.pos) (Nat.cast_pos.mpr (by have h:=S.q2;omega))

theorem momentEq (j : ℕ) : S.moment j=weighted (fieldHeight N) j S.normalized := by
  letI : NeZero N := ⟨S.pos.ne'⟩
  letI : Fact S.q.Prime := ⟨S.prime⟩
  dsimp only [moment]
  rw [rootMoment,rootMoment]
  rw [show weighted (fieldHeight N) j S.normalized=weighted (fieldHeight N) j S.weight from
    SamplingPrimeL1.weightedScale _ _ _ S.scalePos.ne' _]
  simp only [weight,weighted,mul_one]
  rfl

end Setup

theorem denominatorSeparated : ∀ᶠ N : ℕ in atTop,
    ∀ q Q : ℕ,0<q → q≤PhysicalRootIndexRoom.cap N → Q∈fieldPrimes (fieldHeight N) → q<Q := by
  filter_upwards [PhysicalRootIndexRoom.ranges,mainRanges,workTop.eventually_ge_atTop 8,
    fieldAndWidthTop.1.eventually_ge_atTop 8] with N range g work m
  intro q Q qp qc hQ
  have qr : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have mr : 0<(fieldHeight N:ℝ) := Nat.cast_pos.mpr ((by decide : 0<8).trans_le m)
  have lc := log_le_log qr (Nat.cast_le.mpr qc)
  have far : (2:ℝ)*q≤fieldHeight N := (log_le_log_iff (mul_pos (by norm_num) qr) mr).mp (by
    rw [log_mul (by norm_num) qr.ne']
    linarith only [range.2,lc,g.2.1,g.2.2.2.2.1,work,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  have nat : 2*q≤fieldHeight N := by exact_mod_cast far
  have start := (fieldPrimeData hQ).2.1
  omega

theorem pointError (K : ℝ) (kp : 0<K) : ∀ᶠ N : ℕ in atTop,
    ∀ (S : Setup N) Q r,Q∈fieldPrimes (fieldHeight N) → r∈offsets (fieldHeight N) →
      |S.normalized Q r-1|≤3*exp (-(K*H N))+(if IsUnit (Q:ZMod N) then 0 else 1) := by
  filter_upwards [denominatorSeparated,SamplingPrimeRootFlat.main K kp.le,
    PhysicalCrtGuardTransfer.main (ι:=Unit) K kp,timeTop.eventually_gt_atTop 0] with N separated root guard hp
  intro S Q r hQ hr
  letI : NeZero N := ⟨S.pos.ne'⟩
  letI : Fact S.q.Prime := ⟨S.prime⟩
  let δ := exp (-(K*H N))
  have δ0 : 0≤δ := (exp_pos _).le
  have δ1 : δ≤1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg kp.le hp.le))
  let P := vectors (ShortScorePhysicalWidth.sigma N) N.size S.noise
    (by have h:=S.large;omega) (S.n+2)
  let f := S.base.form Q r
  let R := fun a : ZMod S.q => FifthChildRootLaw.event (Q:=Q) (r:=r) f a
  let A := accept (N:=N) Q r f
  let u := fun a : ZMod S.q => finiteMass N.size (ShortScorePhysicalWidth.sigma N) (R a)*
    (conditioned P (accepts id (R a))).prob A
  by_cases qu : IsUnit (Q:ZMod N)
  · rw [if_pos qu,add_zero]
    have qQ := separated S.q Q S.prime.pos S.cutoff hQ
    have qUnit : (Q:ZMod S.q)≠0 := fun hz => qQ.ne
      ((Nat.prime_dvd_prime_iff_eq S.prime (fieldPrimeData hQ).1).mp
        ((ZMod.natCast_eq_zero_iff Q S.q).mp hz))
    have each (a : ZMod S.q) (ad : admissible S.q Q r a) : |(S.q:ℝ)*u a-1|≤3*δ := by
      let g:=FifthChildRootLaw.system f a S.q2 ad
      have index : g.index=S.q := (FifthChildRootLaw.systemSize f a S.q2 ad).2
      have eligible : ∀i,0<g.r i := fun _=>by change 0<(1:ℕ);decide
      have cap : g.index≤PhysicalRootIndexRoom.cap N := index.symm ▸ S.cutoff
      have ga := guard S.odd S.rough S.degree S.base hQ hr qu g eligible cap S.noise (by have h:=S.large;omega)
      have ma := root S.n S.q Q r S.degree S.q2 S.cutoff f a ad
      have eq : g.event=R a := FifthChildRootLaw.systemEvent f a S.q2 ad
      change 1-(conditioned P (accepts id g.event)).prob A≤δ at ga
      rw [eq] at ga
      let B := conditioned P (accepts id (R a))
      have up : B.prob A≤1 := (B.mono (g:=fun _ => 1) (fun xs _=>by split <;> norm_num)).trans_eq (B.mean_const 1)
      change |(S.q:ℝ)*(finiteMass N.size (ShortScorePhysicalWidth.sigma N) (R a)*B.prob A)-1|≤_
      rw [←mul_assoc]
      exact productBound δ0 δ1 ma ga up
    exact sumBound qUnit u (3*δ) each
  · rw [if_neg qu]
    have no : S.weight Q r=0 := nonunit f S.noise (by have h:=S.large;omega) qu
    rw [Setup.normalized,no,mul_zero,zero_sub,abs_neg,abs_one]
    linarith only [δ0]

theorem averagedError (rh : RiemannHypothesis) (K : ℝ) (kp : 0<K) : ∀ᶠ N : ℕ in atTop,
    ∀ S : Setup N,originalMean (fieldHeight N) (fun Q r=>|S.normalized Q r-1|)≤4*exp (-(K*H N)) := by
  filter_upwards [pointError K kp,PhysicalRationalNonunit.original rh K kp,
    FifthIncomingPooledBudget.parentDenominatorLower rh] with N point bad env
  intro S
  have h := originalMono (fieldHeight N) (fun Q r=>|S.normalized Q r-1|)
    (fun Q _=>3*exp (-(K*H N))+(if IsUnit (Q:ZMod N) then 0 else 1)) (fun Q hQ r hr=>point S Q r hQ hr)
  rw [SamplingPrimeL1.meanAdd,constant _ env.2.2.1] at h
  exact h.trans (by linarith only [bad])

theorem along (rh : RiemannHypothesis) (input : ℕ→ℕ) (inputTop : Tendsto input atTop atTop)
    (S : ∀i, Setup (input i)) :
    Tendsto (fun i=>(S i).moment 1) atTop (𝓝 (4*log (4/3))) ∧
    Tendsto (fun i=>(S i).moment 2) atTop (𝓝 (4/3)) := by
  let height := fun i=>fieldHeight (input i)
  let w := fun i=>(S i).normalized
  have top : Tendsto height atTop atTop := fieldAndWidthTop.1.comp inputTop
  have zero : Tendsto (fun i=>4*exp (-H (input i))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using! (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (timeTop.comp inputTop))).const_mul 4
  have err : Tendsto (fun i=>originalMean (height i) (fun Q r=>|w i Q r-1|)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ zero
    filter_upwards [inputTop.eventually (averagedError rh 1 (by norm_num)),
      top.eventually (positiveSupports rh)] with i price ep
    have nonneg : 0≤originalMean (height i) (fun Q r=>|w i Q r-1|) :=
      (constant _ ep 0) ▸ originalMono _ _ _ (fun _ _ _ _=>abs_nonneg _)
    simpa only [Real.norm_eq_abs,abs_of_nonneg nonneg,one_mul,height,w] using price (S i)
  have m := SamplingPrimeMoments.actual rh
  have first := SamplingPrimeL1.fromL1 rh height top 1 (by decide) _ w err
    (by simpa only [pow_one,Function.comp_def] using! m.1.comp top)
  have second := SamplingPrimeL1.fromL1 rh height top 2 (by decide) _ w err (m.2.comp top)
  simpa only [Setup.momentEq,height,w] using And.intro first second


theorem denominatorPositive (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    ∀ S : Setup N,
    letI : NeZero N := ⟨S.pos.ne'⟩
    letI : Fact S.q.Prime := ⟨S.prime⟩
    0<FifthIncomingPublic.markedMean (originalSampler N S.large S.noise) (fieldHeight N) S.base.form
      (fun Q r (_ : ZMod S.q) xs=>if accept (N:=N) Q r (S.base.form Q r) xs then 1 else 0) := by
  filter_upwards [averagedError rh 1 (by norm_num),FifthIncomingPooledBudget.parentDenominatorLower rh,
    timeTop.eventually_ge_atTop 9] with N equal support largeH
  intro S
  letI : NeZero N := ⟨S.pos.ne'⟩
  letI : Fact S.q.Prime := ⟨S.prime⟩
  have err := (SamplingPrimeL1.massError _ support.2.2.1 S.normalized).trans (equal S)
  have small : 4*exp (-(1*H N))≤(1:ℝ)/2 := by
    rw [one_mul,exp_neg,←div_eq_mul_inv]
    exact (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤4) (by norm_num : (0:ℝ)<8)
      (by linarith only [add_one_le_exp (H N),largeH])).trans_eq (by norm_num)
  have p : 0<originalMean (fieldHeight N) S.normalized := by
    linarith only [(abs_le.mp err).1,small]
  change 0<_
  rw [rootMoment]
  simp only [mul_one,show (fun Q r=>rawWeight (q:=S.q) (S.base.form Q r) Q r S.noise (by have h:=S.large;omega))=S.weight from rfl]
  have eq : originalMean (fieldHeight N) S.normalized=S.scale*originalMean (fieldHeight N) S.weight := originalScale _ _ _
  rw [eq] at p
  by_contra! nh
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos S.scalePos.le nh)) p

end SamplingPrimeMarkedMain
#print axioms SamplingPrimeMarkedMain.Setup.momentEq
#print axioms SamplingPrimeMarkedMain.along
#print axioms SamplingPrimeMarkedMain.denominatorPositive
