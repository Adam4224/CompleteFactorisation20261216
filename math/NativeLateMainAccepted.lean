module

public import NativeLateMainMark
public import PhysicalMarkedSourceRestriction
public import PhysicalRootGuardPrice
public import PhysicalRationalNonunit
import all FifthIncomingPublic

@[expose] public section

/-! Astra 6.2. Physical setup guard debit under the actual rounded late
main tape, with no replacement of its sigma or incoming cutoff. -/
noncomputable section
namespace NativeLateMainAccepted

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open NativeLateMainSchedule NativeLateMainIncoming NativeLateMainRootTape
open FifthIncomingNormalization (M y)
open FifthOwnRationalPopulation (mainRanges rootScale scaleTop workScale workTop timeTop)
open FifthIncomingPublic (markedMean)
open OriginalFieldLaw PhysicalAcceptedMoments PhysicalFiniteSampler OriginalFiniteCoefficientLaw
open OriginalSignedRootTape (finiteMass)
open PhysicalMarkedGuardMeasure (mass)
open MainPrivateGenusLimit (Rough)
open scoped Classical BigOperators Topology
open private markedMono from FifthIncomingPublic
set_option maxRecDepth 16500
set_option maxHeartbeats 5400000
local instance {k N : ℕ} (q : Incoming k N) : NeZero q.val := ⟨(incomingData q).1.ne_zero⟩


theorem disintegrate {k N n q M : ℕ} [Fact q.Prime] (large : 64≤N.size)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (F : ℕ→ℕ→ZMod q→List (Option ℤ)→ℝ) :
    let σ:=sigma k N
    let E:=fun Q r (s : ZMod q)=>FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s
    let C:=vectors σ N.size (sigmaPos k large) ((by decide : 0<64).trans_le large) (n+2)
    FifthIncomingPublic.markedMean (originalSampler k N large) M f F=originalMean M
      (fun Q r=>∑s : ZMod q,if admissible q Q r s then
        finiteMass N.size σ (E Q r s)*(conditioned C (accepts id (E Q r s))).mean (F Q r s) else 0) := by
  intro σ E C
  have sp := sigmaPos k large
  let u:=originalSampler k N large
  have point (Q r : ℕ) (s : ZMod q) :
      SamplerTransfer.vector u.mean (n+2) (fun xs=>if FifthIncomingPublic.marked Q r (f Q r) s xs then F Q r s xs else 0)=
      if admissible q Q r s then finiteMass N.size σ (E Q r s)*(conditioned C (accepts id (E Q r s))).mean (F Q r s) else 0 := by
    by_cases hs : admissible q Q r s
    · rw [if_pos hs,←mass σ N.size sp ((by decide : 0<64).trans_le large),conditionalIntegral,OriginalFiniteCoefficientLaw.original,←originalSamplerTape k N large]
      apply FifthIncomingDebit.vectorLength
      intro xs len
      exact if_congr (FifthIncomingDebit.markSupport (f Q r) s hs len) rfl rfl
    · have none (xs : List (Option ℤ)) : ¬FifthIncomingPublic.marked Q r (f Q r) s xs:=fun h=>hs h.1
      simp only [none,hs,if_false,FifthWindowCase.vectorConst]
  unfold FifthIncomingPublic.markedMean
  simp_rw [vectorSum]
  apply congrArg (originalMean M)
  funext Q r
  exact sum_congr rfl (fun s _=>point Q r s)

theorem smallLoss {k N n q M : ℕ} [Fact q.Prime] (large : 64≤N.size)
    (f : ℕ→ℕ→FieldIncidences.Form (n+2))
    (A : ℕ→ℕ→List (Option ℤ)→Prop) (δ : ℝ) (δ0 : 0≤δ)
    (ep : 0<envSize M) (S : ℕ→Prop)
    (bad : originalMean M (fun Q _=>if S Q then (0:ℝ) else 1)≤δ) :
    let σ:=sigma k N
    let E:=fun Q r (s : ZMod q)=>FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s
    let C:=vectors σ N.size (sigmaPos k large) ((by decide : 0<64).trans_le large) (n+2)
    (∀Q∈fieldPrimes M,∀r∈offsets M,∀s,admissible q Q r s →
      (q:ℝ)*finiteMass N.size σ (E Q r s)≤3 ∧
      (S Q → 1-(conditioned C (accepts id (E Q r s))).prob (A Q r)≤δ)) →
    FifthIncomingPublic.markedMean (originalSampler k N large) M f (fun Q r (_ : ZMod q) xs=>if A Q r xs then 0 else 1)≤6*δ := by
  intro σ E C cap
  let b:=fun Q↦if S Q then (0:ℝ) else 1
  have qp : (0:ℝ)<q:=Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  rw [disintegrate]
  have bound:=originalMono M _ (fun Q _=>3*(b Q+δ)) (fun Q hQ r hr=>by
    have each (s : ZMod q) :
        (if admissible q Q r s then finiteMass N.size σ (E Q r s)*
          (conditioned C (accepts id (E Q r s))).mean (fun xs=>if A Q r xs then 0 else 1) else 0)≤
        (3/q)*(b Q+δ) := by
      have bn : 0≤b Q:=by dsimp only [b];split <;> norm_num
      have bp:=add_nonneg bn δ0
      split
      · rename_i hs
        have data:=cap Q hQ r hr s hs
        let p:=conditioned C (accepts id (E Q r s))
        let loss:=p.prob (fun xs=>¬A Q r xs)
        have l0 : 0≤loss:=p.mean_nonneg (fun _ _=>by split <;> norm_num)
        have comp:=AcceptedCountTransfer.complement p (A Q r)
        have l1 : loss≤1:=(p.mono (g:=fun _=>1) (fun _ _=>by split <;> norm_num)).trans_eq (p.mean_const 1)
        have price : loss≤b Q+δ:=by
          by_cases h : S Q
          · simpa only [b,if_pos h,zero_add] using (show loss≤δ by linarith only [data.2 h,comp])
          · simpa only [b,if_neg h] using l1.trans (le_add_of_nonneg_right δ0)
        have convert : p.mean (fun xs=>if A Q r xs then 0 else 1)=loss := by
          apply p.congr
          intro xs _
          by_cases h : A Q r xs <;> simp [h]
        rw [convert]
        exact mul_le_mul ((le_div_iff₀ qp).mpr ((mul_comm _ _).le.trans data.1)) price l0 (div_nonneg (by norm_num) qp.le)
      · exact mul_nonneg (div_nonneg (by norm_num) qp.le) bp
    have h:=sum_le_sum (fun s (_ : s∈(univ : Finset (ZMod q)))=>each s)
    simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul] at h
    exact h.trans_eq (by field_simp))
  have add : originalMean M (fun Q _=>b Q+δ)=originalMean M (fun Q _=>b Q)+δ := by
    calc _ = originalMean M (fun Q _=>b Q)+originalMean M (fun _ _=>δ) := by simp only [originalMean,sum_add_distrib,add_div]
         _ = _ := by rw [FifthOwnRationalPopulation.meanConst M ep δ]
  rw [originalScale,add] at bound
  linarith only [bound,bad]

theorem singleIndex {k : ℕ} (late : 15≤k) (K : ℝ) (kp : 0<K) :
    ∀ᶠ N : ℕ in atTop,∀q : Incoming k N,∀(_large : 64≤N.size),
      q.val≤2^topBits N ∧
      debit N (sigma k N) N.size q.val (PhysicalRootGuardPrice.Y N)≤exp (-(K*H N)) := by
  filter_upwards [rootLogRanges late,mainRanges,PhysicalRootGuardPrice.ledger K kp,
    scaleTop.eventually_ge_atTop (4*(K+3)),timeTop.eventually_gt_atTop 0,
    workTop.eventually_ge_atTop 0] with N bounds ranges fee big Hp W0
  intro q large
  have qp := (incomingData q).1.pos
  have pos : 0<(q.val:ℝ) := Nat.cast_pos.mpr qp
  have sp := sigmaPos k large
  have ⟨_,qhigh⟩ := bounds q
  let V := width k N (topBits N)
  have Wl := ranges.1
  have σL : (3/5:ℝ)*workScale N≤log (sigma k N:ℝ) := by
    have vb : (topBits N:ℝ)≤2*(widthBits k N (topBits N):ℝ) := by
      have l := (widthRound (topBits N) (NativeLateMainSchedule.baseBits k N)).1
      unfold widthBits
      linarith only [l,(Nat.cast_nonneg (topBits N): (0:ℝ)≤topBits N),
        (Nat.cast_nonneg (NativeLateMainSchedule.baseBits k N): (0:ℝ)≤NativeLateMainSchedule.baseBits k N)]
    have l2 : 0≤log (2:ℝ) := log_nonneg (by norm_num)
    have m := mul_le_mul_of_nonneg_right vb l2
    have eq : log (V:ℝ)=(widthBits k N (topBits N):ℝ)*log 2 := by simp [V,width,log_pow]
    have j0 : 0<(N.size:ℝ) := Nat.cast_pos.mpr ((by decide : 0<64).trans_le large)
    have v0 : 0<(V:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    have sigEq : log (sigma k N:ℝ)=2*log (V:ℝ)+10*log (N.size:ℝ) := by
      change log ((V^2*N.size^10:ℕ):ℝ)=_
      simp only [Nat.cast_mul,Nat.cast_pow,log_mul (pow_pos v0 _).ne' (pow_pos j0 _).ne',log_pow,Nat.cast_ofNat]
    have jlog : 0≤log (N.size:ℝ) := log_nonneg (Nat.one_le_cast.mpr ((by decide : 1≤64).trans large))
    linarith only [Wl,m,eq,sigEq,jlog,show (2:ℝ)*(widthBits k N (topBits N):ℝ)*log 2=
      2*((widthBits k N (topBits N):ℝ)*log 2) by ring]
  have qTop : q.val≤2^topBits N := by
    have Yp : 0<((2^topBits N:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    have z : log ((2^topBits N:ℕ):ℝ)=(topBits N:ℝ)*log 2 := by simp [log_pow]
    exact_mod_cast (log_le_log_iff pos Yp).mp (by linarith only [qhigh,Wl,W0,z])
  have room : 4*(K+3)*H N≤workScale N := mul_le_mul_of_nonneg_right big Hp.le
  refine ⟨qTop,fee _ _ sp qp ?_⟩
  linarith only [σL,qhigh,room,W0]

theorem original {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (K : ℝ) (kp : 0<K) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → Rough N →
      ∀n (q : Incoming k N) (_dn : n+2=mainDegree N),
      ∀{F : Polynomial (ZMod 2)} (base : FifthIncomingPublic.BaseFamily N n (M N) F)
        (large : 64≤N.size),
      let u:=originalSampler k N large
      let A:=fun Q r=>accept (N:=N) Q r (base.form Q r)
      let ν:=markedMean u (M N) base.form (q:=q.val)
      ν (fun Q r _ xs=>if A Q r xs then 0 else 1)≤6*exp (-(K*H N)) := by
  filter_upwards [singleIndex late K kp,legalRoot late,finite late,originalEnv rh,
    PhysicalRationalNonunit.original rh K kp,FifthOwnSeparated.coefficientPrices] with
    N cap roots tape env nonunit sizes
  intro nz odd rough n q dn F base large u A ν
  letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
  let δ := exp (-(K*H N))
  have d : n+2≤N.size := by rw [dn];omega
  obtain ⟨qT,charge⟩ := cap q large
  obtain ⟨q2,_,_,flat,wide,_,qMax⟩ := roots q
  have cop : q.val.Coprime N := (incomingData q).1.coprime_iff_not_dvd.mpr (rough _ (incomingData q).1 qT)
  have result := smallLoss (k:=k) (q:=q.val) large base.form A δ (exp_pos _).le env
    (fun Q=>IsUnit (Q:ZMod N)) nonunit
    (fun Q hQ r hr s hs=>by
      let g := FifthChildRootLaw.system (base.form Q r) s q2 hs
      have mEq := (FifthChildRootLaw.systemSize (base.form Q r) s q2 hs).1
      have iEq := (FifthChildRootLaw.systemSize (base.form Q r) s q2 hs).2
      have setEq : g.event=FifthChildRootLaw.event (Q:=Q) (r:=r) (base.form Q r) s :=
        FifthChildRootLaw.systemEvent _ _ _ _
      refine ⟨(tape n dn q large Q r (base.form Q r) s hs (fun _=>0) (by simp)).2.1,?_⟩
      intro unit
      change _ -(conditioned _ (accepts id (FifthChildRootLaw.event (Q:=Q) (r:=r) (base.form Q r) s))).prob (A Q r)≤_
      rw [←setEq]
      have a := PhysicalAcceptedMoments.rejection base hQ hr unit odd g
        (by rwa [mEq]) N.size (sigma k N) large (sigmaPos k large) d
        (by rwa [mEq]) (by rw [mEq,dn];convert wide using 1; ring)
        (by rwa [iEq]) (PhysicalRootGuardPrice.Y N) (pow_pos (by norm_num) _)
        (PhysicalRootGuardPrice.prime_floor rough)
      exact a.trans (by rwa [mEq]))
  exact result

theorem restrict {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀[NeZero N],Odd N → Rough N →
      ∀n (q : Incoming k N) (_dn : n+2=mainDegree N),
      ∀{F : Polynomial (ZMod 2)} (base : FifthIncomingPublic.BaseFamily N n (M N) F)
        (large : 64≤N.size),
      let u:=originalSampler k N large
      let A:=fun Q r=>accept (N:=N) Q r (base.form Q r)
      let ν:=markedMean u (M N) base.form (q:=q.val)
      let mass:=ν (fun _ _ _ _=>1)
      let saved:=ν (fun Q r _ xs=>if A Q r xs then 1 else 0)
      1/16≤saved ∧ mass/2≤saved ∧ ∀X : ℕ→ℕ→ZMod q.val→List (Option ℤ)→ℝ,
        (∀Q r t xs,0≤X Q r t xs) →
        ν (fun Q r t xs=>if A Q r xs then X Q r t xs else 0)/saved≤16*ν X := by
  have et : Tendsto (fun N=>exp (-H N)) atTop (𝓝 0):=tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp timeTop)
  filter_upwards [original late rh 1 zero_lt_one,NativeLateMainMark.original late rh,
     et.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/96))] with N guard measure limit
  intro nz odd rough n q dn F base large u A ν mass saved
  have m : (1:ℝ)/8≤mass := (measure n dn q large base.form).1
  have lost := guard odd rough n q dn base large
  simp only [one_mul] at lost
  have split := PhysicalInternalGuardMass.split (q:=q.val) u (M N) base.form A
  have cut : mass-saved≤6*exp (-H N) := by
    change saved+ν (fun Q r _ xs=>if A Q r xs then 0 else 1)=mass at split
    linarith only [split,lost]
  have sl : (1:ℝ)/16≤saved := by linarith only [cut,limit,m]
  refine ⟨sl,by linarith only [cut,limit,m],?_⟩
  intro X non
  let Y:=fun Q r t xs=>if A Q r xs then X Q r t xs else 0
  have cont : ν Y≤ν X := markedMono u (M N) base.form Y X (fun Q _ r _ t xs _=>by
    dsimp only [Y];split
    · rfl
    · exact non Q r t xs)
  have zn : 0≤ν X := by
    have eq0:=FifthIncomingPublic.scaleOnMarks u (M N) base.form 0 X
    have ident : (fun Q r t xs=>0*X Q r t xs)=(fun _ _ _ _=>0):=by funext;simp
    rw [ident,zero_mul] at eq0
    exact eq0 ▸ markedMono u (M N) base.form (fun _ _ _ _=>0) X (fun Q _ r _ t xs _=>non Q r t xs)
  apply (div_le_iff₀ ((by norm_num : (0:ℝ)<1/16).trans_le sl)).mpr
  have pay:=mul_le_mul_of_nonneg_left sl zn
  exact cont.trans (by linarith only [pay])

end NativeLateMainAccepted
