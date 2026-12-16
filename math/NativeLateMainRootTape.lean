module

public import NativeLateMainIncoming
public import OriginalMainCountAtPrintedStep
public import MainInternalMarked

@[expose] public section

/-! Astra 6.2. The actual bounded coefficient tape of the rounded late main
field, with roots marked on that same tape. -/
noncomputable section
namespace NativeLateMainRootTape

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open NativeLateMainSchedule NativeLateMainIncoming
open FifthIncomingNormalization (M)
open FifthOwnRationalPopulation (mainRanges workScale workTop timeTop primeMargins envLower)
open FifthIncomingPublic (marked markedMean)
open OriginalSignedRootTape (finiteMass finiteMean)
open OriginalMainCountAtPrintedStep (nativeMask)
open scoped Classical BigOperators Topology
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

theorem sigmaPos (k : ℕ) {N : ℕ} (large : 64≤N.size) : 0<sigma k N := by
  unfold sigma width
  exact Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (by decide)))
    (Nat.pow_pos ((by decide : 0<64).trans_le large))

/-- The original dyadic proposal count, with the width of the actual late box. -/
def originalSampler (k N : ℕ) (large : 64≤N.size) : Sampler := by
  let j := N.size
  let σ := sigma k N
  have sp := sigmaPos k large
  have bound := DyadicCoefficientDraw.proposal_bounds sp ((by decide : 0<64).trans_le large)
  exact ⟨j,σ,(fun a => (DyadicCoefficientDraw.weight σ j a:ℝ)),DyadicCoefficientDraw.proposalSize σ j,large,
    by exact_mod_cast bound.1,by exact_mod_cast bound.2,(fun a ha => (DyadicCoefficientDraw.weights sp ha).1),
    (fun a ha => (DyadicCoefficientDraw.weights sp ha).2)⟩

theorem originalSamplerTape (k N : ℕ) (large : 64≤N.size)
    (d : ℕ) (f : List (Option ℤ)→ℝ) :
    SamplerTransfer.vector (originalSampler k N large).mean d f=
      DyadicCoefficientDraw.tape (sigma k N) N.size d f := rfl

theorem publicTape {k N d q M : ℕ} [Fact q.Prime]
    (large : 64≤N.size)
    (f : ℕ→ℕ→FieldIncidences.Form (d+2)) (F : ℕ→ℕ→ZMod q→(Fin (d+2)→ℤ)→ℝ) :
    FifthIncomingPublic.markedMean (originalSampler k N large) M f
        (fun Q r s xs => F Q r s (PhysicalFiniteSampler.decode (d+2) xs))=
      originalMean M (fun Q r => ∑s : ZMod q,if admissible q Q r s then
        DyadicCoefficientDraw.tape (sigma k N) N.size (d+2)
          (DyadicSearchLaw.completed
            ((FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s).indicator (F Q r s))) else 0) := by
  let σ := sigma k N
  let u := originalSampler k N large
  have point (Q r : ℕ) (s : ZMod q) :
      SamplerTransfer.vector u.mean (d+2)
        (fun xs => if marked Q r (f Q r) s xs then F Q r s (PhysicalFiniteSampler.decode (d+2) xs) else 0)=
      if admissible q Q r s then DyadicCoefficientDraw.tape σ N.size (d+2)
        (DyadicSearchLaw.completed
          ((FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s).indicator (F Q r s))) else 0 := by
    by_cases hs : admissible q Q r s
    · rw [if_pos hs]
      let R := FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s
      rw [←nativeMask R (F Q r s),←originalSamplerTape k N large]
      apply FifthIncomingDebit.vectorLength
      intro xs len
      have eq := FifthIncomingDebit.markSupport (f Q r) s hs len
      change (if marked Q r (f Q r) s xs then F Q r s (PhysicalFiniteSampler.decode (d+2) xs) else 0)=
        FiniteGaussianRoot.mask (PhysicalFiniteSampler.accepts id R) (PhysicalFiniteSampler.read id (F Q r s)) xs
      exact if_congr eq rfl rfl
    · have miss (xs : List (Option ℤ)) : ¬marked Q r (f Q r) s xs := fun z => hs z.1
      simp only [miss,hs,if_false,FifthWindowCase.vectorConst]
  unfold FifthIncomingPublic.markedMean
  simp_rw [vectorSum]
  apply le_antisymm
  all_goals
    apply originalMono
    intro Q _ r _
    first
    | exact sum_le_sum (fun s _ => (point Q r s).le)
    | exact sum_le_sum (fun s _ => (point Q r s).ge)

theorem legalRoot {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀q : Incoming k N,
      2<q.val ∧ q.val≤2^N.size ∧ q.val≤3*M N/4 ∧
      2≤(sigma k N:ℝ)/q.val ∧
      log (1024*(mainDegree N:ℝ)+1024)≤Real.pi*((sigma k N:ℝ)/q.val)^2 ∧
      q.val≤sigma k N ∧ (q.val:ℝ)≤exp ((N.size:ℝ)^2) := by
  filter_upwards [rootLogRanges late,levelsApprox late,MainRoutedSchedule.smallTime,
    FifthOwnSeparated.coefficientPrices,mainRanges,workTop.eventually_ge_atTop 32,
    InputDegreeScale.sizeTop.eventually_ge_atTop 4096,timeTop.eventually_ge_atTop 4]
    with N limits lev time sizes main Wbig big Hbig
  intro q
  obtain ⟨prime,_,hi⟩ := incomingData q
  have q0 : 0<(q.val:ℝ) := Nat.cast_pos.mpr prime.pos
  have logq := limits q
  have q2 : (2:ℝ)<q.val := (log_lt_log_iff (by norm_num) q0).mp
    (by linarith only [logq.1,Hbig,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  have top1 : levelBits k N 1≤topBits N := by
    have u := (lev 1 (by decide)).2
    norm_num [MainRoutedSchedule.slope] at u
    exact_mod_cast (show (levelBits k N 1:ℝ)≤topBits N by
      linarith only [u,(Nat.cast_nonneg (topBits N) : (0:ℝ)≤topBits N)])
  have byTop : q.val≤2^topBits N := hi.trans (Nat.pow_le_pow_right (by decide) top1)
  have topSize : topBits N≤N.size := (Nat.sub_le _ _).trans
    ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
  have qj : q.val≤2^N.size := byTop.trans (Nat.pow_le_pow_right (by decide) topSize)
  let V := width k N (topBits N)
  have twoV : topBits N≤2*widthBits k N (topBits N) := by
    have v := (widthApprox (j:=k) (e:=topBits N) time.1 (baseSmall late time.2.1)).1
    exact_mod_cast (show (topBits N:ℝ)≤2*(widthBits k N (topBits N):ℝ) by
      linarith only [v,(Nat.cast_nonneg (topBits N) : (0:ℝ)≤topBits N)])
  have Vq : q.val≤V^2 := by
    dsimp only [V,width]
    rw [←pow_mul,mul_comm]
    exact byTop.trans (Nat.pow_le_pow_right (by decide) twoV)
  let b : ℝ := N.size
  have bl : 4096≤b := by dsimp only [b];exact_mod_cast big
  have b1 : 1≤b := by linarith only [bl]
  have b0 : 0<b := zero_lt_one.trans_le b1
  have b10 : b≤b^10 := le_self_pow₀ b1 (by decide : (10:ℕ)≠0)
  have ratio : b≤(sigma k N:ℝ)/q.val := (le_div_iff₀ q0).mpr (by
    have u := mul_le_mul b10 (show (q.val:ℝ)≤(V:ℝ)^2 by exact_mod_cast Vq) q0.le (pow_nonneg b0.le _)
    change b*(q.val:ℝ)≤((V^2*N.size^10:ℕ):ℝ)
    simpa only [Nat.cast_mul,Nat.cast_pow,mul_comm,b] using u)
  have good : 2≤(sigma k N:ℝ)/q.val := (show (2:ℝ)≤b by linarith only [bl]).trans ratio
  have degree : (mainDegree N:ℝ)≤b := by
    dsimp only [b]
    exact_mod_cast (show mainDegree N≤N.size by omega)
  have cp : 0<1024*(mainDegree N:ℝ)+1024 := by positivity
  have power := pow_le_pow_left₀ b0.le ratio 2
  have pi := le_mul_of_one_le_left (sq_nonneg ((sigma k N:ℝ)/q.val))
    (by linarith only [Real.pi_gt_three] : 1≤Real.pi)
  have bBig := mul_le_mul_of_nonneg_right bl b0.le
  have wide : log (1024*(mainDegree N:ℝ)+1024)≤Real.pi*((sigma k N:ℝ)/q.val)^2 := by
    nlinarith only [log_le_sub_one_of_pos cp,degree,power,pi,bBig,bl]
  have mBig : workScale N≤log (M N:ℝ) := main.2.2.2.2.1
  have mp : 0<(M N:ℝ) := by
    by_contra! h
    have e : (M N:ℝ)=0 := le_antisymm h (Nat.cast_nonneg _)
    rw [e,log_zero] at mBig
    linarith only [mBig,Wbig]
  have qm : 2*q.val≤M N := by
    have c : log (2*(q.val:ℝ))≤log (M N:ℝ) := by
      rw [log_mul (by norm_num) q0.ne']
      linarith only [logq.2,mBig,Wbig,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    exact_mod_cast (log_le_log_iff (mul_pos (by norm_num) q0) mp).mp c
  have wideQ : q.val≤sigma k N := Nat.cast_le.mp (show (q.val:ℝ)≤(sigma k N:ℝ) by
    have h := (le_div_iff₀ q0).mp good
    linarith only [h,q0])
  have small : (q.val:ℝ)≤exp ((N.size:ℝ)^2) := by
    apply (log_le_log_iff q0 (exp_pos ((N.size:ℝ)^2))).mp
    rw [log_exp]
    have h := log_le_log q0 (show (q.val:ℝ)≤(2:ℝ)^N.size by exact_mod_cast qj)
    rw [log_pow] at h
    have l : log 2≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have z := mul_le_mul_of_nonneg_right l b0.le
    change log (q.val:ℝ)≤b^2
    change log (q.val:ℝ)≤b*log 2 at h
    nlinarith only [h,z,b1,sq_nonneg (b-1)]
  exact ⟨by exact_mod_cast q2,qj,by omega,good,wide,wideQ,small⟩

theorem finite {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀ (n : ℕ),n+2=mainDegree N → ∀ (q : Incoming k N),
      ∀ (large : 64≤N.size) (Q r : ℕ) (f : FieldIncidences.Form (n+2)) (s : ZMod q.val),
      admissible q.val Q r s → ∀F : (Fin (n+2)→ℤ)→ℝ,(∀c,|F c|≤1) →
      let R := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
      1/(4*(q.val:ℝ))≤finiteMass N.size (sigma k N) R ∧
      (q.val:ℝ)*finiteMass N.size (sigma k N) R≤3 ∧
      |finiteMean N.size (sigma k N) R F-
        FibreWeights.conditioned (CoefficientLaw.raw (k:=n+2) (sigma k N:ℝ)) id R F|≤
        16*(q.val:ℝ)*exp (-(N.size:ℝ)^10) := by
  filter_upwards [legalRoot late,FifthOwnSeparated.coefficientPrices] with N roots sizes
  intro n deg req large Q r f s ad F bound R
  letI : Fact req.val.Prime := ⟨(incomingData req).1⟩
  obtain ⟨q2,qj,_,flat,wide,_,_⟩ := roots req
  have d : n+2≤N.size := by rw [deg];omega
  exact OriginalSignedRootTape.affineRoot N.size (sigma k N) large (sigmaPos k large) d qj q2 f s ad flat
    (by rwa [deg]) F bound

theorem originalEnv (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,0<envSize (M N) := by
  filter_upwards [mainRanges,workTop.eventually_ge_atTop 10000,primeMargins] with N ranges Wbig price
  have ml : workScale N≤log (M N:ℝ) := ranges.2.2.2.2.1
  have mp : 0<(M N:ℝ) := by
    by_contra! h
    have e : (M N:ℝ)=0 := le_antisymm h (Nat.cast_nonneg _)
    rw [e,log_zero] at ml
    linarith only [ml,Wbig]
  have m32 : 32≤M N := by
    exact_mod_cast (log_le_log_iff (by norm_num : (0:ℝ)<32) mp).mp
      (by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32), Wbig,ml])
  have Lp : 0<log (M N:ℝ) := by linarith only [ml,Wbig]
  exact (div_pos (sq_pos_of_pos mp) (mul_pos (by norm_num) Lp)).trans_le (envLower rh m32 price.2.1)

end NativeLateMainRootTape
