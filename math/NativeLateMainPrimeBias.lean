module

public import NativeLateMainJointLaw
public import SamplingPrimeMarkedMain
public import SamplingPrimeL1
public import PhysicalJointPrimeMoments

@[expose] public section

/-! Astra 6.2. The literal Q-bias of the finite late main root tape is
asymptotically flat relative to the original rational draw. -/
noncomputable section
namespace NativeLateMainPrimeBias

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open NativeLateMainSchedule (sigma width widthBits widthRound)
open NativeLateMainIncoming NativeLateMainRootTape NativeLateMainJointLaw
open FifthIncomingNormalization (M)
open FifthIncomingPublic (markedMean BaseFamily)
open FifthOwnRationalPopulation (fieldHeight fieldAndWidthTop timeTop)
open OriginalFieldLaw
open OriginalSignedRootTape (finiteMass precisionRate)
open SamplingPrimeThetaMoment (value)
open NativeWeightedPooledCentre (primeBias)
open PhysicalJointPrimeMoments (first second)
open FiniteExpectation
open scoped Classical BigOperators Topology
set_option maxRecDepth 20500
set_option maxHeartbeats 8500000

local instance {k N : ℕ} (q : Incoming k N) : NeZero q.val := ⟨(incomingData q).1.ne_zero⟩

theorem individual {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀ (n : ℕ),n+2=mainDegree N →
      ∀q : Incoming k N,∀(_large : 64≤N.size) (Q r : ℕ) (f : FieldIncidences.Form (n+2)) (s : ZMod q.val),
      admissible q.val Q r s →
      |(q.val:ℝ)*finiteMass N.size (sigma k N) (FifthChildRootLaw.event (Q:=Q) (r:=r) f s)-1|≤exp (-H N) := by
  filter_upwards [NativeLateMainAccepted.singleIndex late 1 zero_lt_one,legalRoot late,
    precisionRate 1 zero_le_one,FifthOwnSeparated.coefficientPrices,geometry,
    timeTop.eventually_gt_atTop 0,InputDegreeScale.sizeTop.eventually_ge_atTop 4096] with
    N idx legal prec sizes geo hp big
  intro n deg q large Q r f s ad
  letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
  have qp := (incomingData q).1.pos
  have q0 : 0<(q.val:ℝ) := Nat.cast_pos.mpr qp
  have ⟨q2,qj,_,flat,_,_,_⟩ := legal q
  have top := (idx q large).1
  let V := width k N (topBits N)
  have twoV : topBits N≤2*widthBits k N (topBits N) := by
    have w := (widthRound (topBits N) (NativeLateMainSchedule.baseBits k N)).1
    unfold widthBits
    exact_mod_cast (show (topBits N:ℝ)≤2*(boxBits (topBits N) (NativeLateMainSchedule.baseBits k N):ℝ) by
      linarith only [w,(Nat.cast_nonneg (topBits N) : (0:ℝ)≤topBits N),
        (Nat.cast_nonneg (NativeLateMainSchedule.baseBits k N) : (0:ℝ)≤NativeLateMainSchedule.baseBits k N)])
  have Vq : q.val≤V^2 := by
    dsimp only [V,width]
    rw [←pow_mul,mul_comm]
    exact top.trans (Nat.pow_le_pow_right (by decide) twoV)
  let j : ℝ := N.size
  have jlarge : (4096:ℝ)≤j := by dsimp only [j];exact_mod_cast big
  have j1 : 1≤j := by linarith only [jlarge]
  have j0 : 0<j := zero_lt_one.trans_le j1
  have j10 : j≤j^10 := le_self_pow₀ j1 (by decide : (10:ℕ)≠0)
  have ratio : j≤(sigma k N:ℝ)/q.val := (le_div_iff₀ q0).mpr (by
    have u := mul_le_mul j10 (show (q.val:ℝ)≤(V:ℝ)^2 by exact_mod_cast Vq) q0.le (pow_nonneg j0.le _)
    change j*(q.val:ℝ)≤((V^2*N.size^10:ℕ):ℝ)
    simpa only [Nat.cast_mul,Nat.cast_pow,mul_comm,j] using u)
  have dim : n+2≤N.size := by rw [deg];omega
  have dimR : ((n+2:ℕ):ℝ)≤j := Nat.cast_le.mpr dim
  have cap : log (1024*(((n+2:ℕ):ℝ)+1))≤2048*j := by
    have a := log_le_sub_one_of_pos (show 0<1024*(((n+2:ℕ):ℝ)+1) by positivity)
    linarith only [a,dimR,jlarge]
  have pi := le_mul_of_one_le_left (sq_nonneg ((sigma k N:ℝ)/q.val))
    (by linarith only [pi_gt_three] : (1:ℝ)≤Real.pi)
  have p := pow_le_pow_left₀ j0.le ratio 2
  have W : H N+log (1024*(((n+2:ℕ):ℝ)+1))≤Real.pi*((sigma k N:ℝ)/q.val)^2 := by
    have bigP := mul_le_mul_of_nonneg_right jlarge j0.le
    have Hj : H N≤j := sizes.2.2.2.1
    nlinarith only [pi,p,cap,bigP,Hj]
  have a := SamplingPrimeRootFlat.affine f s q2 ad large (sigmaPos k large) dim flat hp.le W
  let δ:=exp (-H N)
  have δ0 := exp_pos (-H N)
  have δ1 : δ≤1 := exp_le_one_iff.mpr (neg_nonpos.mpr hp.le)
  have de := prec q.val qp qj δ (by simp only [δ,neg_one_mul,le_refl])
  have B0 : 0≤B N := by unfold B;positivity
  have b : (D N)^(-8*B N)≤1 := rpow_le_one_of_one_le_of_nonpos geo.1 (by linarith only [B0])
  have ss : δ^2≤δ := by rw [pow_two];exact mul_le_of_le_one_left δ0.le δ1
  have debt := de.trans ((mul_le_of_le_one_right (sq_nonneg δ) b).trans ss)
  have nn := mul_nonneg q0.le (exp_pos (-(N.size:ℝ)^10)).le
  exact a.trans (by change δ/16+2*(q.val:ℝ)*exp (-(N.size:ℝ)^10)≤δ;linarith only [debt,δ0.le,nn])

def tilt {k N n q : ℕ} [NeZero q] (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (Q r : ℕ) : ℝ :=
  (q:ℝ)/((q-1:ℕ):ℝ)*∑s : ZMod q,if admissible q Q r s then
    finiteMass N.size (sigma k N) (FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s) else 0

theorem tiltFlat {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀ (n : ℕ),n+2=mainDegree N →
      ∀q : Incoming k N,∀(_large : 64≤N.size) (f : ℕ→ℕ→FieldIncidences.Form (n+2)),
      ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),|tilt (k:=k) (N:=N) (q:=q.val) f Q r-1|≤exp (-H N) := by
  filter_upwards [individual late,legalRoot late] with N root domain
  intro n deg q large f Q hQ r _hr
  letI : Fact q.val.Prime := ⟨(incomingData q).1⟩
  have qQ : q.val<Q := (domain q).2.2.1.trans_lt (fieldPrimeData hQ).2.1
  have nz : (Q:ZMod q.val)≠0 := fun hz=>qQ.ne
    ((Nat.prime_dvd_prime_iff_eq (incomingData q).1 (fieldPrimeData hQ).1).mp
      ((ZMod.natCast_eq_zero_iff Q q.val).mp hz))
  exact SamplingPrimeMarkedMain.sumBound nz
    (fun s=>finiteMass N.size (sigma k N) (FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s))
    (exp (-H N)) (fun s ad=>root n deg q large Q r (f Q r) s ad)

theorem tiltedMean {k N n q : ℕ} [Fact q.Prime] (large : 64≤N.size) (ep : 0<envSize (M N))
    (f : ℕ→ℕ→FieldIncidences.Form (n+2)) (G : ℕ→ℕ→ℝ) :
    let P := law k N (M N) (n+2) large ep
    let R := PhysicalRootedLaw.mark (q:=q) f
    let w := tilt (k:=k) (N:=N) (q:=q) f
    ∀mp : 0<PhysicalRootedLaw.count P R (fun _=>1),
      (PhysicalRootedLaw.rooted P R mp).mean (fun z=>G z.1.1.1 z.1.1.2)=
        originalMean (M N) (fun Q r=>w Q r*G Q r)/originalMean (M N) w := by
  intro P R w mp
  let ν := markedMean (originalSampler k N large) (M N) f (q:=q)
  let W := fun Q r=>∑s : ZMod q,if admissible q Q r s then
    finiteMass N.size (sigma k N) (FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s) else 0
  have read (F : ℕ→ℕ→ℝ) :
      ν (fun Q r _ _=>F Q r)=originalMean (M N) (fun Q r=>W Q r*F Q r) := by
    change markedMean (originalSampler k N large) (M N) f (q:=q) (fun Q r _ _=>F Q r)=_
    rw [NativeLateMainMark.projection (k:=k) large f]
    unfold FifthChildRationalGrid.markedMean
    let qR := (q:ℝ)
    have qp : 0<qR := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
    have eq (Q r : ℕ) : (∑s : ZMod q,if admissible q Q r s then NativeLateMainMark.weight k N f Q r s*F Q r else 0)=
        qR*(W Q r*F Q r) := by
      dsimp only [W]
      rw [sum_mul,mul_sum]
      apply sum_congr rfl
      intro s _
      by_cases h : admissible q Q r s
      · simp only [h,if_true,NativeLateMainMark.weight,qR];ring
      · simp [h]
    simp_rw [eq]
    rw [originalScale]
    exact mul_div_cancel_left₀ _ qp.ne'
  rw [PhysicalRootedLaw.mean]
  change PhysicalRootedLaw.count P R (lift (fun Q r (_:ZMod q) _=>G Q r))/
    PhysicalRootedLaw.count P R (lift (fun _ _ (_:ZMod q) _=>1))=_
  rw [original,original]
  change ν (fun Q r _ _=>G Q r)/ν (fun _ _ _ _=>1)=_
  rw [read G,read (fun _ _=>1)]
  simp only [mul_one]
  let α := (q:ℝ)/((q-1:ℕ):ℝ)
  have αp : 0<α := div_pos (Nat.cast_pos.mpr (Fact.out : q.Prime).pos)
    (Nat.cast_pos.mpr (Nat.sub_pos_of_lt (Fact.out : q.Prime).one_lt))
  have eq : w=(fun Q r=>α*W Q r) := rfl
  rw [eq,originalScale,show (fun Q r=>(α*W Q r)*G Q r)=(fun Q r=>α*(W Q r*G Q r)) by funext;ring,
    originalScale]
  exact (mul_div_mul_left _ _ αp.ne').symm

end NativeLateMainPrimeBias
