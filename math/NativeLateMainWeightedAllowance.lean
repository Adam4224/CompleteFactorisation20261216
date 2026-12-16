module

public import NativeWeightedPooledCentre
public import NativeLateMainPoolPrices

@[expose] public section

/-! Astra 6.2. Pay the weighted principal error at the printed main
source octaves, on every allowed incoming root. -/
noncomputable section
namespace NativeLateMainWeightedAllowance
open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthOwnRationalPopulation
open MainRoutedSchedule (Bands)
open MainRoutedRational (lowEdge)
open MainRoutedPooledCells
open MainRoutedPoolPrices (poolByTag)
open NativeLateMainSchedule NativeLateMainOwn NativeLateMainIncoming NativeLateMainPoolPrices
open FifthIncomingNormalization (M y)
open FifthIncomingAllPrimes (tagDeletion)
open RationalGridEnergy
open scoped Classical BigOperators Topology
set_option maxRecDepth 14500
set_option maxHeartbeats 7000000

private theorem directTag {C : ℝ} (C0 : 0≤C) {q Q X M : ℕ} (B : ℝ) (B0 : 0≤B) (A : ℝ)
    (m32 : 32≤M) (qp : 0<q) (hQ : Q∈fieldPrimes M)
    (central : 32*C*(q:ℝ)^(33/32:ℝ)*(X:ℝ)^(17/32:ℝ)≤A) :
    B*(2*(C*(q:ℝ)^SmoothPrefixTransfer.loss)*(X:ℝ)^(1/2+SmoothPrefixTransfer.loss))/Q.totient≤
      A*B/(M:ℝ)/(q:ℝ) := by
  let F := C*(q:ℝ)^(1/32:ℝ)*(X:ℝ)^(17/32:ℝ)
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have m0 : 0<(M:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le m32)
  have f0 : 0≤F := mul_nonneg (mul_nonneg C0 (rpow_nonneg q0.le _)) (rpow_nonneg (Nat.cast_nonneg _) _)
  have halfQ : (M:ℝ)/2≤(Q.totient:ℝ) := by
    rw [Nat.totient_prime (fieldPrimeData hQ).1]
    have h := (fieldPrimeData hQ).2.1
    have c : (M:ℝ)≤2*((Q-1:ℕ):ℝ) := by exact_mod_cast (show M≤2*(Q-1) by omega)
    linarith only [c]
  have bar : 4*F*q≤A := by
    have fac : (q:ℝ)^(1/32:ℝ)*(q:ℝ)=(q:ℝ)^(33/32:ℝ) := by
      nth_rw 2 [←rpow_one (q:ℝ)]
      rw [←rpow_add q0]
      norm_num
    calc
      _ ≤ 32*F*q := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) f0) q0.le
      _ = 32*C*((q:ℝ)^(1/32:ℝ)*(q:ℝ))*(X:ℝ)^(17/32:ℝ) := by dsimp only [F];ring
      _ ≤ _ := by rwa [fac]
  have eq : B*(2*(C*(q:ℝ)^SmoothPrefixTransfer.loss)*(X:ℝ)^(1/2+SmoothPrefixTransfer.loss))=2*F*B := by
    dsimp only [F,SmoothPrefixTransfer.loss]
    rw [show (1/2+1/32:ℝ)=17/32 by norm_num]
    ring
  rw [eq]
  calc
    _ ≤ 2*F*B/((M:ℝ)/2) := div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) f0) B0)
      (div_pos m0 (by norm_num)) halfQ
    _ = (4*F*q)*(B/((M:ℝ)*q)) := by field_simp [m0.ne',q0.ne'];ring
    _ ≤ A*(B/((M:ℝ)*q)) := mul_le_mul_of_nonneg_right bar (div_nonneg B0 (mul_nonneg m0.le q0.le))
    _ = _ := by field_simp [m0.ne',q0.ne']

theorem routed {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) {C : ℝ} (C0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀(j : Fin 5) (s : ℕ), Bands N j s → ∀q : Incoming k N,
      let V := sourceWidth k N j
      let P := lowEdge s
      ∀Q∈fieldPrimes (M N),
        ((dens V).card:ℝ)*NativeWeightedPooledPrincipal.allowance C q.val (M N) V P/Q.totient≤
        sourceReference q.val (y N) (M N) V P/(mesh N:ℝ)^2 := by
  let K := max (64*C) 1
  have Kp : 0<K := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [cofactorFloor late rh,tagHalf late rh,cofactorLog late,rootLogRanges late,
    MainRoutedTopNormalization.bandTags,actualGuards late,meshRanges,ownInputs late,
    scaleTop.eventually_ge_atTop 10000,timeTop.eventually_ge_atTop 1,
    workTop.eventually_ge_atTop (1000*log K)]
    with N floor half size qRange tags guard meshInfo own scale Hbig big
  intro j s band q V P Q hQ
  let J := (mesh N:ℝ)
  obtain ⟨_,tags⟩ := tags j s band
  have geo := guard j s band
  have qp := (incomingData q).1.pos
  have q0 : 0<(q.val:ℝ) := Nat.cast_pos.mpr qp
  have H0 : 0≤H N := by linarith only [Hbig]
  have WH : 10000*H N≤workScale N := mul_le_mul_of_nonneg_right scale H0
  have jp : 0<J := Nat.cast_pos.mpr ((by decide : 0<2).trans_le meshInfo.1)
  have m0 : 0<(M N:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le geo.fieldLarge)
  have dPrice : ∀p∈sourcePrimes P,
      ((dens V).card:ℝ)*(2*(C*(q.val:ℝ)^SmoothPrefixTransfer.loss)*
        (divided k N j p:ℝ)^(1/2+SmoothPrefixTransfer.loss))/Q.totient≤
        ((tagNumerators q.val (y N) (M N) V p).card:ℝ)*(dens V).card/(M N:ℝ)/(q.val:ℝ)/J^2 := by
    intro p hp
    have tp := (tags p hp).1
    let X := (divided k N j p:ℝ)
    have x0 : 0<X := Nat.cast_pos.mpr (by
      have h := (own j p tp).2.2.2.2.1
      omega)
    have lq := (qRange q).2
    have pX := size j p tp
    have jX := meshInfo.2.1
    change log J≤workScale N/10000 at jX
    have logPrice : log K+2*log J+(33/32:ℝ)*log (q.val:ℝ)+(17/32:ℝ)*log X+(1/1000:ℝ)*H N≤log X := by
      change (37/50:ℝ)*workScale N≤log X at pX
      linarith only [big,jX,lq,pX,WH,H0]
    have pay := exp_le_exp.mpr logPrice
    have jj : exp (2*log J)=J^2 := by
      have h : log (J^2)=2*log J := by rw [log_pow,Nat.cast_ofNat]
      rw [←h,exp_log (sq_pos_of_pos jp)]
    rw [exp_add,exp_add,exp_add,exp_add,exp_log Kp,jj,exp_log x0] at pay
    have content : 32*(C*J^2)*(q.val:ℝ)^(33/32:ℝ)*X^(17/32:ℝ)≤
        ((tagNumerators q.val (y N) (M N) V p).card:ℝ) := by
      have a : (K*J^2*(q.val:ℝ)^(33/32:ℝ)*X^(17/32:ℝ))*exp ((1/1000:ℝ)*H N)≤X := by
        rw [rpow_def_of_pos q0,rpow_def_of_pos x0]
        simpa only [mul_comm (log (q.val:ℝ)),mul_comm (log X)] using pay
      have pw := (le_div_iff₀ (exp_pos ((1/1000:ℝ)*H N))).mpr a
      have id : X/exp ((1/1000:ℝ)*H N)=X*exp (-(1/1000:ℝ)*H N) := by
        rw [show -(1/1000:ℝ)*H N=-((1/1000:ℝ)*H N) by ring,exp_neg,div_eq_mul_inv]
      rw [id] at pw
      have k := mul_le_mul_of_nonneg_right (le_max_left (64*C) 1)
        (mul_nonneg (mul_nonneg (sq_nonneg J) (rpow_nonneg q0.le (33/32:ℝ))) (rpow_nonneg x0.le (17/32:ℝ)))
      have f : X*exp (-(1/1000:ℝ)*H N)≤(nums (y N) (M N) V p).card := floor j p tp
      have h : ((nums (y N) (M N) V p).card:ℝ)/2≤(tagNumerators q.val (y N) (M N) V p).card := half j p tp q
      nlinarith only [pw,k,f,h]
    have z := directTag (X:=divided k N j p) (M:=M N) (q:=q.val) (Q:=Q)
      (mul_nonneg C0 (sq_nonneg J)) ((dens V).card:ℝ)
      (Nat.cast_nonneg _) ((tagNumerators q.val (y N) (M N) V p).card:ℝ)
      geo.fieldLarge qp hQ content
    have eq : ((dens V).card:ℝ)*(2*((C*J^2)*(q.val:ℝ)^SmoothPrefixTransfer.loss)*
        (divided k N j p:ℝ)^(1/2+SmoothPrefixTransfer.loss))/Q.totient=
      J^2*(((dens V).card:ℝ)*(2*(C*(q.val:ℝ)^SmoothPrefixTransfer.loss)*
        (divided k N j p:ℝ)^(1/2+SmoothPrefixTransfer.loss))/Q.totient) := by ring
    rw [eq,mul_comm] at z
    exact (le_div_iff₀ (sq_pos_of_pos jp)).mpr z
  unfold NativeWeightedPooledPrincipal.allowance
  rw [mul_sum,sum_div]
  apply (sum_le_sum (fun p hp=>by simpa only [divided,tops,M,V] using dPrice p hp)).trans_eq
  simp_rw [←sum_div]
  have id := poolByTag (N:=N) (V:=V) qp (Nat.cast_pos.mp m0) geo.tagAboveSmooth
  rw [←sum_div] at id
  change (q.val:ℝ)*sourceReference q.val (y N) (M N) V P=
    (∑p∈sourcePrimes P,((tagNumerators q.val (y N) (M N) V p).card:ℝ)*(dens V).card)/(M N:ℝ) at id
  rw [←id]
  change (q.val:ℝ)*sourceReference q.val (y N) (M N) V P/q.val/J^2=_
  rw [mul_div_cancel_left₀ _ q0.ne']


end NativeLateMainWeightedAllowance
