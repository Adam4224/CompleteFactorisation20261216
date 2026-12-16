module

public import LateInternalProjectionPrices
import all PrintedMainPrefixPrice

@[expose] public section

/-! Astra 6.2. Uniform smooth-prefix and large-sieve error prices on all actual late inner levels. -/
noncomputable section
namespace LateInternalProjectionPrices
open Finset Filter Real IntegerInputScales FifthWindowCase FifthOwnRationalPopulation
open FifthIncoming FifthIncomingNormalization FifthChildRationalPopulation MainInternalRational
open FifthIncomingAllPrimes NativeLateMainSchedule LateInternalGeometry
open PrintedMainWeightedEnergy (prefixError)
open private deprice from PrintedMainPrefixPrice
open scoped Classical BigOperators Topology
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
theorem prefixRatio {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) {C : ℝ} (_c0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀e q : ℕ,lower k N≤e → e≤upper k N → q.Prime →
      2^lower k N≤q → q≤2^e →
    (q:ℝ)*prefixError C q (M N) (width k N e)≤exp (-workScale N/100)*
      (childNumerators q (y N) (M N) (width k N e)).card := by
  let K:=max C 1
  have Kp : 0<K := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [LateInternalRational.afterDeletion late rh,LateInternalRational.windows late,sizes late,
    FifthIncomingPooledBudget.parentDenominatorLower rh,mainRanges,
    scaleTop.eventually_ge_atTop 1000,workTop.eventually_ge_atTop (100*log (32*K)),
    workTop.eventually_ge_atTop 1,timeTop.eventually_ge_atTop 1]
    with N supply win boxes many main xa big W1 H1
  intro e q elo ehi pr lo hi
  let V:=width k N e
  let Z:=(numeratorEnd (M N) V:ℝ)
  let W:=workScale N
  obtain ⟨v32,vu,qlog,_⟩:=boxes e q elo ehi pr.pos hi
  have zp : 0<Z := Nat.cast_pos.mpr (win V v32 vu).positive
  have qp : 0<(q:ℝ) := Nat.cast_pos.mpr pr.pos
  have vz : M N≤numeratorEnd (M N) V := (Nat.le_div_iff_mul_le (by decide : 0<8)).mpr
    (Nat.mul_le_mul_left (M N) ((by decide : 8≤32).trans v32))
  have Mp : 0<(M N:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le many.1)
  have Zlog : W≤log Z := main.2.2.2.2.1.trans (log_le_log Mp (Nat.cast_le.mpr vz))
  have HH : 1000*H N≤W := mul_le_mul_of_nonneg_right xa (zero_le_one.trans H1)
  change 1≤W at W1
  change 100*log (32*K)≤W at big
  have cost : log (32*K)+(33/32:ℝ)*log (q:ℝ)+(17/32:ℝ)*log Z+(3/500:ℝ)*H N+W/100≤log Z := by
    linarith only [big,qlog,Zlog,HH,W1]
  have powCost : (32*K)*(q:ℝ)^(33/32:ℝ)*Z^(17/32:ℝ)*exp ((3/500:ℝ)*H N)*exp (W/100)≤Z := by
    have a:=exp_le_exp.mpr cost
    rw [exp_add,exp_add,exp_add,exp_add,exp_log (mul_pos (by norm_num) Kp),exp_log zp] at a
    rw [rpow_def_of_pos qp,rpow_def_of_pos zp]
    simpa only [mul_comm (log (q:ℝ)),mul_comm (log Z)] using a
  have bridge : 16*((q:ℝ)*prefixError C q (M N) V)≤(32*K)*(q:ℝ)^(33/32:ℝ)*Z^(17/32:ℝ) := by
    unfold prefixError
    have eq : (q:ℝ)^(33/32:ℝ)=(q:ℝ)*(q:ℝ)^SmoothPrefixTransfer.loss := by
      rw [show (33/32:ℝ)=1+SmoothPrefixTransfer.loss by norm_num [SmoothPrefixTransfer.loss],rpow_add qp,rpow_one]
    rw [eq,show (1/2:ℝ)+SmoothPrefixTransfer.loss=17/32 by norm_num [SmoothPrefixTransfer.loss]]
    let x := 32*(q:ℝ)*(q:ℝ)^SmoothPrefixTransfer.loss*Z^(17/32:ℝ)
    have x0 : 0≤x := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) qp.le)
      (rpow_nonneg qp.le _)) (rpow_nonneg zp.le _)
    change _≤(32*K)*((q:ℝ)*(q:ℝ)^SmoothPrefixTransfer.loss)*Z^(17/32:ℝ)
    calc
      _ = C*x := by dsimp only [x,Z];ring
      _ ≤ K*x := mul_le_mul_of_nonneg_right (le_max_left C (1:ℝ)) x0
      _ = _ := by dsimp only [x];ring
  have pay := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right bridge (exp_pos _).le) (exp_pos _).le).trans powCost
  have p : (q:ℝ)*prefixError C q (M N) V≤exp (-W/100)*(Z*exp (-(3*H N/500))/16) := by
    let x := exp ((3/500:ℝ)*H N)
    let t := exp (W/100)
    have xp : 0<x := exp_pos _
    have tp : 0<t := exp_pos _
    have e₁ : exp (-W/100)=t⁻¹ := by
      rw [show -W/100=-(W/100) by ring,exp_neg]
    have e₂ : exp (-(3*H N/500))=x⁻¹ := by
      rw [show -(3*H N/500)=-((3/500:ℝ)*H N) by ring,exp_neg]
    rw [e₁,e₂]
    exact deprice xp tp pay
  exact p.trans (mul_le_mul_of_nonneg_left (supply V q v32 vu pr ((Nat.pow_le_pow_right (by decide) (NativeLateMainIncoming.baseMonotone late N)).trans lo)).2 (exp_pos _).le)

theorem residual {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,∀e q : ℕ,
    lower k N≤e → e≤upper k N → q.Prime → 2^lower k N≤q → q≤2^e →
    failureBound q (y N) (M N) (width k N e)≤exp (-(24/25:ℝ)*H N) := by
  filter_upwards [LateInternalRational.referenceFloor late rh,sizes late,FifthIncomingPooledBudget.parentDenominatorLower rh,
    FifthOwnRationalPopulation.primeMargins,mainRanges,geometry,scaleTop.eventually_ge_atTop 100000000,
    lamTop.eventually_ge_atTop 1,workTop.eventually_ge_atTop 2] with N ref gd many pm main geo xx ll ww
  intro e q lo hi qp qlo qhi
  let v := width k N e
  let m := childReference q (y N) (M N) v
  let T := productEnd (M N) v
  have mp : 0<m := (exp_pos _).trans_le (ref e q lo hi qp qlo qhi)
  have M0 := (by decide : 0<32).trans_le many.1
  have room := (gd e q lo hi qp.pos qhi).2.2.2.2.2.2
  have size := (Nat.cast_le.mpr (Nat.size_le_size room) : (T.size:ℝ)≤((M N)^2).size).trans
    (logSize (Nat.pow_pos M0 : 0<(M N)^2))
  rw [Nat.cast_pow,log_pow] at size
  norm_num only [Nat.cast_ofNat] at size
  have sz : (T.size:ℝ)≤6*workScale N := by linarith only [size,main.2.2.2.2.2.1,ww]
  have wp : 0<workScale N := (by norm_num : (0:ℝ)<2).trans_le ww
  have g := mul_le_mul main.2.2.2.2.2.1 sz (Nat.cast_nonneg T.size : (0:ℝ)≤T.size)
    (mul_nonneg (by norm_num : (0:ℝ)≤5/4) wp.le)
  have wN := (le_mul_of_one_le_left wp.le (by linarith only [xx] : 1≤rootScale N)).trans_eq (rootIdentity geo.1 geo.2.1)
  have logw := log_le_log wp wN
  have hBig : 100000000*lam N≤H N := mul_le_mul_of_nonneg_right xx (zero_le_one.trans ll)
  have pay : 600000*(workScale N)^2≤exp (H N/100) := by
    apply (log_le_log_iff (mul_pos (by norm_num) (sq_pos_of_pos wp)) (exp_pos _)).mp
    rw [log_mul (by norm_num) (sq_pos_of_pos wp).ne',log_pow,Nat.cast_ofNat,log_exp]
    change log (workScale N)≤lam N at logw
    linarith only [logw,hBig,ll,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<600000)]
  have h := finiteFailureBound rh many.1 qp.pos mp pm.2.1 room
  have p : 67584*log (M N:ℝ)*(T.size:ℝ)≤exp (H N/100) := by
    have g' := mul_le_mul_of_nonneg_left g (by norm_num : (0:ℝ)≤67584)
    apply le_trans _ pay
    nlinarith only [g',sq_nonneg (workScale N)]
  refine h.trans ((div_le_div₀ (exp_pos _).le p (exp_pos _) (ref e q lo hi qp qlo qhi)).trans ?_)
  rw [←exp_sub]
  apply exp_le_exp.mpr
  linarith

end LateInternalProjectionPrices
#print axioms LateInternalProjectionPrices.prefixRatio
#print axioms LateInternalProjectionPrices.residual
