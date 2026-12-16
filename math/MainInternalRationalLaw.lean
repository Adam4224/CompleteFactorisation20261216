module

public import MainInternalRational
public import Mathlib.Data.Nat.Size

@[expose] public section

/-! Astra 6.2. The original admissible rational environment for every internal box. -/
noncomputable section
namespace MainInternalRationalLaw
open Finset Filter Real IntegerInputScales FifthWindowCase FifthOwnRationalPopulation
open FifthIncoming FifthIncomingNormalization FifthChildRationalPopulation MainInternalRational
open FifthIncomingAllPrimes
open scoped Classical BigOperators Topology
set_option maxRecDepth 7000
set_option maxHeartbeats 900000

theorem allowances (rh : RiemannHypothesis) {C : ℝ} (C0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀e q : ℕ,baseBits N≤e → e≤firstBits N → q.Prime → 2^baseBits N≤q → q≤2^e →
    ∀J : ℝ,0<J → log J≤H N/1000 → ∀Q∈fieldPrimes (M N),
    childAllowance C q (M N) (internalWidth N e) Q ≤ childReference q (y N) (M N) (internalWidth N e)/(4*J^2) := by
  let K := max C 1
  have Kp : 0<K := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [afterDeletion rh,denominators rh,MainInternalRational.logWidth,baseTop.eventually_ge_atTop 32,
    baseLog,mainRanges,childExponent,windows,FifthIncomingPooledBudget.parentDenominatorLower rh,
    scaleTop.eventually_ge_atTop 1000,workTop.eventually_ge_atTop (100*log (512*K)),timeTop.eventually_ge_atTop 1]
    with N nums dens logs bottom base main child win mBig xBig wBig hBig
  intro e q lo hi qr qlo qhi J Jp jlog Q hQ
  let v := internalWidth N e
  let z := numeratorEnd (M N) v
  obtain ⟨vlow,vup⟩ := widthRange lo hi
  have v32 : 32≤v := bottom.trans vlow
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr qr.pos
  have zp : 0<(z:ℝ) := Nat.cast_pos.mpr (win v v32 vup).positive
  have vz : M N≤z := (Nat.le_div_iff_mul_le (by decide : 0<8)).mpr
    (Nat.mul_le_mul_left (M N) ((by decide : 8≤32).trans v32))
  have mp : 0<(M N:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le mBig.1)
  have xl := main.2.2.2.2.1.trans (log_le_log mp (Nat.cast_le.mpr vz))
  have qy : q≤childY N := qhi.trans (Nat.pow_le_pow_right (by decide : 0<2) hi)
  have qmax := (log_le_log q0 (Nat.cast_le.mpr qy)).trans child.2.1
  have qmin := base.trans (log_le_log (Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0<2) : 0<2^baseBits N)) (Nat.cast_le.mpr qlo))
  have wH : 1000*H N≤workScale N := mul_le_mul_of_nonneg_right xBig (zero_le_one.trans hBig)
  have v1 : 1<(v:ℝ) := Nat.one_lt_cast.mpr ((by decide : 1<32).trans_le v32)
  have wide : 32*log (v:ℝ)≤(q:ℝ) := calc
    _ ≤ 4096*log (v:ℝ) := by linarith only [(log_pos v1).le]
    _ ≤ exp ((3/1000:ℝ)*H N) := logs v v32 vup
    _ ≤ _ := (le_log_iff_exp_le q0).mp (by linarith only [qmin,hBig])
  have costlog : log (512*K*J^2)+(33/32:ℝ)*log (q:ℝ)+(17/32:ℝ)*log (z:ℝ)+3*H N/500≤log (z:ℝ) := by
    rw [log_mul (mul_pos (by norm_num) Kp).ne' (pow_pos Jp 2).ne',log_pow,Nat.cast_ofNat]
    linarith only [xl,qmax,wH,wBig,hBig,jlog]
  have power : 512*K*J^2*(q:ℝ)^(33/32:ℝ)*(z:ℝ)^(17/32:ℝ)*exp (3*H N/500)≤(z:ℝ) := by
    have p := exp_le_exp.mpr costlog
    rw [exp_add,exp_add,exp_add,exp_log (mul_pos (mul_pos (by norm_num) Kp) (pow_pos Jp 2)),exp_log zp] at p
    rw [rpow_def_of_pos q0,rpow_def_of_pos zp]
    simpa only [mul_comm (log (q:ℝ)),mul_comm (log (z:ℝ))] using p
  have cost : 32*(C*J^2)*(q:ℝ)^(33/32:ℝ)*(z:ℝ)^(17/32:ℝ)≤(z:ℝ)*exp (-(3*H N/500))/16 := by
    have p := div_le_div_of_nonneg_right ((le_div_iff₀ (exp_pos (3*H N/500))).mpr power) (by norm_num : (0:ℝ)≤16)
    have f : 0≤32*J^2*(q:ℝ)^(33/32:ℝ)*(z:ℝ)^(17/32:ℝ) := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg J)) (rpow_nonneg q0.le _)) (rpow_nonneg zp.le _)
    have k := mul_le_mul_of_nonneg_right (le_max_left C (1:ℝ)) f
    rw [exp_neg]
    calc
      _ = C*(32*J^2*(q:ℝ)^(33/32:ℝ)*(z:ℝ)^(17/32:ℝ)) := by ring
      _ ≤ K*(32*J^2*(q:ℝ)^(33/32:ℝ)*(z:ℝ)^(17/32:ℝ)) := k
      _ = 512*K*J^2*(q:ℝ)^(33/32:ℝ)*(z:ℝ)^(17/32:ℝ)/16 := by ring
      _ ≤ _ := p.trans_eq (by ring)
  have before := FifthActiveRational.allowanceOfCounts (mul_nonneg C0 (sq_nonneg J)) mBig.1 v32 qr.pos hQ
    (dens v q vlow qr) wide (cost.trans (nums v q v32 vup qr qlo).2)
  have eq : childAllowance (C*J^2) q (M N) v Q=childAllowance C q (M N) v Q*J^2 := by
    unfold childAllowance OriginalSmoothRationalGrid.allowance
    ring
  rw [eq] at before
  apply (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<4) (pow_pos Jp 2))).mpr
  have h := mul_le_mul_of_nonneg_left before (by norm_num : (0:ℝ)≤4)
  convert h using 1 <;> ring

theorem guards : ∀ᶠ N : ℕ in atTop,∀e q : ℕ,e≤firstBits N → q≤2^e →
    y N≤3*M N/4 ∧ internalWidth N e≤3*M N/4 ∧ q≤3*M N/4 ∧
    productEnd (M N) (internalWidth N e)≤(M N)^2 := by
  filter_upwards [FifthActiveRational.topExists,arithmetic,mainRanges,childExponent,workTop.eventually_ge_atTop 8] with N top ar main ex big
  intro e q hi high
  obtain ⟨t⟩ := top
  have d := ar t
  have topV : internalWidth N e≤childV N := by
    apply Nat.pow_le_pow_right (by decide : 0<2)
    exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _) _)
  have p : 0<(childY N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have m0 : 0<(M N:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le d.heightLarge)
  have h : 2*(childY N:ℝ)≤(M N:ℝ) := (log_le_log_iff (mul_pos (by norm_num) p) m0).mp (by
    rw [log_mul (by norm_num) p.ne']
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),ex.2.1,main.2.2.2.2.1,big])
  have yy : 2*childY N≤M N := by exact_mod_cast h
  have ql : q≤childY N := high.trans (Nat.pow_le_pow_right (by decide : 0<2) hi)
  refine ⟨d.cutoffGuard.le.trans d.modulusGuard,topV.trans (d.widthGuard.le.trans d.modulusGuard),by omega,?_⟩
  apply le_trans _ d.productGuard
  exact Nat.mul_le_mul (Nat.div_le_div_right (Nat.mul_le_mul_left _ topV)) topV

theorem residual (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,∀e q : ℕ,
    baseBits N≤e → e≤firstBits N → q.Prime → 2^baseBits N≤q → q≤2^e →
    failureBound q (y N) (M N) (internalWidth N e)≤exp (-(24/25:ℝ)*H N) := by
  filter_upwards [MainInternalRational.referenceFloor rh,guards,FifthIncomingPooledBudget.parentDenominatorLower rh,
    FifthOwnRationalPopulation.primeMargins,mainRanges,geometry,scaleTop.eventually_ge_atTop 100000000,
    lamTop.eventually_ge_atTop 1,workTop.eventually_ge_atTop 2] with N ref gd many pm main geo xx ll ww
  intro e q lo hi qp qlo qhi
  let v := internalWidth N e
  let m := childReference q (y N) (M N) v
  let T := productEnd (M N) v
  have mp : 0<m := (exp_pos _).trans_le (ref e q lo hi qp qlo qhi)
  have M0 := (by decide : 0<32).trans_le many.1
  have room := (gd e q hi qhi).2.2.2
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

theorem original (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀e q : ℕ,baseBits N≤e → e≤firstBits N → (qp : q.Prime) → 2^baseBits N≤q → q≤2^e →
    (by letI : Fact q.Prime := ⟨qp⟩
        exact badProbability q (y N) (M N) (internalWidth N e)≤exp (-(24/25:ℝ)*H N)) ∧
    ∀Q∈fieldPrimes (M N),∀r∈offsets (M N),∀s : ZMod q, admissible q Q r s →
    ¬deficient q (y N) (M N) (internalWidth N e) Q r s →
    exp ((97/100:ℝ)*H N)/2≤((childBox q (y N) (M N) (internalWidth N e) Q r s).card:ℝ) := by
  obtain ⟨C,C0,data⟩ := deficientProbability grh
  filter_upwards [allowances rh C0,guards,residual rh,MainInternalRational.referenceFloor rh,
    FifthIncomingPooledBudget.parentDenominatorLower rh,timeTop.eventually_ge_atTop 1] with N allow gd res ref many h1
  intro e q lo hi qp qlo qhi
  letI : Fact q.Prime := ⟨qp⟩
  obtain ⟨a,b,c,_⟩ := gd e q hi qhi
  have f := ref e q lo hi qp qlo qhi
  have jlog : log (1:ℝ)≤H N/1000 := by rw [log_one];linarith only [h1]
  have al := allow e q lo hi qp qlo qhi 1 zero_lt_one jlog
  simp only [one_pow,mul_one] at al
  refine ⟨(data q _ _ _ ((by decide : 0<32).trans_le many.1) a b c many.2.2.1 ((exp_pos _).trans_le f) al).trans
    (res e q lo hi qp qlo qhi),?_⟩
  intro Q hQ r hr s hs good
  have h : childReference q (y N) (M N) (internalWidth N e)/2≤(childCount q (y N) (M N) (internalWidth N e) Q r s:ℝ) :=
    le_of_not_gt (fun lt => good ⟨hs,lt⟩)
  rw [childBoxCount hQ hr s hs] at h
  exact (div_le_div_of_nonneg_right f (by norm_num)).trans h

end MainInternalRationalLaw
#print axioms MainInternalRationalLaw.original
#print axioms MainInternalRationalLaw.allowances
