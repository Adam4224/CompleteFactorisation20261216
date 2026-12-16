module

public import ShortScoreDenominator
public import Mathlib.Data.Nat.Size
public import FifthWindowCase
public import PhysicalCoefficientGrid
public import PhysicalGeometricCells

@[expose] public section

/-! Astra 6.2. Lower bounds for the rounded physical lengths in the fifth
source. The full determinant period is handled before normalization by
the one-point unit period. -/
noncomputable section
namespace ShortScorePhysicalWidth
open Filter Real IntegerInputScales FifthWindowCase ShortScoreDenominator
open scoped Topology BigOperators

def meshCost (N : ℕ) : ℝ := 1000*R N+log (100*(mainDegree N:ℝ))+2*(D N)^(1/6:ℝ)*(lam N)^2
def sigma (N : ℕ) : ℕ := (parentV N)^2*N.size^10
def outer (N q h b : ℕ) (slope : ℝ) : ℝ :=
  8*(N.size:ℝ)^11*(sigma N:ℝ)*h*(b:ℝ)^(mainDegree N-1)*‖EvaluationPlane.row (mainDegree N) slope‖/q

private def base (N : ℕ) : ℝ := (D N)^(1/3:ℝ)

private theorem work (N : ℕ) (d0 : 0<D N) (l0 : 0<lam N) :
    base N*H N=W N ∧ base N*W N=log (N:ℝ) := by
  constructor
  · dsimp only [base,H,W]
    rw [←mul_assoc,←rpow_add d0]
    norm_num
  · dsimp only [base,W]
    rw [←mul_assoc,←rpow_add d0,show (1/3:ℝ)+2/3=1 by norm_num,rpow_one,D]
    exact div_mul_cancel₀ _ l0.ne'

private theorem topUpper (N : ℕ) : mainDegree N*topBits N≤N.size := by
  have twice : mainDegree N≤2*kTop N := by unfold kTop;omega
  have div : topBits N≤(N.size-5)/(2*kTop N) := Nat.sub_le _ _
  exact (Nat.mul_le_mul twice div).trans
    ((Nat.mul_comm _ _).trans_le ((Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)))

private theorem baseUpper (N : ℕ) (tp : 1≤timeBits N) : (baseBits N:ℝ)≤3*timeBits N := by
  have bc := Nat.ceil_lt_add_one (show (0:ℝ)≤(9614997/10000000:ℝ)*timeBits N/(83/100) by positivity)
  change (baseBits N:ℝ)<_ at bc
  have t : (1:ℝ)≤timeBits N := by exact_mod_cast tp
  linarith only [bc,t,(Nat.cast_nonneg (timeBits N) : (0:ℝ)≤timeBits N)]

private theorem childUpper (N : ℕ) (tp : 1≤timeBits N) :
    (firstBits N:ℝ)≤(topBits N:ℝ)+6*timeBits N+1 := by
  let a := ((5001/10000:ℝ)*topBits N+(5099/10000:ℝ)*baseBits N+FifthWindowCase.interior*timeBits N)
  have iz : 0≤FifthWindowCase.interior := by norm_num [FifthWindowCase.interior]
  have az : 0≤a := by dsimp only [a];positivity
  have th : 1≤thetaTop N := by unfold thetaTop; split <;> norm_num
  have z := Nat.ceil_lt_add_one (div_nonneg az (zero_le_one.trans th))
  have cap := div_le_self az th
  have b := baseUpper N tp
  have I := mul_le_mul_of_nonneg_right (by norm_num [FifthWindowCase.interior] : FifthWindowCase.interior≤3) (Nat.cast_nonneg (timeBits N): (0:ℝ)≤timeBits N)
  change ((max (baseBits N) ⌈a/thetaTop N⌉₊:ℕ):ℝ)≤_
  rw [Nat.cast_max,max_le_iff]
  dsimp only [a] at cap
  constructor <;> linarith only [cap,z,b,I,(Nat.cast_nonneg (topBits N):(0:ℝ)≤topBits N),(Nat.cast_nonneg (timeBits N):(0:ℝ)≤timeBits N)]

private theorem logTwoLower : (1/2:ℝ)≤log 2 :=
  (show (1/2:ℝ)≤0.6931471803 by norm_num).trans log_two_gt_d9.le

private theorem logTwoUpper : log 2≤1 := by
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

private theorem degreeAndBox : ∀ᶠ N : ℕ in atTop,
    base N/2≤(mainDegree N:ℝ) ∧ (mainDegree N:ℝ)≤base N ∧ 1≤W N ∧
      W N/16≤log ((parentV N:ℝ)/2) ∧ log (childY N:ℝ)≤64*W N ∧
      (mainDegree N:ℝ)*log (parentV N:ℝ)≤2*log (N:ℝ) := by
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  have deg := (ActualFieldDegree.scale (by norm_num : 0<(83/100:ℝ))).1
  have degL := deg.eventually (lt_mem_nhds (by norm_num : (1/2:ℝ)<83/100))
  have degU := deg.eventually (gt_mem_nhds (by norm_num : (83/100:ℝ)<1))
  have mb := InputDegreeScale.secondBits.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2))
  filter_upwards [geometry,grows.eventually_ge_atTop 1000,degL,degU,mb,eventually_gt_atTop (0:ℕ)] with N geo grow dlo dhi bits np
  have d0 := zero_lt_one.trans_le geo.1
  have l0 := zero_lt_one.trans_le geo.2.1
  have a1 : 1≤base N := one_le_rpow geo.1 (by norm_num)
  have ap := zero_lt_one.trans_le a1
  have Hp : 0<H N := mul_pos ap l0
  have H1 : 1≤H N := one_le_mul_of_one_le_of_one_le a1 geo.2.1
  have ⟨wEq,nEq⟩ := work N d0 l0
  have wLo : base N≤W N := (le_mul_of_one_le_right ap.le H1).trans_eq wEq
  have Hw : H N≤W N := (le_mul_of_one_le_left Hp.le a1).trans_eq wEq
  have w1 := a1.trans wLo
  have dL : base N/2≤(mainDegree N:ℝ) := by
    change (1/2:ℝ)<(mainDegree N:ℝ)/base N at dlo
    have f := (lt_div_iff₀ ap).mp dlo
    linarith only [f]
  have dU : (mainDegree N:ℝ)≤base N := ((div_lt_one ap).mp dhi).le
  have dNat := (ActualFieldDegree.rounding (ActualFieldDegree.target (83/100) N)).2.1
  have tNat : 1≤timeBits N := Nat.mul_pos ((by decide : 0<3).trans_le dNat)
    (Nat.size_pos.mpr (Nat.size_pos.mpr np))
  have b := (div_lt_iff₀ l0).mp bits
  have bb := mul_le_mul_of_nonneg_left logTwoLower (Nat.cast_nonneg N.size.size : (0:ℝ)≤N.size.size)
  have tU : (timeBits N:ℝ)≤4*H N := by
    have size : (N.size.size:ℝ)≤4*lam N := by linarith only [b,bb]
    exact_mod_cast (show ((mainDegree N:ℕ):ℝ)*N.size.size≤4*(base N*lam N) by
      have prod := mul_le_mul dU size (Nat.cast_nonneg _) ap.le
      linarith only [prod])
  have lnSize : log (N:ℝ)≤N.size := (InputDegreeScale.disparity N np).1.trans
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left logTwoUpper (Nat.cast_nonneg N.size))
  have kU : (kTop N:ℝ)≤base N := (Nat.cast_le.mpr (topRounding N).2.1).trans dU
  have eL : W N≤2*(topBits N:ℝ)+9 := by
    have clock : (N.size:ℝ)≤2*(kTop N:ℝ)*((topBits N:ℝ)+2)+5 := by exact_mod_cast (topRounding N).2.2
    have cap := mul_le_mul_of_nonneg_left kU (show 0≤2*((topBits N:ℝ)+2) by positivity)
    apply le_of_mul_le_mul_left _ ap
    rw [nEq]
    nlinarith only [lnSize,clock,cap,a1]
  have boxL : (topBits N:ℝ)/2≤boxBits (topBits N) (baseBits N) := by
    have a : (5001:ℝ)*topBits N≤10000*(boxBits (topBits N) (baseBits N):ℝ) := by exact_mod_cast widthMargin (topBits N) (baseBits N)
    linarith only [a,(Nat.cast_nonneg (topBits N):(0:ℝ)≤topBits N)]
  have logV : log ((parentV N:ℝ)/2)=(boxBits (topBits N) (baseBits N):ℝ)*log 2-log 2 := by
    rw [log_div (by dsimp only [parentV];positivity) (by norm_num)]
    simp [parentV,log_pow]
  have vBound : W N/16≤log ((parentV N:ℝ)/2) := by
    have a := mul_le_mul_of_nonneg_right boxL (log_nonneg (by norm_num : (1:ℝ)≤2))
    have b := mul_le_mul_of_nonneg_left logTwoLower
      (div_nonneg (Nat.cast_nonneg (topBits N)) (by norm_num : (0:ℝ)≤2))
    have bigW : 40≤W N := (show (40:ℝ)≤1000 by norm_num).trans ((show 1000≤base N from grow).trans wLo)
    linarith only [logV,a,b,eL,logTwoUpper,bigW]
  have eU : (topBits N:ℝ)≤6*W N := by
    have e := (Nat.cast_le.mpr (topUpper N) : ((mainDegree N*topBits N:ℕ):ℝ)≤N.size)
    push_cast at e
    have d := mul_le_mul_of_nonneg_right dL (Nat.cast_nonneg (topBits N))
    have sz := IntegerInputScales.logSize np
    have extra : 1≤base N*W N := one_le_mul_of_one_le_of_one_le a1 w1
    rw [←nEq] at sz
    apply le_of_mul_le_mul_left _ (half_pos ap)
    nlinarith only [e,d,sz,extra]
  have yBound : log (childY N:ℝ)≤64*W N := by
    have e := childUpper N tNat
    have lg := mul_le_mul_of_nonneg_left logTwoUpper (Nat.cast_nonneg (firstBits N) : (0:ℝ)≤firstBits N)
    have id : log (childY N:ℝ)=(firstBits N:ℝ)*log 2 := by simp [childY,log_pow]
    linarith only [e,eU,tU,Hw,lg,id,w1]
  have bU : (baseBits N:ℝ)≤12*H N := by linarith only [baseUpper N tNat,tU]
  have wBig : 1000*H N≤W N := (mul_le_mul_of_nonneg_right (show 1000≤base N from grow) Hp.le).trans_eq wEq
  have inside : 4*baseBits N+4≤topBits N := by
    exact_mod_cast (show (4:ℝ)*baseBits N+4≤topBits N by linarith only [bU,wBig,eL,H1])
  have widthBits : boxBits (topBits N) (baseBits N)≤topBits N := by unfold boxBits;omega
  have widthLog : log (parentV N:ℝ)=(boxBits (topBits N) (baseBits N):ℝ)*log 2 := by simp [parentV,log_pow]
  have product : (mainDegree N:ℝ)*boxBits (topBits N) (baseBits N)≤N.size := by
    exact_mod_cast ((Nat.mul_le_mul_left (mainDegree N) widthBits).trans (topUpper N))
  have m := mul_le_mul_of_nonneg_right product (log_nonneg (by norm_num : (1:ℝ)≤2))
  have n1 : 1≤log (N:ℝ) := nEq ▸ one_le_mul_of_one_le_of_one_le a1 w1
  have high : (mainDegree N:ℝ)*log (parentV N:ℝ)≤2*log (N:ℝ) := by
    rw [widthLog]
    linarith only [m,(InputDegreeScale.disparity N np).2,logTwoUpper,n1]
  exact ⟨dL,dU,w1,vBound,yBound,high⟩

private theorem meshBound : ∀ᶠ N : ℕ in atTop, meshCost N≤W N := by
  have advance := Dtop.eventually (TiltedLimits.powers 100 (1/3) 1 (by norm_num))
  have logs := Dtop.eventually (TiltedLimits.polylog 1020 2 (by norm_num : (0:ℝ)<1/2))
  filter_upwards [geometry,degreeAndBox,advance,logs,Ltop.eventually_ge_atTop 2] with N geo box advance logs L2
  have d0 := zero_lt_one.trans_le geo.1
  let a := (D N)^(1/6:ℝ)
  have a1 : 1≤a := one_le_rpow geo.1 (by norm_num)
  have a0 := zero_le_one.trans a1
  have rb : R N≤a := rpow_le_rpow_of_exponent_le geo.1 (by norm_num)
  have d3 : (3:ℝ)≤mainDegree N := by exact_mod_cast (ActualFieldDegree.rounding _).2.1
  have logB : log (100*(mainDegree N:ℝ))≤L N := by
    change log _≤log (2*D N)
    apply log_le_log (by linarith only [d3])
    rw [rpow_one] at advance
    have h := mul_le_mul_of_nonneg_left box.2.1 (by norm_num : (0:ℝ)≤100)
    exact h.trans (advance.trans (by linarith only [d0]))
  have dLam := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans geo.2.1) geo.2.2.1 2) a0
  have lSq : L N≤(L N)^2 := le_self_pow₀ (by linarith only [L2]) (by decide : 2≠0)
  have p : 1≤(L N)^2 := (show 1≤L N by linarith only [L2]).trans lSq
  have m : meshCost N≤1020*(L N)^2*a := by
    change 1000*R N+log (100*(mainDegree N:ℝ))+2*a*(lam N)^2≤_
    nlinarith only [rb,logB,dLam,lSq,mul_le_mul_of_nonneg_left p a0,mul_le_mul_of_nonneg_left a1 (sq_nonneg (L N))]
  have logOrder : L N≤TiltedPrimeBand.L (D N) :=
    log_le_log (mul_pos (by norm_num) d0) (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ)≤8) d0.le)
  have lo := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [L2] : 0≤L N) logOrder 2)
    (by norm_num : (0:ℝ)≤1020)
  have q := mul_le_mul_of_nonneg_right (lo.trans logs) a0
  change 1020*(L N)^2*a≤(D N)^(1/2:ℝ)*a at q
  dsimp only [a] at q
  rw [←rpow_add d0,show (1/2:ℝ)+1/6=2/3 by norm_num] at q
  exact m.trans (q.trans (le_mul_of_one_le_right (rpow_nonneg d0.le _) geo.2.1))

private theorem rowOne {n : ℕ} (np : 0<n) (t : ℝ) : 1≤‖EvaluationPlane.row n t‖ := by
  let j : Fin n := ⟨0,np⟩
  have s := Finset.single_le_sum (f := fun i : Fin n => ‖EvaluationPlane.row n t i‖^2)
    (fun i _ => sq_nonneg ‖EvaluationPlane.row n t i‖) (Finset.mem_univ j)
  have one : ‖EvaluationPlane.row n t j‖^2=1 := by rw [EvaluationPlane.row_apply];simp [j]
  change ‖EvaluationPlane.row n t j‖^2≤∑ i : Fin n,‖EvaluationPlane.row n t i‖^2 at s
  rw [one] at s
  rw [PiLp.norm_eq_of_L2]
  simpa only [sqrt_one] using sqrt_le_sqrt s

private theorem outerSize (N q h b k : ℕ) (t : ℝ) (np : 0<N) (qp : 0<q) (hp : 0<h)
    (bp : 0<b) (kp : 0<k) (period : q*k≤2*childY N*(parentV N)^2) :
    0<outer N q h b t ∧ (mainDegree N-1:ℕ)*log (b:ℝ)-log (2*(childY N:ℝ))
      ≤log (outer N q h b t/((h*k:ℕ):ℝ)) := by
  have n1 : (1:ℝ)≤N.size := by exact_mod_cast Nat.size_pos.mpr np
  have dpos : 0<mainDegree N := (by decide : 0<3).trans_le (ActualFieldDegree.rounding _).2.1
  have y0 : 0<(childY N:ℝ) := by simp only [childY,Nat.cast_pow,Nat.cast_ofNat];positivity
  have qb : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have hb : 0<(h:ℝ) := Nat.cast_pos.mpr hp
  have bb : 0<(b:ℝ) := Nat.cast_pos.mpr bp
  have kb : 0<(k:ℝ) := Nat.cast_pos.mpr kp
  have rows := rowOne dpos t
  have lower : (parentV N:ℝ)^2≤sigma N := by
    rw [sigma,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
    exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (n := 10) n1)
  have V0 : 0<(parentV N:ℝ) := by simp only [parentV,Nat.cast_pow,Nat.cast_ofNat];positivity
  have σ0 : 0<(sigma N:ℝ) := (sq_pos_of_pos V0).trans_le lower
  let A := 8*(N.size:ℝ)^11*(sigma N:ℝ)*‖EvaluationPlane.row (mainDegree N) t‖
  have gain : (sigma N:ℝ)≤A := by
    have npow : 1≤(N.size:ℝ)^11 := one_le_pow₀ (n := 11) n1
    have a1 : 1≤8*(N.size:ℝ)^11 := one_le_mul_of_one_le_of_one_le (by norm_num) npow
    exact (le_mul_of_one_le_left σ0.le a1).trans
      (le_mul_of_one_le_right (mul_nonneg (by linarith only [a1]) σ0.le) rows)
  have A0 := σ0.trans_le gain
  have budget : (q:ℝ)*k≤(2*childY N)*((parentV N:ℝ)^2) := by exact_mod_cast period
  have fraction : 1/(2*(childY N:ℝ))≤A/((q:ℝ)*k) := by
    apply (div_le_div_iff₀ (mul_pos (by norm_num) y0) (mul_pos qb kb)).mpr
    rw [one_mul,mul_comm A]
    exact budget.trans (mul_le_mul_of_nonneg_left (lower.trans gain) (mul_nonneg (by norm_num) y0.le))
  have cancel : outer N q h b t/((h*k:ℕ):ℝ)=A/((q:ℝ)*k)*(b:ℝ)^(mainDegree N-1) := by
    dsimp only [outer,A]
    push_cast
    field_simp [qb.ne',hb.ne',kb.ne']
  have out0 : 0<outer N q h b t := by
    rw [show outer N q h b t=A*h*(b:ℝ)^(mainDegree N-1)/q by dsimp only [outer,A];ring]
    exact div_pos (mul_pos (mul_pos A0 hb) (pow_pos bb _)) qb
  refine ⟨out0,?_⟩
  have comp := mul_le_mul_of_nonneg_right fraction (pow_nonneg bb.le (mainDegree N-1))
  rw [←cancel,one_div,mul_comm,←div_eq_mul_inv] at comp
  have logs := log_le_log (div_pos (pow_pos bb _) (mul_pos (by norm_num) y0)) comp
  rw [log_div (pow_pos bb _).ne' (mul_pos (by norm_num) y0).ne',log_pow] at logs
  exact logs

def integerLength (l r : ℝ) : ℕ := ⌊l*(1+r)⌋₊-⌊l⌋₊

private theorem rounding {l r : ℝ} (lp : 0<l) (rp : 0<r) (large : 2≤r*l) :
    r*l/2≤(integerLength l r:ℝ) := by
  have order : l≤l*(1+r) := le_mul_of_one_le_right lp.le (by linarith only [rp])
  have e : ⌊l*(1+r)⌋₊=⌊l⌋₊+integerLength l r :=
    (Nat.add_sub_of_le (Nat.floor_mono order)).symm
  have upper := Nat.floor_le lp.le
  have lower := Nat.lt_floor_add_one (l*(1+r))
  rw [e,Nat.cast_add] at lower
  nlinarith only [upper,lower,large]

/-- Every retained real radial interval gives the claimed bound after
rounding both endpoints. The period can be the full determinant period
or the single-coordinate period by taking `k=1`. -/
theorem roundedWidths (C c : ℝ) (C0 : 0≤C) (cp : 0<c) : ∀ᶠ N : ℕ in atTop,
    ∀ (q h b k : ℕ) (t l r : ℝ), 0<q → 0<h → 0<k → (parentV N:ℝ)/2≤b →
    q*k≤2*childY N*(parentV N)^2 → outer N q h b t/(2*(childY N:ℝ)^C)≤l →
    exp (-(meshCost N))/4≤r →
    let len := integerLength l r
    0<len ∧ c*W N≤log ((len:ℝ)/((h*k:ℕ):ℝ)) ∧ c*W N≤log ((len:ℝ)/h) := by
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  let threshold := 16*(c+64*(C+1)+16)
  filter_upwards [degreeAndBox,meshBound,grows.eventually_ge_atTop (2*(threshold+2)),eventually_gt_atTop (0:ℕ)] with N box mesh big np
  obtain ⟨dL,_dU,w1,vlog,ylog,_upper⟩ := box
  intro q h b k t l r qp hp kp bStrip period radial meshLower len
  have widthPos : 0<(parentV N:ℝ)/2 := by simp only [parentV,Nat.cast_pow,Nat.cast_ofNat];positivity
  have br := widthPos.trans_le bStrip
  have bp := Nat.cast_pos.mp br
  have ⟨X0,Xlog⟩ := outerSize N q h b k t np qp hp bp kp period
  let X := outer N q h b t
  let m := h*k
  have mpos : 0<(m:ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hp kp)
  have m1 : (1:ℝ)≤m := by exact_mod_cast Nat.mul_pos hp kp
  have y0 : 0<(childY N:ℝ) := by simp only [childY,Nat.cast_pow,Nat.cast_ofNat];positivity
  have yC : 0<(childY N:ℝ)^C := rpow_pos_of_pos y0 C
  have lr : 0<l := (div_pos X0 (mul_pos (by norm_num) yC)).trans_le radial
  have rr : 0<r := (div_pos (exp_pos _) (by norm_num)).trans_le meshLower
  have logl := log_le_log (div_pos X0 (mul_pos (by norm_num) yC)) radial
  change log (X/(2*(childY N:ℝ)^C))≤log l at logl
  rw [log_div X0.ne' (mul_pos (by norm_num) yC).ne',log_mul (by norm_num) yC.ne',log_rpow y0] at logl
  have logr := log_le_log (div_pos (exp_pos _) (by norm_num : (0:ℝ)<4)) meshLower
  rw [log_div (exp_pos _).ne' (by norm_num),log_exp] at logr
  have log4 : log 4≤2 := by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [logTwoUpper]
  change _≤log (X/(m:ℝ)) at Xlog
  rw [log_div X0.ne' mpos.ne',log_mul (by norm_num) y0.ne',Nat.cast_sub (by
    exact (by decide : 1≤3).trans (ActualFieldDegree.rounding _).2.1)] at Xlog
  norm_num only [Nat.cast_one] at Xlog
  have d1 : (1:ℝ)≤mainDegree N := by
    have d3 : 3≤mainDegree N := (ActualFieldDegree.rounding _).2.1
    exact_mod_cast (by omega : 1≤mainDegree N)
  have bLog := vlog.trans (log_le_log widthPos bStrip)
  have gain := mul_le_mul_of_nonneg_left bLog (sub_nonneg.mpr d1)
  have pay := mul_le_mul_of_nonneg_left ylog (show 0≤C+1 by linarith only [C0])
  have time : threshold≤(mainDegree N:ℝ)-1 := by
    change 2*(threshold+2)≤base N at big
    linarith only [big,dL]
  have gainLarge := mul_le_mul_of_nonneg_right time (show 0≤W N/16 by linarith only [w1])
  have long : (c+8)*W N≤log (r*l/(m:ℝ)) := by
    rw [log_div (mul_pos rr lr).ne' mpos.ne',log_mul rr.ne' lr.ne']
    dsimp only [threshold] at gainLarge
    linarith only [logl,logr,log4,logTwoUpper,mesh,Xlog,gain,pay,gainLarge,w1]
  have margin : 2≤log (r*l/(m:ℝ)) := by
    have room := mul_le_mul_of_nonneg_left w1 (show 0≤c+8 by linarith only [cp])
    linarith only [long,room,cp]
  have value := (le_log_iff_exp_le (div_pos (mul_pos rr lr) mpos)).mp margin
  have minexp : (2:ℝ)≤exp 2 := by linarith only [add_one_le_exp (2:ℝ)]
  have realLen : 2≤r*l := (le_mul_of_one_le_right (by norm_num) m1).trans
    ((le_div_iff₀ mpos).mp (minexp.trans value))
  have rounded := rounding lr rr realLen
  have pl : 0<(len:ℝ) := (half_pos (mul_pos rr lr)).trans_le rounded
  have scaled := div_le_div_of_nonneg_right rounded mpos.le
  have logScaled := log_le_log (div_pos (half_pos (mul_pos rr lr)) mpos) scaled
  rw [show r*l/2/(m:ℝ)=(r*l/(m:ℝ))/2 by ring,log_div (div_pos (mul_pos rr lr) mpos).ne' (by norm_num)] at logScaled
  have full : c*W N≤log ((len:ℝ)/m) := by linarith only [long,logScaled,logTwoUpper,w1]
  have pOrd : (h:ℝ)≤m := by
    dsimp only [m]
    exact_mod_cast (by have hm := Nat.mul_le_mul_left h (show 1≤k from kp);simpa only [Nat.mul_one] using hm)
  have unit := log_le_log (div_pos pl mpos)
    (div_le_div_of_nonneg_left pl.le (Nat.cast_pos.mpr hp) pOrd)
  exact ⟨Nat.cast_pos.mp pl,full,full.trans unit⟩

private theorem unitProduct (N q : ℕ) (qy : q≤childY N) : q*1≤2*childY N*(parentV N)^2 := by
  have v1 : 1≤parentV N := by unfold parentV; exact Nat.one_le_pow _ _ (by decide)
  have a : childY N*1≤childY N*((parentV N)^2) := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ v1)
  rw [Nat.mul_one] at a
  have b := Nat.mul_le_mul_right ((parentV N)^2) (show childY N≤2*childY N by omega)
  simpa only [Nat.mul_one] using qy.trans (a.trans b)

/-- At a single point the physical period is `h`. This includes the
original fifth-source request `q=1`. -/
theorem unitWidth (C c : ℝ) (C0 : 0≤C) (cp : 0<c) : ∀ᶠ N : ℕ in atTop,
    ∀ (q h b : ℕ) (t l r : ℝ), 0<q → 0<h → (parentV N:ℝ)/2≤b → q≤childY N →
    outer N q h b t/(2*(childY N:ℝ)^C)≤l → exp (-(meshCost N))/4≤r →
    0< integerLength l r ∧ c*W N≤log ((integerLength l r:ℝ)/h) := by
  filter_upwards [roundedWidths C c C0 cp] with N HN
  intro q h b t l r qp hp strip qy radial mesh
  obtain ⟨lp,_,unit⟩ := HN q h b 1 t l r qp hp Nat.zero_lt_one strip (unitProduct N q qy) radial mesh
  exact ⟨lp,unit⟩

theorem determinantBound (N n : ℕ) (g : BinaryCoefficientLaw.Geometry)
    (root : CoefficientPhaseLattice.Root g n) (size : g.width=(parentV N:ℝ)) :
    root.q.natAbs*root.k.natAbs≤2*(parentV N)^2 := by
  have ident : ((root.q.natAbs*root.k.natAbs:ℕ):ℝ)=|(g.a:ℝ)*g.B-(g.A:ℝ)*g.b| := by
    rw [←Int.natAbs_mul,←root.detEq,Nat.cast_natAbs,Int.cast_abs]
    simp only [PairGeometry.det,Int.cast_sub,Int.cast_mul]
  have first := mul_le_mul g.ba g.bB (abs_nonneg _) g.wp.le
  have second := mul_le_mul g.bA g.bb (abs_nonneg _) g.wp.le
  have tri := abs_sub_le ((g.a:ℝ)*g.B) (0:ℝ) ((g.A:ℝ)*g.b)
  simp only [sub_zero,zero_sub,abs_neg,abs_mul] at tri
  have bd : ((root.q.natAbs*root.k.natAbs:ℕ):ℝ)≤2*(parentV N:ℝ)^2 := by
    rw [ident,←size]
    nlinarith only [tri,first,second]
  exact_mod_cast bd

private theorem absCast {u : ℤ} (up : 0<u) : (u.natAbs:ℝ)=(u:ℝ) := by
  rw [Nat.cast_natAbs,Int.cast_abs,abs_of_pos (Int.cast_pos.mpr up)]

/-- The period here is the actual integer from the rank-two coefficient
lattice. The lower half of the denominator strip is the only pointwise
size requirement. -/
theorem rootWidth (C c : ℝ) (C0 : 0≤C) (cp : 0<c) : ∀ᶠ N : ℕ in atTop,
    ∀ (g : BinaryCoefficientLaw.Geometry) (n : ℕ) (root : CoefficientPhaseLattice.Root g n)
      (h b : ℕ) (t l r : ℝ), g.width=(parentV N:ℝ) →
    0<h → (parentV N:ℝ)/2≤b → outer N root.q.natAbs h b t/(2*(childY N:ℝ)^C)≤l →
    exp (-(meshCost N))/4≤r →
    let len := integerLength l r
    0<len ∧ c*W N≤log ((len:ℝ)/((h*root.k.natAbs:ℕ):ℝ)) ∧ c*W N≤log ((len:ℝ)/h) := by
  filter_upwards [roundedWidths C c C0 cp] with N HN
  intro g n root h b t l r size hp strip radial step len
  have qp := Int.natAbs_pos.mpr root.qpos.ne'
  have kp := Int.natAbs_pos.mpr (CoefficientPhaseLattice.kNonzero g n root)
  have y1 : 1≤childY N := by unfold childY; exact Nat.one_le_pow _ _ (by decide)
  have bnd := determinantBound N n g root size
  have room := Nat.mul_le_mul_right ((parentV N)^2) (Nat.mul_le_mul_left 2 y1)
  have bnd' : root.q.natAbs*root.k.natAbs≤2*childY N*(parentV N)^2 :=
    bnd.trans (by simpa only [Nat.mul_one] using room)
  exact HN root.q.natAbs h b root.k.natAbs t l r qp hp kp strip bnd' radial step

/-- Identity between the outer radius used above and the original
Gaussian coordinate, with no change to the sampler or `h*k` period. -/
theorem leftAxisRadius (N n : ℕ) (g : BinaryCoefficientLaw.Geometry)
    (root : CoefficientPhaseLattice.Root g n) (a : PhysicalCoefficientGrid.Input g n root)
    (j : Fin root.k.natAbs) (degree : n+2=mainDegree N) (draw : g.σ=(sigma N:ℝ)) :
    let axis := PhysicalCoefficientGrid.X g n root a j
    outer N root.q.natAbs a.h.natAbs g.b.natAbs ((g.a:ℝ)/g.b)=8*(N.size:ℝ)^11*axis.width ∧
    axis.step=((a.h.natAbs*root.k.natAbs:ℕ):ℝ) := by
  intro axis
  have pow : mainDegree N-1=n+1 := by omega
  constructor
  · dsimp only [outer,axis,PhysicalCoefficientGrid.X,PhysicalCoefficientGrid.axis,PhysicalCoefficientGrid.width]
    rw [pow,←degree,absCast root.qpos,absCast a.hpos,absCast a.bpos,draw]
    ring
  · dsimp only [axis,PhysicalCoefficientGrid.X,PhysicalCoefficientGrid.axis]
    rw [Nat.cast_mul,absCast a.hpos]

private theorem floorLength {l r : ℝ} (lp : 0<l) (rp : 0<r) :
    r*l-1≤(integerLength l r:ℝ) ∧ (integerLength l r:ℝ)≤r*l+1 := by
  have order : l≤l*(1+r) := le_mul_of_one_le_right lp.le (by linarith only [rp])
  have e : ⌊l*(1+r)⌋₊=⌊l⌋₊+integerLength l r :=
    (Nat.add_sub_of_le (Nat.floor_mono order)).symm
  have loUpper := Nat.floor_le lp.le
  have loLower := Nat.lt_floor_add_one l
  have hiUpper := Nat.floor_le (lp.le.trans order)
  have hiLower := Nat.lt_floor_add_one (l*(1+r))
  rw [e,Nat.cast_add] at hiUpper hiLower
  constructor <;> nlinarith only [loUpper,loLower,hiUpper,hiLower]

/-- The exact relative width after flooring the endpoints of an equal
logarithmic cell. The real step is between one third of the target and
the target itself. -/
theorem relativeEndpoints {l r η : ℝ} (lp : 0<l) (η0 : 0<η) (η1 : η≤1)
    (small : η/3≤r) (big : r≤η) (long : 4≤r*l) :
    let x := ⌊l⌋₊
    let len := integerLength l r
    0<x ∧ η/4≤(len:ℝ)/x ∧ (len:ℝ)/x≤2*η := by
  intro x len
  have rp : 0<r := (div_pos η0 (by norm_num)).trans_le small
  have lo := Nat.floor_le lp.le
  have hi := Nat.lt_floor_add_one l
  have l4 : 4≤l := long.trans (mul_le_of_le_one_left lp.le (big.trans η1))
  have xp : 0<(x:ℝ) := by change l<(x:ℝ)+1 at hi;linarith only [hi,l4]
  have ⟨leLow,leHigh⟩ := floorLength lp rp
  have scaledLo := mul_le_mul_of_nonneg_right small (Nat.cast_nonneg x)
  have shrink := mul_le_mul_of_nonneg_left lo rp.le
  have scaledHi := mul_le_mul_of_nonneg_right big lp.le
  have divHi : 3*l/4≤x := by change l<(x:ℝ)+1 at hi;linarith only [hi,l4]
  have compHi := mul_le_mul_of_nonneg_left divHi rp.le
  have capHi := mul_le_mul_of_nonneg_right big (Nat.cast_nonneg x)
  refine ⟨Nat.cast_pos.mp xp,(le_div_iff₀ xp).mpr ?_,(div_le_iff₀ xp).mpr ?_⟩
  · change _≤(len:ℝ) at leLow
    nlinarith only [scaledLo,shrink,long,leLow]
  · change (len:ℝ)≤_ at leHigh
    nlinarith only [long,leHigh,compHi,capHi,scaledHi]

def steps (A η : ℝ) : ℕ := ⌈A/log (1+η)⌉₊
def relativeStep (A η : ℝ) : ℝ := exp (A/(steps A η:ℝ))-1

/-- Splitting the retained logarithmic range into equal steps avoids a
short final interval. -/
theorem equalSteps {A η : ℝ} (η0 : 0<η) (η1 : η≤1) (room : log (1+η)≤A) :
    0<steps A η ∧ η/3≤relativeStep A η ∧ relativeStep A η≤η := by
  let a := log (1+η)
  let J := steps A η
  have ap : 0<a := log_pos (by linarith only [η0])
  have q : 1≤A/a := (le_div_iff₀ ap).mpr (by simpa only [one_mul] using room)
  have jLo : A/a≤(J:ℝ) := Nat.le_ceil _
  have jHi : (J:ℝ)<A/a+1 := Nat.ceil_lt_add_one (zero_le_one.trans q)
  have jp : 0<(J:ℝ) := zero_lt_one.trans_le (q.trans jLo)
  have j2 : (J:ℝ)≤2*(A/a) := by linarith only [q,jHi]
  have u : A/(J:ℝ)≤a := (div_le_iff₀ jp).mpr (by have price := (div_le_iff₀ ap).mp jLo;simpa only [mul_comm] using price)
  have v : a/2≤A/(J:ℝ) := by
    have q := mul_le_mul_of_nonneg_right j2 (half_pos ap).le
    have Aeq : 2*(A/a)*(a/2)=A := by field_simp [ap.ne']
    rw [Aeq] at q
    exact (le_div_iff₀ jp).mpr (by simpa only [mul_comm] using q)
  have p : 0<1+η/3 := by linarith only [η0]
  have square : (1+η/3)^2≤1+η := by
    nlinarith only [η0,mul_le_mul_of_nonneg_right η1 η0.le]
  have lsq := log_le_log (pow_pos p 2) square
  rw [log_pow] at lsq
  norm_num only [Nat.cast_ofNat] at lsq
  have sLo : log (1+η/3)≤A/(J:ℝ) := by change _≤a at lsq;linarith only [lsq,v]
  have gLo := (log_le_iff_le_exp p).mp sLo
  have gHi := exp_le_exp.mpr u
  change exp (A/(J:ℝ))≤exp (log (1+η)) at gHi
  rw [exp_log (by linarith only [η0] : 0<1+η)] at gHi
  refine ⟨Nat.cast_pos.mp jp,?_,?_⟩ <;> change _≤_ <;> dsimp only [relativeStep] <;> linarith only [gLo,gHi]

private theorem radialHeight (C : ℝ) (C0 : 0≤C) : ∀ᶠ N : ℕ in atTop,
    ∀ (q h b k : ℕ) (t l : ℝ), 0<q → 0<h → 0<k → (parentV N:ℝ)/2≤b →
    q*k≤2*childY N*(parentV N)^2 → outer N q h b t/(2*(childY N:ℝ)^C)≤l →
    log (N:ℝ)/64≤log (⌊l⌋₊:ℝ) := by
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  let A := 64*(64*(C+1)+8)
  filter_upwards [geometry,degreeAndBox,grows.eventually_ge_atTop A,eventually_gt_atTop (0:ℕ)] with N geo box great np
  obtain ⟨degree,_dU,w1,vlog,ylog,_upper⟩ := box
  intro q h b k t l qp hp kp strip bound radial
  have d0 := zero_lt_one.trans_le geo.1
  have l0 := zero_lt_one.trans_le geo.2.1
  have id := (work N d0 l0).2
  have vb : 0<(parentV N:ℝ)/2 := by simp only [parentV,Nat.cast_pow,Nat.cast_ofNat];positivity
  have bp := Nat.cast_pos.mp (vb.trans_le strip)
  have ⟨X0,Xlog⟩ := outerSize N q h b k t np qp hp bp kp bound
  have m0 : 0<((h*k:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hp kp)
  have m1 : (1:ℝ)≤(h*k:ℕ) := by exact_mod_cast Nat.mul_pos hp kp
  have logm := log_nonneg m1
  have y0 : 0<(childY N:ℝ) := by simp only [childY,Nat.cast_pow,Nat.cast_ofNat];positivity
  have yC : 0<(childY N:ℝ)^C := rpow_pos_of_pos y0 C
  have lr : 0<l := (div_pos X0 (mul_pos (by norm_num) yC)).trans_le radial
  have logl := log_le_log (div_pos X0 (mul_pos (by norm_num) yC)) radial
  rw [log_div X0.ne' (mul_pos (by norm_num) yC).ne',log_mul (by norm_num) yC.ne',log_rpow y0] at logl
  have dNat : 3≤mainDegree N := (ActualFieldDegree.rounding _).2.1
  rw [log_div X0.ne' m0.ne',log_mul (by norm_num) y0.ne',Nat.cast_sub (by omega : 1≤mainDegree N)] at Xlog
  norm_num only [Nat.cast_one] at Xlog
  have d1 : (1:ℝ)≤mainDegree N := by exact_mod_cast (by omega : 1≤mainDegree N)
  have bLog := vlog.trans (log_le_log vb strip)
  have gain := mul_le_mul_of_nonneg_left bLog (sub_nonneg.mpr d1)
  have cost := mul_le_mul_of_nonneg_left ylog (show 0≤C+1 by linarith only [C0])
  have dW := mul_le_mul_of_nonneg_right degree (show 0≤W N/16 by linarith only [w1])
  change A≤base N at great
  have reserve := mul_le_mul_of_nonneg_right great (show 0≤W N/64 by linarith only [w1])
  dsimp only [A] at reserve
  have due : log (N:ℝ)/64+2≤log l := by
    rw [←id]
    linarith only [logl,Xlog,logm,logTwoUpper,gain,cost,dW,reserve,w1]
  have logN := (log_nonneg (by exact_mod_cast np : (1:ℝ)≤N))
  have l2 : 2≤l := (log_le_log_iff (by norm_num : (0:ℝ)<2) lr).mp (by linarith only [due,logN,logTwoUpper])
  have lfloor : l/2≤(⌊l⌋₊:ℝ) := by linarith only [Nat.lt_floor_add_one l,l2]
  have res := log_le_log (half_pos lr) lfloor
  rw [log_div lr.ne' (by norm_num)] at res
  linarith only [res,due,logTwoUpper]

private theorem rowUpper {n : ℕ} (np : 0<n) {t : ℝ} (t0 : 0≤t) (t1 : t≤1) :
    ‖EvaluationPlane.row n t‖≤n := by
  have point (i : Fin n) : ‖EvaluationPlane.row n t i‖^2≤(1:ℝ) := by
    rw [EvaluationPlane.row_apply,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg t0 _)]
    exact pow_le_one₀ (n := 2) (pow_nonneg t0 _) (pow_le_one₀ (n := _) t0 t1)
  have s : (∑ i : Fin n,‖EvaluationPlane.row n t i‖^2)≤(n:ℝ) := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using
      Finset.sum_le_sum (s:=Finset.univ) (fun i _ => point i)
  rw [PiLp.norm_eq_of_L2]
  have n1 : (1:ℝ)≤n := by exact_mod_cast np
  exact (sqrt_le_sqrt s).trans ((sqrt_le_left (zero_le_one.trans n1)).mpr
    (le_self_pow₀ n1 (by decide : (2:ℕ)≠0)))

private theorem logOverhead : ∀ᶠ N : ℕ in atTop,
    log 8+21*log (N.size:ℝ)+log (mainDegree N:ℝ)≤log (N:ℝ) := by
  filter_upwards [geometry,degreeAndBox,lamTop.eventually_ge_atTop 100,
    eventually_gt_atTop (1:ℕ)] with N geo box large bigN
  have np : 0<N := by omega
  have d0 := zero_lt_one.trans_le geo.1
  have l0 := zero_lt_one.trans_le geo.2.1
  have xp : 0<log (N:ℝ) := by
    have nz : (1:ℝ)<N := by exact_mod_cast (by omega : 1<N)
    exact log_pos nz
  have ln := (work N d0 l0).2
  have re := exp_log xp
  change exp (lam N)=log (N:ℝ) at re
  have lower := Real.pow_div_factorial_le_exp (lam N) l0.le 2
  norm_num [Nat.factorial] at lower
  rw [re] at lower
  have price := mul_le_mul_of_nonneg_right large l0.le
  have x1 : 1≤log (N:ℝ) := by nlinarith only [lower,price,large]
  have logn := log_le_log (Nat.cast_pos.mpr (Nat.size_pos.mpr np))
    (show (N.size:ℝ)≤3*log (N:ℝ) by linarith only [IntegerInputScales.logSize np,x1])
  rw [log_mul (by norm_num) xp.ne'] at logn
  have deg0 : 0<(mainDegree N:ℝ) := Nat.cast_pos.mpr ((by decide : 0<3).trans_le (ActualFieldDegree.rounding _).2.1)
  have b0 : 0≤base N := rpow_nonneg d0.le _
  have dU : (mainDegree N:ℝ)≤N.size := box.2.1.trans
    ((le_mul_of_one_le_right b0 box.2.2.1).trans (ln.le.trans ((InputDegreeScale.disparity N np).1.trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left logTwoUpper (Nat.cast_nonneg N.size)))))
  have lgd := log_le_log deg0 dU
  have l3 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
  have l8 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)
  change log (N.size:ℝ)≤log 3+lam N at logn
  linarith only [lower,price,large,logn,lgd,l3,l8]

/-- Upper physical height, using the unreduced bound on the rational
height. The printed numerator strip gives the stronger bound `h ≤ M_f V/4`.
The integer `M_f` is at most the real `d`th root of `N`. -/
theorem upperHeight : ∀ᶠ N : ℕ in atTop,
    ∀ (q h b : ℕ) (t : ℝ), 0<q → 0<h → 0<b → b≤parentV N → 0≤t → t≤1 →
    (h:ℝ)≤(N:ℝ)^(1/(mainDegree N:ℝ))*(parentV N:ℝ) →
    h≤N ∧ log (outer N q h b t)≤4*log (N:ℝ) := by
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  filter_upwards [degreeAndBox,logOverhead,grows.eventually_ge_atTop 16,eventually_gt_atTop (0:ℕ)] with N box head big np
  obtain ⟨dL,_dU,_w1,_vlo,_yhi,vUpper⟩ := box
  intro q h b t qp hp bp strip t0 t1 hStrip
  let d := (mainDegree N:ℝ)
  let V := (parentV N:ℝ)
  have d8 : 8≤d := by change 16≤base N at big;linarith only [big,dL]
  have dNat : 1≤mainDegree N := (by decide : 1≤3).trans (ActualFieldDegree.rounding _).2.1
  have nr : 0<(N.size:ℝ) := Nat.cast_pos.mpr (Nat.size_pos.mpr np)
  have Np : 0<(N:ℝ) := Nat.cast_pos.mpr np
  have nq := log_nonneg (by exact_mod_cast qp : (1:ℝ)≤q)
  have logN := log_nonneg (by exact_mod_cast np : (1:ℝ)≤N)
  have vp : 0<V := by dsimp only [V,parentV];simp only [Nat.cast_pow,Nat.cast_ofNat];positivity
  have nPow : 0<(N:ℝ)^(1/d) := rpow_pos_of_pos Np _
  have hr : 0<(h:ℝ) := Nat.cast_pos.mpr hp
  have hb := log_le_log hr hStrip
  change log (h:ℝ)≤log ((N:ℝ)^(1/d)*V) at hb
  rw [log_mul nPow.ne' vp.ne',log_rpow Np] at hb
  have e8 : log (N:ℝ)/d≤log (N:ℝ)/8 := div_le_div_of_nonneg_left logN (by norm_num) d8
  rw [one_div_mul_eq_div] at hb
  have V1 : 1≤V := by
    rw [show V=(parentV N:ℝ) from rfl,parentV,Nat.cast_pow,Nat.cast_ofNat]
    exact one_le_pow₀ (n := _) (by norm_num)
  have v8 : log V≤log (N:ℝ)/4 := by
    have p := mul_le_mul_of_nonneg_right d8 (log_nonneg V1)
    change d*log V≤2*log (N:ℝ) at vUpper
    linarith only [p,vUpper]
  have hN : h≤N := by
    have price : log (h:ℝ)≤log (N:ℝ) := by linarith only [hb,e8,v8,logN]
    exact_mod_cast ((log_le_log_iff hr Np).mp price)
  let row := ‖EvaluationPlane.row (mainDegree N) t‖
  have rowp : 0<row := zero_lt_one.trans_le (rowOne dNat t)
  have rowLog : log row≤log d := log_le_log rowp (rowUpper dNat t0 t1)
  have b0 : 0<(b:ℝ) := Nat.cast_pos.mpr bp
  have bLog : log (b:ℝ)≤log V := log_le_log b0 (Nat.cast_le.mpr strip)
  have power := mul_le_mul_of_nonneg_left bLog (sub_nonneg.mpr (show 1≤d by linarith only [d8]))
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have v2 := pow_pos vp 2
  have np10 := pow_pos nr 10
  have np11 := pow_pos nr 11
  have bp' := pow_pos b0 (mainDegree N-1)
  have a1 := mul_pos (by norm_num : (0:ℝ)<8) np11
  have a2 := mul_pos a1 (mul_pos v2 np10)
  have a3 := mul_pos a2 hr
  have a4 := mul_pos a3 bp'
  have identity : log (outer N q h b t)=log 8+21*log (N.size:ℝ)+2*log V+log (h:ℝ)+
      (d-1)*log (b:ℝ)+log row-log (q:ℝ) := by
    change log (8*(N.size:ℝ)^11*(sigma N:ℝ)*h*(b:ℝ)^(mainDegree N-1)*row/q)=_
    rw [sigma,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
    change log (8*(N.size:ℝ)^11*(V^2*(N.size:ℝ)^10)*h*(b:ℝ)^(mainDegree N-1)*row/q)=_
    rw [log_div (mul_pos a4 rowp).ne' q0.ne',log_mul a4.ne' rowp.ne',log_mul a3.ne' bp'.ne',
      log_mul a2.ne' hr.ne',log_mul a1.ne' (mul_pos v2 np10).ne',log_mul (by norm_num) np11.ne',
      log_mul v2.ne' np10.ne']
    simp only [log_pow,Nat.cast_sub dNat,Nat.cast_one,Nat.cast_ofNat]
    change _=log 8+21*log (N.size:ℝ)+2*log V+log (h:ℝ)+((mainDegree N:ℝ)-1)*log b+log row-log q
    ring
  change log 8+21*log (N.size:ℝ)+log d≤log (N:ℝ) at head
  change d*log V≤2*log (N:ℝ) at vUpper
  refine ⟨hN,?_⟩
  linarith only [identity,head,vUpper,hb,e8,v8,logN,nq,rowLog,power]

theorem fieldHeightGuard (N M h : ℕ) (rootBound : (M:ℝ)≤(N:ℝ)^(1/(mainDegree N:ℝ)))
    (strip : h≤M*parentV N) : (h:ℝ)≤(N:ℝ)^(1/(mainDegree N:ℝ))*(parentV N:ℝ) :=
  (show (h:ℝ)≤(M:ℝ)*(parentV N:ℝ) by exact_mod_cast strip).trans
    (mul_le_mul_of_nonneg_right rootBound (Nat.cast_nonneg (parentV N)))

def fieldM (N : ℕ) : ℕ := ⌊(N:ℝ)^(1/(mainDegree N:ℝ))⌋₊

theorem fieldStrip (N h : ℕ) (strip : h≤fieldM N*parentV N) :
    (h:ℝ)≤(N:ℝ)^(1/(mainDegree N:ℝ))*(parentV N:ℝ) :=
  fieldHeightGuard N (fieldM N) h (Nat.floor_le (rpow_nonneg (Nat.cast_nonneg N) _)) strip

private theorem meshNonneg {N : ℕ} (d1 : 1≤D N) : 0≤meshCost N := by
  have d3 : (3:ℝ)≤mainDegree N := by exact_mod_cast (ActualFieldDegree.rounding _).2.1
  have A : 0≤log (100*(mainDegree N:ℝ)) := log_nonneg (by linarith only [d3])
  have B := rpow_nonneg (zero_le_one.trans d1) (13/100:ℝ)
  have C := rpow_nonneg (zero_le_one.trans d1) (1/6:ℝ)
  dsimp only [meshCost,R]
  nlinarith only [A,B,mul_nonneg C (sq_nonneg (lam N))]

/-- For an equal logarithmic partition the last real boundary is precisely
the lower radial cutoff. Every preceding cell has its lower boundary
above that cutoff. -/
theorem equalBoundary {X y C η : ℝ} (X0 : 0≤X) (yp : 0<y) (η0 : 0<η) (η1 : η≤1)
    (room : log (1+η)≤C*log y) :
    let A := C*log y
    let r := relativeStep A η
    let J := steps A η
    PhysicalGeometricCells.level X r J=X/y^C ∧
    ∀ i : ℕ, i<J → X/y^C≤PhysicalGeometricCells.level X r (i+1) := by
  intro A r J
  have ⟨jp,rlow,_rh⟩ := equalSteps η0 η1 room
  have jp' : 0<(J:ℝ) := Nat.cast_pos.mpr jp
  have eq : 1+r=exp (A/(J:ℝ)) := by dsimp only [r,relativeStep,J];ring
  have pow : (1+r)^J=y^C := by
    rw [eq,←exp_nat_mul,show (J:ℝ)*(A/(J:ℝ))=A by field_simp [jp'.ne'],rpow_def_of_pos yp]
    dsimp only [A];rw [mul_comm]
  have endpoint : PhysicalGeometricCells.level X r J=X/y^C := by rw [PhysicalGeometricCells.level,pow]
  have rp : 0<r := (div_pos η0 (by norm_num)).trans_le rlow
  exact ⟨endpoint,fun i hi => endpoint.ge.trans (PhysicalGeometricCells.down X0 rp (Nat.succ_le_of_lt hi))⟩

/-- The integer endpoints and both physical periods satisfy the ordinary
shortened-descent interface on the fifth source. -/
theorem fittedCells (C c : ℝ) (C0 : 0≤C) (cp : 0<c) : ∀ᶠ N : ℕ in atTop,
    ∀ (q h b k : ℕ) (t l r : ℝ), 0<q → 0<h → 0<k → (parentV N:ℝ)/2≤b → b≤parentV N →
    q*k≤2*childY N*(parentV N)^2 → 0≤t → t≤1 →
    (h:ℝ)≤(N:ℝ)^(1/(mainDegree N:ℝ))*(parentV N:ℝ) →
    outer N q h b t/(2*(childY N:ℝ)^C)≤l → l≤outer N q h b t →
    let η := exp (-(meshCost N))
    η/3≤r → r≤η →
    let x := ⌊l⌋₊
    let len := integerLength l r
    0<x ∧ 0<len ∧ log (N:ℝ)/64≤log (x:ℝ) ∧ log (x:ℝ)≤4*log (N:ℝ) ∧
    η/4≤(len:ℝ)/x ∧ (len:ℝ)/x≤2*η ∧ h≤N ∧
      c*W N≤log ((len:ℝ)/((h*k:ℕ):ℝ)) ∧ c*W N≤log ((len:ℝ)/h) := by
  filter_upwards [geometry,degreeAndBox,radialHeight C C0,upperHeight,
    roundedWidths C (c+4) C0 (by linarith only [cp]),eventually_gt_atTop (0:ℕ)] with N geo box bottom top width np
  intro q h b k t l r qp hp kp strip bU bound t0 t1 hU lo hi η small big x len
  have b0 : 0<(parentV N:ℝ)/2 := by simp only [parentV,Nat.cast_pow,Nat.cast_ofNat];positivity
  have bp := Nat.cast_pos.mp (b0.trans_le strip)
  have η0 : 0<η := exp_pos _
  have η1 : η≤1 := exp_le_one_iff.mpr (neg_nonpos.mpr (meshNonneg geo.1))
  have rp : 0<r := (div_pos η0 (by norm_num)).trans_le small
  have ⟨X0,_⟩ := outerSize N q h b k t np qp hp bp kp bound
  have yp : 0<(childY N:ℝ) := by simp only [childY,Nat.cast_pow,Nat.cast_ofNat];positivity
  have lp : 0<l := (div_pos X0 (mul_pos (by norm_num) (rpow_pos_of_pos yp C))).trans_le lo
  have meshLower : η/4≤r := by linarith only [small,η0]
  obtain ⟨lenp,full,unit⟩ := width q h b k t l r qp hp kp strip bound lo meshLower
  have mp : 0<((h*k:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hp kp)
  have m1 : (1:ℝ)≤(h*k:ℕ) := by exact_mod_cast Nat.mul_pos hp kp
  have lenrp : 0<(len:ℝ) := Nat.cast_pos.mpr lenp
  have W1 := box.2.2.1
  have rise := mul_le_mul_of_nonneg_left W1 (show 0≤c+4 by linarith only [cp])
  have scale4 : 4≤log ((len:ℝ)/((h*k:ℕ):ℝ)) := by linarith only [full,rise,cp]
  have exp4 := (le_log_iff_exp_le (div_pos lenrp mp)).mp scale4
  have five : (5:ℝ)≤exp 4 := by linarith only [add_one_le_exp (4:ℝ)]
  have llong : (5:ℝ)≤len := (le_mul_of_one_le_right (by norm_num) m1).trans ((le_div_iff₀ mp).mp (five.trans exp4))
  have realWide : (4:ℝ)≤r*l := by have u := (floorLength lp rp).2;linarith only [u,llong]
  obtain ⟨xp,meshLo,meshHi⟩ := relativeEndpoints lp η0 η1 small big realWide
  have low := bottom q h b k t l qp hp kp strip bound lo
  obtain ⟨hN,hX⟩ := top q h b t qp hp bp bU t0 t1 hU
  have xX : (x:ℝ)≤outer N q h b t := (Nat.floor_le lp.le).trans hi
  have high := (log_le_log (Nat.cast_pos.mpr xp) xX).trans hX
  have room := mul_nonneg (by norm_num : (0:ℝ)≤4) (zero_le_one.trans W1)
  exact ⟨xp,lenp,low,high,meshLo,meshHi,hN,by linarith only [full,room],by linarith only [unit,room]⟩

private theorem partitionRoom (C : ℝ) (Cp : 0<C) : ∀ᶠ N : ℕ in atTop,
    let η := exp (-(meshCost N))
    0<η ∧ η≤1 ∧ log (1+η)≤C*log (childY N:ℝ) := by
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  filter_upwards [geometry,childGrowth,grows.eventually_ge_atTop (32/C+9)] with N geo child enough
  intro η
  have η0 : 0<η := exp_pos _
  have η1 : η≤1 := exp_le_one_iff.mpr (neg_nonpos.mpr (meshNonneg geo.1))
  have lo : 1≤H N := one_le_mul_of_one_le_of_one_le (one_le_rpow geo.1 (by norm_num)) geo.2.1
  have ba0 : 0≤base N := rpow_nonneg (zero_le_one.trans geo.1) _
  have basePay := le_mul_of_one_le_right ba0 lo
  change base N*H N≤16*(firstBits N:ℝ)+9 at child
  change 32/C+9≤base N at enough
  have due : 32/C≤16*(firstBits N:ℝ) := by linarith only [child,enough,basePay]
  have a := (div_le_iff₀ Cp).mp due
  have b := mul_le_mul_of_nonneg_left logTwoLower (Nat.cast_nonneg (firstBits N) : (0:ℝ)≤firstBits N)
  have c := mul_le_mul_of_nonneg_left b Cp.le
  have eq : log (childY N:ℝ)=(firstBits N:ℝ)*log 2 := by simp [childY,log_pow]
  have pay : 1≤C*log (childY N:ℝ) := by rw [eq];linarith only [a,c]
  have short := log_le_sub_one_of_pos (by linarith only [η0] : 0<1+η)
  exact ⟨η0,η1,by linarith only [η1,short,pay]⟩

/-- The original ordinary fifth-source request has `q=k=1`. This uses
each integer cell of the equal logarithmic partition of its actual
Gaussian radial range. -/
theorem originalCells (C c : ℝ) (Cp : 0<C) (cp : 0<c) : ∀ᶠ N : ℕ in atTop,
    ∀ (h b : ℕ) (t : ℝ), 0<h → (parentV N:ℝ)/2≤b → b≤parentV N → 0≤t → t≤1 →
    h≤fieldM N*parentV N →
    let η := exp (-(meshCost N))
    let A := C*log (childY N:ℝ)
    let X := outer N 1 h b t
    ∀ i : ℕ, i<steps A η →
    let r := relativeStep A η
    let x := PhysicalGeometricCells.node X r (i+1)
    let len := PhysicalGeometricCells.length X r i
    0<x ∧ 0<len ∧ log (N:ℝ)/64≤log (x:ℝ) ∧ log (x:ℝ)≤4*log (N:ℝ) ∧
      η/4≤(len:ℝ)/x ∧ (len:ℝ)/x≤2*η ∧ h≤N ∧ c*W N≤log ((len:ℝ)/h) := by
  filter_upwards [fittedCells C c Cp.le cp,partitionRoom C Cp,eventually_gt_atTop (0:ℕ)] with N fitted size np
  intro h b t hp strip bU t0 t1 rational η A X i ii r x len
  obtain ⟨η0,η1,room⟩ := size
  obtain ⟨_,rlo,rhi⟩ := equalSteps η0 η1 room
  have rp : 0<r := (div_pos η0 (by norm_num)).trans_le rlo
  have y1 : 1≤childY N := by unfold childY; exact Nat.one_le_pow _ _ (by decide)
  have vp : 0<(parentV N:ℝ)/2 := by simp only [parentV,Nat.cast_pow,Nat.cast_ofNat];positivity
  have bp := Nat.cast_pos.mp (vp.trans_le strip)
  have bound := unitProduct N 1 y1
  have Xp := (outerSize N 1 h b 1 t np Nat.zero_lt_one hp bp Nat.zero_lt_one bound).1
  have yp : 0<(childY N:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_one.trans_le y1)
  let l := PhysicalGeometricCells.level X r (i+1)
  have hi := PhysicalGeometricCells.down Xp.le rp (Nat.zero_le (i+1))
  have up : l≤X := by simpa only [l,X,PhysicalGeometricCells.level,pow_zero,div_one] using hi
  have low := (equalBoundary Xp.le yp η0 η1 room).2 i ii
  have lowHalf : X/(2*(childY N:ℝ)^C)≤l := by
    have p := div_le_div_of_nonneg_left Xp.le (rpow_pos_of_pos yp C)
      (le_mul_of_one_le_left (rpow_nonneg yp.le C) (by norm_num : (1:ℝ)≤2))
    exact p.trans low
  have id : len=integerLength l r := by
    have hi := PhysicalGeometricCells.edge (X:=X) rp i
    change PhysicalGeometricCells.length X r i=integerLength l r
    dsimp only [PhysicalGeometricCells.length,PhysicalGeometricCells.node,integerLength,l]
    rw [hi,mul_comm (1+r)]
  obtain ⟨xp,lenp,lo,hi,meshLo,meshHi,hN,_,mesh⟩ := fitted 1 h b 1 t l r Nat.zero_lt_one hp
    Nat.zero_lt_one strip bU bound t0 t1 (fieldStrip N h rational) lowHalf up rlo rhi
  rw [id]
  exact ⟨xp,lenp,lo,hi,meshLo,meshHi,hN,mesh⟩

/-- Size checks for the nonprincipal progression estimate at the actual
fifth-window integer endpoint and full determinant period. -/
theorem phaseSizes : ∀ᶠ N : ℕ in atTop,
    ∀ (q h k x len : ℕ), 0<q → 0<h → 0<k → 0<x → 0<len →
    q*k≤2*childY N*(parentV N)^2 → (h:ℝ)≤(N:ℝ)^(1/(mainDegree N:ℝ))*(parentV N:ℝ) →
    log (N:ℝ)/64≤log (x:ℝ) → exp (-(meshCost N))/4≤(len:ℝ)/x →
    (len:ℝ)/x≤2*exp (-(meshCost N)) →
    ((h*k:ℕ):ℝ)≤(x:ℝ)^(1/8:ℝ) ∧ (x:ℝ)^(15/16:ℝ)≤len ∧ len≤x := by
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  filter_upwards [geometry,degreeAndBox,meshBound,grows.eventually_ge_atTop 40960,
    eventually_gt_atTop (0:ℕ)] with N geo box mesh big np
  obtain ⟨degree,_dU,w1,_vlo,yhi,vhi⟩ := box
  intro q h k x len qp hp kp xp lp detBound rational xHeight meshLo meshHi
  let d := (mainDegree N:ℝ)
  let V := (parentV N:ℝ)
  have d0 := zero_lt_one.trans_le geo.1
  have l0 := zero_lt_one.trans_le geo.2.1
  have id := (work N d0 l0).2
  have dp : 0<d := Nat.cast_pos.mpr ((by decide : 0<3).trans_le (ActualFieldDegree.rounding _).2.1)
  have Np : 0<(N:ℝ) := Nat.cast_pos.mpr np
  have xr : 0<(x:ℝ) := Nat.cast_pos.mpr xp
  have Lr : 0<(len:ℝ) := Nat.cast_pos.mpr lp
  have hr : 0<(h:ℝ) := Nat.cast_pos.mpr hp
  have kr : 0<(k:ℝ) := Nat.cast_pos.mpr kp
  have yr : 0<(childY N:ℝ) := by simp only [childY,Nat.cast_pow,Nat.cast_ofNat];positivity
  have vr : 0<V := by dsimp only [V,parentV];simp only [Nat.cast_pow,Nat.cast_ofNat];positivity
  have W0 := zero_le_one.trans w1
  have dW := mul_le_mul_of_nonneg_right degree W0
  have hD : log (N:ℝ)/d≤2*W N := by
    apply (div_le_iff₀ dp).mpr
    rw [←id]
    linarith only [dW]
  have vW : log V≤4*W N := by
    apply le_of_mul_le_mul_left _ dp
    change d*log V≤2*log (N:ℝ) at vhi
    rw [←id] at vhi
    linarith only [vhi,dW]
  have hlog := log_le_log hr rational
  rw [log_mul (rpow_pos_of_pos Np (1/d)).ne' vr.ne',log_rpow Np,one_div_mul_eq_div] at hlog
  have q1 : (1:ℝ)≤q := by exact_mod_cast qp
  have det : (q:ℝ)*k≤2*(childY N:ℝ)*V^2 := by
    change (q:ℝ)*k≤(2*childY N)*((parentV N:ℝ)^2)
    exact_mod_cast detBound
  have kbound := (le_mul_of_one_le_left kr.le q1).trans det
  have klog := log_le_log kr kbound
  have basePos := mul_pos (by norm_num : (0:ℝ)<2) yr
  rw [log_mul basePos.ne' (pow_pos vr 2).ne',log_mul (by norm_num) yr.ne',log_pow] at klog
  norm_num only [Nat.cast_ofNat] at klog
  have horizon : 40960*W N≤log (N:ℝ) := by
    rw [←id]
    exact mul_le_mul_of_nonneg_right (show 40960≤base N from big) W0
  have periodCast : 0<((h*k:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hp kp)
  have period : ((h*k:ℕ):ℝ)≤(x:ℝ)^(1/8:ℝ) := by
    apply (log_le_log_iff periodCast (rpow_pos_of_pos xr _)).mp
    rw [Nat.cast_mul,log_mul hr.ne' kr.ne',log_rpow xr]
    linarith only [hlog,hD,vW,klog,yhi,logTwoUpper,w1,horizon,xHeight]
  have log4 : log 4≤2 := by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [logTwoUpper]
  have lenLog := log_le_log (div_pos (exp_pos _) (by norm_num : (0:ℝ)<4)) meshLo
  rw [log_div (exp_pos _).ne' (by norm_num),log_exp,log_div Lr.ne' xr.ne'] at lenLog
  have lenLower : (x:ℝ)^(15/16:ℝ)≤len := by
    apply (log_le_log_iff (rpow_pos_of_pos xr _) Lr).mp
    rw [log_rpow xr]
    linarith only [lenLog,log4,mesh,w1,horizon,xHeight]
  have etaHalf : exp (-(meshCost N))≤1/2 := by
    have dNat3 : 3≤mainDegree N := (ActualFieldDegree.rounding _).2.1
    have d3 : (3:ℝ)≤d := by change (3:ℝ)≤mainDegree N;exact_mod_cast dNat3
    have lnd := log_nonneg (by linarith only [d3] : 1≤100*d)
    have r1 : 1≤R N := one_le_rpow geo.1 (by norm_num)
    have b0 := rpow_nonneg d0.le (1/6:ℝ)
    have mesh2 : log 2≤meshCost N := by
      change _≤1000*R N+log (100*d)+2*(D N)^(1/6:ℝ)*(lam N)^2
      nlinarith only [logTwoUpper,lnd,r1,mul_nonneg b0 (sq_nonneg (lam N))]
    have rise := exp_le_exp.mpr (neg_le_neg mesh2)
    rwa [exp_neg (log 2),exp_log (by norm_num : (0:ℝ)<2),←one_div] at rise
  have lenUpper : (len:ℝ)/x≤1 := by linarith only [meshHi,etaHalf]
  exact ⟨period,lenLower,by exact_mod_cast (div_le_one xr).mp lenUpper⟩

end ShortScorePhysicalWidth
#print axioms ShortScorePhysicalWidth.degreeAndBox
#print axioms ShortScorePhysicalWidth.meshBound
#print axioms ShortScorePhysicalWidth.roundedWidths
#print axioms ShortScorePhysicalWidth.unitWidth
#print axioms ShortScorePhysicalWidth.rootWidth
#print axioms ShortScorePhysicalWidth.leftAxisRadius
#print axioms ShortScorePhysicalWidth.relativeEndpoints
#print axioms ShortScorePhysicalWidth.equalSteps
#print axioms ShortScorePhysicalWidth.radialHeight
#print axioms ShortScorePhysicalWidth.upperHeight
#print axioms ShortScorePhysicalWidth.equalBoundary
#print axioms ShortScorePhysicalWidth.fittedCells
#print axioms ShortScorePhysicalWidth.originalCells
#print axioms ShortScorePhysicalWidth.phaseSizes
