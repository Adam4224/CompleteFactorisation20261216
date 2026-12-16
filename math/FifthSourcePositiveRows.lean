module

public import FifthSourceInnerWidth
public import FifthAngleSaddle
public import FifthSourcePairCase
public import FifthOwnSeparated
public import DyadicSearchLaw

@[expose] public section

/-! Astra 6.2. The positive Gaussian rows at the actual fifth source. -/
noncomputable section
namespace FifthSourcePositiveRows
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000
open Real Filter Finset IntegerInputScales FifthWindowCase FifthIncoming FifthSourceInnerWidth
open GaussianMarginals GaussianPair GaussianSlice GaussianFibres PhysicalCoefficientGrid
open BinaryCoefficientLaw CoefficientPhaseLattice PhysicalCentralRows PhysicalPhases
open scoped Classical Topology BigOperators

private theorem startLe (c d : ℝ) (dz : 0≤d) : (start c d:ℝ)≤|c| := by
  have step : start c d≤⌊c-d⌋₊ := Nat.sub_le _ _
  have cast : (start c d:ℝ)≤(⌊c-d⌋₊:ℝ) := by exact_mod_cast step
  by_cases p : 0≤c-d
  · exact cast.trans ((Nat.floor_le p).trans (by linarith only [le_abs_self c,dz]))
  · have r : ⌊c-d⌋₊=0 := Nat.floor_eq_zero.mpr (by linarith only [not_le.mp p])
    rw [r,Nat.cast_zero] at cast
    exact cast.trans (abs_nonneg _)

theorem centralFit {R S T c : ℝ} {X : ℕ} (R2 : 2≤R) (Sp : 0<S) (ST : S≤T)
    (X13 : 13≤X) (cap : 8*R^11*T≤(X:ℝ)+1) (centre : |c|≤((X:ℝ)+1)/2+R*T) :
    let l := length (R*S)
    4*(l:ℝ)≤X ∧ start c (R*S)+l≤X ∧ start (-c) (R*S)+l≤X := by
  intro l
  have R0 : 0<R := (by norm_num : (0:ℝ)<2).trans_le R2
  have Tp : 0<T := Sp.trans_le ST
  have A : 128*R*T≤(X:ℝ)+1 := by
    have h : (16:ℝ)≤R^10 := (by norm_num : (16:ℝ)≤2^10).trans (pow_le_pow_left₀ (by norm_num) R2 10)
    have v := mul_le_mul_of_nonneg_right h (show 0≤8*R*T by positivity)
    have e : R^11=R^10*R := pow_succ R 10
    rw [e] at cap
    linarith only [cap,show 16*(8*R*T)≤8*(R^10*R)*T by simpa only [mul_assoc,mul_left_comm,mul_comm] using v]
  have B : (l:ℝ)≤2*R*S+3 := by
    have h := Nat.ceil_lt_add_one (show 0≤2*(R*S) by positivity)
    change ((⌈2*(R*S)⌉₊+2:ℕ):ℝ)≤_
    push_cast
    linarith only [h]
  have Xr : (13:ℝ)≤X := by exact_mod_cast X13
  have sl := mul_le_mul_of_nonneg_left ST R0.le
  constructor
  · linarith only [B,A,sl,Xr]
  · constructor
    · have h := startLe c (R*S) (by positivity)
      exact_mod_cast (show (start c (R*S):ℝ)+(l:ℝ)≤X by linarith only [h,centre,B,sl,A,Xr])
    · have h := startLe (-c) (R*S) (by positivity)
      rw [abs_neg] at h
      exact_mod_cast (show (start (-c) (R*S):ℝ)+(l:ℝ)≤X by linarith only [h,centre,B,sl,A,Xr])

theorem centreOfMember (x y : Axis) (i : ℤ) {R ρ : ℝ} (corr : |ρ|≤1)
    (flat : thetaError (1*x.width/x.step)≤1/2)
    (hi : i∈(x.mesh 1 zero_lt_one flat).central x.center R) :
    |GaussianMarginals.centre x y ρ i|≤|y.center|+R*y.width := by
  have box := (windowIff x.sp i).mp hi
  change |pos x.origin x.step i-x.center|≤R*(1*x.width) at box
  have u : |coord x i|≤R := by
    rw [coord,abs_div,abs_of_pos x.wp]
    apply (div_le_iff₀ x.wp).mpr
    simpa only [one_mul] using box
  rw [GaussianMarginals.centre]
  refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
  rw [abs_mul,abs_mul,abs_of_pos y.wp]
  calc
    _ ≤ (1*y.width)*R := mul_le_mul (mul_le_mul_of_nonneg_right corr y.wp.le) u (abs_nonneg _)
      (by simpa only [one_mul] using y.wp.le)
    _ = _ := by ring

theorem residueUnit {h k : ℕ} (hp : 0<h) (kp : 0<k) {x step t : ℤ}
    (un : h.Coprime x.natAbs) (eq : step.natAbs=h) (s : ℤ) (sg : s=1 ∨ s= -1) :
    h.Coprime (residue (s*(x-step*t)) (h*k)) := by
  have a : IsCoprime x step := Int.isCoprime_iff_gcd_eq_one.mpr (show x.natAbs.gcd step.natAbs=1 by
    rw [eq,Nat.gcd_comm]; exact un)
  obtain ⟨u,v,uv⟩ := a
  have b : IsCoprime (x-step*t) step := ⟨u,v+u*t,by linear_combination uv⟩
  have c : IsCoprime (s*(x-step*t)) step := by
    rcases sg with rfl|rfl
    · simpa only [one_mul] using b
    · simpa only [neg_one_mul] using b.neg_left
  have d := Int.isCoprime_iff_gcd_eq_one.mp c
  change (s*(x-step*t)).natAbs.gcd step.natAbs=1 at d
  rw [eq] at d
  rw [Nat.coprime_comm]
  change (((s*(x-step*t):ℤ):ZMod (h*k)).val).gcd h=1
  rw [PhysicalCommonContent.residueGcd _ _ (Nat.mul_pos hp kp) (dvd_mul_right h k)]
  exact d

theorem axisMargins (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    ∀ (q h b k : ℕ) (t : ℝ), 0<q → 0<h → 0<k →
    (parentV N:ℝ)/2≤b → b≤parentV N → q*k≤2*childY N*(parentV N)^2 →
    0≤t → t≤1 → h≤ShortScorePhysicalWidth.fieldM N*parentV N →
    let X := ⌊ShortScorePhysicalWidth.outer N q h b t⌋₊
    13≤X ∧ log (N:ℝ)/64≤log (X:ℝ) ∧ log (X:ℝ)≤4*log (N:ℝ) ∧
    ((h*k:ℕ):ℝ)≤(X:ℝ)^(1/8:ℝ) ∧ (parentV N:ℝ)^2≤(X:ℝ)^(1/8:ℝ) ∧
    (childY N:ℝ)≤(X:ℝ)^(1/8:ℝ) ∧ exp (-(2048*H N))≤FifthRadialDensity.ρ N X := by
  filter_upwards [ShortScorePhysicalWidth.fittedCells 0 1 le_rfl zero_lt_one,
    ShortScorePhysicalWidth.phaseSizes,ShortDescent.fifthDensityFloor rh,
    InputDegreeScale.logTop.eventually_ge_atTop 1024] with N cells periods floor large
  intro q h b k t qp hp kp strip box det t0 t1 height X
  let a := ShortScorePhysicalWidth.outer N q h b t
  let r := exp (-(ShortScorePhysicalWidth.meshCost N))
  have a0 : 0≤a := by
    dsimp only [a,ShortScorePhysicalWidth.outer]
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply mul_nonneg _ (norm_nonneg _)
    apply mul_nonneg _ (pow_nonneg (Nat.cast_nonneg _) _)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (pow_nonneg (Nat.cast_nonneg _) 11)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have lo : ShortScorePhysicalWidth.outer N q h b t/(2*(childY N:ℝ)^(0:ℝ))≤a := by
    rw [rpow_zero,mul_one];exact div_le_self a0 (by norm_num)
  have rs : r/3≤r := div_le_self (exp_pos _).le (by norm_num)
  obtain ⟨xp,lp,xl,xh,ml,mh,_⟩ := cells q h b k t a r qp hp kp strip box det t0 t1
    (ShortScorePhysicalWidth.fieldStrip N h height) lo le_rfl rs le_rfl
  have small := (periods q h k X (ShortScorePhysicalWidth.integerLength a r)
    qp hp kp xp lp det (ShortScorePhysicalWidth.fieldStrip N h height) xl ml mh).1
  have vp : 0<parentV N := Nat.pow_pos (by decide)
  have yp : 0<childY N := Nat.pow_pos (by decide)
  let kk := max ((parentV N)^2) (childY N)
  have l : (parentV N)^2≤kk := le_max_left _ _
  have r' : childY N≤kk := le_max_right _ _
  have kkp : 0<kk := yp.trans_le r'
  have lim : 1*kk≤2*childY N*(parentV N)^2 := by
    rw [one_mul]
    apply max_le
    · exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) yp)
    · exact (Nat.le_mul_of_pos_right _ (Nat.pow_pos vp)).trans
        (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide : 0<(2:ℕ))))
  have oneHeight : (1:ℝ)≤(N:ℝ)^(1/(mainDegree N:ℝ))*(parentV N:ℝ) :=
    (Nat.one_le_cast.mpr hp).trans (ShortScorePhysicalWidth.fieldStrip N h height)
  have extra := (periods 1 1 kk X (ShortScorePhysicalWidth.integerLength a r)
    Nat.one_pos Nat.one_pos kkp xp lp lim (by simpa using oneHeight) xl ml mh).1
  rw [one_mul] at extra
  have Vx : (parentV N:ℝ)^2≤kk := by exact_mod_cast l
  have yx : (childY N:ℝ)≤kk := by exact_mod_cast r'
  have X13 : 13≤X := by
    have h13 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<13)
    exact_mod_cast (log_le_log_iff (by norm_num) (Nat.cast_pos.mpr xp)).mp (by linarith only [h13,xl,large] : log (13:ℝ)≤log (X:ℝ))
  exact ⟨X13,xl,xh,small,Vx.trans extra,yx.trans extra,floor X xp xl xh⟩

theorem sizeReserve : ∀ᶠ N : ℕ in atTop, ∀ X : ℕ,
    log (N:ℝ)/64≤log (X:ℝ) → 32*(N.size:ℝ)^10≤(X:ℝ)^(1/8:ℝ) := by
  filter_upwards [IntegerInputScales.geometry,lamTop.eventually_ge_atTop 100000,
    eventually_gt_atTop (1:ℕ)] with N geo big np1
  intro X xl
  have np : 0<N := by omega
  have ln : 0<log (N:ℝ) := log_pos (by exact_mod_cast np1)
  have xp : 0<(X:ℝ) := by
    by_contra! z
    have zx : (X:ℝ)=0 := le_antisymm z (Nat.cast_nonneg X)
    rw [zx,log_zero] at xl
    linarith only [ln,xl]
  have Rpos : 0<(N.size:ℝ) := Nat.cast_pos.mpr (Nat.size_pos.mpr np)
  have e := exp_log ln
  change exp (lam N)=log (N:ℝ) at e
  have l1 := geo.2.1
  have l0 := zero_le_one.trans l1
  have sq := Real.pow_div_factorial_le_exp (lam N) l0 2
  norm_num [Nat.factorial] at sq
  rw [e] at sq
  have gain := mul_le_mul_of_nonneg_right big l0
  have n1 : 1≤log (N:ℝ) := by nlinarith only [l1,sq,gain]
  have size := log_le_log Rpos (show (N.size:ℝ)≤3*log (N:ℝ) by
    linarith only [IntegerInputScales.logSize np,n1])
  rw [log_mul (by norm_num) ln.ne'] at size
  change log (N.size:ℝ)≤log 3+lam N at size
  apply (log_le_log_iff (by positivity : 0<32*(N.size:ℝ)^10) (rpow_pos_of_pos xp _)).mp
  rw [log_mul (by norm_num) (pow_ne_zero _ Rpos.ne'),log_pow,log_rpow xp]
  norm_num only [Nat.cast_ofNat]
  nlinarith only [xl,size,sq,gain,l1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]

theorem densityReserve (C : ℝ) (Cz : 0≤C) : ∀ᶠ N : ℕ in atTop, ∀ X : ℕ, 0<X →
    log (N:ℝ)/64≤log (X:ℝ) → 4*C*(X:ℝ)^(-(1/16):ℝ)≤exp (-(2048*H N)) := by
  let A := log (4*(C+1))
  have Az : 0≤A := log_nonneg (by linarith)
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/3)).comp Dtop
  filter_upwards [IntegerInputScales.geometry,grows.eventually_ge_atTop (1024*(2048+A))]
    with N geo big
  intro X xp xl
  have dp := zero_lt_one.trans_le geo.1
  have lp := zero_lt_one.trans_le geo.2.1
  have h1 : 1≤H N := by unfold H; exact one_le_mul_of_one_le_of_one_le (one_le_rpow geo.1 (by norm_num)) geo.2.1
  have id : (D N)^(2/3:ℝ)*H N=log (N:ℝ) := by
    unfold H
    rw [←mul_assoc,←rpow_add dp]
    norm_num
    exact div_mul_cancel₀ _ lp.ne'
  change 1024*(2048+A)≤(D N)^(2/3:ℝ) at big
  have pay := mul_le_mul_of_nonneg_right big (zero_le_one.trans h1)
  rw [id] at pay
  have cb := le_mul_of_one_le_right Az h1
  have co : 0<4*(C+1) := by positivity
  refine (mul_le_mul_of_nonneg_right (show 4*C≤4*(C+1) by linarith)
    (rpow_nonneg (Nat.cast_nonneg X) _)).trans ?_
  rw [rpow_def_of_pos (Nat.cast_pos.mpr xp),←exp_log co,←exp_add,exp_le_exp]
  change A+log (X:ℝ)*(-(1/16))≤-(2048*H N)
  nlinarith only [xl,pay,cb]

theorem discrepancyPrice {C : ℝ} (Cz : 0≤C) {y X m l x x' : ℕ} (xp : 0<X)
    (mp : 0<m) (lp : 0<l) (mX : (m:ℝ)≤(X:ℝ)^(1/8:ℝ)) (lX : (X:ℝ)^(3/4:ℝ)≤l)
    (e1 : x+l≤X) (e2 : x'+l≤X) {ρ : ℝ} (debt : 4*C*(X:ℝ)^(-(1/16):ℝ)≤ρ) :
    PhysicalSignedPhase.discrepancy (.ordinary (y:=y)) C m x l+
      PhysicalSignedPhase.discrepancy (.ordinary (y:=y)) C m x' l≤((l:ℝ)/m)*ρ := by
  have Xp : 0<(X:ℝ) := Nat.cast_pos.mpr xp
  have Xone : (1:ℝ)≤X := Nat.one_le_cast.mpr xp
  have mr : 0<(m:ℝ) := Nat.cast_pos.mpr mp
  have lr : 0<(l:ℝ) := Nat.cast_pos.mpr lp
  have Xlim := rpow_le_rpow_of_exponent_le Xone (by norm_num : (1/8:ℝ)≤1)
  rw [rpow_one] at Xlim
  have mx : (m:ℝ)≤X := mX.trans Xlim
  have h (t : ℕ) (tx : t+l≤X) : PhysicalSignedPhase.discrepancy (.ordinary (y:=y)) C m t l≤2*C*(X:ℝ)^(9/16:ℝ) := by
    have a := rpow_le_rpow mr.le mx (by norm_num : (0:ℝ)≤1/32)
    have b := rpow_le_rpow (Nat.cast_nonneg (t+l)) (Nat.cast_le.mpr tx : ((t+l:ℕ):ℝ)≤X)
      (by norm_num : (0:ℝ)≤17/32)
    have p := mul_le_mul (mul_le_mul_of_nonneg_left a (show 0≤2*C by positivity)) b
      (rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
    change 2*(C*(m:ℝ)^SmoothPrefixTransfer.loss)*((t+l:ℕ):ℝ)^(1/2+SmoothPrefixTransfer.loss)*1≤_
    norm_num [SmoothPrefixTransfer.loss]
    push_cast at p
    calc
      _ ≤ (2*C*(X:ℝ)^(1/32:ℝ))*(X:ℝ)^(17/32:ℝ) := by
        convert p using 1; ring
      _ = 2*C*((X:ℝ)^(1/32:ℝ)*(X:ℝ)^(17/32:ℝ)) := by ring
      _ = _ := by rw [←rpow_add Xp];norm_num
  have pr : ((m:ℝ)/l)≤(X:ℝ)^(-(5/8):ℝ) := by
    calc
      _ ≤ (X:ℝ)^(1/8:ℝ)/l := div_le_div_of_nonneg_right mX lr.le
      _ ≤ (X:ℝ)^(1/8:ℝ)/(X:ℝ)^(3/4:ℝ) := div_le_div_of_nonneg_left (rpow_nonneg Xp.le _) (rpow_pos_of_pos Xp _) lX
      _ = _ := by rw [←rpow_sub Xp];norm_num
  let L := PhysicalSignedPhase.discrepancy (.ordinary (y:=y)) C m x l+
    PhysicalSignedPhase.discrepancy (.ordinary (y:=y)) C m x' l
  have bound : L≤4*C*(X:ℝ)^(9/16:ℝ) := by dsimp [L]; linarith only [h x e1,h x' e2]
  have paid : L*((m:ℝ)/l)≤ρ := by
    calc
      _ ≤ (4*C*(X:ℝ)^(9/16:ℝ))*(X:ℝ)^(-(5/8):ℝ) := mul_le_mul bound pr (div_nonneg mr.le lr.le) (by positivity)
      _ = 4*C*((X:ℝ)^(9/16:ℝ)*(X:ℝ)^(-(5/8):ℝ)) := by ring
      _ ≤ _ := by rw [←rpow_add Xp]; norm_num; exact debt
  have scale := mul_le_mul_of_nonneg_right paid (div_pos lr mr).le
  have eq : ((m:ℝ)/l)*((l:ℝ)/m)=1 := by field_simp
  rw [mul_assoc,eq,mul_one,mul_comm ρ] at scale
  exact scale

theorem meshNumbers {q V h k K : ℕ} (qp : 0<q) (Vp : 0<V) (hp : 0<h) (kp : 0<k)
    (Kk : K≤k) {τ f W R : ℝ} (τp : 0<τ) (tf : τ≤f) (R2 : 2≤R)
    (period : (k:ℝ)/τ≤8*(V:ℝ)^2/q) (noise : 16*(V:ℝ)^2≤W) (X : ℕ) (xp : 0<X)
    (vX : (V:ℝ)^2≤(X:ℝ)^(1/8:ℝ)) (rX : 32*R^10≤(X:ℝ)^(1/8:ℝ)) :
    let T := W*(h:ℝ)/q
    let S := f*T
    let l := length (R*S)
    (X:ℝ)≤8*R^11*T →
    1≤S ∧ 2*(h*k)≤l ∧ thetaError (S/(h*k:ℕ))≤1/2 ∧ (X:ℝ)^(3/4:ℝ)≤l ∧
      ∀y:ℕ, 2*(X:ℝ)*y*K/l≤256*R^10*y*(V:ℝ)^2 := by
  intro T S l cap
  have R1 : 1≤R := (by norm_num : (1:ℝ)≤2).trans R2
  have qr : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have q1 : (1:ℝ)≤q := Nat.one_le_cast.mpr qp
  have k1 : (1:ℝ)≤k := Nat.one_le_cast.mpr kp
  have Wp : 0<W := (show 0<16*(V:ℝ)^2 by positivity).trans_le noise
  have Tp : 0<T := by dsimp only [T]; positivity
  have wperiod : 2*((k:ℝ)/τ)≤W/q := by
    calc
      _ ≤ 2*(8*(V:ℝ)^2/q) := mul_le_mul_of_nonneg_left period (by norm_num)
      _ = 16*(V:ℝ)^2/q := by ring
      _ ≤ _ := div_le_div_of_nonneg_right noise qr.le
  have wideMesh : 2*((h*k:ℕ):ℝ)≤τ*T := by
    have bound := (div_le_iff₀ τp).mp (show 2*(k:ℝ)/τ≤W/q by simpa only [mul_div_assoc] using wperiod)
    have mul := mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg h)
    rw [Nat.cast_mul]
    change 2*((h:ℝ)*k)≤τ*(W*h/q)
    convert mul using 1 <;> ring
  have st : τ*T≤S := mul_le_mul_of_nonneg_right tf Tp.le
  have S1 : 1≤S := by
    have mk : (1:ℝ)≤(h*k:ℕ) := Nat.one_le_cast.mpr (Nat.mul_pos hp kp)
    linarith only [wideMesh,st,mk]
  let inner := length (R*τ*T)
  have il : inner≤l := by
    change ⌈2*(R*τ*T)⌉₊+2≤⌈2*(R*S)⌉₊+2
    apply Nat.add_le_add_right (Nat.ceil_mono _) _
    have z := mul_le_mul_of_nonneg_left st (zero_le_one.trans R1)
    nlinarith only [z]
  have RatioCap : (X:ℝ)≤32*R^11*T := cap.trans (by
    have z : 0≤R^11*T := by positivity
    linarith only [z])
  have ratio := innerRows qp Vp hp kp Kk τp R1 (by norm_num : (0:ℝ)≤32) period noise RatioCap
  have mp : 0<(h*k:ℕ) := Nat.mul_pos hp kp
  have theta := (thetaErrorAntitone
    (div_pos (mul_pos τp Tp) (Nat.cast_pos.mpr mp : 0<((h*k:ℕ):ℝ)))
    (div_le_div_of_nonneg_right st (Nat.cast_nonneg (h*k)))).trans ratio.2.1
  have recip : τ⁻¹≤8*(V:ℝ)^2 := by
    calc
      _ ≤ (k:ℝ)/τ := by rw [←one_div];exact div_le_div_of_nonneg_right k1 τp.le
      _ ≤ 8*(V:ℝ)^2/q := period
      _ ≤ _ := div_le_self (by positivity) q1
  have reach : T≤8*(V:ℝ)^2*S := by
    have a := mul_le_mul_of_nonneg_right recip (mul_pos τp Tp).le
    have b := mul_le_mul_of_nonneg_left st (show 0≤8*(V:ℝ)^2 by positivity)
    calc
      _ = τ⁻¹*(τ*T) := by field_simp
      _ ≤ _ := a.trans b
  have span : 2*R*S≤(l:ℝ) := by
    have z := Nat.le_ceil (2*(R*S))
    change _≤((⌈2*(R*S)⌉₊+2:ℕ):ℝ)
    push_cast
    linarith only [z]
  have xid : (X:ℝ)≤(32*R^10*(V:ℝ)^2)*(l:ℝ) := by
    calc
      _ ≤ 8*R^11*T := cap
      _ ≤ 8*R^11*(8*(V:ℝ)^2*S) := mul_le_mul_of_nonneg_left reach (by positivity)
      _ = (32*R^10*(V:ℝ)^2)*(2*R*S) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left span (by positivity)
  have Xr : 0<(X:ℝ) := Nat.cast_pos.mpr xp
  have px : (X:ℝ)^(1/8:ℝ)*(X:ℝ)^(1/8:ℝ)=(X:ℝ)^(1/4:ℝ) := by rw [←rpow_add Xr];norm_num
  have fit : (X:ℝ)^(3/4:ℝ)≤l := by
    apply le_of_mul_le_mul_right _ (rpow_pos_of_pos Xr (1/4))
    calc
      _ = (X:ℝ) := by rw [←rpow_add Xr];norm_num
      _ ≤ (32*R^10*(V:ℝ)^2)*(l:ℝ) := xid
      _ ≤ (X:ℝ)^(1/4:ℝ)*(l:ℝ) := by
        rw [←px];exact mul_le_mul_of_nonneg_right (mul_le_mul rX vX (sq_nonneg _) (rpow_nonneg Xr.le _)) (Nat.cast_nonneg l)
      _ = _ := mul_comm _ _
  refine ⟨S1,ratio.1.trans il,theta,fit,?_⟩
  intro y
  have middle := ratio.2.2 y
  change 2*(X:ℝ)*y*K/inner≤_ at middle
  norm_num at middle
  exact (div_le_div_of_nonneg_left (by positivity)
    (Nat.cast_pos.mpr (ratio.1.trans_lt' (Nat.mul_pos (by decide) mp))) (Nat.cast_le.mpr il)).trans
      (middle.trans (div_le_self (by positivity) q1))

def allowance (R P ρ : ℝ) : ℝ := (2*R+3)*(5*P+1)*ρ

theorem fullPrice {C R S P ρ : ℝ} {e X h k K : ℕ} {c G γ : ℝ}
    (Cz : 0≤C) (Rz : 0≤R) (Sz : 1≤S) (Pz : 0≤P) (ρz : 0≤ρ)
    (hp : 0<h) (kp : 0<k) (xp : 0<X)
    (mX : ((h*k:ℕ):ℝ)≤(X:ℝ)^(1/8:ℝ)) (deb : 4*C*(X:ℝ)^(-(1/16):ℝ)≤ρ)
    (pool : AllAnglePointCount.cap (.ordinary (e:=e)) h K X G γ≤P*ρ) :
    let l := length (R*S)
    let m := h*k
    2*m≤l → (X:ℝ)^(3/4:ℝ)≤l → start c (R*S)+l≤X → start (-c) (R*S)+l≤X →
    2*(3*(l:ℝ)/(2*(m:ℝ))+2)*AllAnglePointCount.cap (.ordinary (e:=e)) h K X G γ+
      PhysicalSignedPhase.discrepancy (.ordinary (y:=2^e)) C m (start c (R*S)) l+
      PhysicalSignedPhase.discrepancy (.ordinary (y:=2^e)) C m (start (-c) (R*S)) l
      ≤(S/(m:ℝ))*allowance R P ρ := by
  intro l m wide lower e1 e2
  have mp : 0<m := Nat.mul_pos hp kp
  have mpos : 0<(m:ℝ) := Nat.cast_pos.mpr mp
  have lp : 0<l := (Nat.mul_pos (by decide) mp).trans_le wide
  have q : (2:ℝ)≤(l:ℝ)/m := (le_div_iff₀ mpos).mpr (by exact_mod_cast wide)
  have bound : 2*(3*(l:ℝ)/(2*(m:ℝ))+2)≤5*((l:ℝ)/m) := by
    rw [show 3*(l:ℝ)/(2*(m:ℝ))=(3/2:ℝ)*((l:ℝ)/m) by field_simp]
    linarith only [q]
  have pre : 2*(3*(l:ℝ)/(2*(m:ℝ))+2)*AllAnglePointCount.cap (.ordinary (e:=e)) h K X G γ
      ≤5*((l:ℝ)/m)*(P*ρ) :=
    (mul_le_mul_of_nonneg_left pool (by positivity)).trans
      (mul_le_mul_of_nonneg_right bound (mul_nonneg Pz ρz))
  have disc := discrepancyPrice Cz xp mp lp mX lower e1 e2 deb (y:=2^e)
  have len : (l:ℝ)≤(2*R+3)*S := by
    have h := Nat.ceil_lt_add_one (show 0≤2*(R*S) by positivity)
    change ((⌈2*(R*S)⌉₊+2:ℕ):ℝ)≤_
    push_cast
    nlinarith only [h,Sz]
  have endp := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right len mpos.le)
    (show 0≤(5*P+1)*ρ by positivity)
  have eq : ((2*R+3)*S/(m:ℝ))*((5*P+1)*ρ)=S/(m:ℝ)*allowance R P ρ := by
    unfold allowance; ring
  rw [eq] at endp
  linarith only [pre,disc,endp,show ((l:ℝ)/m)*((5*P+1)*ρ)=5*((l:ℝ)/m)*(P*ρ)+((l:ℝ)/m)*ρ by ring]

private theorem twiceLog (e : ℕ) : Nat.log2 (2^e)=e := by
  rw [Nat.log2_eq_log_two, Nat.log_pow (by decide : 1 < 2)]

theorem capForBits {N h k X e : ℕ} {G γ : ℝ} (Gz : 0≤G) (g : 1≤D N) (ll : 1≤lam N) (np : 0<N)
    (R2 : 2≤N.size) (hp : h≤N) (kp : k≤N) (yp : (2^e:ℕ)≤N)
    (tilt : G^γ≤(2048*ShortDescent.scale N)^1280) :
    AllAnglePointCount.cap (.ordinary (e:=e)) h k X G γ
      ≤(N.size:ℝ)^15370*(SmoothRatios.Ψ (2^e) X/(X:ℝ)) := by
  let R := (N.size:ℝ)
  let d := (SmoothRatios.Ψ (2^e) X/(X:ℝ))
  have Rr : 2≤R := by dsimp only [R];exact_mod_cast R2
  have R1 : 1≤R := (by norm_num : (1:ℝ)≤2).trans Rr
  have hR : (h.size:ℝ)≤R := by dsimp only [R];exact_mod_cast Nat.size_le_size hp
  have kR : (k.size:ℝ)≤R := by dsimp only [R];exact_mod_cast Nat.size_le_size kp
  have eR : e+1≤N.size := by
    have k := Nat.size_le_size yp
    simpa only [Nat.size_pow] using k
  have er : (e:ℝ)+1≤R := by dsimp only [R];exact_mod_cast eR
  have logN := log_le_log (Nat.cast_pos.mpr np : 0<(N:ℝ))
    (by exact_mod_cast (Nat.lt_size_self N).le : (N:ℝ)≤2^N.size)
  rw [log_pow] at logN
  have lx : log (N:ℝ)≤R := by
    have ln : log 2≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    exact logN.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ln (Nat.cast_nonneg N.size))
  have Dto : D N≤R := (div_le_self (log_nonneg (Nat.one_le_cast.mpr np)) ll).trans lx
  have dscale : ShortDescent.scale N≤R := by
    unfold ShortDescent.scale
    have e := rpow_le_rpow_of_exponent_le g (by norm_num : (1/3:ℝ)≤1)
    rw [rpow_one] at e
    exact e.trans Dto
  have R11 : (2048:ℝ)≤R^11 := (by norm_num : (2048:ℝ)≤2^11).trans (pow_le_pow_left₀ (by norm_num) Rr 11)
  have rad : 2048*ShortDescent.scale N≤R^12 :=
    (mul_le_mul_of_nonneg_left dscale (by norm_num)).trans
      ((mul_le_mul_of_nonneg_right R11 (zero_le_one.trans R1)).trans_eq (pow_succ R 11).symm)
  have first : G^γ≤R^15360 := by
    have pos : 0≤2048*ShortDescent.scale N := by unfold ShortDescent.scale; positivity
    exact tilt.trans ((pow_le_pow_left₀ pos rad 1280).trans_eq (by rw [←pow_mul]))
  have size₄ : (1+4*((2^(e):ℕ).log2+2:ℕ):ℝ)≤9*R := by
    push_cast
    rw [twiceLog]
    linarith only [er,Rr]
  have ρ0 : 0≤d := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  simp only [AllAnglePointCount.cap,ScalarPopulations.loss,PhysicalContentSource.inflation,
    AllAnglePointCount.factor,PhysicalPointTest.ref,FixedContentBand.dens, Nat.cast_one,div_one,one_mul]
  change 2*(h.size:ℝ)*k.size*(6*G^γ*(1+4*(((2^e:ℕ)).log2+2:ℕ))*d)≤_
  have P := mul_le_mul hR kR (Nat.cast_nonneg _) (zero_le_one.trans R1)
  have F := mul_le_mul (mul_le_mul_of_nonneg_left first (by norm_num : (0:ℝ)≤6))
    (show (1+4*(((2^e:ℕ)).log2+2:ℕ):ℝ)≤9*R from size₄) (by positivity) (by positivity)
  have u0 : 0≤6*G^γ*(1+4*(((2^e:ℕ)).log2+2:ℕ))*d :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (rpow_nonneg Gz γ)) (by positivity)) ρ0
  have U := mul_le_mul (mul_le_mul_of_nonneg_left P (by norm_num : (0:ℝ)≤2))
    (mul_le_mul_of_nonneg_right F ρ0) u0 (by positivity)
  have high : (108:ℝ)≤R^7 := (by norm_num : (108:ℝ)≤2^7).trans (pow_le_pow_left₀ (by norm_num) Rr 7)
  rw [mul_assoc (2:ℝ) (h.size:ℝ) (k.size:ℝ)]
  calc
    _ ≤ _ := U
    _ = 108*(R^15363*d) := by ring
    _ ≤ R^7*(R^15363*d) := mul_le_mul_of_nonneg_right high (mul_nonneg (pow_nonneg (zero_le_one.trans R1) _) ρ0)
    _ = _ := by change _=R^15370*d;rw [←mul_assoc,←pow_add]

private theorem capOrdinary {N h k X : ℕ} {G γ : ℝ} (Gz : 0≤G) (g : 1≤D N) (ll : 1≤lam N) (np : 0<N)
    (R2 : 2≤N.size) (hp : h≤N) (kp : k≤N) (yp : childY N≤N)
    (tilt : G^γ≤(2048*ShortDescent.scale N)^1280) :
    AllAnglePointCount.cap (.ordinary (e:=firstBits N)) h k X G γ
      ≤(N.size:ℝ)^15370*FifthRadialDensity.ρ N X := by
  exact capForBits Gz g ll np R2 hp kp yp tilt

theorem belowInput {X N : ℕ} (xp : 0<X) (np : 0<N)
    (hi : log (X:ℝ)≤4*log (N:ℝ)) : (X:ℝ)^(1/8:ℝ)≤N := by
  have x0 : 0<(X:ℝ) := Nat.cast_pos.mpr xp
  have Np : 0<(N:ℝ) := Nat.cast_pos.mpr np
  apply (log_le_log_iff (rpow_pos_of_pos x0 _) Np).mp
  rw [log_rpow x0]
  linarith only [hi,log_nonneg (Nat.one_le_cast.mpr np : (1:ℝ)≤N)]

theorem physicalRow (rh : RiemannHypothesis) (T₀ C : ℝ) (Cz : 0≤C) (P₀ : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀(q h b k : ℕ) (t W τ f : ℝ),
      0<q → 0<h → 0<k → (parentV N:ℝ)/2≤b → b≤parentV N →
      q*k≤2*childY N*(parentV N)^2 → 0≤t → t≤1 → h≤ShortScorePhysicalWidth.fieldM N*parentV N →
      0<τ → τ≤f → f≤1 → (k:ℝ)/τ≤8*(parentV N:ℝ)^2/q → 16*(parentV N:ℝ)^2≤W →
      let R := (N.size:ℝ)
      let T := W*(h:ℝ)/q
      let X := ⌊8*R^11*T⌋₊
      8*R^11*T=ShortScorePhysicalWidth.outer N q h b t →
      ∀ (M : Mesh) (c : ℝ) (u a j : ℤ), M.width=f*T → M.step=((h*k:ℕ):ℝ) →
      a.natAbs=h → h.Coprime u.natAbs → |c|≤((X:ℝ)+1)/2+R*T →
      Nonempty (AllAngleGaussianField.Setup (PhysicalPointTest.Request.ordinary (e:=firstBits N)) T₀ C P₀
        h k (u-a*j) M c R (allowance R (R^15370) (FifthRadialDensity.ρ N X))) := by
  filter_upwards [axisMargins rh,sizeReserve,densityReserve C Cz,FifthAngleSaddle.physical T₀,
    IntegerInputScales.geometry,InputDegreeScale.sizeTop.eventually_ge_atTop 2,
    eventually_gt_atTop (0:ℕ)] with N axis reserve density saddle geo size np
  intro q h b k t W τ f qp hp kp strip box det t0 t1 height τp tf f1 period noise R T X
    outer M c u a j mw ms astep unit cen
  have Mpx : 0<parentV N := Nat.pow_pos (by decide)
  have R2 : (2:ℝ)≤R := by dsimp only [R];exact_mod_cast size
  have R0 : 0≤R := Nat.cast_nonneg _
  have Vreal : 0<(parentV N:ℝ) := Nat.cast_pos.mpr Mpx
  have noisePos : 0<16*(parentV N:ℝ)^2 := mul_pos (by norm_num) (pow_pos Vreal _)
  have Tx : 0<T := div_pos (mul_pos (noisePos.trans_le noise)
    (Nat.cast_pos.mpr hp)) (Nat.cast_pos.mpr qp)
  have Xcap : (X:ℝ)≤8*R^11*T := Nat.floor_le (by positivity)
  have qfit := Nat.lt_floor_add_one (8*R^11*T)
  have nz : (0:ℝ)<f := τp.trans_le tf
  have etc := axis q h b k t qp hp kp strip box det t0 t1 height
  rw [←outer] at etc
  obtain ⟨large,xl,xh,mX,vX,yX,positive⟩ := etc
  have xp : 0<X := (by decide : 0<13).trans_le large
  have nd := belowInput xp np xh
  have mN : h*k≤N := by exact_mod_cast mX.trans nd
  have hN := (Nat.le_mul_of_pos_right h kp).trans mN
  have kN := (Nat.le_mul_of_pos_left k hp).trans mN
  have yN : childY N≤N := by exact_mod_cast yX.trans nd
  obtain ⟨K,d,sh,cop,sup⟩ := PhysicalPhases.split h k kp
  have Kp : 0<K := Nat.pos_of_ne_zero (fun z => kp.ne' (by simpa only [z,Nat.zero_mul] using sh))
  have dp : 0<d := Nat.pos_of_ne_zero (fun z => kp.ne' (by simpa only [z,Nat.mul_zero] using sh))
  have Kk : K≤k := sh ▸ Nat.le_mul_of_pos_right K dp
  have K_N := Kk.trans kN
  obtain ⟨S1,lsize,_,lLower,budget⟩ := meshNumbers qp Mpx hp kp Kk τp tf R2 period noise X xp
    vX (reserve X xl) Xcap
  have fit := centralFit R2 (mul_pos nz Tx) (by simpa only [one_mul] using mul_le_mul_of_nonneg_right f1 Tx.le)
    large qfit.le cen
  have exactReady := saddle X xl xh
  have Gz : 0≤256*R^10*(childY N:ℝ)*(parentV N:ℝ)^2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg R0 _)) (Nat.cast_nonneg _)) (sq_nonneg _)
  have cap := capOrdinary (X:=X) Gz geo.1 geo.2.1 np size hN K_N yN exactReady.2
  let ρ := FifthRadialDensity.ρ N X
  have ρ0 : 0≤ρ := (exp_pos _).le.trans positive
  have debt := (density X xp xl).trans positive
  refine ⟨
    { K := K, b := d, X := X, G := 256*R^10*(childY N:ℝ)*(parentV N:ℝ)^2
      γ := FifthRadialDensity.γ N X
      hp := hp, kp := Kp, mp := Nat.mul_pos hp kp, split := sh, cop := cop, supported := sup
      size := ?_, positive := xp, fits := ?_, budget := ?_, parameters := exactReady.1
      unit := residueUnit hp kp unit astep
      price := ?_ }⟩
  · rw [mw]; exact lsize
  · rw [mw]; exact fit.1
  · rw [mw]; exact budget (childY N)
  · change _≤M.scale*allowance R (R^15370) ρ
    rw [GaussianPair.Mesh.scale,mw,ms]
    simpa only [mw,T,PhysicalPointTest.test] using fullPrice Cz R0 S1 (pow_nonneg R0 _) ρ0 hp kp xp mX debt cap
      lsize lLower fit.2.1 fit.2.2

theorem absCast {a : ℤ} (ap : 0<a) : (a.natAbs:ℝ)=(a:ℝ) := by
  rw [Nat.cast_natAbs,Int.cast_abs,abs_of_pos (Int.cast_pos.mpr ap)]

theorem rightAxisRadius (N n : ℕ) (g : Geometry) (root : Root g n) (a : Input g n root)
    (j : Fin root.k.natAbs) (degree : n+2=mainDegree N) (draw : g.σ=(ShortScorePhysicalWidth.sigma N:ℝ)) :
    let y := Y g n root a j
    ShortScorePhysicalWidth.outer N root.q.natAbs a.h'.natAbs g.B.natAbs ((g.A:ℝ)/g.B)=8*(N.size:ℝ)^11*y.width ∧
      y.step=((a.h'.natAbs*root.k.natAbs:ℕ):ℝ) := by
  intro y
  have pow : mainDegree N-1=n+1 := by omega
  constructor
  · dsimp only [ShortScorePhysicalWidth.outer,y,PhysicalCoefficientGrid.Y,PhysicalCoefficientGrid.axis,PhysicalCoefficientGrid.width]
    rw [pow,←degree,absCast root.qpos,absCast a.h'pos,absCast a.Bpos,draw]
    ring
  · dsimp only [y,PhysicalCoefficientGrid.Y,PhysicalCoefficientGrid.axis]
    rw [Nat.cast_mul,absCast a.h'pos]

theorem widthNoise (g : Geometry) (n : ℕ) (b : ℤ) (bp : 0<b) (t : ℝ) :
    g.σ≤PhysicalCoefficientGrid.width g n b t := by
  have norm : 1≤‖EvaluationPlane.row (n+2) t‖ := by
    simpa only [EvaluationPlane.row_apply,Fin.val_zero,pow_zero,abs_one] using
      EvaluationPlane.coordinateBound (EvaluationPlane.row (n+2) t) 0
  have b1 : (1:ℝ)≤(b:ℝ) := by exact_mod_cast (show 1≤b by omega)
  have bn := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := (n+1)) b1) norm
  unfold PhysicalCoefficientGrid.width
  simpa only [mul_one,mul_assoc] using mul_le_mul_of_nonneg_left bn (zero_le_one.trans g.σlarge)

def radiusFloor (N : ℕ) (x : Axis) : ℕ := ⌊8*(N.size:ℝ)^11*x.width⌋₊

theorem noiseAt {N : ℕ} (large : 2≤N.size) :
    16*(parentV N:ℝ)^2≤(ShortScorePhysicalWidth.sigma N:ℝ) := by
  rw [ShortScorePhysicalWidth.sigma,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,mul_comm (16:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact (by norm_num : (16:ℝ)≤2^10).trans (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast large) 10)

theorem pairPrice {R d e t γ : ℝ} (R2 : 2≤R) (d0 : 0≤d) (e0 : 0≤e) (t0 : 0≤t)
    (td : 4*t≤d) (te : 4*t≤e) (prod : 8*t≤d*e) (γ2 : γ≤2) :
    γ*(4*((allowance R (R^15370) d+4*t)*(allowance R (R^15370) e+4*t)+8*t))
      ≤R^30760*d*e := by
  have R1 := (by norm_num : (1:ℝ)≤2).trans R2
  have R0 := zero_le_one.trans R1
  have b : (2*R+3)*(5*R^15370+1)+1≤R^15377 := by
    have a1 : 2*R+3≤4*R := by linarith only [R2]
    have a2 : 5*R^15370+1≤6*R^15370 := by linarith only [one_le_pow₀ (n := 15370) R1]
    have step := mul_le_mul a1 a2 (by positivity) (by positivity)
    have grow : (25:ℝ)≤R^6 := (by norm_num : (25:ℝ)≤2^6).trans (pow_le_pow_left₀ (by norm_num) R2 6)
    have exactP : R^15377=R^6*(R*R^15370) := by rw [←pow_succ',←pow_add]
    rw [exactP]
    have pr := mul_le_mul_of_nonneg_right grow (by positivity : 0≤R*R^15370)
    have one := one_le_mul_of_one_le_of_one_le R1 (one_le_pow₀ (n := 15370) R1)
    nlinarith only [step,pr,one]
  have left : allowance R (R^15370) d+4*t≤R^15377*d := by
    have h := mul_le_mul_of_nonneg_right b d0
    unfold allowance
    linarith only [h,td,show ((2*R+3)*(5*R^15370+1)+1)*d=(2*R+3)*(5*R^15370+1)*d+d by ring]
  have right : allowance R (R^15370) e+4*t≤R^15377*e := by
    have h := mul_le_mul_of_nonneg_right b e0
    unfold allowance
    linarith only [h,te,show ((2*R+3)*(5*R^15370+1)+1)*e=(2*R+3)*(5*R^15370+1)*e+e by ring]
  have both := mul_le_mul left right (show 0≤allowance R (R^15370) e+4*t by unfold allowance; positivity)
    (mul_nonneg (pow_nonneg R0 _) d0)
  have mid : 0≤4*((allowance R (R^15370) d+4*t)*(allowance R (R^15370) e+4*t)+8*t) := by
    unfold allowance; positivity
  have two := mul_le_mul_of_nonneg_right γ2 mid
  have one := one_le_pow₀ (n := 30754) R1
  have ne : d*e≤R^30754*(d*e) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right one (mul_nonneg d0 e0)
  have eq : (R^15377*d)*(R^15377*e)=R^30754*(d*e) := by
    rw [show (30754:ℕ)=15377+15377 by decide,pow_add];ring
  rw [eq] at both
  have mid' : 2*(4*((allowance R (R^15370) d+4*t)*(allowance R (R^15370) e+4*t)+8*t))≤40*(R^30754*(d*e)) := calc
    _ ≤ 2*(4*(R^30754*(d*e)+R^30754*(d*e))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add both (prod.trans ne)) (by norm_num)) (by norm_num)
    _ ≤ _ := by
      rw [show (2:ℝ)*(4*(R^30754*(d*e)+R^30754*(d*e)))=16*(R^30754*(d*e)) by ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (pow_nonneg R0 _) (mul_nonneg d0 e0))
  have s : (40:ℝ)≤R^6 := (by norm_num : (40:ℝ)≤2^6).trans (pow_le_pow_left₀ (by norm_num) R2 6)
  exact two.trans (mid'.trans ((mul_le_mul_of_nonneg_right s (mul_nonneg (pow_nonneg R0 _) (mul_nonneg d0 e0))).trans_eq (by
    rw [←mul_assoc,←pow_add]; ring)))

theorem physicalPair (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) : ∀ᶠ N : ℕ in atTop,
    ∀(g : Geometry) (n : ℕ) (root : Root g n) (a : Input g n root),
    n+2=mainDegree N → g.width=(parentV N:ℝ) → g.σ=(ShortScorePhysicalWidth.sigma N:ℝ) →
    (parentV N:ℝ)/2≤(g.b:ℝ) → (parentV N:ℝ)/2≤(g.B:ℝ) →
    0≤(g.a:ℝ)/g.b → (g.a:ℝ)/g.b≤1 → 0≤(g.A:ℝ)/g.B → (g.A:ℝ)/g.B≤1 →
    a.h.natAbs≤ShortScorePhysicalWidth.fieldM N*parentV N →
    a.h'.natAbs≤ShortScorePhysicalWidth.fieldM N*parentV N →
    a.h.natAbs.Coprime a.x.natAbs → a.h'.natAbs.Coprime a.y.natAbs →
    (root.k.natAbs:ℝ)/sinAngle g n≤8*(parentV N:ℝ)^2/root.q.natAbs →
    let z := PhysicalPairOmission.zeroTag g n root
    let x := X g n root a z
    let y := Y g n root a z
    let R := (N.size:ℝ)
    |x.center|≤8*R^11*x.width/2 → |y.center|≤8*R^11*y.width/2 →
    |FibreWeights.conditioned (CoefficientLaw.raw g.σ) (BinaryCoefficientLaw.target (n:=n) g)
      (allowed g n root) (CoefficientCellLaw.tests g n root a
        (ScalarPopulations.ordinary (childY N)) (ScalarPopulations.ordinary (childY N)))|
      ≤ R^30760*FifthRadialDensity.ρ N (radiusFloor N x)*FifthRadialDensity.ρ N (radiusFloor N y) := by
  obtain ⟨T₀,C,P₀,Cz,positive⟩ := AllAngleGaussianField.fromRH rh grh
  filter_upwards [physicalRow rh T₀ C Cz P₀,axisMargins rh,sizeReserve,ShortDescent.scoreShifts,
    FifthRetainedPair.gaussianDebts,InputDegreeScale.sizeTop.eventually_ge_atTop 2,IntegerInputScales.geometry]
    with N rows margins reserve bits tail size geo
  intro g n root a degree wid draw strip strip' t0 t1 t0' t1' hN hN' u u' period z x y R cx cy
  let τ := sinAngle g n
  let q := root.q.natAbs
  let k := root.k.natAbs
  let h := a.h.natAbs
  let h' := a.h'.natAbs
  let W := PhysicalCoefficientGrid.width g n g.b ((g.a:ℝ)/g.b)
  let W' := PhysicalCoefficientGrid.width g n g.B ((g.A:ℝ)/g.B)
  let X₀ := radiusFloor N x
  let Y₀ := radiusFloor N y
  have qp : 0<q := Int.natAbs_pos.mpr root.qpos.ne'
  have kp : 0<k := Int.natAbs_pos.mpr (kNonzero g n root)
  have hp : 0<h := Int.natAbs_pos.mpr a.hpos.ne'
  have hp' : 0<h' := Int.natAbs_pos.mpr a.h'pos.ne'
  have Vp : 0<parentV N := Nat.pow_pos (by decide)
  have R2 : 2≤R := by dsimp only [R]; exact_mod_cast size
  have Rz : 0≤R := Nat.cast_nonneg _
  obtain ⟨τp,cosine⟩ := PhysicalPairOmission.angles g n
  have τ1 : τ≤1 := by change sinAngle g n≤1; nlinarith only [cosine,τp,sq_nonneg (corr g n)]
  have cos1 : |corr g n|≤1 := by rw [abs_le];constructor <;> nlinarith only [cosine,sq_nonneg (sinAngle g n)]
  have d1 : (1:ℕ)≤childY N := Nat.one_le_pow _ _ (by decide)
  have det := (ShortScorePhysicalWidth.determinantBound N n g root wid).trans
    (by simpa only [Nat.mul_one] using Nat.mul_le_mul_right ((parentV N)^2) (Nat.mul_le_mul_left 2 d1))
  have strip₁ : (parentV N:ℝ)/2≤(g.b.natAbs:ℝ) := strip.trans_eq (absCast a.bpos).symm
  have strip₂ : (parentV N:ℝ)/2≤(g.B.natAbs:ℝ) := strip'.trans_eq (absCast a.Bpos).symm
  have b₁ : g.b.natAbs≤parentV N := by
    exact_mod_cast (show (g.b.natAbs:ℝ)≤parentV N by rw [Nat.cast_natAbs,Int.cast_abs,←wid]; exact g.bb)
  have b₂ : g.B.natAbs≤parentV N := by
    exact_mod_cast (show (g.B.natAbs:ℝ)≤parentV N by rw [Nat.cast_natAbs,Int.cast_abs,←wid]; exact g.bB)
  have noise : 16*(parentV N:ℝ)^2≤g.σ := by rw [draw]; exact noiseAt size
  have Wn := noise.trans (widthNoise g n g.b a.bpos ((g.a:ℝ)/g.b))
  have Wn' := noise.trans (widthNoise g n g.B a.Bpos ((g.A:ℝ)/g.B))
  have wx : x.width=W*(h:ℝ)/q := by
    change (a.h:ℝ)*W/(root.q:ℝ)=_; rw [absCast a.hpos,absCast root.qpos];ring
  have wy : y.width=W'*(h':ℝ)/q := by
    change (a.h':ℝ)*W'/(root.q:ℝ)=_; rw [absCast a.h'pos,absCast root.qpos];ring
  obtain ⟨eX,sX⟩ := ShortScorePhysicalWidth.leftAxisRadius N n g root a z degree draw
  obtain ⟨eY,sY⟩ := rightAxisRadius N n g root a z degree draw
  have mx0 := margins q h g.b.natAbs k ((g.a:ℝ)/g.b) qp hp kp strip₁ b₁ det t0 t1 hN
  have my0 := margins q h' g.B.natAbs k ((g.A:ℝ)/g.B) qp hp' kp strip₂ b₂ det t0' t1' hN'
  rw [eX] at mx0
  rw [eY] at my0
  obtain ⟨xl,xh,_,_,vx,_,dx⟩ := mx0
  obtain ⟨yl,yh,_,_,vy,_,dy⟩ := my0
  change 13≤X₀ at xl
  change 13≤Y₀ at yl
  have xp : 0<X₀ := (by decide : 0<13).trans_le xl
  have yp : 0<Y₀ := (by decide : 0<13).trans_le yl
  have fitx : (X₀:ℝ)≤8*R^11*(W*(h:ℝ)/q) := by
    rw [←wx]; exact Nat.floor_le (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg Rz _)) x.wp.le)
  have fity : (Y₀:ℝ)≤8*R^11*(W'*(h':ℝ)/q) := by
    rw [←wy]; exact Nat.floor_le (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg Rz _)) y.wp.le)
  have fx : X₀=⌊8*R^11*(W*(h:ℝ)/q)⌋₊ := by rw [←wx];rfl
  have fy : Y₀=⌊8*R^11*(W'*(h':ℝ)/q)⌋₊ := by rw [←wy];rfl
  have meshx := meshNumbers qp Vp hp kp (Nat.zero_le k) τp τ1 R2 period Wn X₀ xp vx (reserve X₀ xh) fitx
  have meshy := meshNumbers qp Vp hp' kp (Nat.zero_le k) τp le_rfl R2 period Wn' Y₀ yp vy (reserve Y₀ yh) fity
  have ax : thetaError (1*x.width/x.step)≤1/2 := by rw [wx,sX];exact meshx.2.2.1
  have ay : thetaError (τ*y.width/y.step)≤1/2 := by rw [wy,sY];exact meshy.2.2.1
  have outer (j : Fin root.k.natAbs) :
      AllAngleGaussianField.Setup (PhysicalPointTest.Request.ordinary (e:=firstBits N)) T₀ C P₀ h k
        (a.x-a.h*(j.val:ℤ)) ((X g n root a j).mesh 1 zero_lt_one ax) (X g n root a j).center R
        (allowance R (R^15370) (FifthRadialDensity.ρ N X₀)) := by
    have c : |(X g n root a j).center|≤((X₀:ℝ)+1)/2+R*(W*(h:ℝ)/q) := by
      have f := Nat.lt_floor_add_one (8*R^11*x.width)
      change 8*R^11*x.width<(X₀:ℝ)+1 at f
      rw [←wx]
      change |x.center|≤_
      linarith only [cx,f,mul_nonneg Rz x.wp.le]
    have H := rows q h g.b.natAbs k ((g.a:ℝ)/g.b) W τ 1 qp hp kp strip₁ b₁ det t0 t1 hN
      τp τ1 le_rfl period Wn (by rw [←wx];exact eX.symm) ((X g n root a j).mesh 1 zero_lt_one ax)
      (X g n root a j).center a.x a.h j.val
      (by change 1*x.width=1*(W*(h:ℝ)/q);rw [wx]) sX rfl u (by simpa only [←wx,X₀,radiusFloor,R] using c)
    rw [fx]
    exact Classical.choice H
  have inner (j : Fin root.k.natAbs) (i : ℤ) (hi : i∈((X g n root a j).mesh 1 zero_lt_one ax).central (X g n root a j).center R) :
      AllAngleGaussianField.Setup (PhysicalPointTest.Request.ordinary (e:=firstBits N)) T₀ C P₀ h' k
        (a.y-a.h'*(slopePower g n*(j.val:ℤ))) ((Y g n root a j).mesh τ τp ay)
        (GaussianMarginals.centre (X g n root a j) (Y g n root a j) (corr g n) i) R
        (allowance R (R^15370) (FifthRadialDensity.ρ N Y₀)) := by
    have bound := centreOfMember (X g n root a j) (Y g n root a j) i cos1 ax hi
    have c : |GaussianMarginals.centre (X g n root a j) (Y g n root a j) (corr g n) i|≤
        ((Y₀:ℝ)+1)/2+R*(W'*(h':ℝ)/q) := by
      have f := Nat.lt_floor_add_one (8*R^11*y.width)
      change 8*R^11*y.width<(Y₀:ℝ)+1 at f
      change |GaussianMarginals.centre (X g n root a j) (Y g n root a j) (corr g n) i|≤|y.center|+R*y.width at bound
      rw [←wy]
      linarith only [cy,f,bound]
    have H := rows q h' g.B.natAbs k ((g.A:ℝ)/g.B) W' τ τ qp hp' kp strip₂ b₂ det t0' t1' hN'
      τp le_rfl τ1 period Wn' (by rw [←wy];exact eY.symm) ((Y g n root a j).mesh τ τp ay)
      (GaussianMarginals.centre (X g n root a j) (Y g n root a j) (corr g n) i) a.y a.h' (slopePower g n*j.val)
      (by change τ*y.width=τ*(W'*(h':ℝ)/q);rw [wy]) sY rfl u' (by simpa only [←wy,Y₀,radiusFloor,R] using c)
    rw [fy]
    exact Classical.choice H
  let d := FifthRadialDensity.ρ N X₀
  let e := FifthRadialDensity.ρ N Y₀
  have dz : 0≤d := (exp_pos _).le.trans dx
  have ez : 0≤e := (exp_pos _).le.trans dy
  have raw := positive g n root a (firstBits N) (firstBits N) .ordinary .ordinary R
    (allowance R (R^15370) d) (allowance R (R^15370) e) bits.2.2.2 bits.2.2.2 Rz
    (by unfold allowance; positivity) (by unfold allowance; positivity) ax ay outer inner
  obtain ⟨far,tilt⟩ := tail g n degree wid draw
  have D0 : 0≤D N := zero_le_one.trans geo.1
  have H0 : 0≤H N := mul_nonneg (rpow_nonneg D0 _) (zero_le_one.trans geo.2.1)
  have tn : 0≤ShortScoreDenominator.R N := rpow_nonneg D0 _
  have tprod : exp (-(FifthRadialDensity.stripDebt N+H N))≤d*e := by
    have cost : exp (-(FifthRadialDensity.stripDebt N+H N))≤exp (-(2048*H N))*exp (-(2048*H N)) := by
      rw [←exp_add,exp_le_exp,FifthRadialDensity.stripDebt];linarith only [tn,H0]
    exact cost.trans (mul_le_mul dx dy (exp_pos _).le dz)
  have tsmall : exp (-(FifthRadialDensity.stripDebt N+H N))≤exp (-(2048*H N)) := by
    rw [exp_le_exp,FifthRadialDensity.stripDebt];linarith only [tn,H0]
  have γ2 : (1+BinaryCoefficientLaw.err g)^n/(1-BinaryCoefficientLaw.err g)^n≤2 := by
    have b : exp (-(FifthRadialDensity.stripDebt N+H N))≤1 :=
      (tsmall.trans (exp_le_one_iff.mpr (by linarith only [H0])))
    linarith only [tilt,b]
  let t := GaussianSlice.tail R
  have tz : 0≤t := (exp_pos _).le
  change 64*t≤exp (-(FifthRadialDensity.stripDebt N+H N))/2 at far
  have tx : exp (-(FifthRadialDensity.stripDebt N+H N))≤d := tsmall.trans dx
  have ty : exp (-(FifthRadialDensity.stripDebt N+H N))≤e := tsmall.trans dy
  have result := pairPrice R2 dz ez tz (by linarith only [far,tx,tz])
    (by linarith only [far,ty,tz]) (by linarith only [far,tprod,tz]) γ2
  dsimp only [PhysicalPointTest.test,PhysicalSignedPhase.Test.read] at raw
  exact raw.trans result

private theorem pointSteps {q y M V P Q r : ℕ} (s : ZMod q) {v : ℕ×ℕ}
    (hv : v∈sourcePoints q y M V P Q r s) :
    FifthSourceUnit.step Q r v=2*|(Q:ℤ)*v.1-(r:ℤ)*v.2| ∧
    ((M:ℝ)*V)/16≤-((Q:ℝ)*v.1-(r:ℝ)*v.2) ∧ (FifthSourceUnit.step Q r v).natAbs≤M*V := by
  obtain ⟨_,eq,cap⟩ := FifthSourceIdealPair.heightData s hv
  let z := FifthSourceIdealPair.rationalHeight Q r v
  have eql : (Q:ℤ)*v.1+(z:ℤ)=(r:ℤ)*v.2 := by exact_mod_cast eq
  have er : (Q:ℝ)*v.1+(z:ℝ)=(r:ℝ)*v.2 := by exact_mod_cast eq
  have eql' : (Q:ℤ)*v.1-(r:ℤ)*v.2=-(z:ℤ) := by linarith only [eql]
  have sh := FifthSourceUnit.stepHeight s hv
  change FifthSourceUnit.step Q r v=2*(z:ℤ) at sh
  have floor : M*V≤16*z := by
    obtain ⟨_,hn,_,_⟩ := mem_filter.mp hv
    obtain ⟨p,ph,hm⟩ := mem_biUnion.mp hn
    obtain ⟨k,hk,eq₀⟩ := mem_image.mp hm
    have h : p*k=z := eq₀.trans (by simp [PhysicalRationalHistogram.numerator,FifthSourceIdealPair.rationalHeight,z])
    exact h ▸ (tagData (sourcePrimeData ph).1.pos hk).2.1
  have lo : (M:ℝ)*V≤16*(z:ℝ) := by exact_mod_cast floor
  constructor
  · rw [eql',abs_neg,abs_of_nonneg (Int.natCast_nonneg z)]
    exact sh
  constructor
  · linarith only [er,lo]
  · rw [sh,Int.natAbs_mul]
    simpa using (show 2*z≤M*V by omega)

private theorem evaluate (n Q r : ℕ) (c e : ℕ → ℤ) (v : ℕ×ℕ) :
    FieldIncidences.evaluation (FifthSourcePairCase.fixed n Q r c e) v =
      FifthBaseCenter.homogeneous (FifthBaseCenter.corrected Q r c e) (n+2) (v.1:ℤ) v.2 := by
  simp only [FieldIncidences.evaluation,ProjectiveRoots.homogeneous,FifthBaseCenter.homogeneous,FifthSourcePairCase.fixed]
  exact Fin.sum_univ_eq_sum_range (fun j => FifthBaseCenter.corrected Q r c e j*(v.1:ℤ)^j*(v.2:ℤ)^(n+2-j)) _

def pairValue (N n : ℕ) (g : Geometry) (root : Root g n) (a : Input g n root) : Prop :=
  let j := PhysicalPairOmission.zeroTag g n root
  let X₀ := radiusFloor N (X g n root a j)
  let Y₀ := radiusFloor N (Y g n root a j)
  |FibreWeights.conditioned (CoefficientLaw.raw g.σ) (BinaryCoefficientLaw.target (n:=n) g)
      (allowed g n root) (CoefficientCellLaw.tests g n root a
        (ScalarPopulations.ordinary (childY N)) (ScalarPopulations.ordinary (childY N)))|
      ≤ (N.size:ℝ)^30760*FifthRadialDensity.ρ N X₀*FifthRadialDensity.ρ N Y₀

private theorem memberPair (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop, ∀ (n q P Q r y : ℕ) (c e : ℕ → ℤ),
      n+2=mainDegree N →
      let M := ShortScorePhysicalWidth.fieldM N
      let V := parentV N
      0<q → Q∈fieldPrimes M → r∈offsets M →
      FifthBaseCenter.homogeneous c (mainDegree N) (r:ℤ) (Q:ℤ)=N →
      (∀ j : ℕ,0<j → j≤mainDegree N → |(c j:ℝ)|≤(Q:ℝ)/2) →
      (∀ j,0≤e j ∧ e j≤1) →
      let f := FifthSourcePairCase.fixed n Q r c e
      ∀ (s : ZMod q) (v w : ℕ×ℕ),
      v∈sourcePoints q y M V P Q r s → w∈sourcePoints q y M V P Q r s → v≠w →
      ∀ (g : Geometry) (root : Root g n) (a : Input g n root),
      g.a=(v.1:ℤ) → g.b=(v.2:ℤ) → g.A=(w.1:ℤ) → g.B=(w.2:ℤ) →
      g.σ=(ShortScorePhysicalWidth.sigma N:ℝ) → g.width=(V:ℝ) → root.q=(q:ℤ) →
      a.F=FieldIncidences.evaluation f v → a.F'=FieldIncidences.evaluation f w →
      a.h=FifthSourceUnit.step Q r v → a.h'=FifthSourceUnit.step Q r w →
      a.h.natAbs.Coprime a.x.natAbs → a.h'.natAbs.Coprime a.y.natAbs →
      pairValue N n g root a := by
  filter_upwards [physicalPair rh grh,FifthBaseCenter.fittedCenters] with N positive centers
  intro n q P Q r y c e degree M V qp hQ hr anchor digits bits f s v w hv hw distinct
    g root a ga gb gA gB gσ gV rq eval₁ eval₂ step₁ step₂ unit₁ unit₂
  let nz : NeZero q := ⟨qp.ne'⟩
  with_reducible
    obtain ⟨_,vb,_,_,vd,_⟩ := sourcePointGeometry s hQ hr hv
    obtain ⟨_,wb,_,_,wd,_⟩ := sourcePointGeometry s hQ hr hw
    obtain ⟨stepv,strv,capv⟩ := pointSteps s hv
    obtain ⟨stepw,strw,capw⟩ := pointSteps s hw
  have Qlo : 3*M<4*Q := by have lo := (fieldPrimeData hQ).2.1; omega
  have al : 0≤g.a := by rw [ga]; exact Int.natCast_nonneg _
  have a2 : g.a≤g.b := by rw [ga,gb]; exact_mod_cast vb.le
  have Al : 0≤g.A := by rw [gA]; exact Int.natCast_nonneg _
  have A2 : g.A≤g.B := by rw [gA,gB]; exact_mod_cast wb.le
  have hv₁ : a.h=2*|(Q:ℤ)*g.a-(r:ℤ)*g.b| := by rw [ga,gb,step₁,stepv]
  have hw₁ : a.h'=2*|(Q:ℤ)*g.A-(r:ℤ)*g.B| := by rw [gA,gB,step₂,stepw]
  have hl₁ : ((M:ℝ)*V)/16≤-((Q:ℝ)*g.a-(r:ℝ)*g.b) := by
    simpa only [ga,gb,Int.cast_natCast] using strv
  have hl₂ : ((M:ℝ)*V)/16≤-((Q:ℝ)*g.A-(r:ℝ)*g.B) := by
    simpa only [gA,gB,Int.cast_natCast] using strw
  have F₁ : a.F=FifthBaseCenter.homogeneous (FifthBaseCenter.corrected Q r c e) (mainDegree N) g.a g.b := by
    rw [ga,gb,eval₁,←degree]; exact evaluate n Q r c e v
  have F₂ : a.F'=FifthBaseCenter.homogeneous (FifthBaseCenter.corrected Q r c e) (mainDegree N) g.A g.B := by
    rw [gA,gB,eval₂,←degree]; exact evaluate n Q r c e w
  obtain ⟨center₁,center₂⟩ := centers Q r c e (fieldPrimeData hQ).1.pos Qlo (fieldPrimeData hQ).2.2
    (offsetLt hQ hr).le anchor digits bits g n root a (PhysicalPairOmission.zeroTag g n root)
    degree gV gσ al a2 Al A2 hv₁ hw₁ hl₁ hl₂ F₁ F₂
  have b₁ : (V:ℝ)/2≤(g.b:ℝ) := by
    have b := (denominatorData vd).2.1
    have lc : V≤2*v.2 := by omega
    rw [gb,Int.cast_natCast]
    have lr : (V:ℝ)≤2*(v.2:ℝ) := by exact_mod_cast lc
    linarith only [lr]
  have b₂ : (V:ℝ)/2≤(g.B:ℝ) := by
    have b := (denominatorData wd).2.1
    have lc : V≤2*w.2 := by omega
    rw [gB,Int.cast_natCast]
    have lr : (V:ℝ)≤2*(w.2:ℝ) := by exact_mod_cast lc
    linarith only [lr]
  have sl (v : ℕ×ℕ) (vp : v.1<v.2) : 0≤(v.1:ℝ)/v.2 ∧ (v.1:ℝ)/v.2≤1 := by
    have p : 0<(v.2:ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt vp)
    exact ⟨div_nonneg (Nat.cast_nonneg _) p.le, (div_le_one p).mpr (by exact_mod_cast vp.le)⟩
  obtain ⟨s0,s1⟩ := sl v vb
  obtain ⟨t0,t1⟩ := sl w wb
  have matchDet : sourceDet v w=root.q*root.k := by
    rw [←root.detEq,ga,gb,gA,gB];rfl
  have matchK : (sourceDet v w).natAbs/q=root.k.natAbs := by
    rw [matchDet,rq,Int.natAbs_mul]
    change q*root.k.natAbs/q=root.k.natAbs
    rw [Nat.mul_comm q,Nat.mul_div_cancel _ qp]
  have angleAll : 0<(sourceDet v w).natAbs/q ∧ 0<sinAngle g n ∧
      (((sourceDet v w).natAbs/q:ℕ):ℝ)/sinAngle g n≤8*(V:ℝ)^2/q := by
    with_reducible exact @periodAngle n q y M V P Q r nz s hQ hr v w hv hw distinct g ga gb gA gB
  have angle := angleAll.2.2
  rw [matchK] at angle
  exact positive g n root a degree gV gσ b₁ b₂
    (by simpa only [ga,gb,Int.cast_natCast] using s0) (by simpa only [ga,gb,Int.cast_natCast] using s1)
    (by simpa only [gA,gB,Int.cast_natCast] using t0) (by simpa only [gA,gB,Int.cast_natCast] using t1)
    (step₁ ▸ capv) (step₂ ▸ capw) unit₁ unit₂ (by rw [rq];exact angle) center₁ center₂

/-- The factor-size conditions give coprimality for each pooled source point. -/
private theorem balancedUnit {n q y M V P Q r A B N : ℕ} (ap : A.Prime) (bp : B.Prime)
    (shape : N=A*B) (ca : M*V<8*A) (cb : M*V<8*B) (vc : V≤3*M/4)
    (hQ : Q∈fieldPrimes M) (hr : r∈offsets M) (s : ZMod q) {v : ℕ×ℕ}
    (hv : v∈sourcePoints q y M V P Q r s) (f : FieldIncidences.Form (n+2))
    (anchor : FieldIncidences.evaluation f (r,Q)=N)
    (binary : Irreducible (baseForm 2 f)) (monic : (baseForm 2 f).Monic)
    (degree : (baseForm 2 f).natDegree=n+2) :
    IsCoprime (FieldIncidences.evaluation f v) (FifthSourceUnit.step Q r v) := by
  with_reducible
    have primitive := (@sourcePointGeometry q y M V P Q r s hQ hr v hv).2.2.1
    simpa only [FifthSourceUnit.step] using (@FifthSourceIdealPair.sourceBaseUnit (n+2) q y M V P Q r A B ap bp ca cb vc hQ hr s v hv f
      (shape ▸ anchor) (FifthSourceUnit.binaryParity f v primitive (by omega) binary monic degree)).neg_right

/-- Distinct points in the pooled box, including adjacent slopes, with arbitrary coprime evaluations. -/
theorem sourcePairOfUnits (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop, ∀ (n q P Q r y : ℕ) (c e : ℕ → ℤ),
      n+2=mainDegree N →
      let M := ShortScorePhysicalWidth.fieldM N
      let V := parentV N
      let σ := (ShortScorePhysicalWidth.sigma N:ℝ)
      q.Prime → 2<q → q≤V/2 →
      Q∈fieldPrimes M → r∈offsets M →
      FifthBaseCenter.homogeneous c (mainDegree N) (r:ℤ) (Q:ℤ)=N →
      (∀ j : ℕ,0<j → j≤mainDegree N → |(c j:ℝ)|≤(Q:ℝ)/2) →
      (∀ j,0≤e j ∧ e j≤1) →
      let f := FifthSourcePairCase.fixed n Q r c e
      FieldIncidences.evaluation f (r,Q)=N →
      Irreducible (baseForm 2 f) →
      (baseForm 2 f).Monic →
      (baseForm 2 f).natDegree=n+2 →
      ∀ (s : ZMod q), admissible q Q r s →
      ∀ v w : ℕ×ℕ, v∈sourcePoints q y M V P Q r s → w∈sourcePoints q y M V P Q r s →
      v≠w →
      IsCoprime (FieldIncidences.evaluation f v) (FifthSourceUnit.step Q r v) →
      IsCoprime (FieldIncidences.evaluation f w) (FifthSourceUnit.step Q r w) →
      ∃ (g : Geometry) (root : Root g n) (a : Input g n root),
        (g.a,g.b)=((v.1:ℤ),(v.2:ℤ)) ∧ (g.A,g.B)=((w.1:ℤ),(w.2:ℤ)) ∧
        g.σ=σ ∧ g.width=V ∧ root.q=(q:ℤ) ∧
        a.F=FieldIncidences.evaluation f v ∧ a.F'=FieldIncidences.evaluation f w ∧
        a.h=FifthSourceUnit.step Q r v ∧ a.h'=FifthSourceUnit.step Q r w ∧
        FieldIncidences.isRoot (sampledForm Q r f (VectorCoefficientLaw.listed root.base)) q s.val ∧
        pairValue N n g root a := by
  filter_upwards [memberPair rh grh,FifthSourcePairCase.actualScale] with N members actual
  intro n q P Q r y c e degree M V σ qp q2 qv hQ hr
    anchor digits bits f _ _ _ _ s hs v w hv hw distinct vx wx
  obtain ⟨σ1,flat⟩ := actual
  have geom : ∃ g : Geometry,
      g.a=(v.1:ℤ) ∧ g.b=(v.2:ℤ) ∧ g.A=(w.1:ℤ) ∧ g.B=(w.2:ℤ) ∧ g.σ=σ ∧ g.width=V := by
    with_reducible exact @FifthSourceIdealPair.actualPairGeometry q y M V P Q r hQ hr s v w hv hw distinct σ σ1 flat
  obtain ⟨g,ga,gb,gA,gB,gσ,gV⟩ := geom
  letI : Fact q.Prime := ⟨qp⟩
  have left : (g.a,g.b)=((v.1:ℤ),(v.2:ℤ)) := Prod.ext ga gb
  have right : (g.A,g.B)=((w.1:ℤ),(w.2:ℤ)) := Prod.ext gA gB
  with_reducible
    obtain ⟨root,a,rq,eval₁,eval₂,step₁,step₂,isRoot⟩ :=
      @FifthSourceUnit.commonRootInput n q y M V P Q r _ f q2 qv hQ hr s hs v w hv hw g left right
  have unit₁ := FifthSourceUnit.dividedUnit a.base₁ (show IsCoprime a.F a.h by rwa [eval₁,step₁])
  have unit₂ := FifthSourceUnit.dividedUnit a.base₂ (show IsCoprime a.F' a.h' by rwa [eval₂,step₂])
  with_reducible
    have physical := members n q P Q r y c e degree qp.pos hQ hr anchor digits bits s v w hv hw distinct
      g root a ga gb gA gB gσ gV rq eval₁ eval₂ step₁ step₂ unit₁ unit₂
  exact ⟨g,root,a,left,right,gσ,gV,rq,eval₁,eval₂,step₁,step₂,isRoot,physical⟩

theorem sourcePair (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop, ∀ (n q P Q r A B y : ℕ) (c e : ℕ → ℤ),
      n+2=mainDegree N → A.Prime → B.Prime → N=A*B →
      let M := ShortScorePhysicalWidth.fieldM N
      let V := parentV N
      let σ := (ShortScorePhysicalWidth.sigma N:ℝ)
      M*V<8*A → M*V<8*B → V≤3*M/4 →
      q.Prime → 2<q → q≤V/2 →
      Q∈fieldPrimes M → r∈offsets M →
      FifthBaseCenter.homogeneous c (mainDegree N) (r:ℤ) (Q:ℤ)=N →
      (∀ j : ℕ,0<j → j≤mainDegree N → |(c j:ℝ)|≤(Q:ℝ)/2) →
      (∀ j,0≤e j ∧ e j≤1) →
      let f := FifthSourcePairCase.fixed n Q r c e
      FieldIncidences.evaluation f (r,Q)=N →
      Irreducible (baseForm 2 f) →
      (baseForm 2 f).Monic →
      (baseForm 2 f).natDegree=n+2 →
      ∀ (s : ZMod q), admissible q Q r s →
      ∀ v w : ℕ×ℕ, v∈sourcePoints q y M V P Q r s → w∈sourcePoints q y M V P Q r s →
      v≠w →
      ∃ (g : Geometry) (root : Root g n) (a : Input g n root),
        (g.a,g.b)=((v.1:ℤ),(v.2:ℤ)) ∧ (g.A,g.B)=((w.1:ℤ),(w.2:ℤ)) ∧
        g.σ=σ ∧ g.width=V ∧ root.q=(q:ℤ) ∧
        a.F=FieldIncidences.evaluation f v ∧ a.F'=FieldIncidences.evaluation f w ∧
        a.h=FifthSourceUnit.step Q r v ∧ a.h'=FifthSourceUnit.step Q r w ∧
        FieldIncidences.isRoot (sampledForm Q r f (VectorCoefficientLaw.listed root.base)) q s.val ∧
        pairValue N n g root a := by
  filter_upwards [sourcePairOfUnits rh grh] with N physical
  intro n q P Q r A B y c e degree ap bp shape M V _σ ca cb vc qp q2 qv hQ hr
    anchor digits bits f fa binary monic fd s hs v w hv hw distinct
  with_reducible
    exact physical n q P Q r y c e degree qp q2 qv hQ hr anchor digits bits fa binary monic fd s hs v w hv hw distinct
      (@balancedUnit n q y M V P Q r A B N ap bp shape ca cb vc hQ hr s v hv f fa binary monic fd)
      (@balancedUnit n q y M V P Q r A B N ap bp shape ca cb vc hQ hr s w hw f fa binary monic fd)

/-- The two positive tests recover the exact two scalar divided observations on
the original coefficient fibre. This identity also holds off the root coset. -/
theorem cofactorExact {n q y M V P Q r : ℕ} [Fact q.Prime] (f : FieldIncidences.Form (n+2))
    (q2 : 2<q) (qv : q≤V/2) (hQ : Q∈fieldPrimes M) (hr : r∈offsets M)
    (s : ZMod q) (hs : admissible q Q r s) {v w : ℕ×ℕ}
    (hv : v∈sourcePoints q y M V P Q r s) (hw : w∈sourcePoints q y M V P Q r s)
    (g : Geometry) (root : Root g n) (a : Input g n root)
    (rq : root.q=(q:ℤ))
    (ev : a.F=FieldIncidences.evaluation f v) (ew : a.F'=FieldIncidences.evaluation f w)
    (hv' : a.h=FifthSourceUnit.step Q r v) (hw' : a.h'=FifthSourceUnit.step Q r w)
    (z : ℕ) :
    (fun j => FifthSourceIdealPair.pairCofactorTest
      (FifthSourceIdealPair.sourceRoot f q2 qv hQ hr s hs hv)
      (FifthSourceIdealPair.sourceRoot f q2 qv hQ hr s hs hw) z
      (FifthSourceIdealPair.recoverPair g n j)) =
    CoefficientCellLaw.tests g n root a (ScalarPopulations.ordinary z) (ScalarPopulations.ordinary z) := by
  funext j
  simp only [FifthSourceIdealPair.pairCofactorTest,FifthSourceIdealPair.recoverPair,
    FifthSourceIdealPair.cofactorTest,ScalarConditioned.Root.divide,CoefficientCellLaw.tests,
    CoefficientCellLaw.observed,ScalarPopulations.ordinary,ev,ew,hv',hw',rq,FifthSourceUnit.step,
    FifthSourceIdealPair.sourceRoot,FifthSourceIdealPair.makeRoot,neg_mul,sub_neg_eq_add]
  simp only [mul_comm j.1,mul_comm j.2]

/-- On every coefficient vector, the physical lattice anchor and the original
scalar root test give the same event. -/
theorem cosetExact {n q y M V P Q r : ℕ} [Fact q.Prime] (f : FieldIncidences.Form (n+2))
    (q2 : 2<q) (qv : q≤V/2) (hQ : Q∈fieldPrimes M) (hr : r∈offsets M)
    (s : ZMod q) (hs : admissible q Q r s) {v w : ℕ×ℕ}
    (hv : v∈sourcePoints q y M V P Q r s) (g : Geometry) (root : Root g n) (a : Input g n root)
    (ga : g.a=(v.1:ℤ)) (gb : g.b=(v.2:ℤ)) (rq : root.q=(q:ℤ))
    (ev : a.F=FieldIncidences.evaluation f v) (hv' : a.h=FifthSourceUnit.step Q r v)
    (c : Fin (n+2)→ℤ) :
    BinaryCoefficientLaw.target g c∈allowed g n root ↔
      (FifthSourceIdealPair.pairTarget n v w c).1∈(FifthSourceIdealPair.sourceRoot f q2 qv hQ hr s hs hv).allowed := by
  rw [FifthSourceIdealPair.pairAllowedResidue g n root c,rq]
  let j := ScalarCoefficientPlane.target n v.1 v.2 c
  let j₀ := ScalarCoefficientPlane.target n v.1 v.2 root.base
  let h := FifthSourceIdealPair.multiplier Q r v
  let F := FieldIncidences.evaluation f v
  have left (c' : Fin (n+2)→ℤ) : CoefficientPhaseLattice.left g n c' =
      ScalarCoefficientPlane.target n v.1 v.2 c' := by
    unfold CoefficientPhaseLattice.left
    rw [ga,gb]
  simp only [left]
  change ((q:ℤ)∣j-j₀) ↔ ((q:ℤ)∣F+h*j)
  have base : F+h*j₀=(q:ℤ)*a.x := by
    simpa only [ev,hv',rq,FifthSourceUnit.step,left,neg_mul,sub_neg_eq_add] using a.base₁
  have anchor : ((F+h*j₀:ℤ):ZMod q)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨a.x,base⟩
  have unit : (h:ZMod q)≠0 := FifthSourceIdealPair.multiplierModUnit q2 qv hQ hr s hs hv
  have transfer : ((F+h*j:ℤ):ZMod q)=(h:ZMod q)*((j-j₀:ℤ):ZMod q) := by
    push_cast at anchor ⊢
    calc
      _ = ((F:ZMod q)+(h:ZMod q)*(j₀:ZMod q))+(h:ZMod q)*((j:ZMod q)-(j₀:ZMod q)) := by ring
      _ = _ := by rw [anchor,zero_add]
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,←ZMod.intCast_zmod_eq_zero_iff_dvd,transfer]
  simp only [mul_eq_zero,unit,false_or]

private theorem compareTheta {g : Geometry} {v : ℕ×ℕ}
    (ga : g.a=(v.1:ℤ)) (gb : g.b=(v.2:ℤ)) (V1 : 1≤g.width) (b0 : 0<v.2) :
    FifthSourceIdealPair.scalarError v g.σ≤BinaryCoefficientLaw.err g := by
  have av : (v.1:ℝ)≤g.width := by
    simpa only [ga,Int.cast_natCast,abs_of_nonneg (show (0:ℝ)≤v.1 from Nat.cast_nonneg _)] using g.ba
  have bv : (v.2:ℝ)≤g.width := by
    simpa only [gb,Int.cast_natCast,abs_of_nonneg (show (0:ℝ)≤v.2 from Nat.cast_nonneg _)] using g.bb
  have bpos : 0<(v.2:ℝ) := Nat.cast_pos.mpr b0
  have sp : 0<(v.1:ℝ)^2+(v.2:ℝ)^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos bpos)
  have V2 := one_le_pow₀ (n := 2) V1
  have grow : g.width^2≤(g.width^2)^2 := by
    rw [pow_two (g.width^2)]
    exact le_mul_of_one_le_right (sq_nonneg _) V2
  have box : (v.1:ℝ)^2+(v.2:ℝ)^2≤(sqrt 6*g.width^2)^2 := by
    rw [mul_pow,sq_sqrt (by norm_num : (0:ℝ)≤6)]
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg v.1) av 2,pow_le_pow_left₀ (Nat.cast_nonneg v.2) bv 2,
      grow,sq_nonneg (g.width^2)]
  have sb : sqrt ((v.1:ℝ)^2+(v.2:ℝ)^2)≤sqrt 6*g.width^2 :=
    (sqrt_le_iff.mpr ⟨mul_nonneg (sqrt_nonneg _) (sq_nonneg _),box⟩)
  unfold FifthSourceIdealPair.scalarError BinaryCoefficientLaw.err
  apply thetaErrorAntitone (div_pos (zero_lt_one.trans_le g.σlarge)
    (mul_pos (sqrt_pos.mpr (by norm_num)) (pow_pos g.wp _)))
  exact div_le_div_of_nonneg_left (zero_le_one.trans g.σlarge) (sqrt_pos.mpr sp) sb

/-- The original source root costs at most (12/q) on the same unconditioned
coefficient vector. The scalar Gaussian tests use the actual fifth width. -/
theorem originalPair : ∀ᶠ N : ℕ in atTop, ∀{n q y M P Q r : ℕ} [Fact q.Prime]
    (f : FieldIncidences.Form (n+2)) (q2 : 2<q) (qv : q≤parentV N/2)
    (hQ : Q∈fieldPrimes M) (hr : r∈offsets M) (s : ZMod q) (hs : admissible q Q r s)
    {v w : ℕ×ℕ}
    (hv : v∈sourcePoints q y M (parentV N) P Q r s)
    (hw : w∈sourcePoints q y M (parentV N) P Q r s)
    (g : Geometry) (root : Root g n) (a : Input g n root),
    n+2=mainDegree N → g.width=(parentV N:ℝ) → g.σ=(ShortScorePhysicalWidth.sigma N:ℝ) →
    g.a=(v.1:ℤ) → g.b=(v.2:ℤ) → g.A=(w.1:ℤ) → g.B=(w.2:ℤ) → root.q=(q:ℤ) →
    a.F=FieldIncidences.evaluation f v → a.F'=FieldIncidences.evaluation f w →
    a.h=FifthSourceUnit.step Q r v → a.h'=FifthSourceUnit.step Q r w →
    pairValue N n g root a →
    let j := PhysicalPairOmission.zeroTag g n root
    let X₀ := radiusFloor N (X g n root a j)
    let Y₀ := radiusFloor N (Y g n root a j)
    SamplerTransfer.vector (SamplerTransfer.ideal g.σ) (n+2)
      (fun xs => sourcePointTest q (childY N) Q r f s v xs*sourcePointTest q (childY N) Q r f s w xs)
      ≤12*((N.size:ℝ)^30760*FifthRadialDensity.ρ N X₀*FifthRadialDensity.ρ N Y₀)/q := by
  filter_upwards [FifthRetainedPair.gaussianDebts,IntegerInputScales.geometry,
    InputDegreeScale.sizeTop.eventually_ge_atTop 2] with N tilt geo large
  intro n q y M P Q r _ f q2 qv hQ hr s hs v w hv hw g root a degree wid σ ga gb gA gB rq fv fw h h'
    localBound j X₀ Y₀
  with_reducible obtain ⟨_,vb,_,_,_,_⟩ := sourcePointGeometry s hQ hr hv
  have vb0 : 0<v.2 := (Nat.zero_le _).trans_lt vb
  have v1 : 1≤parentV N := Nat.one_le_pow _ _ (by decide)
  have vg : 1≤g.width := by rw [wid];exact_mod_cast v1
  let ε := FifthSourceIdealPair.scalarError v g.σ
  let δ := BinaryCoefficientLaw.err g
  have eδ : ε≤δ := compareTheta ga gb vg vb0
  have δ1 : δ<1 := g.fine
  have ε1 : ε<1 := eδ.trans_lt δ1
  have ε0 : 0≤ε := thetaErrorNonneg (div_pos (zero_lt_one.trans_le g.σlarge)
    (sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (Nat.cast_pos.mpr vb0)))))
  have ratio : (1+ε)/(1-ε)≤(1+δ)/(1-δ) :=
    div_le_div₀ (add_nonneg zero_le_one (ε0.trans eδ)) (by linarith only [eδ]) (sub_pos.mpr δ1)
      (by linarith only [eδ])
  have b1 : 1≤(1+δ)/(1-δ) :=
    (one_le_div (sub_pos.mpr δ1)).mpr (by linarith only [ε0,eδ])
  obtain ⟨_,δn⟩ := tilt g n degree wid σ
  have debt0 : 0≤FifthRadialDensity.stripDebt N+H N := by
    have D0 := zero_le_one.trans geo.1
    have H0 : 0≤H N := mul_nonneg (rpow_nonneg D0 _) (zero_le_one.trans geo.2.1)
    have R0 : 0≤ShortScoreDenominator.R N := rpow_nonneg D0 _
    unfold FifthRadialDensity.stripDebt
    linarith only [H0,R0]
  have δp := exp_le_one_iff.mpr (neg_nonpos.mpr debt0)
  have dupper : ((1+δ)/(1-δ))^n≤17/16 := by
    rw [div_pow]
    linarith only [δn,δp]
  have d3 : 3≤mainDegree N := (ActualFieldDegree.rounding (ActualFieldDegree.target (83/100) N)).2.1
  have plus : n+1≤n+n := by omega
  have scalarTilt : (1+ε)^(n+1)/(1-ε)^(n+1)≤2 := by
    rw [←div_pow]
    have i := pow_le_pow_left₀ (div_nonneg (add_nonneg zero_le_one ε0) (sub_nonneg.mpr ε1.le)) ratio (n+1)
    have j' := pow_le_pow_right₀ b1 plus
    apply i.trans (j'.trans _)
    rw [pow_add]
    exact (mul_le_mul dupper dupper (pow_nonneg (zero_le_one.trans b1) _) (by norm_num)).trans (by norm_num)
  let S := FifthSourceIdealPair.scalarWidth n v g.σ
  have SS : g.σ≤S := scalarWidthAtLeast n v vb0 (zero_le_one.trans g.σlarge)
  have S1 : 1≤S := g.σlarge.trans SS
  have vn : 0<(parentV N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have v1r : (1:ℝ)≤parentV N := by exact_mod_cast v1
  have qLe : (q:ℝ)≤parentV N := by exact_mod_cast qv.trans (Nat.div_le_self _ _)
  have qp : 0<(q:ℝ) := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  have qNoise : 16*(parentV N:ℝ)^2≤g.σ := by rw [σ];exact noiseAt large
  have qwide : (2:ℝ)≤S/q := (le_div_iff₀ qp).mpr (by nlinarith only [qLe,
    (le_mul_of_one_le_right vn.le v1r : (parentV N:ℝ)≤(parentV N:ℝ)*(parentV N:ℝ)),qNoise,SS,vn])
  have sFlat := (thetaErrorAntitone (by norm_num : (0:ℝ)<2) qwide).trans GaussianContent.flatTwo
  let K := (N.size:ℝ)^30760*FifthRadialDensity.ρ N X₀*FifthRadialDensity.ρ N Y₀
  have K0 : 0≤K := (abs_nonneg _).trans localBound
  with_reducible
    have math := @FifthSourceIdealPair.idealOffDiagonalFromPlane n q y (childY N) M (parentV N) P Q r _
      g.σ g.σlarge f q2 qv hQ hr s hs v w hv hw g root ga gb gA gB S1 ε1 sFlat scalarTilt K K0
    have matchFun := @cofactorExact n q y M (parentV N) P Q r _ f q2 qv hQ hr s hs v w hv hw
      g root a rq fv fw h h' (childY N)
    apply math (fun c => @cosetExact n q y M (parentV N) P Q r _ f q2 qv hQ hr s hs v w
      hv g root a ga gb rq fv h c)
  rw [matchFun]
  exact (le_abs_self _).trans localBound

private theorem evalRowBound (n : ℕ) (np : 0<n) {t : ℝ} (t0 : 0≤t) (t1 : t≤1) :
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

/-- The lowest real outer endpoint permitted by the fifth-source box. -/
def boxReferenceReal (N q : ℕ) : ℝ :=
  (N.size:ℝ)^11*(ShortScorePhysicalWidth.sigma N:ℝ)*(ShortScorePhysicalWidth.fieldM N:ℝ)*
    (parentV N:ℝ)/q*((parentV N:ℝ)/2)^(mainDegree N-1)

def boxReference (N q : ℕ) : ℕ := ⌊boxReferenceReal N q⌋₊

/-- The gap is logarithmic in the change of the `(d-1)`-st power of the
denominator. It is linear in the degree, uniformly in the prime and the angle. -/
theorem boxRadiusGap {N q h b : ℕ} {t : ℝ}
    (size : 2≤N.size) (Mp : 0<ShortScorePhysicalWidth.fieldM N) (V2 : 2≤parentV N)
    (qp : 0<q) (qV : q≤parentV N) (t0 : 0≤t) (t1 : t≤1)
    (hlo : (ShortScorePhysicalWidth.fieldM N:ℝ)*(parentV N:ℝ)/8≤h)
    (hhi : h≤ShortScorePhysicalWidth.fieldM N*parentV N)
    (blo : (parentV N:ℝ)/2≤b) (bhi : b≤parentV N) :
    let X := ⌊ShortScorePhysicalWidth.outer N q h b t⌋₊
    0<boxReference N q ∧ boxReference N q≤X ∧
      FifthRadialDensity.gap X (boxReference N q)≤8*(mainDegree N:ℝ) := by
  intro X
  let R := (N.size:ℝ)
  let V := (parentV N:ℝ)
  let M := (ShortScorePhysicalWidth.fieldM N:ℝ)
  let σ := (ShortScorePhysicalWidth.sigma N:ℝ)
  let d := mainDegree N
  let p := d-1
  let H₀ := M*V/8
  let B := 8*R^11*σ/(q:ℝ)
  let U := boxReferenceReal N q
  let x := boxReference N q
  let A := ShortScorePhysicalWidth.outer N q h b t
  let F := ‖EvaluationPlane.row d t‖
  have d3 : 3≤d := (ActualFieldDegree.rounding (ActualFieldDegree.target (83/100) N)).2.1
  have dp : 0<d := (by decide : 0<3).trans_le d3
  have d1 : (1:ℝ)≤d := by exact_mod_cast dp
  have qp' : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have V2' : 2≤V := by dsimp only [V];exact_mod_cast V2
  have Vp : 0<V := (by norm_num : (0:ℝ)<2).trans_le V2'
  have M1 : 1≤M := Nat.one_le_cast.mpr Mp
  have R2 : 2≤R := by dsimp only [R];exact_mod_cast size
  have σ2 : 2≤σ := by
    have v := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) V2' 2
    exact (by norm_num : (2:ℝ)≤16*2^2).trans
      ((mul_le_mul_of_nonneg_left v (by norm_num)).trans (noiseAt size))
  have B0 : 0≤B := div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
    (pow_nonneg (zero_le_two.trans R2) _)) (zero_le_two.trans σ2)) qp'.le
  have H0 : 0≤H₀ := div_nonneg (mul_nonneg (zero_le_one.trans M1) Vp.le) (by norm_num)
  have Vh : 1≤V/2 := by linarith only [V2']
  have bup : (b:ℝ)≤V := Nat.cast_le.mpr bhi
  have hup : (h:ℝ)≤8*H₀ := by
    have a : (h:ℝ)≤M*V := by dsimp only [M,V];exact_mod_cast hhi
    dsimp only [H₀];linarith only [a]
  have F1 : 1≤F := by
    let i : Fin d := ⟨0,dp⟩
    simpa only [i,EvaluationPlane.row_apply,pow_zero,abs_one] using
      EvaluationPlane.coordinateBound (EvaluationPlane.row d t) i
  have Fd : F≤d := evalRowBound d dp t0 t1
  have Uf : U=B*H₀*(V/2)^p := by dsimp only [U,boxReferenceReal,B,H₀,V,R,σ,M,p,d]; ring
  have Af : A=B*(h:ℝ)*(b:ℝ)^p*F := by
    dsimp only [A,ShortScorePhysicalWidth.outer,B,R,σ,p,d,F]
    ring
  have U2 : 2≤U := by
    have R1 : 1≤R := (by norm_num : (1:ℝ)≤2).trans R2
    have a : 1≤V/q := (one_le_div qp').mpr (Nat.cast_le.mpr qV)
    have cb : 1≤R^11*M*(V/q)*(V/2)^p :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := _) R1) M1) a)
        (one_le_pow₀ (n := _) Vh)
    have eq : U=σ*(R^11*M*(V/q)*(V/2)^p) := by dsimp only [U,boxReferenceReal,R,σ,M,V,p,d];ring
    rw [eq]
    exact σ2.trans (le_mul_of_one_le_right (zero_le_two.trans σ2) cb)
  have lo : U≤A := by
    rw [Uf,Af]
    have a := mul_le_mul_of_nonneg_left hlo B0
    have c := pow_le_pow_left₀ (zero_le_one.trans Vh) blo p
    have prod := mul_le_mul a c (pow_nonneg (zero_le_one.trans Vh) _) (mul_nonneg B0 (Nat.cast_nonneg _))
    exact prod.trans (le_mul_of_one_le_right
      (mul_nonneg (mul_nonneg B0 (Nat.cast_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) _)) F1)
  have hi : A≤(8*2^p*(d:ℝ))*U := by
    have u := mul_le_mul (mul_le_mul_of_nonneg_left hup B0)
      (pow_le_pow_left₀ (Nat.cast_nonneg b) bup p) (pow_nonneg (Nat.cast_nonneg b) _)
      (mul_nonneg B0 (mul_nonneg (by norm_num) H0))
    have ur := mul_le_mul u Fd (zero_le_one.trans F1)
      (mul_nonneg (mul_nonneg B0 (mul_nonneg (by norm_num) H0)) (pow_nonneg Vp.le _))
    rw [Af,Uf]
    refine ur.trans_eq ?_
    rw [show V^p=2^p*(V/2)^p by rw [←mul_pow];congr 1;ring]
    ring
  have xl : x≤X := Nat.floor_mono lo
  have xReal : U/2≤(x:ℝ) := by
    have f := Nat.lt_floor_add_one U
    change U<(x:ℝ)+1 at f
    linarith only [f,U2]
  have xp : 0<x := Nat.cast_pos.mp ((half_pos ((by norm_num : (0:ℝ)<2).trans_le U2)).trans_le xReal)
  have Xp : 0<X := xp.trans_le xl
  have Xl : (X:ℝ)≤A := Nat.floor_le ((zero_le_two.trans U2).trans lo)
  have f : (X:ℝ)/x≤16*2^p*(d:ℝ) := (div_le_iff₀ (Nat.cast_pos.mpr xp)).mpr (by
    have u : 16*2^p*(d:ℝ)*(U/2)≤16*2^p*(d:ℝ)*(x:ℝ) := mul_le_mul_of_nonneg_left xReal
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤16) (pow_nonneg (by norm_num : (0:ℝ)≤2) p)) (Nat.cast_nonneg d))
    exact (Xl.trans hi).trans (by convert u using 1; ring))
  have lg := log_le_log (div_pos (Nat.cast_pos.mpr Xp) (Nat.cast_pos.mpr xp)) f
  have q2 : (0:ℝ)<(2:ℝ)^p := pow_pos (by norm_num) _
  rw [log_mul (mul_ne_zero (by norm_num) q2.ne') (Nat.cast_ne_zero.mpr dp.ne'),
    log_mul (by norm_num) q2.ne',log_pow,show (16:ℝ)=2^4 by norm_num,log_pow] at lg
  have two : log 2≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have pp : (p:ℝ)≤d := Nat.cast_le.mpr (Nat.sub_le _ _)
  have hp2 := (mul_le_mul_of_nonneg_left two (Nat.cast_nonneg p)).trans (by simpa only [mul_one] using pp)
  have last := log_le_sub_one_of_pos (Nat.cast_pos.mpr dp : (0:ℝ)<d)
  have l4 : 4*log 2≤4 := by linarith only [two]
  norm_num only [Nat.cast_ofNat] at lg
  refine ⟨xp,xl,?_⟩
  change log ((X:ℝ)/x)≤8*(d:ℝ)
  linarith only [lg,l4,hp2,last,d1]

def boxDensity (N q : ℕ) : ℝ := FifthRadialDensity.ρ N (boxReference N q)

/-- A single reference density serves every point in the actual fifth-source
box, at fixed `N,q`. The two-sided multiplier tends uniformly to one. -/
theorem boxDensityNear (rh : RiemannHypothesis) (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (q h b k : ℕ) (t : ℝ),
    0<ShortScorePhysicalWidth.fieldM N → 2≤parentV N → 0<q → q≤parentV N → 0<h → 0<k →
    (parentV N:ℝ)/2≤b → b≤parentV N → q*k≤2*childY N*(parentV N)^2 → 0≤t → t≤1 →
    (ShortScorePhysicalWidth.fieldM N:ℝ)*(parentV N:ℝ)/8≤h → h≤ShortScorePhysicalWidth.fieldM N*parentV N →
    let X := ⌊ShortScorePhysicalWidth.outer N q h b t⌋₊
    0<boxDensity N q ∧ exp (-ε)*boxDensity N q≤FifthRadialDensity.ρ N X ∧
      FifthRadialDensity.ρ N X≤exp ε*boxDensity N q := by
  have degreeEnd := (ActualFieldDegree.scale (by norm_num : (0:ℝ)<83/100)).1.eventually
    (gt_mem_nhds (by norm_num : (83/100:ℝ)<1))
  filter_upwards [axisMargins rh,FifthRadialDensity.saddleLogNearScale rh ε ep,degreeEnd,
    InputDegreeScale.sizeTop.eventually_ge_atTop 2,IntegerInputScales.geometry] with N margins transfer degree size geo
  intro q h b k t Mp V2 qp qV hp kp blo bhi det t0 t1 hlo hhi X
  have sp : 0<ShortDescent.scale N := rpow_pos_of_pos (zero_lt_one.trans_le geo.1) _
  change (mainDegree N:ℝ)/ShortDescent.scale N<1 at degree
  have dcap : (mainDegree N:ℝ)≤ShortDescent.scale N := ((div_lt_one sp).mp degree).le
  obtain ⟨rp,xx,xgap⟩ := boxRadiusGap size Mp V2 qp qV t0 t1 hlo hhi blo bhi
  obtain ⟨_,low,high,_,_,_,density⟩ := margins q h b k t qp hp kp blo bhi det t0 t1 hhi
  have ratio := transfer X (boxReference N q) rp xx low high (xgap.trans (mul_le_mul_of_nonneg_left dcap (by norm_num)))
  have pos : 0<boxDensity N q :=
    div_pos (SmoothRatios.positive (by exact_mod_cast rp : (1:ℝ)≤boxReference N q)) (Nat.cast_pos.mpr rp)
  have dp : 0<FifthRadialDensity.ρ N X := (exp_pos _).trans_le density
  change |log (boxDensity N q/FifthRadialDensity.ρ N X)|≤ε at ratio
  obtain ⟨lo,hi⟩ := abs_le.mp ratio
  have A := (le_log_iff_exp_le (div_pos pos dp)).mp lo
  have B := (log_le_iff_le_exp (div_pos pos dp)).mp hi
  have B' := (div_le_iff₀ dp).mp B
  have C := (mul_le_mul_of_nonneg_left B' (exp_pos (-ε)).le)
  rw [←mul_assoc,←exp_add,show -ε+ε=0 by ring,exp_zero,one_mul] at C
  have A' := (le_div_iff₀ dp).mp A
  have E := mul_le_mul_of_nonneg_left A' (exp_pos ε).le
  rw [←mul_assoc,←exp_add,show ε+(-ε)=0 by ring,exp_zero,one_mul] at E
  exact ⟨pos,C,E⟩

/-- The reference comparison indexed by each original rational source point.
The same formula at modulus one gives the own-source comparison. -/
theorem sourcePointDensityNear (rh : RiemannHypothesis) (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (q P Q r y : ℕ) (s : ZMod q),
      let M := ShortScorePhysicalWidth.fieldM N
      let V := parentV N
      0<q → q≤V → Q∈fieldPrimes M → r∈offsets M →
      ∀v∈sourcePoints q y M V P Q r s,
      let h := (FifthSourceUnit.step Q r v).natAbs
      let X := ⌊ShortScorePhysicalWidth.outer N q h v.2 ((v.1:ℝ)/v.2)⌋₊
      0<boxDensity N q ∧ exp (-ε)*boxDensity N q≤FifthRadialDensity.ρ N X ∧
        FifthRadialDensity.ρ N X≤exp ε*boxDensity N q := by
  filter_upwards [boxDensityNear rh ε ep] with N hnear
  intro q P Q r y s M V qp qV hQ hr v hv h X
  with_reducible
    obtain ⟨_,vb,_,_,vd,_⟩ := @sourcePointGeometry q y M V P Q r s hQ hr v hv
    obtain ⟨_,ht,hhi⟩ := @pointSteps q y M V P Q r s v hv
    have hp := @FifthSourceUnit.stepPositive q y M V P Q r s v hv
    have sh := @FifthSourceUnit.stepHeight q y M V P Q r s v hv
    obtain ⟨_,rational,_⟩ := @FifthSourceIdealPair.heightData q y M V P Q r s v hv
  have Mp : 0<M := (fieldPrimeData hQ).1.pos.trans_le (fieldPrimeData hQ).2.2
  have bV : v.2≤V := denominatorLe vd
  have V2 : 2≤V := (denominatorData vd).1.two_le.trans bV
  have blo : (V:ℝ)/2≤v.2 := by
    have b := (denominatorData vd).2.1
    have br : (V:ℝ)≤2*(v.2:ℝ) := by exact_mod_cast (show V≤2*v.2 by omega)
    linarith only [br]
  have Y1 : 1≤childY N := Nat.one_le_pow _ _ (by decide)
  have cover : q*1≤2*childY N*V^2 := by
    rw [mul_one]
    exact qV.trans ((Nat.le_self_pow (by decide : 2≠0) V).trans (Nat.le_mul_of_pos_left _ (by omega)))
  have bp : 0<(v.2:ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt vb)
  have t0 : 0≤(v.1:ℝ)/v.2 := div_nonneg (Nat.cast_nonneg _) bp.le
  have t1 : (v.1:ℝ)/v.2≤1 := (div_le_one bp).mpr (by exact_mod_cast vb.le)
  let z := FifthSourceIdealPair.rationalHeight Q r v
  change FifthSourceUnit.step Q r v=2*(z:ℤ) at sh
  have eq : (h:ℝ)=2*(z:ℝ) := by
    change ((FifthSourceUnit.step Q r v).natAbs:ℝ)=_
    rw [absCast hp,sh]
    push_cast
    rfl
  have hrz : (Q:ℝ)*v.1+(z:ℝ)=(r:ℝ)*v.2 := by exact_mod_cast rational
  have hlo : (M:ℝ)*V/8≤h := by linarith only [ht,hrz,eq]
  exact hnear q h v.2 1 ((v.1:ℝ)/v.2) Mp V2 qp qV
    (Int.natAbs_pos.mpr hp.ne') Nat.one_pos blo bV cover t0 t1 hlo hhi

def ownOrdinary (N n Q r : ℕ) (f : FieldIncidences.Form (n+2))
    (v : ℕ×ℕ) (cs : List (Option ℤ)) : ℝ :=
  DyadicSearchLaw.completed (fun a : Fin (n+2)→ℤ => ScalarPopulations.ordinary (childY N)
    (FieldIncidences.evaluation (sampledForm Q r f (VectorCoefficientLaw.listed a)) v).natAbs) cs

private theorem ownOrdinaryUnit (N n Q r : ℕ) (f : FieldIncidences.Form (n+2)) (v : ℕ×ℕ)
    (cs : List (Option ℤ)) : 0≤ownOrdinary N n Q r f v cs ∧ ownOrdinary N n Q r f v cs≤1 := by
  unfold ownOrdinary DyadicSearchLaw.completed ScalarPopulations.ordinary
  split
  · dsimp only
    split <;> norm_num
  · norm_num

private theorem completedMul {d : ℕ} (f g : (Fin d→ℤ)→ℝ) (cs : List (Option ℤ)) :
    DyadicSearchLaw.completed f cs*DyadicSearchLaw.completed g cs=
      DyadicSearchLaw.completed (fun c => f c*g c) cs := by
  unfold DyadicSearchLaw.completed
  by_cases h : cs=VectorCoefficientLaw.listed (PhysicalFiniteSampler.decode d cs)
  · rw [if_pos h,if_pos h,if_pos h]
  · rw [if_neg h,if_neg h,if_neg h,zero_mul]

/-- The actual modulus-one ordinary pair. This applies to every distinct
pair, including pairs in the same angular bin, on the finite coefficient tape. -/
theorem ownFinitePair (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop, ∀ (n P p Q r y : ℕ) (c e : ℕ → ℤ),
      n+2=mainDegree N →
      let M := ShortScorePhysicalWidth.fieldM N
      let V := parentV N
      Q∈fieldPrimes M → r∈offsets M → p∈sourcePrimes P →
      FifthBaseCenter.homogeneous c (mainDegree N) (r:ℤ) (Q:ℤ)=N →
      (∀ j : ℕ,0<j → j≤mainDegree N → |(c j:ℝ)|≤(Q:ℝ)/2) →
      (∀ j,0≤e j ∧ e j≤1) →
      let f := FifthSourcePairCase.fixed n Q r c e
      ∀ v w : ℕ×ℕ, v∈FifthSourcePairCase.ownPoints y M V p Q r → w∈FifthSourcePairCase.ownPoints y M V p Q r →
      IsCoprime (FieldIncidences.evaluation f v) (FifthSourceUnit.step Q r v) →
      IsCoprime (FieldIncidences.evaluation f w) (FifthSourceUnit.step Q r w) →
      v≠w →
      ∀u : Sampler, u.σ=ShortScorePhysicalWidth.sigma N → n+2≤u.j →
      SamplerTransfer.vector u.mean (n+2) (fun cs => ownOrdinary N n Q r f v cs*ownOrdinary N n Q r f w cs) ≤
        (N.size:ℝ)^30760*FifthRadialDensity.ρ N ⌊FifthSourcePairCase.ownRadius N n Q r v⌋₊*
          FifthRadialDensity.ρ N ⌊FifthSourcePairCase.ownRadius N n Q r w⌋₊+exp (-((u.j:ℝ)^10)) := by
  filter_upwards [memberPair rh grh,FifthSourcePairCase.actualScale] with N pair actual
  intro n P p Q r y c e degree M V hQ hr hp anchor digits bits f v w hv hw vx wx distinct u su ju
  with_reducible
    have hv' := @FifthSourcePairCase.ownMem y M V P p Q r hp v hv
    have hw' := @FifthSourcePairCase.ownMem y M V P p Q r hp w hw
    obtain ⟨_,vb,_,_,_,_⟩ := @sourcePointGeometry 1 y M V P Q r 0 hQ hr v hv'
    obtain ⟨_,wb,_,_,_,_⟩ := @sourcePointGeometry 1 y M V P Q r 0 hQ hr w hw'
    have vp := @FifthSourceUnit.stepPositive 1 y M V P Q r 0 v hv'
    have wp := @FifthSourceUnit.stepPositive 1 y M V P Q r 0 w hw'
    obtain ⟨g,ga,gb,gA,gB,gσ,gV⟩ :=
      @FifthSourceIdealPair.actualPairGeometry 1 y M V P Q r hQ hr 0 v w hv' hw' distinct
        (ShortScorePhysicalWidth.sigma N:ℝ) actual.1 actual.2
  have bp : 0<g.b := by rw [gb]; exact Int.natCast_pos.mpr ((Nat.zero_le _).trans_lt vb)
  have Bp : 0<g.B := by rw [gB]; exact Int.natCast_pos.mpr ((Nat.zero_le _).trans_lt wb)
  let root := FifthSourcePairCase.ownRoot g n
  let x := FieldIncidences.evaluation f v
  let y' := FieldIncidences.evaluation f w
  let a : Input g n root := ⟨bp,Bp,x,y',FifthSourceUnit.step Q r v,FifthSourceUnit.step Q r w,
    vp,wp,x,y',by
      simp [root,FifthSourcePairCase.ownRoot,CoefficientPhaseLattice.left,ScalarCoefficientPlane.target,
        EvaluationPlane.homogeneous],by
      simp [root,FifthSourcePairCase.ownRoot,CoefficientPhaseLattice.right,ScalarCoefficientPlane.target,
        EvaluationPlane.homogeneous]⟩
  have rq : root.q=1 := rfl
  have rq' : root.q=((1:ℕ):ℤ) := by simpa only [Nat.cast_one] using rq
  have vunit := FifthSourceUnit.dividedUnit a.base₁ (show IsCoprime a.F a.h from vx)
  have wunit := FifthSourceUnit.dividedUnit a.base₂ (show IsCoprime a.F' a.h' from wx)
  with_reducible
    have bound := pair n 1 P Q r y c e degree Nat.one_pos hQ hr anchor digits bits 0 v w hv' hw' distinct
      g root a ga gb gA gB gσ gV rq' rfl rfl rfl rfl vunit wunit
  let j := PhysicalPairOmission.zeroTag g n root
  have Xv : radiusFloor N (X g n root a j)=⌊FifthSourcePairCase.ownRadius N n Q r v⌋₊ := by
    unfold radiusFloor FifthSourcePairCase.ownRadius FifthRadialDensity.outerWidth
    dsimp only [PhysicalCoefficientGrid.X,axis,width,a]
    rw [rq,gσ,ga,gb]
    push_cast
    simp only [div_one]
    apply congrArg (fun z : ℝ => (⌊z⌋₊:ℕ))
    ring
  have Yw : radiusFloor N (Y g n root a j)=⌊FifthSourcePairCase.ownRadius N n Q r w⌋₊ := by
    unfold radiusFloor FifthSourcePairCase.ownRadius FifthRadialDensity.outerWidth
    dsimp only [PhysicalCoefficientGrid.Y,axis,width,a]
    rw [rq,gσ,gA,gB]
    push_cast
    simp only [div_one]
    apply congrArg (fun z : ℝ => (⌊z⌋₊:ℕ))
    ring
  have full (z : Fin (n+2)→ℤ) : BinaryCoefficientLaw.target g z∈allowed g n root := by
    rw [FifthSourceIdealPair.pairAllowedResidue,rq]
    exact one_dvd _
  let J := fun cs => ownOrdinary N n Q r f v cs*ownOrdinary N n Q r f w cs
  have test (cs) : 0≤J cs ∧ J cs≤1 := by
    obtain ⟨a0,a1⟩ := ownOrdinaryUnit N n Q r f v cs
    obtain ⟨b0,b1⟩ := ownOrdinaryUnit N n Q r f w cs
    exact ⟨mul_nonneg a0 b0,(mul_le_mul a1 b1 b0 zero_le_one).trans_eq (one_mul 1)⟩
  have exactObs (z : Fin (n+2)→ℤ) :
      CoefficientCellLaw.tests g n root a (ScalarPopulations.ordinary (childY N))
        (ScalarPopulations.ordinary (childY N)) (BinaryCoefficientLaw.target g z)=
      J (VectorCoefficientLaw.listed z) := by
    rw [physicalTarget]
    dsimp only [J]
    unfold CoefficientCellLaw.tests CoefficientCellLaw.observed ownOrdinary DyadicSearchLaw.completed
    have hb := pow_ne_zero (n+1) (Int.cast_ne_zero.mpr g.hb : (g.b:ℚ)≠0)
    have hB := pow_ne_zero (n+1) (Int.cast_ne_zero.mpr g.hB : (g.B:ℚ)≠0)
    simp only [rq,Int.ediv_one,PhysicalFiniteSampler.inverse,if_true,Prod.fst,Prod.snd]
    rw [mul_comm ((g.b:ℚ)^(n+1)),div_mul_cancel₀ _ hb,Int.floor_intCast,
      mul_comm ((g.B:ℚ)^(n+1)),div_mul_cancel₀ _ hB,Int.floor_intCast,
      FifthSourceIdealPair.listedObservation,FifthSourceIdealPair.listedObservation]
    simp only [a,x,y',FifthSourceUnit.step,CoefficientPhaseLattice.left,CoefficientPhaseLattice.right,
      ga,gb,gA,gB,neg_mul,sub_neg_eq_add]
  change |FibreWeights.conditioned (CoefficientLaw.raw g.σ) (BinaryCoefficientLaw.target (n:=n) g)
    (allowed g n root) _|≤(N.size:ℝ)^30760*FifthRadialDensity.ρ N (radiusFloor N (X g n root a j))*
      FifthRadialDensity.ρ N (radiusFloor N (Y g n root a j)) at bound
  rw [Xv,Yw] at bound
  unfold FibreWeights.conditioned at bound
  simp only [Set.indicator_of_mem (full _),mul_one,exactObs] at bound
  have main := VectorCoefficientLaw.physical g.σlarge (n+2) J test
  unfold FibreWeights.mean at main
  have ideal := (le_abs_self _).trans bound
  rw [←main,gσ,←su] at ideal
  have uσp : 0<u.σ := Nat.cast_pos.mp (by rw [su];exact zero_lt_one.trans_le actual.1 : (0:ℝ)<u.σ)
  have transfer := FiniteGaussianCost.product u.j u.σ (n+2) u.large uσp ju
    u.w u.M u.capacity u.volume u.positive u.rounded J test
  change |SamplerTransfer.vector u.mean (n+2) J-SamplerTransfer.vector (SamplerTransfer.ideal u.σ) (n+2) J|
    ≤exp (-((u.j:ℝ)^10)) at transfer
  exact (sub_le_iff_le_add.mp (abs_le.mp transfer).2).trans
    ((add_le_add_right ideal _).trans_eq (add_comm _ _))

/-- The two Gaussian outer endpoints are the corresponding rational-source
endpoints used by the common density comparison. -/
theorem sourceRadii (N n q Q r : ℕ) (v w : ℕ×ℕ) (g : Geometry)
    (root : Root g n) (a : Input g n root)
    (degree : n+2=mainDegree N) (draw : g.σ=(ShortScorePhysicalWidth.sigma N:ℝ))
    (ga : g.a=(v.1:ℤ)) (gb : g.b=(v.2:ℤ)) (gA : g.A=(w.1:ℤ)) (gB : g.B=(w.2:ℤ))
    (rq : root.q=(q:ℤ)) (hv : a.h=FifthSourceUnit.step Q r v) (hw : a.h'=FifthSourceUnit.step Q r w)
    (j : Fin root.k.natAbs) :
    radiusFloor N (X g n root a j)=⌊ShortScorePhysicalWidth.outer N q
      (FifthSourceUnit.step Q r v).natAbs v.2 ((v.1:ℝ)/v.2)⌋₊ ∧
    radiusFloor N (Y g n root a j)=⌊ShortScorePhysicalWidth.outer N q
      (FifthSourceUnit.step Q r w).natAbs w.2 ((w.1:ℝ)/w.2)⌋₊ := by
  have l := (ShortScorePhysicalWidth.leftAxisRadius N n g root a j degree draw).1
  have r' := (rightAxisRadius N n g root a j degree draw).1
  constructor
  · unfold radiusFloor
    rw [←l]
    simp only [ga,gb,rq,hv,Int.cast_natCast]
    rfl
  · unfold radiusFloor
    rw [←r']
    simp only [gA,gB,rq,hw,Int.cast_natCast]
    rfl

/-- Finite marked coefficient tape at the actual fifth source, with one
reference density for the entire q-box. -/
theorem finiteMarkedPairOfUnits (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (n q P Q r y : ℕ) (c e : ℕ → ℤ),
      n+2=mainDegree N →
      let M := ShortScorePhysicalWidth.fieldM N
      let V := parentV N
      ∀ qp : q.Prime,
      letI : Fact q.Prime := ⟨qp⟩
      2<q → q≤V/2 →
      Q∈fieldPrimes M → r∈offsets M →
      FifthBaseCenter.homogeneous c (mainDegree N) (r:ℤ) (Q:ℤ)=N →
      (∀ j : ℕ,0<j → j≤mainDegree N → |(c j:ℝ)|≤(Q:ℝ)/2) →
      (∀ j,0≤e j ∧ e j≤1) →
      let f := FifthSourcePairCase.fixed n Q r c e
      FieldIncidences.evaluation f (r,Q)=N →
      Irreducible (baseForm 2 f) →
      (baseForm 2 f).Monic →
      (baseForm 2 f).natDegree=n+2 →
      ∀ (s : ZMod q), admissible q Q r s →
      ∀ v w : ℕ×ℕ, v∈sourcePoints q y M V P Q r s → w∈sourcePoints q y M V P Q r s →
      v≠w →
      IsCoprime (FieldIncidences.evaluation f v) (FifthSourceUnit.step Q r v) →
      IsCoprime (FieldIncidences.evaluation f w) (FifthSourceUnit.step Q r w) →
      ∀u : Sampler, u.σ=ShortScorePhysicalWidth.sigma N → n+2≤u.j →
      SamplerTransfer.vector u.mean (n+2)
        (fun xs => sourcePointTest q (childY N) Q r f s v xs*sourcePointTest q (childY N) Q r f s w xs)≤
      12*((N.size:ℝ)^30760*(exp ε*boxDensity N q)^2)/q+exp (-((u.j:ℝ)^10)) := by
  filter_upwards [sourcePairOfUnits rh grh,originalPair,sourcePointDensityNear rh ε ep] with N source original density
  intro n q P Q r y c e degree M V qp q2 qv hQ hr
    anchor digits bits f fAnchor binary monic fDegree s hs v w hv hw distinct vx wx u su ju
  letI : Fact q.Prime := ⟨qp⟩
  with_reducible
    obtain ⟨g,root,a,left,right,gσ,gV,rq,fv,fw,hv',hw',_,physical⟩ :=
      source n q P Q r y c e degree qp q2 qv hQ hr anchor digits bits
        fAnchor binary monic fDegree s hs v w hv hw distinct vx wx
  have ga : g.a=(v.1:ℤ) := congrArg Prod.fst left
  have gb : g.b=(v.2:ℤ) := congrArg Prod.snd left
  have gA : g.A=(w.1:ℤ) := congrArg Prod.fst right
  have gB : g.B=(w.2:ℤ) := congrArg Prod.snd right
  let j := PhysicalPairOmission.zeroTag g n root
  obtain ⟨lx,ly⟩ := sourceRadii N n q Q r v w g root a degree gσ ga gb gA gB rq hv' hw' j
  have qV : q≤V := qv.trans (Nat.div_le_self _ _)
  with_reducible
    have ideal := @original n q y M P Q r _ f q2 qv hQ hr s hs v w hv hw g root a degree gV gσ ga gb gA gB rq
      fv fw hv' hw' physical
    have dx := density q P Q r y s qp.pos qV hQ hr v hv
    have dy := density q P Q r y s qp.pos qV hQ hr w hw
  let ρx := FifthRadialDensity.ρ N (radiusFloor N (X g n root a j))
  let ρy := FifthRadialDensity.ρ N (radiusFloor N (Y g n root a j))
  have dx0 : 0≤ρx := by
    dsimp only [ρx]
    rw [lx]
    exact (mul_nonneg (exp_pos _).le dx.1.le).trans dx.2.1
  have dy0 : 0≤ρy := by
    dsimp only [ρy]
    rw [ly]
    exact (mul_nonneg (exp_pos _).le dy.1.le).trans dy.2.1
  let C := exp ε*boxDensity N q
  have cx : ρx≤C := by dsimp only [ρx];rw [lx];exact dx.2.2
  have cy : ρy≤C := by dsimp only [ρy];rw [ly];exact dy.2.2
  have prod : ρx*ρy≤C^2 := by rw [pow_two];exact mul_le_mul cx cy dy0 (dx0.trans cx)
  have K : 0≤(N.size:ℝ)^30760 := pow_nonneg (Nat.cast_nonneg _) _
  let J := fun xs => sourcePointTest q (childY N) Q r f s v xs*sourcePointTest q (childY N) Q r f s w xs
  change SamplerTransfer.vector (SamplerTransfer.ideal g.σ) (n+2) J≤12*((N.size:ℝ)^30760*ρx*ρy)/q at ideal
  have hi : SamplerTransfer.vector (SamplerTransfer.ideal g.σ) (n+2) J≤12*((N.size:ℝ)^30760*C^2)/q := by
    apply ideal.trans
    rw [mul_assoc ((N.size:ℝ)^30760) ρx ρy]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left prod K)
      (by norm_num)) (Nat.cast_nonneg _)
  have uσp : 0<u.σ := by
    rw [su]
    exact Nat.cast_pos.mp (by rw [←gσ];exact zero_lt_one.trans_le g.σlarge)
  have test (xs) : 0≤J xs ∧ J xs≤1 := by
    obtain ⟨az,au⟩ := sourcePointUnit (q:=q) (z:=childY N) f s v xs
    obtain ⟨bz,bu⟩ := sourcePointUnit (q:=q) (z:=childY N) f s w xs
    exact ⟨mul_nonneg az bz,(mul_le_mul au bu bz zero_le_one).trans_eq (one_mul 1)⟩
  have trans := FiniteGaussianCost.product u.j u.σ (n+2) u.large uσp ju
    u.w u.M u.capacity u.volume u.positive u.rounded J test
  change |SamplerTransfer.vector u.mean (n+2) J-SamplerTransfer.vector (SamplerTransfer.ideal u.σ) (n+2) J|
    ≤exp (-((u.j:ℝ)^10)) at trans
  rw [gσ,←su] at hi
  exact (sub_le_iff_le_add.mp (abs_le.mp trans).2).trans
    ((add_le_add_right hi _).trans_eq (add_comm _ _))

theorem finiteMarkedPair (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (n q P Q r A B y : ℕ) (c e : ℕ → ℤ),
      n+2=mainDegree N → A.Prime → B.Prime → N=A*B →
      let M := ShortScorePhysicalWidth.fieldM N
      let V := parentV N
      M*V<8*A → M*V<8*B → V≤3*M/4 →
      ∀ qp : q.Prime,
      letI : Fact q.Prime := ⟨qp⟩
      2<q → q≤V/2 →
      Q∈fieldPrimes M → r∈offsets M →
      FifthBaseCenter.homogeneous c (mainDegree N) (r:ℤ) (Q:ℤ)=N →
      (∀ j : ℕ,0<j → j≤mainDegree N → |(c j:ℝ)|≤(Q:ℝ)/2) →
      (∀ j,0≤e j ∧ e j≤1) →
      let f := FifthSourcePairCase.fixed n Q r c e
      FieldIncidences.evaluation f (r,Q)=N →
      Irreducible (baseForm 2 f) →
      (baseForm 2 f).Monic →
      (baseForm 2 f).natDegree=n+2 →
      ∀ (s : ZMod q), admissible q Q r s →
      ∀ v w : ℕ×ℕ, v∈sourcePoints q y M V P Q r s → w∈sourcePoints q y M V P Q r s →
      v≠w →
      ∀u : Sampler, u.σ=ShortScorePhysicalWidth.sigma N → n+2≤u.j →
      SamplerTransfer.vector u.mean (n+2)
        (fun xs => sourcePointTest q (childY N) Q r f s v xs*sourcePointTest q (childY N) Q r f s w xs)≤
      12*((N.size:ℝ)^30760*(exp ε*boxDensity N q)^2)/q+exp (-((u.j:ℝ)^10)) := by
  filter_upwards [finiteMarkedPairOfUnits rh grh ε ep] with N physical
  intro n q P Q r A B y c e degree ap bp shape M V ca cb vc qp q2 qv hQ hr
    anchor digits bits f fa binary monic fd s hs v w hv hw distinct
  with_reducible
    exact physical n q P Q r y c e degree qp q2 qv hQ hr anchor digits bits fa binary monic fd s hs v w hv hw distinct
      (@balancedUnit n q y M V P Q r A B N ap bp shape ca cb vc hQ hr s v hv f fa binary monic fd)
      (@balancedUnit n q y M V P Q r A B N ap bp shape ca cb vc hQ hr s w hw f fa binary monic fd)

private theorem ownEndpoint (N n Q r : ℕ) (v : ℕ×ℕ)
    (degree : n+2=mainDegree N) (hp : 0<FifthSourceUnit.step Q r v) :
    ShortScorePhysicalWidth.outer N 1 (FifthSourceUnit.step Q r v).natAbs v.2 ((v.1:ℝ)/v.2)=
      FifthSourcePairCase.ownRadius N n Q r v := by
  unfold ShortScorePhysicalWidth.outer FifthSourcePairCase.ownRadius
  rw [←degree,absCast hp]
  simp only [Nat.cast_one,div_one,show n+2-1=n+1 by omega,FifthRadialDensity.outerWidth]
  ring

/-- A common density at modulus one bounds the actual own-source densities
within a factor of two, uniformly over the original rational labels. -/
theorem ownDensityNear (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,
    let d := exp (-(log 2/2))*boxDensity N 1
    ∀ (n P p Q r y : ℕ),
      n+2=mainDegree N →
      let M := ShortScorePhysicalWidth.fieldM N
      let V := parentV N
      Q∈fieldPrimes M → r∈offsets M → p∈sourcePrimes P →
      ∀v∈FifthSourcePairCase.ownPoints y M V p Q r,
      0<d ∧ d≤FifthRadialDensity.ρ N ⌊FifthSourcePairCase.ownRadius N n Q r v⌋₊ ∧
        FifthRadialDensity.ρ N ⌊FifthSourcePairCase.ownRadius N n Q r v⌋₊≤2*d := by
  have l2 : (0:ℝ)<log 2 := log_pos (by norm_num)
  filter_upwards [sourcePointDensityNear rh (log 2/2) (half_pos l2)] with N h
  intro d n P p Q r y degree M V hQ hr hp v hv
  have V1 : 1≤parentV N := Nat.one_le_pow _ _ (by decide)
  with_reducible
    have hv' := @FifthSourcePairCase.ownMem y M V P p Q r hp v hv
    have pos := @FifthSourceUnit.stepPositive 1 y M V P Q r 0 v hv'
    have near := h 1 P Q r y 0 Nat.one_pos V1 hQ hr v hv'
  change 0<boxDensity N 1 ∧ d≤FifthRadialDensity.ρ N ⌊ShortScorePhysicalWidth.outer N 1
    (FifthSourceUnit.step Q r v).natAbs v.2 ((v.1:ℝ)/v.2)⌋₊ ∧
    FifthRadialDensity.ρ N ⌊ShortScorePhysicalWidth.outer N 1 (FifthSourceUnit.step Q r v).natAbs v.2
      ((v.1:ℝ)/v.2)⌋₊≤exp (log 2/2)*boxDensity N 1 at near
  rw [ownEndpoint N n Q r v degree pos] at near
  have fac : exp (log 2/2)=2*exp (-(log 2/2)) := calc
    _ = exp (log 2+(-(log 2/2))) := congrArg exp (by ring)
    _ = _ := by rw [exp_add,exp_log (by norm_num)]
  have upper : exp (log 2/2)*boxDensity N 1=2*d := by
    change _=2*(exp (-(log 2/2))*boxDensity N 1)
    rw [fac,mul_assoc]
  exact ⟨mul_pos (exp_pos _) near.1,near.2.1,near.2.2.trans_eq upper⟩

/-- The actual finite dyadic own-source pair bound with the completed
observable and the sampler error absorbed into the product of densities. -/
theorem ownDyadicPair (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop, ∀ (n P p Q r y : ℕ) (c e : ℕ → ℤ),
      n+2=mainDegree N →
      let M := ShortScorePhysicalWidth.fieldM N
      let V := parentV N
      Q∈fieldPrimes M → r∈offsets M → p∈sourcePrimes P →
      FifthBaseCenter.homogeneous c (mainDegree N) (r:ℤ) (Q:ℤ)=N →
      (∀ j : ℕ,0<j → j≤mainDegree N → |(c j:ℝ)|≤(Q:ℝ)/2) →
      (∀ j,0≤e j ∧ e j≤1) →
      let f := FifthSourcePairCase.fixed n Q r c e
      ∀ v w : ℕ×ℕ, v∈FifthSourcePairCase.ownPoints y M V p Q r → w∈FifthSourcePairCase.ownPoints y M V p Q r →
      IsCoprime (FieldIncidences.evaluation f v) (FifthSourceUnit.step Q r v) →
      IsCoprime (FieldIncidences.evaluation f w) (FifthSourceUnit.step Q r w) →
      v≠w →
      DyadicCoefficientDraw.tape (ShortScorePhysicalWidth.sigma N) N.size (n+2)
        (DyadicSearchLaw.completed (fun a : Fin (n+2)→ℤ =>
          ScalarPopulations.ordinary (childY N) (FieldIncidences.evaluation (sampledForm Q r f (VectorCoefficientLaw.listed a)) v).natAbs*
          ScalarPopulations.ordinary (childY N) (FieldIncidences.evaluation (sampledForm Q r f (VectorCoefficientLaw.listed a)) w).natAbs)) ≤
        ((N.size:ℝ)^30760+1)*FifthRadialDensity.ρ N ⌊FifthSourcePairCase.ownRadius N n Q r v⌋₊*
          FifthRadialDensity.ρ N ⌊FifthSourcePairCase.ownRadius N n Q r w⌋₊ := by
  filter_upwards [ownFinitePair rh grh,FifthOwnSeparated.coefficientPrices,FifthSourcePairCase.ownDensityFloor rh]
    with N pair prices floor
  intro n P p Q r y c e degree M V hQ hr hp anchor digits bits f v w hv hw vx wx distinct
  obtain ⟨large,d8,sp,Hj,_,_⟩ := prices
  let σ := ShortScorePhysicalWidth.sigma N
  let j := N.size
  have jl : 0<j := (by decide : 0<64).trans_le large
  obtain ⟨cap,vol⟩ := DyadicCoefficientDraw.proposal_bounds sp jl
  let u : Sampler := ⟨j,σ,(fun a => (DyadicCoefficientDraw.weight σ j a:ℝ)),DyadicCoefficientDraw.proposalSize σ j,
    large,by exact_mod_cast cap,by exact_mod_cast vol,(fun a ha => (DyadicCoefficientDraw.weights sp ha).1),
    (fun a ha => (DyadicCoefficientDraw.weights sp ha).2)⟩
  have dj : n+2≤j := by change 8*mainDegree N≤j at d8; omega
  with_reducible
    have bound := pair n P p Q r y c e degree hQ hr hp anchor digits bits v w hv hw vx wx distinct u rfl dj
    have dx := floor n P p Q r y degree hQ hr hp v hv
    have dy := floor n P p Q r y degree hQ hr hp w hw
  let dv := FifthRadialDensity.ρ N ⌊FifthSourcePairCase.ownRadius N n Q r v⌋₊
  let dw := FifthRadialDensity.ρ N ⌊FifthSourcePairCase.ownRadius N n Q r w⌋₊
  have j0 : 0<(j:ℝ) := Nat.cast_pos.mpr jl
  have j64 : 64≤(j:ℝ) := Nat.cast_le.mpr large
  have power : (4096:ℝ)≤(j:ℝ)^9 :=
    (by norm_num : (4096:ℝ)≤64^9).trans (pow_le_pow_left₀ (by norm_num) j64 9)
  have moved := mul_le_mul_of_nonneg_right power j0.le
  rw [←pow_succ] at moved
  have debt : 4096*H N≤(j:ℝ)^10 := (mul_le_mul_of_nonneg_left Hj (by norm_num : (0:ℝ)≤4096)).trans moved
  have err : exp (-((j:ℝ)^10))≤dv*dw := by
    have small : exp (-((j:ℝ)^10))≤exp (-(2048*H N))*exp (-(2048*H N)) := by
      rw [←exp_add,exp_le_exp]
      linarith only [debt]
    exact small.trans (mul_le_mul dx dy (exp_pos _).le ((exp_pos _).le.trans dx))
  have obser (cs : List (Option ℤ)) :
    ownOrdinary N n Q r f v cs*ownOrdinary N n Q r f w cs=
      DyadicSearchLaw.completed (fun a : Fin (n+2)→ℤ =>
          ScalarPopulations.ordinary (childY N) (FieldIncidences.evaluation (sampledForm Q r f (VectorCoefficientLaw.listed a)) v).natAbs*
          ScalarPopulations.ordinary (childY N) (FieldIncidences.evaluation (sampledForm Q r f (VectorCoefficientLaw.listed a)) w).natAbs) cs := by
    unfold ownOrdinary
    exact completedMul _ _ _
  change DyadicCoefficientDraw.tape σ j (n+2) (fun cs => ownOrdinary N n Q r f v cs*ownOrdinary N n Q r f w cs)
    ≤(j:ℝ)^30760*dv*dw+exp (-((j:ℝ)^10)) at bound
  simp only [obser] at bound
  exact bound.trans ((add_le_add_right err _).trans_eq (by ring))

end FifthSourcePositiveRows
#print axioms FifthSourcePositiveRows.sourcePair
#print axioms FifthSourcePositiveRows.finiteMarkedPair
#print axioms FifthSourcePositiveRows.ownDensityNear
#print axioms FifthSourcePositiveRows.ownDyadicPair
