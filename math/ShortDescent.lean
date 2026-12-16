module

public import FifthWindowCase
public import Mathlib.Data.Nat.Size
public import RootIncomingExcess
public import KalaiAcceptance
public import SaddleProducts
public import ScoreSieveAccuracy
public import PhysicalSmoothSieve
public import PhysicalUnitCorrection
public import FifthScoreTail
public import ShortScorePhysicalWidth

@[expose] public section

/-! Astra 6.2. Actual depth and exceptional-mass propagation for the
modified integer switch in Section 7. -/
noncomputable section
namespace ShortDescent
open Real Filter Finset FifthWindowCase IntegerInputScales
open scoped Topology BigOperators Classical

def boundary (N : ℕ) := max (100*timeBits N) (topBits N/N.size.size)
def proposed (N e : ℕ) (θ : ℝ) := max (baseBits N)
  ⌈((5001/10000:ℝ)*e+(5099/10000:ℝ)*baseBits N+FifthWindowCase.interior*timeBits N)/θ⌉₊
def high (N e : ℕ) := if boundary N<e then proposed N e (61/50) else e
def low (N e : ℕ) := proposed N e (69/20)
def excess (N e : ℕ) := e-baseBits N
def run (step : ℕ→ℕ) (start : ℕ) : ℕ→ℕ
  | 0 => start
  | k+1 => step (run step start k)

theorem baseRange (N : ℕ) (tp : 1≤timeBits N) :
    (9614997/8300000:ℝ)*timeBits N≤(baseBits N:ℝ) ∧ (baseBits N:ℝ)≤3*timeBits N := by
  let a := (9614997/10000000:ℝ)*timeBits N/(83/100)
  have low := Nat.le_ceil a
  have hi := Nat.ceil_lt_add_one (show 0≤a by dsimp [a];positivity)
  change _≤(baseBits N:ℝ) at low
  change (baseBits N:ℝ)<_ at hi
  have t : (1:ℝ)≤timeBits N := by exact_mod_cast tp
  dsimp only [a] at low hi
  constructor <;> linarith only [low,hi,t]

theorem highHalf (N e : ℕ) (tp : 1≤timeBits N) (active : boundary N<e) :
    (high N e:ℝ)≤(e:ℝ)/2 := by
  have long : 100*timeBits N≤e := (le_max_left _ _).trans active.le
  have L : (100:ℝ)*timeBits N≤e := by exact_mod_cast long
  have t : (1:ℝ)≤timeBits N := by exact_mod_cast tp
  have pos : 0≤FifthWindowCase.interior := by norm_num [FifthWindowCase.interior]
  have I : FifthWindowCase.interior*(timeBits N:ℝ) ≤ 3*timeBits N :=
    mul_le_mul_of_nonneg_right (by norm_num [FifthWindowCase.interior] : FifthWindowCase.interior≤3) (Nat.cast_nonneg _)
  let z := ((5001/10000:ℝ)*e+(5099/10000:ℝ)*baseBits N+FifthWindowCase.interior*timeBits N)/(61/50)
  have upper := Nat.ceil_lt_add_one (show 0≤z by dsimp only [z]; positivity)
  simp only [high,if_pos active,proposed,Nat.cast_max,max_le_iff]
  have b := (baseRange N tp).2
  dsimp only [z] at upper
  exact ⟨by linarith only [b,L,t],by linarith only [upper,b,L,I,t]⟩

theorem lowStep (N e : ℕ) (tp : 200≤timeBits N) :
    (excess N (low N e):ℝ)≤(29/200:ℝ)*excess N e ∧
      ((excess N e:ℝ)≤(timeBits N:ℝ)/100 → low N e=baseBits N) := by
  have t : (200:ℝ)≤timeBits N := by exact_mod_cast tp
  have b := (baseRange N (by omega)).1
  let z := ((5001/10000:ℝ)*e+(5099/10000:ℝ)*baseBits N+FifthWindowCase.interior*timeBits N)/(69/20)
  have iz : 0≤FifthWindowCase.interior := by norm_num [FifthWindowCase.interior]
  have ht := Nat.ceil_lt_add_one (show 0≤z by dsimp only [z];positivity)
  have iv := mul_le_mul_of_nonneg_right (by norm_num [FifthWindowCase.interior] : FifthWindowCase.interior≤2761/1000) (Nat.cast_nonneg (timeBits N) : (0:ℝ)≤timeBits N)
  have init : (e:ℝ)≤(excess N e:ℝ)+baseBits N := by
    exact_mod_cast (show e≤excess N e+baseBits N by dsimp [excess];omega)
  have raw : (⌈z⌉₊:ℝ)≤(baseBits N:ℝ)+(29/200:ℝ)*excess N e-(timeBits N:ℝ)/100 := by
    have zcheap : z+1≤(baseBits N:ℝ)+(29/200:ℝ)*excess N e-(timeBits N:ℝ)/100 := by
      dsimp only [z]
      linarith only [iv,init,b,t,(Nat.cast_nonneg (excess N e) : (0:ℝ)≤excess N e)]
    exact ht.le.trans zcheap
  change (excess N (max (baseBits N) ⌈z⌉₊):ℝ)≤_ ∧ (_ → max (baseBits N) ⌈z⌉₊=baseBits N)
  constructor
  · by_cases h : ⌈z⌉₊≤baseBits N
    · rw [max_eq_left h];simp [excess]
    · rw [max_eq_right (le_of_not_ge h)]
      dsimp only [excess]
      rw [Nat.cast_sub (le_of_not_ge h)]
      change _≤(29/200:ℝ)*(excess N e:ℝ)
      linarith only [raw,t]
  · intro small
    apply max_eq_left
    exact_mod_cast (show (⌈z⌉₊:ℝ)≤baseBits N by linarith only [raw,small,t])

theorem highEnvelope (N start k : ℕ) (tp : 1≤timeBits N) :
    (run (high N) start k:ℝ) ≤ max (boundary N:ℝ) ((start:ℝ)/(2:ℝ)^k) := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    let b := run (high N) start k
    by_cases a : boundary N<b
    · have br : (boundary N:ℝ)<b := by exact_mod_cast a
      have old : (b:ℝ)≤(start:ℝ)/(2:ℝ)^k :=
        le_of_not_gt (fun h => (not_le.mpr (max_lt br h)) ih)
      refine (highHalf N b tp a).trans (le_trans ?_ (le_max_right _ _))
      calc
        (b:ℝ)/2 ≤ ((start:ℝ)/(2:ℝ)^k)/2 := div_le_div_of_nonneg_right old (by norm_num)
        _ = _ := by rw [pow_succ]; ring
    · change (high N b:ℝ)≤_
      rw [high,if_neg a]
      exact (Nat.cast_le.mpr (le_of_not_gt a)).trans (le_max_left _ _)

theorem highDone (N : ℕ) (tp : 1≤timeBits N) :
    run (high N) (topBits N) N.size.size.size ≤ boundary N := by
  let m := N.size.size
  let e := topBits N
  let k := m.size
  have ml : m<2^k := Nat.lt_size_self m
  have bd := highEnvelope N e k tp
  by_contra! bad
  have rn : (boundary N:ℝ)<(run (high N) e k:ℝ) := by exact_mod_cast bad
  have ratio : (run (high N) e k:ℝ)≤(e:ℝ)/(2:ℝ)^k :=
    le_of_not_gt (fun h => (not_le.mpr (max_lt rn h)) bd)
  have prod : run (high N) e k*(2^k)≤e := by
    exact_mod_cast (le_div_iff₀ (by positivity : 0<(2:ℝ)^k)).mp ratio
  have m0 : 0<m := Nat.size_pos.mpr (Nat.size_pos.mpr (by
    by_contra! hz;have z : N=0 := by omega
    simp [z,timeBits] at tp))
  have quotient : run (high N) e k≤e/m := (Nat.le_div_iff_mul_le m0).mpr
    ((Nat.mul_le_mul_left _ ml.le).trans prod)
  exact (not_le.mpr bad) (quotient.trans (le_max_right _ _))

theorem topTime {N : ℕ} (np : 0<N) : topBits N ≤ 2*mainDegree N*timeBits N := by
  let d := mainDegree N
  let k := kTop N
  have dpos : 0<d := (by decide : 0<3).trans_le (ActualFieldDegree.rounding _).2.1
  have twice : d≤2*k := by dsimp only [k,kTop,d];omega
  have div : topBits N≤(N.size-5)/(2*k) := Nat.sub_le _ _
  have nlb : d*topBits N≤N.size := (Nat.mul_le_mul twice div).trans
    ((Nat.mul_comm _ _).trans_le ((Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)))
  have spec := (ActualFieldDegree.specification (δ:=83/100) (by norm_num) np).2.2.1
  change (83/100:ℝ)^3*N.size≤(d:ℝ)^3*N.size.size at spec
  have nb : N.size≤2*d^3*N.size.size := by
    exact_mod_cast (show (N.size:ℝ)≤2*(d:ℝ)^3*N.size.size by
      linarith only [spec,(Nat.cast_nonneg N.size : (0:ℝ)≤N.size)])
  apply le_of_mul_le_mul_left _ dpos
  exact (nlb.trans nb).trans_eq (by change 2*d^3*N.size.size=d*(2*d*(d*N.size.size));ring)

theorem highDecrease (N start k : ℕ) (tp : 1≤timeBits N) : run (high N) start k≤start := by
  induction k with
  | zero => exact le_refl _
  | succ k ih =>
    let a := run (high N) start k
    by_cases act : boundary N<a
    · have h := highHalf N a tp act
      exact (show high N a≤a by exact_mod_cast
        (show (high N a:ℝ)≤a by linarith only [h,(Nat.cast_nonneg a : (0:ℝ)≤a)])).trans ih
    · change (if boundary N<a then proposed N a (61/50) else a)≤start
      rw [if_neg act]
      exact ih

theorem lowAfter (N start k : ℕ) (tp : 200≤timeBits N) :
    (excess N (run (low N) start k):ℝ) ≤ (29/200:ℝ)^k*excess N start := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    calc
      _ ≤ (29/200:ℝ)*excess N (run (low N) start k) := (lowStep N _ tp).1
      _ ≤ (29/200:ℝ)*((29/200:ℝ)^k*excess N start) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by rw [pow_succ];ring

def blocks (d : ℕ) := d.size/11+2
def highEnd (N : ℕ) := run (high N) (topBits N) N.size.size.size
def depth (N : ℕ) := N.size.size.size+4*blocks (mainDegree N)+1

theorem shrinkBlocks (d : ℕ) : 200*d≤2^(11*blocks d) := by
  calc
    _ ≤ 256*2^d.size := Nat.mul_le_mul (by decide) (Nat.lt_size_self d).le
    _ = 2^(8+d.size) := by rw [pow_add];rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold blocks;omega)

theorem finished {N : ℕ} (np : 0<N) (tp : 200≤timeBits N) :
    highEnd N ≤ boundary N ∧ run (low N) (highEnd N) (4*blocks (mainDegree N)+1)=baseBits N := by
  have highStart : highEnd N≤topBits N := highDecrease _ _ _ (by omega)
  refine ⟨highDone N (by omega),?_⟩
  let d := mainDegree N
  let k := blocks d
  have shrink : (29/200:ℝ)^(4*k)≤1/(2:ℝ)^(11*k) := by
    rw [pow_mul,pow_mul,←one_div_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num : (29/200:ℝ)^4≤1/2^11) k
  have mass : (excess N (highEnd N):ℝ)≤2*(d:ℝ)*timeBits N := by
    exact_mod_cast (Nat.sub_le (highEnd N) (baseBits N)).trans (highStart.trans (topTime np))
  have per : (200:ℝ)*d≤(2:ℝ)^(11*k) := by exact_mod_cast shrinkBlocks d
  have small : (excess N (run (low N) (highEnd N) (4*k)):ℝ)≤(timeBits N:ℝ)/100 := by
    refine (lowAfter N (highEnd N) (4*k) tp).trans ((mul_le_mul shrink mass (Nat.cast_nonneg _) (by positivity)).trans ?_)
    have money := mul_le_mul_of_nonneg_right per (Nat.cast_nonneg (timeBits N) : (0:ℝ)≤timeBits N)
    calc
      _ = (2*(d:ℝ)*timeBits N)/(2:ℝ)^(11*k) := by ring
      _ ≤ (timeBits N:ℝ)/100 := (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<100)).mpr
        (by linarith only [money])
  exact (lowStep N _ tp).2 small

theorem bitDen {n : ℕ} (p : 0<n) : 2^n.size≤2*n := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.size_pos.mpr p).ne'
  have l : 2^k≤n := Nat.lt_size.mp (by omega)
  rw [hk,pow_succ,mul_comm]; exact Nat.mul_le_mul_left _ l

theorem depthPrice {N : ℕ} (np : 0<N) :
    (2:ℝ)^depth N ≤ 1024*(N.size.size:ℝ)*(2*(mainDegree N:ℝ))^(4/11:ℝ) := by
  let m := N.size.size
  let d := mainDegree N
  let k := d.size/11
  have dp : 0<d := (by decide : 0<3).trans_le (ActualFieldDegree.rounding _).2.1
  have mp : 0<m := Nat.size_pos.mpr (Nat.size_pos.mpr np)
  have hi : (2:ℝ)^m.size≤2*m := by exact_mod_cast bitDen mp
  have ltd : 11*k≤d.size := by dsimp [k]; omega
  have h : (2:ℝ)^(11*k)≤2*(d:ℝ) := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) ltd).trans (bitDen dp)
  have id : ((2:ℝ)^(11*k))^(4/11:ℝ) = (2:ℝ)^(4*k) := by
    calc
      _ = (2:ℝ)^(((11*k:ℕ):ℝ)*(4/11:ℝ)) := by rw [Real.rpow_mul (by norm_num),Real.rpow_natCast]
      _ = (2:ℝ)^((4*k:ℕ):ℝ) := by push_cast;ring_nf
      _ = _ := Real.rpow_natCast _ _
  have lo := Real.rpow_le_rpow (by positivity : 0≤(2:ℝ)^(11*k)) h (by norm_num : (0:ℝ)≤4/11)
  rw [id] at lo
  have v : depth N=m.size+4*k+9 := by dsimp only [depth,blocks,m,d,k];omega
  rw [v,pow_add,pow_add]
  have caps := mul_le_mul hi lo (by positivity) (by positivity)
  calc
    _ ≤ (2*(m:ℝ)*(2*(d:ℝ))^(4/11:ℝ))*(2:ℝ)^9 :=
      mul_le_mul_of_nonneg_right caps (by positivity)
    _ = _ := by dsimp only [m,d];ring

theorem depthBound (additional : ℕ) : ∀ᶠ N : ℕ in atTop,
    (2:ℝ)^(depth N+additional)≤(D N)^(1/8:ℝ) := by
  let A := (2:ℝ)^additional
  have room := Dtop.eventually (TiltedLimits.polylog (16384*A) 1 (by norm_num : (0:ℝ)<1/264))
  have near := (ActualFieldDegree.scale (by norm_num : 0<(83/100:ℝ))).1.eventually
    (gt_mem_nhds (by norm_num : (83/100:ℝ)<1))
  filter_upwards [room,near,geometry,bits,IntegerInputScales.Ltop.eventually_ge_atTop 1,eventually_gt_atTop (0:ℕ)] with N budget q g budgetB L1 np
  have dp := zero_lt_one.trans_le g.1
  have xp := Real.rpow_pos_of_pos dp (1/3:ℝ)
  have main : (mainDegree N:ℝ)≤(D N)^(1/3:ℝ) := ((div_lt_one xp).mp q).le
  have Lz := zero_le_one.trans L1
  have mb : (N.size.size:ℝ)≤8*L N := by
    by_contra! h
    have h' := pow_lt_pow_left₀ h (by positivity : (0:ℝ)≤8*L N) (by decide : (3:ℕ)≠0)
    have b := pow_le_pow_left₀ (Nat.cast_nonneg N.size.size : (0:ℝ)≤N.size.size)
      (by linarith only : (N.size.size:ℝ)≤10+N.size.size) 3
    change (10+(N.size.size:ℝ))^3≤_ at budgetB
    linarith only [h',b,budgetB]
  have dscale : (2*(mainDegree N:ℝ))^(4/11:ℝ)≤2*(D N)^(4/33:ℝ) := by
    rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
    have two := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by norm_num : (4/11:ℝ)≤1)
    rw [Real.rpow_one] at two
    have md := Real.rpow_le_rpow (Nat.cast_nonneg _) main (by norm_num : (0:ℝ)≤4/11)
    rw [←Real.rpow_mul dp.le,show (1/3:ℝ)*(4/11)=4/33 by norm_num] at md
    exact mul_le_mul two md (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by norm_num)
  have l : L N≤TiltedPrimeBand.L (D N) := log_le_log (mul_pos (by norm_num) dp) (by
    change 2*D N≤8*D N; linarith only [dp])
  rw [pow_one] at budget
  have az : 0≤A := by dsimp [A];positivity
  have c := (mul_le_mul_of_nonneg_left l (by positivity : 0≤16384*A)).trans budget
  have paid := mul_le_mul_of_nonneg_right c (Real.rpow_nonneg dp.le (4/33:ℝ))
  rw [←Real.rpow_add dp,show (1/264:ℝ)+4/33=1/8 by norm_num] at paid
  have h := (depthPrice np).trans (mul_le_mul (mul_le_mul_of_nonneg_left mb (by norm_num : (0:ℝ)≤1024))
    dscale (Real.rpow_nonneg (by positivity) _) (by positivity))
  rw [pow_add]
  refine (mul_le_mul_of_nonneg_right h az).trans ?_
  convert paid using 1
  ring

theorem squareRootSteps {A t : ℝ} (a1 : 1≤A) (tz : 0≤t) (f : ℕ→ℝ)
    (zero : f 0=0) (step : ∀k,f (k+1)≤A*(sqrt (f k)+exp (-t))) (k : ℕ) :
    f k ≤ 4*A^2*exp (-t/(2:ℝ)^k) := by
  have az := zero_le_one.trans a1
  induction k with
  | zero => rw [zero];positivity
  | succ k ih =>
    let b := exp (-t/(2:ℝ)^(k+1))
    have bz : 0≤b := (exp_pos _).le
    have eq : (2*A*b)^2=4*A^2*exp (-t/(2:ℝ)^k) := by
      have b2 : b^2=exp (-t/(2:ℝ)^k) := by
        dsimp only [b];rw [←Real.exp_nat_mul,pow_succ];congr 1;push_cast;ring
      rw [mul_pow,b2];ring
    have root := (Real.sqrt_le_left (mul_nonneg (by linarith only [az] : 0≤2*A) bz)).mpr (ih.trans_eq eq.symm)
    have tiny : exp (-t)≤b := by
      apply exp_le_exp.mpr
      rw [neg_div,neg_le_neg_iff]
      exact div_le_self tz (one_le_pow₀ (n := _) (by norm_num : (1:ℝ)≤2))
    have both := mul_le_mul_of_nonneg_left (add_le_add root tiny) az
    refine (step k).trans (both.trans ?_)
    change A*(2*A*b+b)≤4*A^2*b
    have ab : A*b≤A^2*b := mul_le_mul_of_nonneg_right (by
      nlinarith only [mul_nonneg az (sub_nonneg.mpr a1)] : A≤A^2) bz
    nlinarith only [ab,mul_nonneg (sq_nonneg A) bz]

section FieldDebit
open FiniteExpectation OriginalFieldLaw IncomingBandLaw FieldIncidences
open RootIncomingExcess MarkedRootEnergy JointDescent CommonFieldStep DescendantRecurrence
variable {E F J : Type*} [DecidableEq J] {d : ℕ}

def labelMass (M : Level E F J d) (p : Law E) (c : E→Law F)
    (B : ℕ→ℕ→Tape E F→Prop) (q : ℕ) :=
  ∑s∈range q,(joint p c).prob (fun w => M.root q s w ∧ B q s w)

theorem atOnePrime (M : Level E F J d) (p : Law E) (c : E→Law F) (q : ℕ) (qp : 0<q)
    (B : ℕ→ℕ→Tape E F→Prop) {K : ℝ} (kp : 0≤K)
    (energy : integral (tapeLaw M p c q qp) (weight M c q)
      (fun x => (observe (M.incoming q) x)^2)≤(K/q)^2) :
    (∑s∈range q,(joint p c).mean (keep (fun z => M.root q s z ∧ B q s z) (M.incoming q s))) ≤
      K*((1/(q:ℝ))*sqrt (labelMass M p c B q)) := by
  have nonneg (x : Tape (Tape E ℕ) F) : 0≤observe (M.incoming q) x :=
    sum_nonneg (fun j hj => M.testNonneg j hj _ _ _)
  have result := selectionAtPrime M p c q qp (B q) (cap:=0)
    (div_nonneg kp (Nat.cast_nonneg q)) (by simpa only [sub_zero,max_eq_left (nonneg _)] using energy)
  dsimp only at result
  change _≤0*labelMass M p c B q+sqrt (labelMass M p c B q)*(K/q) at result
  exact result.trans_eq (by ring)

theorem reciprocalCS (Q : Finset ℕ) (f : ℕ→ℝ) (nonneg : ∀q∈Q,0≤f q) :
    (∑q∈Q,(1/(q:ℝ))*sqrt (f q))≤
      sqrt (∑q∈Q,1/(q:ℝ))*sqrt (∑q∈Q,(1/(q:ℝ))*f q) := by
  let w := fun q : ℕ => 1/(q:ℝ)
  let a := fun q => sqrt (w q)
  let b := fun q => a q*sqrt (f q)
  have wz (q) : 0≤w q := by dsimp [w];positivity
  have term (q) : a q*b q=w q*sqrt (f q) := by
    dsimp only [a,b];rw [←mul_assoc,←sq,Real.sq_sqrt (wz q)]
  have sa (q) : a q^2=w q := Real.sq_sqrt (wz q)
  have sb (q) (hq : q∈Q) : b q^2=w q*f q := by
    change (a q*sqrt (f q))^2=_
    rw [mul_pow,sa,Real.sq_sqrt (nonneg q hq)]
  have cs := Real.sum_mul_le_sqrt_mul_sqrt Q a b
  rw [sum_congr rfl (fun q _ => term q),sum_congr rfl (fun q _ => sa q),sum_congr rfl sb] at cs
  exact cs

/-- Active parents and failed child labels are defined by counts and valuations
of the very same form. Only an untruncated positive energy bound is used. -/
theorem activeDebit (M : Level E F J d) (p : Law E) (c : E→Law F) (Q : Finset ℕ)
    (prime : ∀q∈Q,q.Prime) (B : ℕ→ℕ→Tape E F→Prop) (O : J→ℕ→ℕ→Tape E F→Prop)
    {K c₀ : ℝ} (kp : 0≤K) (pos : 0<c₀)
    (ref : ∀z∈(joint p c).support,∀j∈M.bands,∀l∈M.parents j,∀t∈range l,M.root l t z →
      ¬O j l t z → c₀*(M.T j*M.c j l/l)≤M.μ c j l t z.1)
    (energy : ∀q, (hq : q∈Q) → integral (tapeLaw M p c q (prime q hq).pos) (weight M c q)
      (fun x => (observe (M.incoming q) x)^2)≤(K/q)^2) :
    (joint p c).mean (fun z => ∑j∈M.bands,activeBand M c O Q B j z)≤
      (joint p c).mean (fun z => ∑j∈M.bands,ownBand M c O j z)+
      (4/c₀)*(K*(sqrt (∑q∈Q,1/(q:ℝ))*sqrt (mass M p c Q B))) := by
  let mask := fun q s z => M.root q s z ∧ B q s z
  let tape := joint p c
  have exchange (z : Tape E F) :
      (∑j∈M.bands,sumLabels Q (fun q s => keep (mask q s) (M.test j q s) z))=
      sumLabels Q (fun q s => keep (mask q s) (M.incoming q s) z) := by
    simp only [←labels];rw [sum_comm];apply sum_congr rfl;intro u _
    by_cases a : mask u.1 u.2 z <;> simp [keep,a,Level.incoming]
  have bound := tape.mono (fun z hz => sum_le_sum (fun j hj => M.perBand c j hj z Q prime B O pos (ref z hz j hj)))
  change tape.mean (fun z => ∑j∈M.bands,activeBand M c O Q B j z)≤
    tape.mean (fun z => ∑j∈M.bands,(ownBand M c O j z+(4/c₀)*
      sumLabels Q (fun q s => keep (mask q s) (M.test j q s) z))) at bound
  simp only [sum_add_distrib,←mul_sum,exchange,tape.mean_add,tape.mean_scale,meanLabels] at bound
  refine bound.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _)
  have first := sum_le_sum (fun q hq => atOnePrime M p c q (prime q hq).pos B kp (energy q hq))
  rw [←mul_sum] at first
  apply first.trans
  exact mul_le_mul_of_nonneg_left (reciprocalCS Q (labelMass M p c B)
    (fun q _ => sum_nonneg (fun _ _ => tape.mean_nonneg (fun z _ => by dsimp only;split <;> norm_num)))) kp
end FieldDebit

section SmallPrimes
open SmoothEuler
/-- Change of a single unit-avoidance factor when the smooth saddle moves. -/
theorem unitLoss {p γ : ℝ} (p2 : 2≤p) (gz : 0≤γ) (small : γ*log p≤1/4) :
    log ((1-p^(-1+γ))⁻¹)-log ((1-p^(-1:ℝ))⁻¹) ≤ 4*γ*(log p/p) := by
  have pp : 0<p := by linarith only [p2]
  let x := γ*log p
  let a := exp x/p
  have xz : 0≤x := mul_nonneg gz (log_nonneg (by linarith only [p2]))
  have xm : x≤1/4 := small
  have lin : (1-x)*exp x≤1 := by
    have m := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
    rw [←exp_add,show -x+x=0 by ring,exp_zero] at m
    linarith only [m]
  have ex : exp x≤4/3 := by
    have m := mul_le_mul_of_nonneg_right xm (exp_pos x).le
    linarith only [lin,m]
  have gap : exp x-1≤(4/3)*x := by
    have h := mul_le_mul_of_nonneg_left ex xz
    linarith only [lin,h]
  have lp : a≤2/3 := (div_le_iff₀ pp).mpr (by linarith only [ex,p2])
  have ap : 0<1-a := by linarith only [lp]
  have bp : 0<1-p⁻¹ := by rw [←one_div];exact sub_pos.mpr ((div_lt_one pp).mpr (by linarith only [p2]))
  have rp : p^(-1+γ)=a := by
    rw [Real.rpow_add pp,rpow_neg_one,rpow_def_of_pos pp];dsimp only [a,x];rw [mul_comm γ];ring
  rw [rp,rpow_neg_one,log_inv,log_inv,show -log (1-a)- -log (1-p⁻¹)=log (1-p⁻¹)-log (1-a) by ring,←log_div bp.ne' ap.ne']
  have upper := log_le_sub_one_of_pos (div_pos bp ap)
  have pa : p*a=exp x := by dsimp only [a];field_simp
  have eq : (1-p⁻¹)/(1-a)-1=(exp x-1)/(p*(1-a)) := by
    rw [div_sub_one ap.ne']
    have num : p*((1-p⁻¹)-(1-a))=exp x-1 := by
      rw [show p*((1-p⁻¹)-(1-a))=p*a-p*p⁻¹ by ring,pa,mul_inv_cancel₀ pp.ne']
    rw [←num,mul_div_mul_left _ _ pp.ne']
  rw [eq] at upper
  apply upper.trans
  have ep : 0≤exp x-1 := sub_nonneg.mpr (one_le_exp xz)
  have h : (exp x-1)/(p*(1-a))≤(exp x-1)/(p*(1/3)) :=
    div_le_div_of_nonneg_left ep (mul_pos pp (by norm_num)) (mul_le_mul_of_nonneg_left (by linarith only [lp]) pp.le)
  refine h.trans ((div_le_div_of_nonneg_right gap (by positivity : 0≤p*(1/3))).trans_eq ?_)
  dsimp only [x];ring

/-- Both absolute-error multipliers in the ordinary score sieve have at
most one power of log z. This holds for every subset of the primes. -/
theorem sieveProducts (z : ℕ) (wide : 4≤z) {γ : ℝ} (gz : 0≤γ) (small : γ*log z≤1/4)
    (S : Finset ℕ) (sub : S⊆(z+1).primesBelow) :
    (∏p∈S,(1-(p:ℝ)^(-1+γ))⁻¹)≤exp 6*(1+log z) ∧
    (∏p∈S,(1+(p:ℝ)^(-1+γ)))≤exp 6*(1+log z) := by
  have z4 : (4:ℝ)≤z := by exact_mod_cast wide
  have lz : log 4≤log z := log_le_log (by norm_num) z4
  have l1 : 1≤log (z:ℝ) := by
    have eq : log 4=2*log 2 := by convert log_pow (2:ℝ) 2 using 1;norm_num
    have half : (1/2:ℝ)≤log 2 := (by norm_num : (1/2:ℝ)≤0.6931471803).trans Real.log_two_gt_d9.le
    linarith only [lz,eq,half]
  have g1 : γ<1 := by
    have t := mul_le_mul_of_nonneg_left l1 gz
    linarith only [small,t]
  have neg : -1+γ<0 := by linarith only [g1]
  let primes := (z+1).primesBelow
  have one (p) (hp : p∈primes) := unitLoss (γ:=γ)
    (by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).two_le : (2:ℝ)≤p) gz
    ((mul_le_mul_of_nonneg_left (log_le_log (by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).pos : (0:ℝ)<p)
      (Nat.cast_le.mpr (Nat.le_of_lt_succ (Nat.lt_of_mem_primesBelow hp)))) gz).trans small)
  have sum := sum_le_sum one
  have logE (r : ℝ) (rn : r<0) : log (euler z r)=∑p∈primes,log ((1-(p:ℝ)^r)⁻¹) :=
    log_prod (fun p hp => inv_ne_zero (localPositive (Nat.prime_of_mem_primesBelow hp) rn).ne')
  rw [sum_sub_distrib,←logE _ neg,←logE _ (by norm_num),←mul_sum] at sum
  have harmonic := mul_le_mul_of_nonneg_left (PrimeHarmonic.upper z (by omega)) (show 0≤4*γ by positivity)
  change log (euler z (-1+γ))-log (euler z (-1))≤4*γ*PrimeHarmonic.H z at sum
  have ls := mul_le_mul_of_nonneg_left lz gz
  have shifted := exp_le_exp.mpr (show log (euler z (-1+γ))≤2+log (euler z (-1)) by
    linarith only [sum,harmonic,ls,small])
  rw [exp_log (eulerPos z neg),exp_add,exp_log (eulerPos z (by norm_num))] at shifted
  have plain := KalaiAcceptance.trials z wide
  rw [KalaiAcceptance.reciprocal] at plain
  have all := shifted.trans (mul_le_mul_of_nonneg_left plain (exp_pos 2).le)
  rw [←mul_assoc,←exp_add,show (2+4:ℝ)=6 by norm_num] at all
  have upper := (SaddleProducts.reciprocalSubset S primes sub (fun _ hp => Nat.prime_of_mem_primesBelow hp) neg).trans all
  exact ⟨upper,(SaddleProducts.positiveToReciprocal S (fun _ hp => Nat.prime_of_mem_primesBelow (sub hp)) neg).trans upper⟩
end SmallPrimes

theorem sourcePrice (K c : ℝ) (kz : 0≤K) (cp : 0<c) (additional : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀(f : ℕ→ℝ), f 0=0 →
      (∀k,f (k+1)≤(D N)^K*(sqrt (f k)+exp (-(c*(D N)^(13/100:ℝ)))) ) →
      ∀k≤depth N+additional,f k≤(D N)^(-B N) := by
  let C := (520+2*K)/c
  have room := Dtop.eventually (TiltedLimits.polylog C 4 (by norm_num : (0:ℝ)<1/200))
  filter_upwards [room,depthBound additional,geometry,bits,IntegerInputScales.Ltop.eventually_ge_atTop 1] with N alloc dep geo b l1
  intro f first step k hk
  let d := D N
  let l := L N
  have d1 : 1≤d := geo.1
  have dp := zero_lt_one.trans_le d1
  have lpos := zero_le_one.trans l1
  have lgs : log d≤l := log_le_log dp (by change d≤2*d;linarith only [dp])
  have ld := log_nonneg d1
  have l' : l≤TiltedPrimeBand.L d := log_le_log (mul_pos (by norm_num) dp) (by
    change 2*d≤8*d;linarith only [dp])
  have cz : 0≤C := by dsimp only [C];positivity
  have less := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lpos l' 4) cz).trans alloc
  have paid : (520+2*K)*l^4≤c*d^(1/200:ℝ) := by
    have prod := mul_le_mul_of_nonneg_left less cp.le
    convert prod using 1
    dsimp only [C,d,l]
    field_simp
  have l4 : l≤l^4 := le_self_pow₀ l1 (by decide)
  have bd := mul_le_mul b lgs ld (by positivity : 0≤512*(L N)^3)
  have logfour := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  have upper : log 4+2*K*log d+B N*log d≤c*d^(1/200:ℝ) := by
    refine le_trans ?_ paid
    have mult := mul_le_mul_of_nonneg_left (lgs.trans l4) (mul_nonneg (by norm_num : (0:ℝ)≤2) kz)
    change B N*log d≤512*l^3*l at bd
    nlinarith only [bd,mult,logfour,one_le_pow₀ (n := 4) l1]
  have depthK := (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hk).trans dep
  have loss := mul_le_mul_of_nonneg_left depthK (rpow_nonneg dp.le (1/200:ℝ))
  rw [←rpow_add dp,show (1/200:ℝ)+1/8=13/100 by norm_num] at loss
  have cpaid := mul_le_mul_of_nonneg_left loss cp.le
  have cg : c*d^(1/200:ℝ)≤c*d^(13/100:ℝ)/(2:ℝ)^k := (le_div_iff₀ (by positivity)).mpr
    (by simpa only [mul_assoc] using cpaid)
  let A := d^K
  have a1 : 1≤A := Real.one_le_rpow d1 kz
  have rel := squareRootSteps a1 (mul_nonneg cp.le (Real.rpow_nonneg dp.le (13/100:ℝ))) f first step k
  refine rel.trans ?_
  change 4*(d^K)^2*exp (-(c*d^(13/100:ℝ))/(2:ℝ)^k)≤d^(-B N)
  rw [rpow_def_of_pos dp K,←Real.exp_nat_mul,show (4:ℝ)=exp (log 4) from (exp_log (by norm_num)).symm,
    ←exp_add,←exp_add,rpow_def_of_pos dp (-B N),exp_le_exp]
  push_cast
  rw [neg_div]
  linarith only [upper,cg]

section OrdinaryScore
open SmoothShortSieve SmoothSieveTransfer SmoothPatternCounts ScalarPopulations
open SmoothIntervals SaddleFormula SaddleProducts

def price (z : ℕ) := 2*(exp 6*(1+log z))

theorem rawNumerator (y h Q s z k : ℕ) (β ε : ℝ) (hp : 0<h) (wide : 4≤z)
    (sq : s∣Q) (qs : smooth z Q) (ez : 0≤ε) (bp : 0<β) (bo : β≤1)
    (tilt : (1-β)*log z≤1/4) (rare : (h.size:ℝ)*(z:ℝ)^(-β)≤1/2) :
    let E := forbidden y h Q s
    let S := E.filter (·≤z)
    let G := price z
    rawError S (E\S) β ε k≤signed E β*(G*(2*(log G)^k/(k.factorial:ℝ)+ε*G+
      (2+ε)*(h.size:ℝ)*(z:ℝ)^(-β))) := by
  intro E S G
  let T := E\S
  let t := (h.size:ℝ)*(z:ℝ)^(-β)
  have zp : 0<z := by omega
  have sub : S⊆E := filter_subset _ _
  have primes (p) (hp : p∈E) := SaddleFormula.primes y h Q s p hp
  have subZ : S⊆(z+1).primesBelow := fun p ph => Nat.mem_primesBelow.mpr
    ⟨Nat.lt_succ_of_le (mem_filter.mp ph).2,primes p (sub ph)⟩
  have factors := sieveProducts z wide (sub_nonneg.mpr bo) tilt S subZ
  rw [show -1+(1-β)= -β by ring] at factors
  have unit : 0<signed S β := signedPos S (fun p hp => primes p (sub hp)) bp
  have outside (p) (pt : p∈T) : z<p := lt_of_not_ge (fun le =>
    (mem_sdiff.mp pt).2 (mem_filter.mpr ⟨(mem_sdiff.mp pt).1,le⟩))
  have outsideH : T⊆h.primeFactors := by
    intro p pt
    rcases mem_union.mp (show p∈forbidden y h Q s from (mem_sdiff.mp pt).1) with a|b
    · exact (mem_filter.mp a).1
    · have ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp b
      exact (not_le.mpr (outside _ pt) (Nat.le_of_lt_succ (Nat.mem_smoothNumbers'.mp qs p pr (dv.trans (Nat.div_dvd_of_dvd sq))))).elim
  have count : (T.card:ℝ)≤h.size := by exact_mod_cast (card_le_card outsideH).trans (TotientLoss.primeCount h hp).le
  have tailCost := mul_le_mul_of_nonneg_right count (rpow_nonneg (Nat.cast_nonneg z) (-β))
  have tailProduct := (PhysicalUnitCorrection.tailProduct T z zp bp
    (fun p pt => primes p (mem_sdiff.mp pt).1) (fun p pt => (outside p pt).le)).2.trans tailCost
  have lower : 1/2≤signed T β := by linarith only [tailProduct,rare]
  have tail : (∑p∈T,(p:ℝ)^(-β))≤t := by
    apply (sum_le_sum (fun p ph => rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr zp)
      (Nat.cast_le.mpr (outside p ph).le) (neg_nonpos.mpr bp.le))).trans
    simpa only [sum_const,nsmul_eq_mul] using tailCost
  let g := exp 6*(1+log z)
  have gp : 0<g := mul_pos (exp_pos _) (by linarith only [log_natCast_nonneg z])
  have prodS : (signed S β)⁻¹≤g := by
    simpa only [signed,prod_inv_distrib,g] using factors.1
  have paidS : 1≤signed S β*g := by
    have b := mul_le_mul_of_nonneg_left prodS unit.le
    rwa [mul_inv_cancel₀ unit.ne'] at b
  have twist := mul_le_mul_of_nonneg_left lower (mul_nonneg unit.le gp.le)
  have decomp : signed E β=signed T β*signed S β := (prod_sdiff sub).symm
  have paid : 1≤signed E β*G := by
    rw [decomp];change 1≤signed T β*signed S β*(2*g)
    nlinarith only [twist,paidS]
  have gG : g≤G := by change g≤2*g;linarith only [gp]
  have total (p) (ph : p∈S) : (p:ℝ)^(-β)≤log ((1-(p:ℝ)^(-β))⁻¹) := by
    rw [log_inv]
    linarith only [log_le_sub_one_of_pos (SmoothEuler.localPositive (primes p (sub ph)) (neg_lt_zero.mpr bp))]
  have gr := sum_le_sum total
  rw [←log_prod (fun p ph => inv_ne_zero (SmoothEuler.localPositive (primes p (sub ph)) (neg_lt_zero.mpr bp)).ne')] at gr
  have pr := prod_pos (s:=S) (fun p ph => inv_pos.mpr (SmoothEuler.localPositive (primes p (sub ph)) (neg_lt_zero.mpr bp)))
  have sumPrice := gr.trans (log_le_log pr (factors.1.trans gG))
  have fprice := pow_le_pow_left₀ (sum_nonneg (fun p _ => rpow_nonneg (Nat.cast_nonneg p) (-β))) sumPrice k
  have a := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left fprice (by norm_num : (0:ℝ)≤2)) (Nat.cast_nonneg k.factorial)
  have b := mul_le_mul_of_nonneg_left (factors.2.trans gG) ez
  have c := mul_le_mul_of_nonneg_left tail (show 0≤2+ε by linarith only [ez])
  let R := 2*(log G)^k/(k.factorial:ℝ)+ε*G+(2+ε)*(h.size:ℝ)*(z:ℝ)^(-β)
  have lgz := (sum_nonneg (fun p (_:p∈S) => rpow_nonneg (Nat.cast_nonneg p) (-β))).trans sumPrice
  have Gz := gp.le.trans gG
  have rz : 0≤R := by dsimp only [R];positivity
  have raw : rawError S T β ε k≤R := by
    dsimp only [R,rawError,positive];change _+(2+ε)*(∑p∈T,(p:ℝ)^(-β))≤_
    dsimp only [t] at c
    linarith only [a,b,c]
  exact raw.trans ((le_mul_of_one_le_left rz paid).trans_eq (mul_assoc _ _ _))

theorem patternFromRH (rh : RiemannHypothesis) :
    ∀ᶠ u : ℝ in atTop,∀(e x len h Q s z k : ℕ),64≤e → 0<x → 0<h → 0<Q → s∣Q → s.Coprime h →
      let y : ℕ := 2^e
      let Y := log y
      let β := SmoothRatios.saddle e (log x)
      let r := (len:ℝ)/(x:ℝ)
      let M := (r*SmoothRatios.Ψ y x*(s:ℝ)^(-β))*signed (forbidden y h Q s) β
      smooth z Q → z≤y → u*Y=log x → u≤Y → Y≤u^4 → exp (-(TiltedLimits.eta u))≤r → r≤1/u →
      log ((s*max (z^k) y:ℕ):ℝ)≤Y*(TiltedPrimeBand.L u)^5 →
      u^10≤(z:ℝ) → log z≤u^(2/5:ℝ) → (h.size:ℝ)≤u^4 → (TiltedPrimeBand.L u)^2≤(k:ℝ) →
      |((numerator y x len h Q s).card:ℝ)-M|≤M*u^(-(1/10):ℝ) := by
  let C := 4*exp 6
  filter_upwards [PhysicalSmoothSieve.numerator rh,ScoreSieveAccuracy.factorialPrice,TiltedPhysicalBand.parameters,
    TiltedLimits.polylog PhysicalSmoothWindow.constant 12 (by norm_num : (0:ℝ)<1/20),
    TiltedLimits.polylog 128 1 (by norm_num : (0:ℝ)<3/5),
    TiltedLimits.powers C (2/5) 1 (by norm_num),
    TiltedLimits.powers (6*C^2) (-(3/20)) (-(1/10)) (by norm_num)]
    with u counted factorial par scalar tiltSmall power final
  intro e x len h Q s z k wide xp hp qp sq cs y Y β r M smoothQ zy eq uy yu lo hi shift zl zh bits order
  have ul := par.1
  have u1 : 1≤u := by linarith only [ul]
  have up := zero_lt_one.trans_le u1
  have near := TiltedPhysicalPrefix.saddleAt e wide ul par.2.2 uy
  change 3/4≤SmoothRatios.saddle e (u*Y) ∧ _ at near
  rw [eq] at near
  obtain ⟨bb,bo,sad⟩ := near
  change 3/4≤β at bb
  change β≤1 at bo
  have b2 : 1/2≤β := by linarith only [bb]
  have bp : 0<β := by linarith only [bb]
  have sadd : DyadicSaddle.pressure (2^e) β=u*log ((2^e:ℕ):ℝ) := by
    change DyadicSaddle.pressure (2^e) β=log x at sad
    exact sad.trans eq.symm
  have steep := (DyadicSaddle.steep e wide u β ul b2 bo sadd).1
  change (1-β)*Y≤32*TiltedPrimeBand.L u at steep
  have gu := (mul_le_mul_of_nonneg_left uy (sub_nonneg.mpr bo)).trans steep
  have inv : 1-β≤32*TiltedPrimeBand.L u/u := (le_div_iff₀ up).mpr gu
  have z4 : 4≤z := by
    exact_mod_cast (show (4:ℝ)≤z by linarith only [ul,(le_self_pow₀ u1 (by decide : 10≠0)).trans zl])
  have ln0 := log_natCast_nonneg z
  have tilt : (1-β)*log z≤1/4 := by
    have h := mul_le_mul inv zh ln0 (div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤32) (zero_le_one.trans par.2.1)) up.le)
    refine h.trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ up]
    rw [pow_one] at tiltSmall
    have price := mul_le_mul_of_nonneg_right tiltSmall (rpow_nonneg up.le (2/5:ℝ))
    rw [←rpow_add up,show (3/5:ℝ)+2/5=1 by norm_num,rpow_one] at price
    linarith only [price]
  have tail := ScaleUnitSieve.tail u1 zl bits (show -β≤ -(1/2:ℝ) by linarith only [bb])
  rw [rpow_neg_one,←one_div] at tail
  have ts : 1/u≤1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith only [ul])
  let ε := PhysicalSmoothWindow.precision u
  let G := price z
  let P := C*u^(2/5:ℝ)
  let U := u^(-(19/20):ℝ)
  have ez : 0≤ε := PhysicalSmoothProjection.nonnegPrecision up
  have uz : 0≤U := rpow_nonneg up.le _
  have uo : U≤1 := rpow_le_one_of_one_le_of_nonpos u1 (by norm_num)
  have gm : G≤P := by
    have pow1 := one_le_rpow u1 (by norm_num : (0:ℝ)≤2/5)
    have v := mul_le_mul_of_nonneg_left (add_le_add pow1 zh) (by positivity : 0≤2*exp 6)
    dsimp only [G,price,P,C];linarith only [v]
  have g1 : 1≤G := by
    have e1 : 1≤exp (6:ℝ) := one_le_exp (by norm_num)
    have w := mul_le_mul e1 (le_add_of_nonneg_right ln0 : (1:ℝ)≤1+log z) (by norm_num : (0:ℝ)≤1) (exp_pos _).le
    change 1≤2*(exp 6*(1+log z));linarith only [w]
  rw [rpow_one] at power
  have gU : G≤u := gm.trans power
  have eps : ε≤U := by
    apply (div_le_iff₀ up).mpr
    change _≤u^(-(19/20):ℝ)*u
    have id : u^(-(19/20):ℝ)*u=u^(1/20:ℝ) := by
      conv_lhs => rhs;rw [←rpow_one u]
      rw [←rpow_add up];norm_num
    rwa [id]
  have invU : 1/u≤U := by
    rw [one_div,←rpow_neg_one];exact rpow_le_rpow_of_exponent_le u1 (by norm_num)
  have fact := (factorial k G order g1 gU).trans invU
  have htail := tail.trans invU
  have paid := UnitSieveDecay.budget g1 gm uz uo ez eps htail fact
  have cost : 6*P^2*U≤u^(-(1/10):ℝ) := by
    dsimp only [P,U]
    rw [mul_pow,←rpow_natCast (u^(2/5:ℝ)) 2,←rpow_mul up.le]
    push_cast
    convert final using 1
    rw [show -(3/20:ℝ)=(2/5)*2+(-(19/20)) by norm_num,rpow_add up]
    ring
  let κ := r*SmoothRatios.Ψ y x*(s:ℝ)^(-β)
  have kz : 0≤κ := mul_nonneg (mul_nonneg ((exp_pos _).le.trans lo) (Nat.cast_nonneg _)) (rpow_nonneg (Nat.cast_nonneg _) _)
  have shape := rawNumerator y h Q s z k β ε hp z4 sq smoothQ ez bp bo tilt (tail.trans ts)
  have global := counted e x len h Q s z k wide xp hp qp sq cs (by omega)
    (show smooth y Q from Nat.mem_smoothNumbers'.mpr (fun p pp dv =>
      (Nat.mem_smoothNumbers'.mp smoothQ p pp dv).trans_le (Nat.succ_le_succ zy))) eq uy yu lo hi (by simpa only [Nat.cast_mul] using shift)
  have sp := (signedPos (forbidden y h Q s) (SaddleFormula.primes y h Q s) bp).le
  refine global.trans ((mul_le_mul_of_nonneg_left shape kz).trans ?_)
  change κ*(signed _ β*_)≤(κ*signed _ β)*_
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg kz sp)
  simpa only [mul_div_assoc,mul_assoc] using paid.trans cost

/-- Use one saddle for all divisors, even those outside the central shifted
window. Only the reference prefix uses a local analytic estimate. -/
theorem allDivisors (rh : RiemannHypothesis) :
    ∀ᶠ u : ℝ in atTop,∀(e : ℕ) (r : ℝ),64≤e →
      let y : ℕ := 2^e
      let Y := log y
      let x := exp (u*Y)
      let β := SmoothRatios.saddle e (u*Y)
      u≤Y → Y≤u^4 → exp (-(TiltedLimits.eta u))≤r → r≤1/u →
      ∀a : ℝ,0<a →
        SmoothRatios.Ψ y (x/a) ≤ (2*sqrt (2*Real.pi)*u^5)*(a^(-β)*SmoothRatios.Ψ y x) := by
  filter_upwards [TiltedPhysicalPrefix.fromRH rh,PhysicalSmoothWindow.tolerable,
    TiltedPhysicalBand.parameters,eventually_ge_atTop (TiltedMoments.constant 1)] with u preEst tol par cu
  intro e r wide y Y x β uy yu r0 r1 a ap
  have up : 0<u := by linarith only [par.1]
  have u1 : 1≤u := by linarith only [par.1]
  obtain ⟨b3,bo,sad⟩ := TiltedPhysicalPrefix.saddleAt e wide par.1 par.2.2 uy
  change 3/4≤β at b3
  change β≤1 at bo
  change DyadicSaddle.pressure y β=u*Y at sad
  have b2 : 1/2≤β := by linarith only [b3]
  have bp : 0<β := by linarith only [b3]
  let s := sqrt (DyadicSaddle.curvature y β)
  have yp := up.trans_le uy
  have low := (DyadicSaddle.steep e wide u β par.1 b2 bo sad).2
  have cv : 0<DyadicSaddle.curvature y β := (show 0<u*Y^2/128 by positivity).trans_le low
  have sp : 0<s := sqrt_pos.mpr cv
  have sb := TiltedPhysicalDensity.varianceBound y b2 u1 yu cu (sq_sqrt cv.le) sad
  change s≤u^5 at sb
  let T := TiltedPrefix.target y β s (u*Y)
  let M := TiltedUnweight.multiple y β (u*Y)
  have tp : 0<T := TiltedPrefix.targetPos y bp sp _
  have ref := (abs_le.mp (preEst e β r wide uy yu b2 bo sad r0 r1)).1
  change -(T*TiltedPrefix.tolerance u)≤SmoothRatios.Ψ y x-T at ref
  have err := mul_le_mul_of_nonneg_left tol tp.le
  have tcap : T≤2*SmoothRatios.Ψ y x := by linarith only [ref,err]
  let k := sqrt (2*Real.pi)
  have kp : 0<k := sqrt_pos.mpr (by positivity)
  have eq : T*(β*(k*s))=M := by
    dsimp only [T,M,TiltedPrefix.target,TiltedPhysicalDensity.scale,k];field_simp
  have betas := mul_le_mul bo sb sp.le (by norm_num : (0:ℝ)≤1)
  have per : β*(k*s)≤k*u^5 := by
    have h := mul_le_mul_of_nonneg_left betas kp.le
    simpa only [one_mul,mul_left_comm] using h
  have price := mul_le_mul tcap per (mul_nonneg bp.le (mul_nonneg kp.le sp.le)) (mul_nonneg (by norm_num : (0:ℝ)≤2) (Nat.cast_nonneg _))
  rw [eq] at price
  have rank := TiltedUnweight.prefixUpper y bp (u*Y-log a)
  have X : exp (u*Y-log a)=x/a := by rw [exp_sub,exp_log ap]
  have A : exp (β*(-log a))=a^(-β) := by rw [rpow_def_of_pos ap];congr 1;ring
  rw [X,sub_eq_add_neg,TiltedPrefix.shiftM,A] at rank
  refine rank.trans ((mul_le_mul_of_nonneg_right price (rpow_nonneg ap.le _)).trans_eq ?_)
  dsimp only [k];ring

end OrdinaryScore

section FifthSource
def scale (N : ℕ) := (D N)^(1/3:ℝ)
def work (N : ℕ) := scale N*H N
def smoothLog (N : ℕ) := (firstBits N:ℝ)*log 2
def rate (N : ℕ) := (D N)^(13/100:ℝ)
def scoreCut (N : ℕ) := RoundedScoreCutoffs.up (1000*rate N)
def sieveOrder (N : ℕ) := ⌈(L N)^2⌉₊
def index (N x : ℕ) := log (x:ℝ)/smoothLog N

theorem workIdentity (N : ℕ) (dp : 0<D N) (lp : 0<lam N) :
    scale N*work N=log (N:ℝ) := by
  have cube : (scale N)^3=D N := by
    rw [←rpow_natCast];dsimp only [scale];rw [←rpow_mul dp.le];norm_num
  change scale N*(scale N*(scale N*lam N))=_
  rw [show scale N*(scale N*(scale N*lam N))=(scale N)^3*lam N by ring,cube]
  exact div_mul_cancel₀ _ lp.ne'

theorem firstUpper (N : ℕ) (tp : 1≤timeBits N) :
    (firstBits N:ℝ)≤(topBits N:ℝ)+6*timeBits N+1 := by
  let a := ((5001/10000:ℝ)*topBits N+(5099/10000:ℝ)*baseBits N+FifthWindowCase.interior*timeBits N)
  have iz : 0≤FifthWindowCase.interior := by norm_num [FifthWindowCase.interior]
  have az : 0≤a := by dsimp only [a];positivity
  have th : 1≤thetaTop N := by unfold thetaTop;split <;> norm_num
  have z := Nat.ceil_lt_add_one (div_nonneg az (zero_le_one.trans th))
  have cap := div_le_self az th
  have b := (baseRange N tp).2
  have I := mul_le_mul_of_nonneg_right (by norm_num [FifthWindowCase.interior] : FifthWindowCase.interior≤3) (Nat.cast_nonneg (timeBits N): (0:ℝ)≤timeBits N)
  change ((max (baseBits N) ⌈a/thetaTop N⌉₊:ℕ):ℝ)≤_
  rw [Nat.cast_max,max_le_iff]
  dsimp only [a] at cap
  constructor <;> linarith only [cap,z,b,I,(Nat.cast_nonneg (topBits N):(0:ℝ)≤topBits N),(Nat.cast_nonneg (timeBits N):(0:ℝ)≤timeBits N)]

theorem firstRange : ∀ᶠ N : ℕ in atTop, work N/64≤smoothLog N ∧ smoothLog N≤64*work N := by
  have degree := (ActualFieldDegree.scale (by norm_num : 0<(83/100:ℝ))).1.eventually
    (gt_mem_nhds (by norm_num : (83/100:ℝ)<1))
  have second := InputDegreeScale.secondBits.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2))
  filter_upwards [degree,second,geometry,childGrowth,eventually_gt_atTop (0:ℕ)] with N deg mb g growth np
  have dp := zero_lt_one.trans_le g.1
  have xp : 0<scale N := rpow_pos_of_pos dp _
  have x1 : 1≤scale N := one_le_rpow g.1 (by norm_num)
  have d : (mainDegree N:ℝ)≤scale N := ((div_lt_one xp).mp deg).le
  have lp := zero_lt_one.trans_le g.2.1
  have mb' := (div_lt_iff₀ lp).mp mb
  have l2 : (1/2:ℝ)≤log 2 := (by norm_num : (1/2:ℝ)≤0.6931471803).trans Real.log_two_gt_d9.le
  have hb := mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg N.size.size : (0:ℝ)≤N.size.size)
  have m : (N.size.size:ℝ)≤4*lam N := by linarith only [mb',hb]
  have t : (timeBits N:ℝ)≤4*H N := by
    have h := mul_le_mul d m (Nat.cast_nonneg _) xp.le
    change ((mainDegree N*N.size.size:ℕ):ℝ)≤4*(scale N*lam N)
    push_cast;linarith only [h]
  have hs : 1≤H N := by change 1≤scale N*lam N;simpa only [one_mul] using mul_le_mul x1 g.2.1 (by norm_num : (0:ℝ)≤1) xp.le
  have hw : H N≤work N := le_mul_of_one_le_left (zero_le_one.trans hs) x1
  have dt := mul_le_mul d t (Nat.cast_nonneg _) xp.le
  have top := topTime np
  have dd : (topBits N:ℝ)≤2*(mainDegree N:ℝ)*timeBits N := by exact_mod_cast top
  have tn : 1≤timeBits N := Nat.mul_pos ((by decide : 0<3).trans_le (ActualFieldDegree.rounding _).2.1)
    (Nat.size_pos.mpr (Nat.size_pos.mpr np))
  have ew := firstUpper N tn
  have hi2 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)) (Nat.cast_nonneg (firstBits N) : (0:ℝ)≤firstBits N)
  have lo2 := mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg (firstBits N) : (0:ℝ)≤firstBits N)
  have f1 : 1≤(firstBits N:ℝ) := by
    have b := (baseRange N tn).1
    have fb : (baseBits N:ℝ)≤firstBits N := by exact_mod_cast (le_max_left (baseBits N) _)
    have tw : (1:ℝ)≤timeBits N := by exact_mod_cast tn
    linarith only [b,fb,tw]
  change work N≤16*(firstBits N:ℝ)+9 at growth
  change (mainDegree N:ℝ)*timeBits N≤scale N*(4*H N) at dt
  change _≤(firstBits N:ℝ)*log 2 ∧ (firstBits N:ℝ)*log 2≤_
  dsimp only [work] at growth hw ⊢
  constructor <;> linarith only [ew,dd,dt,hi2,lo2,t,hs,hw,f1,growth]

theorem inputIndex : ∀ᶠ N : ℕ in atTop,∀x : ℕ,
    log (N:ℝ)/64≤log (x:ℝ) → log (x:ℝ)≤4*log (N:ℝ) →
    let u := index N x
    let Y := smoothLog N
    scale N≤4096*u ∧ u≤256*scale N ∧ u≤Y ∧ Y≤u^4 ∧ u*Y=log x := by
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  have logs := Dtop.eventually (TiltedLimits.polylog 2 1 (by norm_num : (0:ℝ)<1/3))
  filter_upwards [firstRange,geometry,grows.eventually_ge_atTop (64*4096^4:ℝ),logs] with N bounds g large room
  intro x lower upper u Y
  let d := scale N
  have dp : 0<d := rpow_pos_of_pos (zero_lt_one.trans_le g.1) _
  have lp := zero_lt_one.trans_le g.2.1
  have wp : 0<work N := by change 0<d*(d*lam N);positivity
  have yp : 0<Y := (div_pos wp (by norm_num : (0:ℝ)<64)).trans_le bounds.1
  have id := workIdentity N (zero_lt_one.trans_le g.1) lp
  change d*work N=log (N:ℝ) at id
  have eq : u*Y=log (x:ℝ) := div_mul_cancel₀ _ yp.ne'
  have uz : 0<u := pos_of_mul_pos_left (by rw [eq];exact (div_pos (by rw [←id];positivity) (by norm_num : (0:ℝ)<64)).trans_le lower) yp.le
  have lb : d≤4096*u := by
    apply le_of_mul_le_mul_right _ wp
    have paid := mul_le_mul_of_nonneg_left bounds.2 uz.le
    change u*Y≤u*(64*work N) at paid
    rw [←eq,←id] at lower
    linarith only [lower,paid]
  have ub : u≤256*d := by
    apply le_of_mul_le_mul_right _ wp
    have paid := mul_le_mul_of_nonneg_left bounds.1 uz.le
    change u*(work N/64)≤u*Y at paid
    rw [←eq,←id] at upper
    linarith only [upper,paid]
  have dl : L N≤TiltedPrimeBand.L (D N) := log_le_log (mul_pos (by norm_num) (zero_lt_one.trans_le g.1)) (by
    change 2*D N≤8*D N; linarith only [g.1])
  rw [pow_one] at room
  have lamSmall : lam N≤d := g.2.2.1.trans ((mul_le_mul_of_nonneg_left dl (by norm_num : (0:ℝ)≤2)).trans room)
  have dBig : (64:ℝ)*4096^4≤d := large
  have dlb := mul_le_mul_of_nonneg_left g.2.1 (sq_nonneg d)
  have dub := mul_le_mul_of_nonneg_left lamSmall (sq_nonneg d)
  have workEq : work N=d^2*lam N := by change d*(d*lam N)=_;ring
  have lowY := bounds.1
  have highY := bounds.2
  rw [workEq] at lowY highY
  have lowD : (16384:ℝ)≤d := by linarith only [dBig]
  have y1 : u≤Y := by
    have high := mul_le_mul_of_nonneg_right lowD dp.le
    change _≤Y at lowY
    linarith only [ub,high,dlb,lowY]
  have y2 : Y≤u^4 := by
    have h₀ := mul_le_mul_of_nonneg_right dBig (pow_nonneg dp.le 3)
    have h₁ := pow_le_pow_left₀ dp.le lb 4
    change Y≤_ at highY
    nlinarith only [highY,dub,h₀,h₁]
  exact ⟨lb,ub,y1,y2,eq⟩

theorem cutoffAtInput : ∀ᶠ N : ℕ in atTop,∀u : ℝ,
    scale N≤4096*u → u≤256*scale N →
    u^10≤(scoreCut N:ℝ) ∧ log (scoreCut N:ℝ)≤u^(2/5:ℝ) ∧
    (TiltedPrimeBand.L u)^2≤(sieveOrder N:ℝ) := by
  have hi := Dtop.eventually (TiltedLimits.powers (1001*(4096:ℝ)^(2/5:ℝ)) (13/100) (2/15) (by norm_num))
  have lo := Dtop.eventually (TiltedLimits.polylog 10 1 (by norm_num : (0:ℝ)<13/100))
  have small := Dtop.eventually (TiltedLimits.powers 1024 (1/3) 1 (by norm_num))
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  filter_upwards [hi,lo,small,geometry,grows.eventually_ge_atTop 4096] with N cap pay little geo big
  change 4096≤scale N at big
  intro u lower upper
  let d := D N
  let a := scale N
  have dp := zero_lt_one.trans_le geo.1
  have ap : 0<a := rpow_pos_of_pos dp _
  have up : 0<u := pos_of_mul_pos_right (ap.trans_le lower) (by norm_num : (0:ℝ)≤4096)
  have r1 : 1≤rate N := one_le_rpow geo.1 (by norm_num)
  have cutoff := RoundedScoreCutoffs.ceilLog (show 0≤1000*rate N by linarith only [r1])
  change 0<scoreCut N ∧ 1000*rate N≤log (scoreCut N:ℝ) ∧ _ at cutoff
  have zp : 0<(scoreCut N:ℝ) := Nat.cast_pos.mpr cutoff.1
  have lowerPower := rpow_le_rpow ap.le lower (by norm_num : (0:ℝ)≤2/5)
  change a^(2/5:ℝ)≤(4096*u)^(2/5:ℝ) at lowerPower
  have e : a^(2/5:ℝ)=d^(2/15:ℝ) := by
    dsimp only [a,scale,d];rw [←rpow_mul dp.le];norm_num
  rw [e,mul_rpow (by norm_num) up.le] at lowerPower
  have top : log (scoreCut N:ℝ)≤1001*rate N := by
    have b := cutoff.2.2
    change log (scoreCut N:ℝ)≤1000*rate N+log 2 at b
    linarith only [b,r1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have ub : log (scoreCut N:ℝ)≤u^(2/5:ℝ) := by
    apply top.trans
    apply le_of_mul_le_mul_left _ (rpow_pos_of_pos (by norm_num : (0:ℝ)<4096) (2/5:ℝ))
    change _≤d^(2/15:ℝ) at cap
    refine le_trans ?_ (cap.trans lowerPower)
    change 4096^(2/5:ℝ)*(1001*rate N)≤1001*4096^(2/5:ℝ)*rate N
    exact le_of_eq (by ring)
  rw [rpow_one] at little
  change 1024*a≤d at little
  have ucut : 8*u≤2*d := by linarith only [little,upper]
  have lu := log_le_log (mul_pos (by norm_num : (0:ℝ)<8) up) ucut
  change TiltedPrimeBand.L u≤L N at lu
  have lu0 : 0≤TiltedPrimeBand.L u := log_nonneg (by change 1≤8*u;linarith only [lower,big])
  have p := pow_le_pow_left₀ lu0 lu 2
  have eceil := Nat.le_ceil ((L N)^2)
  have lg : log u≤TiltedPrimeBand.L d := by
    apply log_le_log up
    linarith only [ucut,dp]
  have price := (mul_le_mul_of_nonneg_left lg (by norm_num : (0:ℝ)≤10)).trans (by simpa only [pow_one] using pay)
  change 10*log u≤rate N at price
  have lowerZ := (log_le_log_iff (pow_pos up 10) zp).mp (by rw [log_pow];push_cast;linarith only [price,cutoff.2.1,r1] :
    log (u^10)≤log (scoreCut N:ℝ))
  exact ⟨lowerZ,ub,p.trans eceil⟩

theorem logarithmBudget (C : ℝ) (cz : 0≤C) (k : ℕ) {r : ℝ} (rp : 0<r) :
    ∀ᶠ N : ℕ in atTop,C*(L N)^k≤(D N)^r := by
  filter_upwards [Dtop.eventually (TiltedLimits.polylog C k rp),geometry,Ltop.eventually_ge_atTop 1] with N h g ll
  have dp := zero_lt_one.trans_le g.1
  have l : L N≤TiltedPrimeBand.L (D N) := log_le_log (mul_pos (by norm_num) dp) (by
    change 2*D N≤8*D N;linarith only [dp])
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans ll) l k) cz).trans h

theorem scoreShifts : ∀ᶠ N : ℕ in atTop,
    (rate N)^2*(L N)^3≤smoothLog N ∧
    (sieveOrder N:ℝ)*log (scoreCut N:ℝ)≤smoothLog N ∧
    log (scoreCut N:ℝ)≤smoothLog N ∧ 64≤firstBits N := by
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  filter_upwards [logarithmBudget 1 (by norm_num) 3 (by norm_num : (0:ℝ)<11/150),
    logarithmBudget 2002 (by norm_num) 2 (by norm_num : (0:ℝ)<61/300),
    firstRange,geometry,Ltop.eventually_ge_atTop 1,grows.eventually_ge_atTop 128] with N sm big range g ll size
  let a := scale N
  have dp := zero_lt_one.trans_le g.1
  have la := g.2.1
  have ap : 0<a := rpow_pos_of_pos dp _
  have hi : 128≤a := size
  have base := mul_le_mul_of_nonneg_left la (sq_nonneg a)
  have id : work N=a^2*lam N := by change a*(a*lam N)=_;ring
  have m := range.1
  rw [id] at m
  have mult := mul_le_mul_of_nonneg_right hi ap.le
  have fit : a≤smoothLog N := by nlinarith only [mult,base,m,ap]
  have e0 : 64≤firstBits N := by
    have price := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2))
      (Nat.cast_nonneg (firstBits N) : (0:ℝ)≤firstBits N)
    exact_mod_cast (show (64:ℝ)≤firstBits N by change a≤(firstBits N:ℝ)*log 2 at fit;linarith only [fit,hi,price])
  have inv0 : 1≤rate N := one_le_rpow g.1 (by norm_num)
  have inv := RoundedScoreCutoffs.ceilLog (show 0≤1000*rate N by linarith only [inv0])
  have cost : log (scoreCut N:ℝ)≤1001*rate N := by
    have b := inv.2.2
    change log (scoreCut N:ℝ)≤1000*rate N+log 2 at b
    linarith only [b,inv0,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have order := Nat.ceil_lt_add_one (sq_nonneg (L N))
  change (sieveOrder N:ℝ)<_ at order
  have l2 := one_le_pow₀ (n := 2) ll
  have high : (sieveOrder N:ℝ)≤2*(L N)^2 := by linarith only [order,l2]
  have actual := mul_le_mul high cost (log_natCast_nonneg _) (mul_nonneg (by norm_num : (0:ℝ)≤2) (sq_nonneg _))
  have power := mul_le_mul_of_nonneg_right big (rpow_nonneg dp.le (13/100:ℝ))
  rw [←rpow_add dp,show (61/300:ℝ)+13/100=1/3 by norm_num] at power
  change _≤a at power
  have fit2 : (sieveOrder N:ℝ)*log (scoreCut N:ℝ)≤a := by
    apply actual.trans
    convert power using 1
    dsimp only [rate]
    ring
  have one : 1≤(sieveOrder N:ℝ) := l2.trans (Nat.le_ceil _)
  have line := mul_le_mul_of_nonneg_right one (log_natCast_nonneg (scoreCut N))
  have s := mul_le_mul_of_nonneg_right (by simpa using sm : (L N)^3≤(D N)^(11/150:ℝ))
    (rpow_nonneg dp.le (26/100:ℝ))
  rw [←rpow_add dp,show (11/150:ℝ)+26/100=1/3 by norm_num] at s
  have two : (rate N)^2=(D N)^(26/100:ℝ) := by
    rw [←rpow_natCast];dsimp only [rate];rw [←rpow_mul dp.le];norm_num
  rw [two,mul_comm ((D N)^(26/100:ℝ))]
  exact ⟨s.trans fit,fit2.trans fit,(by simpa only [one_mul] using line.trans (fit2.trans fit)),e0⟩

theorem reachableResidue (v : Sampler) {q : ℕ} [NeZero q] (t : ZMod q)
    (width : q≤v.σ) (cost : (q:ℝ)≤exp ((v.j:ℝ)^2)) : 1/(10*(q:ℝ))≤v.mean (hit t) := by
  have qr : 0<(q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have w : (q:ℝ)≤v.σ := by exact_mod_cast width
  have sp := qr.trans_le w
  have E1 : GaussianFibres.thetaError 1≤2/3 := by
    have b : exp (-Real.pi)≤1/4 := by
      rw [exp_neg,←one_div];exact one_div_le_one_div_of_le (by norm_num)
        (by linarith only [add_one_le_exp Real.pi,Real.pi_gt_three])
    unfold GaussianFibres.thetaError
    simp only [one_pow,mul_one];rw [←mul_div_assoc]
    apply (div_le_iff₀ (by linarith only [b])).mpr;linarith only [b]
  let e := GaussianFibres.thetaError ((v.σ:ℝ)/q)
  have ez : 0≤e := GaussianFibres.thetaErrorNonneg (div_pos sp qr)
  have e' : e≤2/3 := (GaussianFibres.thetaErrorAntitone (by norm_num : (0:ℝ)<1) ((one_le_div qr).mpr w)).trans E1
  have flat := (RootLikelihood.residueProbability (NeZero.pos q) t sp (show e<1 by linarith only [e'])).1
  have low : (1/5:ℝ)≤(q:ℝ)*SamplerTransfer.ideal v.σ (hit t) := by
    rw [idealHit];refine le_trans ?_ flat
    apply (le_div_iff₀ (show 0<1+e by linarith only [ez])).mpr
    linarith only [e']
  let f := fun xs : List (Option ℤ) => hit t xs.head?.join
  have h := FiniteGaussianCost.product v.j v.σ 1 v.large ((NeZero.pos q).trans_le width) (by have := v.large;omega)
    v.w v.M v.capacity v.volume v.positive v.rounded f (fun xs => isTest t xs.head?.join)
  change |v.mean (hit t)-SamplerTransfer.ideal v.σ (hit t)|≤exp (-((v.j:ℝ)^10)) at h
  have loss := FiniteGaussianRoot.price (by exact_mod_cast v.large : (64:ℝ)≤v.j) qr cost
  have j1 : (1:ℝ)≤v.j := by exact_mod_cast ((by decide : 1≤64).trans v.large)

  have ex : exp (-((v.j:ℝ)^9))≤1/3 := by
    have j3 : (3:ℝ)≤v.j := by exact_mod_cast ((by decide : 3≤64).trans v.large)
    have m := le_self_pow₀ j1 (by decide : 9≠0)
    rw [exp_neg,←one_div];apply one_div_le_one_div_of_le (by norm_num)
    linarith only [j3,m,add_one_le_exp ((v.j:ℝ)^9)]
  have qlo := mul_le_mul_of_nonneg_left (abs_le.mp h).1 qr.le
  apply (div_le_iff₀ (mul_pos (by norm_num) qr)).mpr
  linarith only [qlo,loss,ex,low]

/-- Two empty slopes suffice to avoid any one excluded rational slope. The
positive mass is for the genuine final scalar of the coefficient sampler. -/
theorem reachableEmpty (v : Sampler) {q : ℕ} [Fact q.Prime] (F C : Polynomial (ZMod q))
    {Q r : ZMod q} (Qp : Q≠0) (odd : (2:ZMod q)≠0) (width : q≤v.σ)
    (cost : (q:ℝ)≤exp ((v.j:ℝ)^2)) (V : ℕ) (small : V≤q) :
    ∃s : ZMod q, s≠r/Q ∧
      1/(10*(q:ℝ))≤v.mean (rootTest (F.eval s) (2*(Q*s-r)) (C.eval s)) ∧
      ∀a b : ℕ,0<a → a<b → b<V → (a:ZMod q)≠s*(b:ZMod q) := by
  have root (s : ZMod q) (ne : s≠r/Q) :
      1/(10*(q:ℝ))≤v.mean (rootTest (F.eval s) (2*(Q*s-r)) (C.eval s)) := by
    let step := 2*(Q*s-r)
    let base := F.eval s
    let extra := C.eval s
    have nz : step≠0 := mul_ne_zero odd (sub_ne_zero.mpr (fun a => ne ((eq_div_iff Qp).mpr (by rwa [mul_comm]))))
    let t := -(base+step*extra)/step
    have eq : rootTest base step extra=hit t := by
      funext x;cases x with
      | none => rfl
      | some z =>
        have iff' : base+step*(extra+(z:ZMod q))=0 ↔ (z:ZMod q)=t := by
          dsimp only [t];rw [eq_div_iff nz]
          constructor <;> intro a <;> linear_combination a
        simp only [rootTest,hit,iff']
    change _≤v.mean (rootTest base step extra)
    rw [eq];exact reachableResidue v t width cost
  by_cases excluded : (0:ZMod q)=r/Q
  · have ne : (1:ZMod q)≠r/Q := by rw [←excluded];exact one_ne_zero
    refine ⟨1,ne,root _ ne,?_⟩
    intro a b _ ab bv he
    rw [one_mul] at he
    have same := (ZMod.natCast_eq_natCast_iff _ _ _).mp he
    change a%q=b%q at same
    rw [Nat.mod_eq_of_lt ((ab.trans bv).trans_le small),Nat.mod_eq_of_lt (bv.trans_le small)] at same
    exact ab.ne same
  · refine ⟨0,excluded,root _ excluded,?_⟩
    intro a b ap ab bv he
    rw [zero_mul] at he
    exact (not_le.mpr ((ab.trans bv).trans_le small)) (Nat.le_of_dvd ap ((ZMod.natCast_eq_zero_iff _ _).mp he))

def meshCost (N : ℕ) := 1000*rate N+log (100*(mainDegree N:ℝ))+2*(D N)^(1/6:ℝ)*(lam N)^2

theorem meshRange : ∀ᶠ N : ℕ in atTop,∀(u r : ℝ),scale N≤4096*u → u≤256*scale N →
    exp (-(meshCost N))/4≤r → r≤2*exp (-(meshCost N)) →
    exp (-(TiltedLimits.eta u))≤r ∧ r≤1/u := by
  have charge := logarithmBudget (4096*1020) (by norm_num) 2 (by norm_num : (0:ℝ)<1/30)
  have short' := logarithmBudget 1 (by norm_num) 1 (by norm_num : (0:ℝ)<13/100)
  have small := Dtop.eventually (TiltedLimits.powers 1024 (1/3) 1 (by norm_num))
  have deg := (ActualFieldDegree.scale (by norm_num : 0<(83/100:ℝ))).1.eventually
    (gt_mem_nhds (by norm_num : (83/100:ℝ)<1))
  filter_upwards [charge,short',small,deg,geometry,Ltop.eventually_ge_atTop 100] with N money cheap ld deg g ll
  intro u r lo hi left right
  let a := scale N
  let d := D N
  let l := L N
  let b := d^(1/6:ℝ)
  have dp := zero_lt_one.trans_le g.1
  have ap : 0<a := rpow_pos_of_pos dp _
  have up : 0<u := pos_of_mul_pos_right (ap.trans_le lo) (by norm_num : (0:ℝ)≤4096)
  have l1 : 1≤l := by linarith only [ll]
  have lz := zero_le_one.trans l1
  have b1 : 1≤b := one_le_rpow g.1 (by norm_num)
  have bz := zero_le_one.trans b1
  have rateOne : 1≤rate N := one_le_rpow g.1 (by norm_num)
  have db : (mainDegree N:ℝ)≤a := ((div_lt_one ap).mp deg).le
  have d3 : (3:ℝ)≤mainDegree N := by exact_mod_cast (ActualFieldDegree.rounding _).2.1
  have dd : 0<(mainDegree N:ℝ) := by linarith only [d3]
  rw [rpow_one] at ld
  change 1024*a≤d at ld
  have lb : log (100*(mainDegree N:ℝ))≤l := log_le_log (mul_pos (by norm_num) dd)
    (by change 100*(mainDegree N:ℝ)≤2*d;linarith only [db,ld,ap])
  have posL : 0≤log (100*(mainDegree N:ℝ)) := log_nonneg (by linarith only [d3])
  have base := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) bz) (sq_nonneg (lam N))
  have minimum : 1000*rate N≤meshCost N := by change _≤1000*rate N+_+2*b*(lam N)^2;linarith only [base,posL]
  have gU : log (2*u)≤l := log_le_log (mul_pos (by norm_num) up) (by
    change 2*u≤2*d;linarith only [hi,ld,ap])
  rw [one_mul,pow_one] at cheap
  have price : log (2*u)≤meshCost N := gU.trans (cheap.trans (by change (rate N)≤_;linarith only [minimum,rateOne]))
  have rtop : r≤1/u := by
    refine right.trans ((le_div_iff₀ up).mpr ?_)
    have h := exp_le_exp.mpr price
    rw [exp_log (mul_pos (by norm_num) up)] at h
    rw [exp_neg,←div_eq_mul_inv,div_mul_eq_mul_div,div_le_one (exp_pos _)]
    exact h
  have powc := mul_le_mul_of_nonneg_right money bz
  change 4096*1020*l^2*b≤d^(1/30:ℝ)*d^(1/6:ℝ) at powc
  rw [←rpow_add dp,show (1/30:ℝ)+1/6=1/5 by norm_num] at powc
  have scale' := rpow_le_rpow ap.le lo (by norm_num : (0:ℝ)≤3/5)
  change a^(3/5:ℝ)≤(4096*u)^(3/5:ℝ) at scale'
  have eq : a^(3/5:ℝ)=d^(1/5:ℝ) := by dsimp only [a,scale,d];rw [←rpow_mul dp.le];norm_num
  have c4096 := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤4096) (by norm_num : (3/5:ℝ)≤1)
  rw [rpow_one] at c4096
  rw [eq,mul_rpow (by norm_num) up.le] at scale'
  have cg := powc.trans (scale'.trans (mul_le_mul_of_nonneg_right c4096 (rpow_nonneg up.le (3/5:ℝ))))
  have budget : 1020*l^2*b≤TiltedLimits.eta u := by
    change _≤u^(3/5:ℝ);linarith only [cg]
  have lq := pow_le_pow_left₀ (zero_le_one.trans g.2.1) g.2.2.1 2
  have lamBound := mul_le_mul_of_nonneg_left lq bz
  have rb : rate N≤b := rpow_le_rpow_of_exponent_le g.1 (by norm_num)
  have Lb := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) l1) bz
  have Lb' := mul_le_mul_of_nonneg_left b1 (sq_nonneg l)
  have lm := le_self_pow₀ l1 (by decide : 2≠0)
  have cut : meshCost N+log 4≤TiltedLimits.eta u := by
    change 1000*rate N+log (100*(mainDegree N:ℝ))+2*b*(lam N)^2+log 4≤_
    change b*(lam N)^2≤b*(2*l)^2 at lamBound
    nlinarith only [budget,lamBound,rb,lb,Lb,Lb',lm,ll,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  refine ⟨(le_trans ?_ left),rtop⟩
  rw [←exp_log (by norm_num : (0:ℝ)<4),←exp_sub,exp_le_exp]
  linarith only [cut]

theorem childBelowOctave : ∀ᶠ N : ℕ in atTop,∀q : InOctave (childY N),childV N≤q.val := by
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  have deg := (ActualFieldDegree.scale (by norm_num : 0<(83/100:ℝ))).1.eventually
    (gt_mem_nhds (by norm_num : (83/100:ℝ)<1))
  have mb := InputDegreeScale.secondBits.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2))
  filter_upwards [firstRange,geometry,grows.eventually_ge_atTop 4096,deg,mb,eventually_gt_atTop (0:ℕ)] with N range g big dlim blim np
  intro q
  have dp := zero_lt_one.trans_le g.1
  have ap : 0<scale N := rpow_pos_of_pos dp _
  have d : (mainDegree N:ℝ)≤scale N := ((div_lt_one ap).mp dlim).le
  have b := (div_lt_iff₀ (zero_lt_one.trans_le g.2.1)).mp blim
  have l2 : (1/2:ℝ)≤log 2 := (by norm_num : (1/2:ℝ)≤0.6931471803).trans Real.log_two_gt_d9.le
  have m := mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg N.size.size : (0:ℝ)≤N.size.size)
  have t := mul_le_mul d (show (N.size.size:ℝ)≤4*lam N by linarith only [b,m]) (Nat.cast_nonneg _) ap.le
  change (mainDegree N:ℝ)*N.size.size≤scale N*(4*lam N) at t
  have tn : 1≤timeBits N := Nat.mul_pos ((by decide : 0<3).trans_le (ActualFieldDegree.rounding _).2.1)
    (Nat.size_pos.mpr (Nat.size_pos.mpr np))
  have ba := (baseRange N tn).2
  change (baseBits N:ℝ)≤3*((mainDegree N*N.size.size:ℕ):ℝ) at ba
  push_cast at ba
  have base : (baseBits N:ℝ)≤12*H N := by change _≤12*(scale N*lam N);linarith only [t,ba]
  have hz : 0≤H N := mul_nonneg ap.le (zero_le_one.trans g.2.1)
  have mult := mul_le_mul_of_nonneg_right (show 4096≤scale N from big) hz
  have width := range.1
  have less := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)) (Nat.cast_nonneg (firstBits N) : (0:ℝ)≤firstBits N)
  change scale N*H N/64≤(firstBits N:ℝ)*log 2 at width
  have four : 4*baseBits N≤firstBits N := by exact_mod_cast (show (4:ℝ)*baseBits N≤firstBits N by linarith only [mult,base,width,less,hz])
  have fb : 0<baseBits N := by
    have p := (baseRange N tn).1
    have tt : (1:ℝ)≤timeBits N := by exact_mod_cast tn
    exact Nat.cast_pos.mp (by linarith only [p,tt] : (0:ℝ)<baseBits N)
  have power : boxBits (firstBits N) (baseBits N)+1≤firstBits N := by unfold boxBits;omega
  have before : 2*childV N≤childY N := by
    change 2*2^boxBits (firstBits N) (baseBits N)≤2^firstBits N
    rw [←pow_succ'];exact Nat.pow_le_pow_right (by decide) power
  have qlo := (mem_Ioc.mp (mem_filter.mp q.property).1).1
  omega

theorem possibleEmptyChild : ∀ᶠ N : ℕ in atTop,∀q : InOctave (childY N),∀(v : Sampler)
    (F C : Polynomial (ZMod q.val)) (Q r : ZMod q.val), Q≠0 → (2:ZMod q.val)≠0 →
    q.val≤v.σ → (q.val:ℝ)≤exp ((v.j:ℝ)^2) →
    ∃s : ZMod q.val,s≠r/Q ∧
      1/(10*(q.val:ℝ))≤v.mean (rootTest (F.eval s) (2*(Q*s-r)) (C.eval s)) ∧
      ∀a b : ℕ,0<a → a<b → b<childV N → (a:ZMod q.val)≠s*(b:ZMod q.val) := by
  filter_upwards [childBelowOctave] with N h
  intro q v F C Q r qp odd width cost
  exact reachableEmpty v F C qp odd width cost _ (h q)

theorem unitSize : ∀ᶠ N : ℕ in atTop,∀(u : ℝ) (h : ℕ),scale N≤4096*u → 0<h → h≤N → (h.size:ℝ)≤u^4 := by
  filter_upwards [logarithmBudget (16*4096^4) (by norm_num) 1 (by norm_num : (0:ℝ)<1/3),
    geometry,InputDegreeScale.logTop.eventually_ge_atTop 1] with N pay g nl
  intro u h lo hp hn
  let a := scale N
  have dp := zero_lt_one.trans_le g.1
  have ap : 0<a := rpow_pos_of_pos dp _
  have price := mul_le_mul_of_nonneg_left g.2.2.1 (by norm_num : (0:ℝ)≤8*4096^4)
  rw [pow_one] at pay
  change 16*4096^4*L N≤a at pay
  have lamBound : 8*4096^4*lam N≤a := by linarith only [pay,price]
  have lc := mul_le_mul_of_nonneg_right lamBound (pow_nonneg ap.le 3)
  have size := IntegerInputScales.logSize hp
  have logh := log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr hn)
  have ln := workIdentity N dp (zero_lt_one.trans_le g.2.1)
  change a*(a*(a*lam N))=log (N:ℝ) at ln
  have hi := pow_le_pow_left₀ ap.le lo 4
  change a^4≤(4096*u)^4 at hi
  have hln : (h.size:ℝ)≤3*log (N:ℝ) := by linarith only [size,logh,nl]
  have cap : 8*4096^4*log (N:ℝ)≤a^4 := by rw [←ln];nlinarith only [lc]
  nlinarith only [hi,cap,hln,nl]

/-- The numerator on each small-score unit cell of the fifth source. Every
sieve and saddle parameter is determined by the input and the integer endpoints. -/
theorem fifthNumerator (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,∀x len h s : ℕ,
    0<x → 0<h → h≤N → log (N:ℝ)/64≤log (x:ℝ) → log (x:ℝ)≤4*log (N:ℝ) →
    let r := (len:ℝ)/(x:ℝ)
    exp (-(meshCost N))/4≤r → r≤2*exp (-(meshCost N)) →
    let z := scoreCut N
    let Q := DeterminantExceptions.modulus z h
    s∣Q → log (s:ℝ)≤smoothLog N →
    let y := childY N
    let β := SmoothRatios.saddle (firstBits N) (log (x:ℝ))
    let M := r*SmoothRatios.Ψ y x*(s:ℝ)^(-β)*SmoothSieveTransfer.signed (SmoothPatternCounts.forbidden y h Q s) β
    |((SmoothPatternCounts.numerator y x len h Q s).card:ℝ)-M|≤M*(index N x)^(-(1/10):ℝ) := by
  obtain ⟨u₀,win⟩ := eventually_atTop.1 (patternFromRH rh)
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  filter_upwards [grows.eventually_ge_atTop (4096*(max u₀ 100)),inputIndex,cutoffAtInput,scoreShifts,meshRange,unitSize,geometry]
    with N big ix sieve shifts mesh unit g
  intro x len h s xp hp hn xl xh r l0 l1 z Q sq sc y β M
  let u := index N x
  let Y := smoothLog N
  obtain ⟨low,high,uy,yu,eq⟩ := ix x xl xh
  have u0 : u₀≤u ∧ 100≤u := by
    change 4096*(max u₀ 100)≤scale N at big
    constructor <;> linarith only [big,low,le_max_left u₀ 100,le_max_right u₀ 100]
  obtain ⟨zl,zh,order⟩ := sieve u low high
  obtain ⟨r0,r1⟩ := mesh u r low high l0 l1
  have size := unit u h low hp hn
  have zylog : log (z:ℝ)≤Y := shifts.2.2.1
  have yeq : log (y:ℝ)=Y := by
    change log ((2^firstBits N:ℕ):ℝ)=(firstBits N:ℝ)*log 2
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
  have ypositive : 0<(y:ℝ) := Nat.cast_pos.mpr (pow_pos (by decide : (0:ℕ)<2) _)
  have rp : 0≤rate N := rpow_nonneg (zero_le_one.trans g.1) _
  have zp : 0<(z:ℝ) := Nat.cast_pos.mpr (RoundedScoreCutoffs.ceilLog (mul_nonneg (by norm_num) rp)).1
  have zy : z≤y := Nat.cast_le.mp ((log_le_log_iff zp ypositive).mp (zylog.trans_eq yeq.symm))
  have qp := DeterminantExceptions.modulusPos z h
  have sp := Nat.pos_of_dvd_of_pos sq qp
  have powZ : z^sieveOrder N≤y := by
    apply (Nat.cast_le (α:=ℝ)).mp
    apply (log_le_log_iff (Nat.cast_pos.mpr (pow_pos (Nat.cast_pos.mp zp) _)) ypositive).mp
    rw [Nat.cast_pow,log_pow,yeq];exact shifts.2.1
  have up : 0<u := by linarith only [u0.2]
  have l2 : 2≤TiltedPrimeBand.L u := by
    have lg := log_le_log (by norm_num : (0:ℝ)<2^4) (by linarith only [u0.2] : (2:ℝ)^4≤8*u)
    rw [log_pow] at lg
    have half : (1/2:ℝ)≤log 2 := (by norm_num : (1/2:ℝ)≤0.6931471803).trans Real.log_two_gt_d9.le
    change 2≤log (8*u)
    push_cast at lg
    linarith only [lg,half]
  have l5 := le_self_pow₀ (by linarith only [l2] : (1:ℝ)≤TiltedPrimeBand.L u) (by decide : 5≠0)
  have y0 := up.le.trans uy
  have money := mul_le_mul_of_nonneg_left (l2.trans l5) y0
  have sum : log ((s:ℝ)*(max (z^(sieveOrder N)) y:ℕ))≤log (y:ℝ)*(TiltedPrimeBand.L u)^5 := by
    rw [max_eq_right powZ,log_mul (Nat.cast_ne_zero.mpr sp.ne') ypositive.ne',yeq]
    linarith only [sc,money]
  have result := win u u0.1 (firstBits N) x len h Q s z (sieveOrder N) shifts.2.2.2 xp hp qp sq
    (Nat.Coprime.coprime_dvd_right sq (DeterminantExceptions.modulusCoprime z h)).symm
    (DeterminantExceptions.modulusSmooth z h) zy (by change u*log (y:ℝ)=_; rwa [yeq]) (by change u≤log (y:ℝ); rwa [yeq]) (by change log (y:ℝ)≤_; rwa [yeq])
    r0 r1 (by simpa only [y,childY,Nat.cast_mul] using sum) zl zh size order
  exact result

/-- Every small score in the fifth source fits the rounded denominator reserve. -/
theorem retainedSmall (ρ : ℝ) (ρ0 : 0≤ρ) : ∀ᶠ N : ℕ in atTop,∀s : ℕ,0<s →
    log (s:ℝ)≤(rate N)^2*(L N)^3 → s≤ShortScoreDenominator.U N ρ := by
  filter_upwards [logarithmBudget 1 (by norm_num) 3 (by norm_num : (0:ℝ)<61/300),geometry] with N cost g
  intro s sp small
  have dp := zero_lt_one.trans_le g.1
  have rp : 0<rate N := rpow_pos_of_pos dp _
  have hp := (rpow_pos_of_pos dp (1/3:ℝ))
  have h0 : 0≤H N := mul_nonneg hp.le (zero_le_one.trans g.2.1)
  rw [one_mul] at cost
  have m := mul_le_mul_of_nonneg_left cost rp.le
  change rate N*(L N)^3≤(D N)^(13/100:ℝ)*(D N)^(61/300:ℝ) at m
  rw [←rpow_add dp,show (13/100:ℝ)+61/300=1/3 by norm_num] at m
  have Hge := le_mul_of_one_le_right hp.le g.2.1
  have zc := RoundedScoreCutoffs.ceilLog (mul_nonneg (by norm_num : (0:ℝ)≤1000) rp.le)
  have zp : 0<(scoreCut N:ℝ) := Nat.cast_pos.mpr zc.1
  have lz : rate N≤log (2*(scoreCut N:ℝ)) := by
    have bound := log_le_log zp (show (scoreCut N:ℝ)≤2*(scoreCut N:ℝ) by linarith only [zp])
    have bottom : 1000*rate N≤log (scoreCut N:ℝ) := zc.2.1
    linarith only [bottom,bound,rp]
  have hfund : H N≤(4*ρ+100)*(H N+rate N) := by nlinarith only [mul_nonneg ρ0 (add_nonneg h0 rp.le),h0,rp.le]
  have ud : (rate N)^2*(L N)^3≤ShortScoreDenominator.logU N ρ := by
    change _≤(4*ρ+100)*(H N+rate N)*log (2*(scoreCut N:ℝ))
    calc
      _ = (rate N*(L N)^3)*rate N := by ring
      _ ≤ H N*rate N := mul_le_mul_of_nonneg_right (m.trans Hge) rp.le
      _ ≤ _ := mul_le_mul hfund lz rp.le (h0.trans hfund)
  have un : 0≤ShortScoreDenominator.logU N ρ := by
    exact (mul_nonneg (sq_nonneg _) (pow_nonneg (log_nonneg (by change (1:ℝ)≤2*D N; linarith only [g.1])) 3)).trans ud
  have round := RoundedScoreCutoffs.ceilLog un
  exact (Nat.cast_le (α:=ℝ)).mp ((log_le_log_iff (Nat.cast_pos.mpr sp) (Nat.cast_pos.mpr round.1)).mp
    (small.trans (ud.trans round.2.1)))

/-- On the first descent from the fifth source even the largest retained
score has negligible saddle tilt. The multiplier may be arbitrarily large. -/
theorem fullScoreBudget (ρ A : ℝ) (ρ0 : 0≤ρ) (ap : 1≤A) : ∀ᶠ N : ℕ in atTop,
    A*L N*(log (ShortScoreDenominator.U N ρ:ℝ)+4)≤smoothLog N := by
  let C := 65*A*(2004*(4*ρ+100)+5)
  have a0 := zero_le_one.trans ap
  have c0 : 0≤C := by dsimp [C];positivity
  filter_upwards [logarithmBudget C c0 1 (by norm_num : (0:ℝ)<61/300),firstRange,
    geometry,Ltop.eventually_ge_atTop 1] with N cash range g ll
  let R := rate N
  let Hn := H N
  have dp := zero_lt_one.trans_le g.1
  have r1 : 1≤R := one_le_rpow g.1 (by norm_num)
  have rz := zero_le_one.trans r1
  have a1 : 1≤scale N := one_le_rpow g.1 (by norm_num)
  have ha : scale N≤Hn := le_mul_of_one_le_right (zero_le_one.trans a1) g.2.1
  have rh : R≤Hn := (rpow_le_rpow_of_exponent_le g.1 (by norm_num : (13/100:ℝ)≤1/3)).trans ha
  have h1 := a1.trans ha
  have hr : 1≤Hn*R := h1.trans (le_mul_of_one_le_right (zero_le_one.trans h1) r1)
  have z := RoundedScoreCutoffs.ceilLog (show 0≤1000*R by positivity)
  have v0 : 0<(scoreCut N:ℝ) := Nat.cast_pos.mpr z.1
  have ll2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have zhi : log (2*(scoreCut N:ℝ))≤1002*R := by
    rw [log_mul (by norm_num) v0.ne']
    have h : log (scoreCut N:ℝ)≤1000*R+log 2 := z.2.2
    linarith only [h,ll2,r1]
  have zlo : 0≤log (2*(scoreCut N:ℝ)) := log_nonneg (by
    have le : 1≤(scoreCut N:ℝ) := by exact_mod_cast z.1
    linarith only [le])
  have nn : 0≤4*ρ+100 := by linarith only [ρ0]
  have h0 := zero_le_one.trans h1
  have top := mul_le_mul (mul_le_mul_of_nonneg_left (show Hn+R≤2*Hn by linarith only [rh]) nn)
    zhi zlo (mul_nonneg nn (by linarith only [h0]))
  have logUz : 0≤ShortScoreDenominator.logU N ρ := mul_nonneg (mul_nonneg nn (add_nonneg h0 rz)) zlo
  have up := (RoundedScoreCutoffs.ceilLog logUz).2.2
  have uhi : log (ShortScoreDenominator.U N ρ:ℝ)+4≤(2004*(4*ρ+100)+5)*(Hn*R) := by
    change log (ShortScoreDenominator.U N ρ:ℝ)≤(4*ρ+100)*(Hn+R)*log (2*(scoreCut N:ℝ))+log 2 at up
    nlinarith only [up,top,hr,ll2]
  have lh := zero_le_one.trans ll
  have raw := mul_le_mul_of_nonneg_right cash rz
  rw [pow_one] at raw
  change C*L N*R≤(D N)^(61/300:ℝ)*(D N)^(13/100:ℝ) at raw
  rw [←rpow_add dp,show (61/300:ℝ)+13/100=1/3 by norm_num] at raw
  have m := mul_le_mul_of_nonneg_right raw h0
  have left := mul_le_mul_of_nonneg_left uhi (mul_nonneg a0 lh)
  have cost : 64*A*(2004*(4*ρ+100)+5)≤C := by dsimp [C];nlinarith only [mul_nonneg a0 (show 0≤2004*(4*ρ+100)+5 by linarith only [ρ0])]
  have extra := mul_le_mul_of_nonneg_right cost (mul_nonneg lh (mul_nonneg rz h0))
  change C*L N*R*Hn≤work N at m
  nlinarith only [m,left,extra,range.1]

/-- Conditional ordinary success on the actual gcd-score fibre. This divides
the checked fifth-window numerator by the independently counted denominator. -/
theorem fifthConditional (rh : RiemannHypothesis) (ρ c : ℝ) (ρ0 : 0≤ρ) (cp : 0<c) :
    ∀ᶠ N : ℕ in atTop,∀ x len h s : ℕ,0<x → 0<h → h≤N →
    log (N:ℝ)/64≤log (x:ℝ) → log (x:ℝ)≤4*log (N:ℝ) →
    c*ShortScoreDenominator.W N≤log ((len:ℝ)/h) →
    let r := (len:ℝ)/(x:ℝ)
    exp (-(meshCost N))/4≤r → r≤2*exp (-(meshCost N)) →
    let Q := DeterminantExceptions.modulus (scoreCut N) h
    s∣Q → s≤ShortScoreDenominator.U N ρ →
    let y := childY N
    let β := SmoothRatios.saddle (firstBits N) (log (x:ℝ))
    let M := SaddleFormula.shape (SmoothRatios.Ψ y x/x) β h y Q s
    let p := ContentProjection.mean (ContentProjection.cell x len h) (fun n => n.gcd Q) (ScalarPopulations.ordinary y) s
    |p-M|≤2*((index N x)^(-(1/10):ℝ)+3*exp (-(ShortScoreDenominator.κ N ρ+H N))/16)*M := by
  filter_upwards [fifthNumerator rh,ShortScoreDenominator.unitCell ρ c ρ0 cp,fullScoreBudget ρ 1 ρ0 le_rfl,geometry,inputIndex,Ltop.eventually_ge_atTop 1]
    with N num den cut g ix ll
  intro x len h s xp hp hn xl xh width r l0 l1 Q sq small y β M p
  let A : ℝ := (SmoothPatternCounts.numerator y x len h Q s).card
  let C : ℝ := ((ContentProjection.cell x len h).filter (fun n => n.gcd Q=s)).card
  let mass := ((h.totient:ℝ)*len/h)*UnitCellPattern.probability Q s
  let η := 3*exp (-(ShortScoreDenominator.κ N ρ+H N))/16
  let ε := (index N x)^(-(1/10):ℝ)
  have dp := zero_lt_one.trans_le g.1
  have rr : 0<r := (div_pos (exp_pos _) (by norm_num : (0:ℝ)<4)).trans_le l0
  have lp : 0<len := by
    by_contra! bad
    have zero : len=0 := by omega
    simp [r,zero] at rr
  have qp := DeterminantExceptions.modulusPos (scoreCut N) h
  have sp := Nat.pos_of_dvd_of_pos sq qp
  have d : |C-mass|≤mass*η := den x len h s hp lp width sq small
  have lu := log_natCast_nonneg (ShortScoreDenominator.U N ρ)
  have sc := log_le_log (Nat.cast_pos.mpr sp : 0<(s:ℝ)) (Nat.cast_le.mpr small)
  have cash := mul_le_mul_of_nonneg_right ll (show 0≤log (ShortScoreDenominator.U N ρ:ℝ)+4 by linarith only [lu])
  have shift : log (s:ℝ)≤smoothLog N := by linarith only [cut,cash,sc]
  have unity := num x len h s xp hp hn xl xh l0 l1 sq shift
  have iden : r*SmoothRatios.Ψ y x*(s:ℝ)^(-β)*SmoothSieveTransfer.signed (SmoothPatternCounts.forbidden y h Q s) β=mass*M := by
    rw [←SaddleFormula.factorShape _ _ h y Q s len hp qp sq (DeterminantExceptions.modulusCoprime _ _)]
    dsimp only [r]
    ring
  change |A-_|≤_*ε at unity
  rw [iden] at unity
  have ep : 0<ε := by
    have a : 0<scale N := rpow_pos_of_pos dp _
    have b := (ix x xl xh).1
    exact rpow_pos_of_pos (pos_of_mul_pos_right (a.trans_le b) (by norm_num : (0:ℝ)≤4096)) _
  have hs : 0<(s:ℝ) := Nat.cast_pos.mpr sp
  have dens := PatternFrequency.densityPositive (Q/s).primeFactors fun _ hx => Nat.prime_of_mem_primeFactors hx
  have mp : 0<mass := mul_pos
    (div_pos (mul_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hp)) (Nat.cast_pos.mpr lp)) (Nat.cast_pos.mpr hp))
    (mul_pos (div_pos zero_lt_one hs) dens)
  have mz : 0≤M := nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans unity) ep) mp
  have h0 := mul_nonneg (rpow_nonneg dp.le (1/3:ℝ)) (zero_le_one.trans g.2.1)
  have k0 : 0≤ShortScoreDenominator.κ N ρ := add_nonneg (mul_nonneg (mul_nonneg (by norm_num) ρ0) h0)
    (mul_nonneg (by norm_num) (rpow_nonneg dp.le _))
  have eh : exp (-(ShortScoreDenominator.κ N ρ+H N))≤1 := exp_le_one_iff.mpr (neg_nonpos.mpr (add_nonneg k0 h0))
  have ez : 0≤η := by dsimp [η];positivity
  have half : η≤1/2 := by dsimp only [η];linarith only [eh]
  rw [show p=A/C from SaddleFormula.conditionalMean y x len h Q s]
  exact SaddleFormula.quotientError A C mass M ε η mp mz ep.le ez half unity d

theorem unitScoreShape {y h z Q s : ℕ} (hp : 0<h) (zp : 0<z) (zy : z≤y)
    (qp : 0<Q) (qs : SmoothIntervals.smooth z Q) (sq : s∣Q)
    {β ρ u b : ℝ} (rp : 0<ρ) (bb : 3/4≤β) (bo : β≤1)
    (u1 : 1≤u) (zl : u^10≤(z:ℝ)) (bits : (h.size:ℝ)≤u^4)
    (ub : 1/u≤b) (bs : b≤1/16) (tilt : (1-β)*(log (s:ℝ)+log (z:ℝ)+4)≤b) :
    |SaddleFormula.shape ρ β h y Q s/ρ-1|≤12*b := by
  have up := zero_lt_one.trans_le u1
  have bz := (div_pos zero_lt_one up).le.trans ub
  have bp : 0<β := by linarith only [bb]
  have gz := sub_nonneg.mpr bo
  have ls := log_natCast_nonneg s
  have lz := log_natCast_nonneg z
  have l4 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  have st : (1-β)*log (s:ℝ)≤b := (mul_le_mul_of_nonneg_left (by linarith only [lz]) gz).trans tilt
  have zt : (1-β)*(log (z:ℝ)+log 4)≤b := (mul_le_mul_of_nonneg_left (by linarith only [ls,l4]) gz).trans tilt
  have cut : (1-β)*log (z:ℝ)≤1 := by
    have e := mul_nonneg gz (log_nonneg (by norm_num : (1:ℝ)≤4))
    linarith only [zt,bs,e,mul_add (1-β) (log (z:ℝ)) (log 4)]
  have t1 := ScaleUnitSieve.tail u1 zl bits (show -β≤ -(1/2:ℝ) by linarith only [bb])
  have t2 := ScaleUnitSieve.tail u1 zl bits (show (-1:ℝ)≤ -(1/2:ℝ) by norm_num)
  rw [rpow_neg_one,←one_div] at t1
  simp only [rpow_neg_one,←div_eq_mul_inv,←one_div] at t2
  have hTail : (h.size:ℝ)/(z:ℝ)≤b := by simpa only [div_eq_mul_inv,one_mul] using t2.trans ub
  have unit := PhysicalUnitCorrection.relative h y z hp zp zy rp bp bo cut (by linarith only [hTail,bs])
  let A := SaddleFormula.corrected ρ β h y/ρ
  let B := (s:ℝ)^(1-β)
  let P := SmoothSieveTransfer.signed (Q/s).primeFactors β/ProgressionSieve.density (Q/s).primeFactors
  have aa : |A-1|≤7*b := unit.trans (by linarith only [zt,t1.trans ub,hTail])
  obtain ⟨al,ah⟩ := abs_le.mp aa
  have a0 : 0≤A := by linarith only [al,bs]
  have sp : 0<s := Nat.pos_of_dvd_of_pos sq qp
  have sr : 0<(s:ℝ) := Nat.cast_pos.mpr sp
  have sg := mul_nonneg gz ls
  have br : B=exp ((1-β)*log (s:ℝ)) := by rw [show B=(s:ℝ)^(1-β) from rfl,rpow_def_of_pos sr,mul_comm]
  have b1 : 1≤B := by rw [br];exact one_le_exp sg
  have bh : B≤1+2*b := by
    have e := (le_abs_self (exp ((1-β)*log (s:ℝ))-1)).trans
      (abs_exp_sub_one_le ((abs_of_nonneg sg).le.trans (st.trans (by linarith only [bs]))))
    rw [abs_of_nonneg sg,←br] at e
    linarith only [e,st]
  have sub : (Q/s).primeFactors⊆(z+1).primesBelow := by
    intro p ph
    have d := (Nat.dvd_of_mem_primeFactors ph).trans (Nat.div_dvd_of_dvd sq)
    exact Nat.mem_primesBelow.mpr ⟨((Nat.mem_smoothNumbers'.mp qs) p (Nat.prime_of_mem_primeFactors ph) d),Nat.prime_of_mem_primeFactors ph⟩
  obtain ⟨ph,pl⟩ := SaddleEulerCorrection.correction z zp _ sub bp bo cut
  change P≤1 at ph
  have loss : 1-P≤4*b := pl.trans (by linarith only [zt])
  have pp : 0≤P := by linarith only [loss,bs]
  have prodUpper := mul_le_mul (show A≤1+7*b by linarith only [ah]) bh (zero_le_one.trans b1) (by linarith only [bz] : 0≤1+7*b)
  have smax := mul_le_of_le_one_right (mul_nonneg a0 (zero_le_one.trans b1)) ph
  have prodLower := mul_le_mul (show 1-7*b≤A by linarith only [al]) (show 1-4*b≤P by linarith only [loss])
    (by linarith only [bs]) a0
  have smin := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right a0 b1) pp
  have e2 := mul_le_mul_of_nonneg_right bs bz
  have id : SaddleFormula.shape ρ β h y Q s/ρ=A*B*P := by dsimp only [SaddleFormula.shape,A,B,P];ring
  rw [id,abs_le]
  constructor <;> nlinarith only [prodUpper,prodLower,smin,smax,e2,sq_nonneg b]

theorem retainedTilt (ρ b : ℝ) (ρ0 : 0≤ρ) (bp : 0<b) (b1 : b≤1) : ∀ᶠ N : ℕ in atTop,
    ∀x s : ℕ,log (N:ℝ)/64≤log (x:ℝ) → log (x:ℝ)≤4*log (N:ℝ) → 0<s → s≤ShortScoreDenominator.U N ρ →
    let β := SmoothRatios.saddle (firstBits N) (log (x:ℝ))
    3/4≤β ∧ β≤1 ∧ 1/(index N x)≤b ∧
      (1-β)*(log (s:ℝ)+log (scoreCut N:ℝ)+4)≤b := by
  obtain ⟨u₀,pars⟩ := eventually_atTop.mp TiltedPhysicalBand.parameters
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  have short' := Dtop.eventually (TiltedLimits.powers 4096 (1/3) 1 (by norm_num))
  have A1 : 1≤64/b := (le_div_iff₀ bp).mpr (by linarith only [b1])
  filter_upwards [inputIndex,scoreShifts,fullScoreBudget ρ (64/b) ρ0 A1,geometry,
    grows.eventually_ge_atTop (4096*max u₀ (2/b)),short'] with N ix shifts price g huge room
  intro x s xl xh sp kept β
  let u := index N x
  let Y := smoothLog N
  obtain ⟨low,high,uy,yu,eq⟩ := ix x xl xh
  change 4096*max u₀ (2/b)≤scale N at huge
  have b2 := le_max_right u₀ (2/b)
  have u0 : u₀≤u := by linarith only [huge,low,le_max_left u₀ (2/b)]
  obtain ⟨ul,_l1,slow⟩ := pars u u0
  have up : 0<u := by linarith only [ul]
  have yp : 0<Y := up.trans_le uy
  have bu : 1/u≤b := (div_le_iff₀ up).mpr (by
    have a : 2/b≤u := by linarith only [huge,low,b2]
    have m := (div_le_iff₀ bp).mp a
    linarith only [m,mul_comm u b])
  have ylog : log (((2^firstBits N:ℕ):ℝ))=Y := by
    change log (((2^firstBits N:ℕ):ℝ))=(firstBits N:ℝ)*log 2
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
  have data := TiltedPhysicalPrefix.saddleAt (firstBits N) shifts.2.2.2 ul slow (ylog ▸ uy)
  change 3/4≤SmoothRatios.saddle _ (u*log (((2^firstBits N:ℕ):ℝ))) ∧ _ at data
  rw [ylog,eq] at data
  obtain ⟨bb,bo,field⟩ := data
  change 3/4≤β at bb
  change β≤1 at bo
  have sadd : DyadicSaddle.pressure (2^firstBits N) β=u*log (((2^firstBits N:ℕ):ℝ)) := by rw [ylog,eq];exact field
  have lim := (DyadicSaddle.steep (firstBits N) shifts.2.2.2 u β ul (by linarith only [bb]) bo sadd).1
  rw [ylog] at lim
  rw [rpow_one] at room
  change 4096*scale N≤D N at room
  change u≤256*scale N at high
  have sell : log (8*u)≤L N := log_le_log (mul_pos (by norm_num) up) (by change 8*u≤2*D N;linarith only [high,room,up])
  have Ytilt : (1-β)*Y≤32*L N := lim.trans (mul_le_mul_of_nonneg_left sell (by norm_num))
  let U := ShortScoreDenominator.U N ρ
  let z := scoreCut N
  have dp := zero_lt_one.trans_le g.1
  have rr : 1≤rate N := one_le_rpow g.1 (by norm_num)
  have rr0 := zero_le_one.trans rr
  have hr : 1≤H N := (one_le_rpow g.1 (by norm_num : (0:ℝ)≤1/3)).trans
    (le_mul_of_one_le_right (rpow_nonneg dp.le _) g.2.1)
  have zn := RoundedScoreCutoffs.ceilLog (mul_nonneg (by norm_num : (0:ℝ)≤1000) rr0)
  have zp : 0<(z:ℝ) := Nat.cast_pos.mpr zn.1
  have zlog := log_natCast_nonneg z
  have zz : log (z:ℝ)≤log (2*(z:ℝ)) := log_le_log zp (by linarith only [zp])
  have mult : 1≤(4*ρ+100)*(H N+rate N) := by nlinarith only [mul_nonneg ρ0 (add_nonneg (zero_le_one.trans hr) rr0),hr,rr]
  have upper : log (z:ℝ)≤ShortScoreDenominator.logU N ρ := zz.trans (le_mul_of_one_le_left (zlog.trans zz) mult)
  have zU := upper.trans (RoundedScoreCutoffs.ceilLog (zlog.trans upper)).2.1
  change log (z:ℝ)≤log (U:ℝ) at zU
  have sU : log (s:ℝ)≤log (U:ℝ) := log_le_log (Nat.cast_pos.mpr sp : 0<(s:ℝ)) (Nat.cast_le.mpr kept)
  let J := log (s:ℝ)+log (z:ℝ)+4
  have jr : J≤2*(log (U:ℝ)+4) := by dsimp only [J];linarith only [sU,zU]
  have jz : 0≤J := by dsimp only [J];linarith only [zlog,log_natCast_nonneg s]
  have rly := mul_le_mul_of_nonneg_right Ytilt jz
  have L0 : 0≤L N := log_nonneg (by change (1:ℝ)≤2*D N;linarith only [g.1])
  have hj := mul_le_mul_of_nonneg_left jr (mul_nonneg (by norm_num : (0:ℝ)≤32) L0)
  have cash := mul_le_mul_of_nonneg_right price bp.le
  change 64/b*L N*(log (U:ℝ)+4)*b≤Y*b at cash
  rw [show 64/b*L N*(log (U:ℝ)+4)*b=64*L N*(log (U:ℝ)+4) by field_simp] at cash
  refine ⟨bb,bo,bu,(le_of_mul_le_mul_right ?_ yp)⟩
  change (1-β)*J*Y≤b*Y
  nlinarith only [cash,rly,hj]

/-- Uniform ordinary success density, including the rare but retained scores
up to the actual upper clipping threshold at the fifth source. -/
theorem fifthAllScores (rh : RiemannHypothesis) (ρ c ε : ℝ) (ρ0 : 0≤ρ) (cp : 0<c) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀ x len h s : ℕ,0<x → 0<h → h≤N →
    log (N:ℝ)/64≤log (x:ℝ) → log (x:ℝ)≤4*log (N:ℝ) →
    c*ShortScoreDenominator.W N≤log ((len:ℝ)/h) →
    let r := (len:ℝ)/(x:ℝ)
    exp (-(meshCost N))/4≤r → r≤2*exp (-(meshCost N)) →
    let Q := DeterminantExceptions.modulus (scoreCut N) h
    s∣Q → s≤ShortScoreDenominator.U N ρ →
    let y := childY N
    let d := SmoothRatios.Ψ y x/x
    let p := ContentProjection.mean (ContentProjection.cell x len h) (fun n => n.gcd Q) (ScalarPopulations.ordinary y) s
    |p/d-1|≤ε := by
  let b := min (1/16:ℝ) (ε/20)
  have bp : 0<b := lt_min (by norm_num) (div_pos ep (by norm_num))
  have bs : b≤1/16 := min_le_left _ _
  have target : 20*b≤ε := by have m : b≤ε/20 := min_le_right _ _;linarith only [m]
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  obtain ⟨u₀,powSmall⟩ := eventually_atTop.mp
    ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/10)).eventually (gt_mem_nhds bp))
  filter_upwards [fifthConditional rh ρ c ρ0 cp,retainedTilt ρ b ρ0 bp (by linarith only [bs]),inputIndex,
    cutoffAtInput,scoreShifts,unitSize,geometry,grows.eventually_ge_atTop (4096*u₀),
    ShortScoreDenominator.vanishingReserve.eventually (gt_mem_nhds bp)]
    with N prob tilt ix sieve shifts units g big mesh
  intro x len h s xp hp hn xl xh width r l0 l1 Q sq kept y d p
  let β := SmoothRatios.saddle (firstBits N) (log (x:ℝ))
  let M := SaddleFormula.shape d β h y Q s
  let z := scoreCut N
  let u := index N x
  have positive : 0<d := div_pos (SmoothRatios.positive (show 1≤(x:ℝ) by exact_mod_cast xp)) (Nat.cast_pos.mpr xp)
  obtain ⟨low,_,_,_⟩ := ix x xl xh
  have high := (ix x xl xh).2.1
  have cut := sieve u low high
  have qp := DeterminantExceptions.modulusPos z h
  obtain ⟨bb,bo,ub,tilted⟩ := tilt x s xl xh (Nat.pos_of_dvd_of_pos sq qp) kept
  have up : 0<u := pos_of_mul_pos_right ((rpow_pos_of_pos (zero_lt_one.trans_le g.1) (1/3:ℝ)).trans_le low) (by norm_num : (0:ℝ)≤4096)
  have one : 1≤u := by by_contra! hu;have a := (div_le_iff₀ up).mp ub; nlinarith only [a,bs,up,hu,mul_le_mul_of_nonneg_right bs up.le]
  have z1 : 1≤(z:ℝ) := (one_le_pow₀ (n := 10) one).trans cut.1
  have zp : 0<z := Nat.cast_pos.mp (zero_lt_one.trans_le z1)
  have yp : 0<(y:ℝ) := Nat.cast_pos.mpr (pow_pos (by decide : (0:ℕ)<2) _)
  have yl : log (y:ℝ)=smoothLog N := by
    change log (((2^firstBits N:ℕ):ℝ))=(firstBits N:ℝ)*log 2
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
  have zy := (Nat.cast_le (α:=ℝ)).mp ((log_le_log_iff (Nat.cast_pos.mpr zp) yp).mp (shifts.2.2.1.trans_eq yl.symm))
  have shape : |M/d-1|≤12*b := unitScoreShape hp zp zy qp (DeterminantExceptions.modulusSmooth z h) sq
    positive bb bo one cut.1 (units u h low hp hn) ub bs tilted
  have law := prob x len h s xp hp hn xl xh width l0 l1 sq kept
  change |p-M|≤2*(u^(-(1/10):ℝ)+3*exp (-(ShortScoreDenominator.κ N ρ+H N))/16)*M at law
  change 4096*u₀≤scale N at big
  have err : u^(-(1/10):ℝ)≤b := (powSmall u (by linarith only [big,low])).le
  have dp := zero_lt_one.trans_le g.1
  have hn0 : 0≤H N := mul_nonneg (rpow_nonneg dp.le _) (zero_le_one.trans g.2.1)
  have κ0 : 0≤ShortScoreDenominator.κ N ρ := add_nonneg (mul_nonneg (mul_nonneg (by norm_num) ρ0) hn0)
    (mul_nonneg (by norm_num) (rpow_nonneg dp.le _))
  have eta := exp_le_exp.mpr (show -(ShortScoreDenominator.κ N ρ+H N)≤ -H N by linarith only [κ0])
  change exp (-H N)<b at mesh
  have charge : 2*(u^(-(1/10):ℝ)+3*exp (-(ShortScoreDenominator.κ N ρ+H N))/16)≤4*b := by linarith only [err,eta,mesh,bp]
  have MM := abs_le.mp shape
  have mz : 0≤M := by simpa only [zero_mul] using (le_div_iff₀ positive).mp (by linarith only [MM.1,bs] : 0≤M/d)
  have mm : M/d≤2 := by linarith only [MM.2,bs]
  have price : |p-M|/d≤8*b := by
    apply (div_le_div_of_nonneg_right (law.trans (mul_le_mul_of_nonneg_right charge mz)) positive.le).trans
    rw [mul_div_assoc]
    linarith only [mul_le_mul_of_nonneg_left mm (show 0≤4*b by linarith only [bp])]
  have add := abs_add_le ((p-M)/d) (M/d-1)
  rw [show (p-M)/d+(M/d-1)=p/d-1 by ring,abs_div,abs_of_pos positive] at add
  linarith only [add,price,shape,target]

theorem determinantSize : ∀ᶠ N : ℕ in atTop,∀K : ℕ,0<K → K≤2*(parentV N)^2 →
    log (K:ℝ)≤22*smoothLog N ∧ K≤N := by
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  filter_upwards [geometry,firstRange,scoreShifts,grows.eventually_ge_atTop 2048,eventually_gt_atTop (0:ℕ)] with N g range sh large np
  intro K kp diam
  have base : baseBits N≤firstBits N := le_max_left _ _
  have top : topBits N≤8*firstBits N := by exact_mod_cast childLower N
  have box : 1+2*(boxBits (topBits N) (baseBits N))≤22*firstBits N := by unfold boxBits;omega
  have fit : K≤2^(22*firstBits N) := by
    refine diam.trans ?_
    change 2*(2^boxBits (topBits N) (baseBits N))^2≤2^(22*firstBits N)
    rw [←pow_mul,←pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have l := log_le_log (Nat.cast_pos.mpr kp : (0:ℝ)<K) (Nat.cast_le.mpr fit)
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_mul,Nat.cast_ofNat] at l
  have ll : log (K:ℝ)≤22*smoothLog N := by change _≤22*((firstBits N:ℝ)*log 2);linarith only [l,mul_assoc (22:ℝ) (firstBits N:ℝ) (log 2)]
  have work0 : 0≤work N := mul_nonneg (rpow_nonneg (zero_le_one.trans g.1) _)
    (mul_nonneg (rpow_nonneg (zero_le_one.trans g.1) _) (zero_le_one.trans g.2.1))
  have p := mul_le_mul_of_nonneg_right (show 2048≤scale N from large) work0
  have eid := workIdentity N (zero_lt_one.trans_le g.1) (zero_lt_one.trans_le g.2.1)
  exact ⟨ll,(Nat.cast_le (α:=ℝ)).mp ((log_le_log_iff (Nat.cast_pos.mpr kp) (Nat.cast_pos.mpr np)).mp
    (by linarith only [ll,range.2,p,eid,work0]))⟩

set_option maxRecDepth 12000 in
/-- Every full determinant-content fibre at an actual fifth-window
mesh cell has a polynomial ordinary conditional mean, even for contents
larger than the retained small-prime score. -/
theorem fifthFullContent (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,∀x len h K : ℕ,
    0<x → 0<h → h≤N → 0<K → K≤2*(parentV N)^2 → h.Coprime K → 2*(h*K)≤len →
    log (N:ℝ)/64≤log (x:ℝ) → log (x:ℝ)≤4*log (N:ℝ) →
    let r := (len:ℝ)/(x:ℝ)
    exp (-(meshCost N))/4≤r → r≤2*exp (-(meshCost N)) →
    let y := childY N
    let u := index N x
    ∀t, ContentProjection.mean (ContentProjection.cell x len h) (fun n => n.gcd K) (ScalarPopulations.ordinary y) t
       ≤4*u^8*(8*u)^704*(SmoothRatios.Ψ y x/x) := by
  obtain ⟨u₀,all⟩ := eventually_atTop.mp (((PhysicalSmoothSieve.segmentFrom rh).and TiltedPhysicalBand.parameters).and
    (TiltedLimits.polylog PhysicalSmoothWindow.constant 12 (by norm_num : (0:ℝ)<1)))
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  filter_upwards [inputIndex,scoreShifts,meshRange,unitSize,determinantSize,grows.eventually_ge_atTop (4096*u₀)]
    with N ix shifts mesh units det large
  intro x len h K xp hp hn kp size cop wide xl xh r rl rr y u t
  obtain ⟨low,high,uy,yu,eq⟩ := ix x xl xh
  obtain ⟨kl,kh⟩ := det K kp size
  have unitH := units u h low hp hn
  have unitK := units u K low kp kh
  change 4096*u₀≤scale N at large
  obtain ⟨⟨counted,par⟩,scalar⟩ := all u (by linarith only [large,low])
  obtain ⟨ul,_,slow⟩ := par
  have up : 0<u := by linarith only [ul]
  have lG : 2≤TiltedPrimeBand.L u := by
    have b := log_le_log (by norm_num : (0:ℝ)<2^4) (by linarith only [ul] : (2:ℝ)^4≤8*u)
    rw [log_pow] at b
    change 2≤log (8*u)
    push_cast at b
    have half : (1/2:ℝ)≤log 2 := (by norm_num : (1/2:ℝ)≤0.6931471803).trans Real.log_two_gt_d9.le
    linarith only [b,half]
  have yl : log (y:ℝ)=smoothLog N := by
    change log (((2^firstBits N:ℕ):ℝ))=(firstBits N:ℝ)*log 2
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
  let β := SmoothRatios.saddle (firstBits N) (log (x:ℝ))
  have frame := TiltedPhysicalPrefix.saddleAt (firstBits N) shifts.2.2.2 ul slow (yl ▸ uy)
  have realY : log (((2^firstBits N:ℕ):ℝ))=smoothLog N := yl
  change 3/4≤SmoothRatios.saddle _ (u*log (((2^firstBits N:ℕ):ℝ))) ∧ _ at frame
  rw [realY,eq] at frame
  obtain ⟨bb,bo,pressure⟩ := frame
  change β≤1 at bo
  have y0 := up.le.trans uy
  have d := DyadicSaddle.steep (firstBits N) shifts.2.2.2 u β ul (by linarith only [bb]) bo
    (by change DyadicSaddle.pressure y β=u*log (y:ℝ);rw [yl,eq];exact pressure)
  have steep : (1-β)*smoothLog N≤32*log (8*u) := by have a := d.1;change (1-β)*log (y:ℝ)≤_ at a;rwa [yl] at a
  have gpow := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) lG 5
  have pay : 22*smoothLog N≤smoothLog N*(TiltedPrimeBand.L u)^5 :=
    (mul_comm (22:ℝ) _).le.trans (mul_le_mul_of_nonneg_left (by linarith only [gpow] : 22≤(TiltedPrimeBand.L u)^5) y0)
  let ρ := SmoothRatios.Ψ y x/(x:ℝ)
  have rp : 0<ρ := div_pos (SmoothRatios.positive (show 1≤(x:ℝ) by exact_mod_cast xp)) (Nat.cast_pos.mpr xp)
  let peak := (8*u)^704
  have pz : 0≤peak := pow_nonneg (by linarith only [up]) _
  have iz := (mesh u r low high rl rr)
  rw [rpow_one] at scalar
  have precision : PhysicalSmoothWindow.precision u≤1 := (div_le_one up).mpr scalar
  have law := ScalarContentBounds.ordinaryContent x len h K y (2*peak) ρ
    (mul_nonneg (mul_nonneg (by norm_num) pz) rp.le) hp kp cop wide (fun a ha => ?_) t
  · have loss := mul_le_mul unitH unitK (Nat.cast_nonneg K.size) (pow_nonneg up.le 4)
    change (h.size:ℝ)*K.size≤u^4*u^4 at loss
    have c : ScalarPopulations.loss h K≤2*u^8 := by unfold ScalarPopulations.loss;nlinarith only [loss]
    exact law.trans ((mul_le_mul_of_nonneg_right c (by positivity : 0≤2*peak*ρ)).trans_eq (by dsimp only [peak,ρ];ring))
  · have ap := Nat.pos_of_dvd_of_pos ha kp
    have ar : 0<(a:ℝ) := Nat.cast_pos.mpr ap
    have sizeA := log_le_log ar (Nat.cast_le.mpr (Nat.le_of_dvd kp ha))
    have la := sizeA.trans kl
    have sc := counted (firstBits N) x len a shifts.2.2.2 xp ap
      (by change u*log (y:ℝ)=_;rwa [yl]) (by change u≤log (y:ℝ);rwa [yl]) (by change log (y:ℝ)≤_;rwa [yl])
      iz.1 iz.2 (by change log (a:ℝ)≤log (y:ℝ)*_;rw [yl];exact la.trans pay)
    let m := r*SmoothRatios.Ψ y x*(a:ℝ)^(-β)
    change |_ -m|≤m*PhysicalSmoothWindow.precision u at sc
    have posR := (div_pos (exp_pos _) (by norm_num : (0:ℝ)<4)).trans_le rl
    have mz : 0≤m := mul_nonneg (mul_nonneg posR.le (SmoothRatios.positive (show 1≤(x:ℝ) by exact_mod_cast xp)).le) (rpow_nonneg ar.le _)
    have ceiling := (le_abs_self _).trans (sc.trans (mul_le_of_le_one_right mz precision))
    have tf := mul_le_mul_of_nonneg_left la (sub_nonneg.mpr bo)
    have le : (1-β)*log (a:ℝ)≤704*log (8*u) := by nlinarith only [steep,tf]
    have power : (a:ℝ)^(1-β)≤peak := by
      rw [rpow_def_of_pos ar]
      change _≤(8*u)^704
      rw [←exp_log (pow_pos (mul_pos (by norm_num : (0:ℝ)<8) up) 704),exp_le_exp,log_pow]
      push_cast;linarith only [le,mul_comm (log (a:ℝ)) (1-β)]
    have id : m=((len:ℝ)/a)*ρ*((a:ℝ)^(1-β)) := by
      rw [sub_eq_add_neg,rpow_add ar,rpow_one]
      dsimp only [m,r,ρ]
      field_simp [ar.ne'] <;> ring
    have base := mul_le_mul_of_nonneg_left power (mul_nonneg (div_nonneg (Nat.cast_nonneg len) ar.le) rp.le)
    rw [←id] at base
    change ((ScalarPopulations.segment y x len a).card:ℝ)-m≤m at ceiling
    nlinarith only [ceiling,base]

theorem fifthDensityFloor (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,∀x : ℕ,0<x →
    log (N:ℝ)/64≤log (x:ℝ) → log (x:ℝ)≤4*log (N:ℝ) →
    exp (-(2048*H N))≤SmoothRatios.Ψ (childY N) x/x := by
  obtain ⟨u₀,law⟩ := eventually_atTop.mp (PhysicalSmoothDensity.fromRH rh)
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  have room := Dtop.eventually (TiltedLimits.powers 4096 (1/3) 1 (by norm_num))
  filter_upwards [inputIndex,scoreShifts,geometry,grows.eventually_ge_atTop (4096*(max u₀ 2)),
    room,Ltop.eventually_ge_atTop 530] with N ix shifts g large sep ll
  intro x xp xl xh
  let y := childY N
  let u := index N x
  obtain ⟨low,high,uy,yu,eq⟩ := ix x xl xh
  change u≤256*scale N at high
  change 4096*(max u₀ 2)≤scale N at large
  have u2 : 2≤u := by linarith only [large,low,le_max_right u₀ 2]
  have up : 0<u := pos_of_mul_pos_right ((rpow_pos_of_pos (zero_lt_one.trans_le g.1) (1/3:ℝ)).trans_le low) (by norm_num : (0:ℝ)≤4096)
  have yl : log (y:ℝ)=smoothLog N := by
    change log (((2^firstBits N:ℕ):ℝ))=(firstBits N:ℝ)*log 2
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
  have raw := law u (by linarith only [large,low,le_max_left u₀ 2]) (firstBits N) shifts.2.2.2 (yl ▸ uy) (yl ▸ yu)
  change |log (SmoothRatios.Ψ y (exp (u*log (y:ℝ)))/exp (u*log (y:ℝ)))+u*log u|≤_ at raw
  rw [yl,eq,exp_log (Nat.cast_pos.mpr xp : 0<(x:ℝ))] at raw
  rw [rpow_one] at sep
  change 4096*scale N≤D N at sep
  have l := log_le_log (mul_pos (by norm_num : (0:ℝ)<8) up) (show 8*u≤2*D N by linarith only [high,sep,up])
  have L0 : 0≤L N := by linarith only [ll]
  have lu : log u≤L N := (log_le_log up (by linarith only [up] : u≤8*u)).trans l
  have ull : log (TiltedPrimeBand.L u)≤L N := by
    have uL : TiltedPrimeBand.L u≤L N := l
    have pos : 0<TiltedPrimeBand.L u := log_pos (by linarith only [u2] : (1:ℝ)<8*u)
    linarith only [log_le_sub_one_of_pos pos,uL]
  have cost := mul_le_mul_of_nonneg_left (show 530+log (TiltedPrimeBand.L u)+log u≤3*L N by linarith only [ll,ull,lu]) up.le
  have work := mul_le_mul high g.2.2.2.1 L0 (mul_nonneg (by norm_num : (0:ℝ)≤256) (rpow_nonneg (zero_le_one.trans g.1) _))
  change u*L N≤256*scale N*(2*lam N) at work
  have Hn : 0≤H N := mul_nonneg (rpow_nonneg (zero_le_one.trans g.1) _) (zero_le_one.trans g.2.1)
  have identity : scale N*lam N=H N := rfl
  have floor : -(2048*H N)≤log (SmoothRatios.Ψ y x/x) := by nlinarith only [(abs_le.mp raw).1,cost,work,identity,Hn]
  exact (le_trans (exp_le_exp.mpr floor) (exp_log (div_pos
    (SmoothRatios.positive (show 1≤(x:ℝ) by exact_mod_cast xp)) (Nat.cast_pos.mpr xp))).le)

def contentEnergy (N x len h K : ℕ) : ℝ :=
  let y := childY N
  let Q := DeterminantExceptions.modulus (scoreCut N) h
  let d := SmoothRatios.Ψ y x/x
  let U := ShortScoreDenominator.U N 2048
  let rem := fun n => ScalarPopulations.ordinary y n-
    PhysicalSignedPhase.proxy (.ordinary : PhysicalSignedPhase.Test y) x len h (scoreCut N) U d (n.gcd Q)
  (∑t∈K.divisors,((K/t).totient:ℝ)*(ContentProjection.mean (ContentProjection.cell x len h)
     (fun n => n.gcd K) rem t)^2)/(K:ℝ)

/-- Exponential determinant energy on one physical fifth-source scalar
cell. The ordinary indicator, original cell, saturated score, clipped
proxy, unseen determinant primes and every determinant content are explicit. -/
theorem fifthEnergy (rh : RiemannHypothesis) (c : ℝ) (cp : 0<c) : ∀ᶠ N : ℕ in atTop,∀x len h K : ℕ,
    0<x → 0<h → h≤N → 0<K → K≤2*(parentV N)^2 → h.Coprime K → 2*(h*K)≤len →
    log (N:ℝ)/64≤log (x:ℝ) → log (x:ℝ)≤4*log (N:ℝ) →
    c*ShortScoreDenominator.W N≤log ((len:ℝ)/h) →
    let r := (len:ℝ)/(x:ℝ)
    exp (-(meshCost N))/4≤r → r≤2*exp (-(meshCost N)) →
    let u := index N x
    let dens := SmoothRatios.Ψ (childY N) x/x
    contentEnergy N x len h K ≤ (128*u^4*(4*u^8*(8*u)^704+2)^2+16)*dens^2*exp (-(80*rate N)) := by
  filter_upwards [fifthAllScores rh 2048 c 1 (by norm_num) cp (by norm_num),fifthFullContent rh,
    fifthDensityFloor rh,FifthScoreTail.actual 2048 c (by norm_num) cp,
    ShortScoreDenominator.prices 2048 c (by norm_num) cp,geometry,inputIndex,unitSize,determinantSize]
    with N success full density tails priced g ix units det
  intro x len h K xp hp hn kp size cop wide xl xh width r rl rr u dens
  let y := childY N
  let z := scoreCut N
  let Q := DeterminantExceptions.modulus z h
  let U := ShortScoreDenominator.U N 2048
  let τ := ScaleUnitSieve.tau z
  let S := fun n : ℕ => n.gcd Q
  let F := ScalarPopulations.ordinary y
  let cell := ContentProjection.cell x len h
  let d := ContentProjection.mean cell S (fun n => if S n≤U then F n else 0)
  let M := 4*u^8*(8*u)^704*dens
  have dp := zero_lt_one.trans_le g.1
  have rp : 0<dens := div_pos (SmoothRatios.positive (show 1≤(x:ℝ) by exact_mod_cast xp)) (Nat.cast_pos.mpr xp)
  have mp : 0≤M := by dsimp only [M];positivity
  have lp : 0<len := (Nat.mul_pos (by decide : 0<2) (Nat.mul_pos hp kp)).trans_le wide
  have zpos : 0<z := (RoundedScoreCutoffs.ceilLog (mul_nonneg (by norm_num : (0:ℝ)≤1000) (rpow_nonneg dp.le (13/100:ℝ)))).1
  have Ur : exp (ShortScoreDenominator.logU N 2048)≤(U:ℝ) := Nat.le_ceil _
  have Up : 0<U := Nat.cast_pos.mp ((exp_pos _).trans_le Ur)
  have pe := priced h len hp lp width
  obtain ⟨inv,thin,tail⟩ := tails h len hp lp width
  have mean := full x len h K xp hp hn kp size cop wide xl xh rl rr
  have d0 (n : ℕ) : d (S n)=if S n≤U then ContentProjection.mean cell S F (S n) else 0 :=
    SaddleFormula.retained x len h Q U (S n) F
  have cap (n : ℕ) : d (S n)≤2*dens := by
    rw [d0]
    split
    · rename_i keep
      have a := success x len h (S n) xp hp hn xl xh width rl rr (Nat.gcd_dvd_right n Q) keep
      have b := (abs_le.mp a).2
      change ContentProjection.mean cell S F (S n)/dens-1≤1 at b
      apply (div_le_iff₀ rp).mp
      linarith only [b]
    · linarith only [rp]
  have indicator (n : ℕ) : 0≤F n ∧ F n≤1 := by
    dsimp only [F,ScalarPopulations.ordinary];split <;> norm_num
  have en := DeterminantTransfer.periodEnergy x len h K z U U F M dens 2 τ 1 hp kp zpos Up Up cop wide
    pe.1 pe.2.1 pe.2.2.1 rp.le mp (fun n _ => indicator n) mean (fun n _ _ => cap n) (fun n _ => cap n)
  have H1 : 1≤H N := (one_le_rpow g.1 (by norm_num : (0:ℝ)≤1/3)).trans (le_mul_of_one_le_right (rpow_nonneg dp.le _) g.2.1)
  have two := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have cut : DeterminantTransfer.tail U z h len τ 1≤exp (-(80*rate N+2*log 2)) := tail.trans
    (exp_le_exp.mpr (by change -(2*2048*H N+80*rate N)≤_;linarith only [H1,two]))
  have largeTail : DeterminantTransfer.tail U z h len τ 1≤exp (-(80*rate N+2*(2048*H N))) := by
    apply tail.trans_eq
    congr 1
    change -(2*2048*H N+80*rate N)= -(80*rate N+2*(2048*H N))
    ring
  have bound := PhysicalDeterminantPrices.energy (by norm_num : (0:ℝ)≤2) (Nat.cast_nonneg K.primeFactors.card)
    (exp_log (by norm_num : (0:ℝ)<2)).symm.le (density x xp xl xh) inv thin cut largeTail en
  have eq (n : ℕ) : min (d (S n)) (2*dens)=PhysicalSignedPhase.proxy (.ordinary : PhysicalSignedPhase.Test y)
      x len h z U dens (S n) := by rw [d0];rfl
  change (∑t∈K.divisors,((K/t).totient:ℝ)*(ContentProjection.mean cell (fun n => n.gcd K)
    (fun n => F n-min (d (S n)) (2*dens)) t)^2)/(K:ℝ)≤_ at bound
  simp_rw [eq] at bound
  have kh := (det K kp size).2
  have num : (K.primeFactors.card:ℝ)≤u^4 := (Nat.cast_le.mpr (TotientLoss.primeCount K kp).le).trans
    (units u K (ix x xl xh).1 kp kh)
  have adjust := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left num (by norm_num : (0:ℝ)≤128)) (sq_nonneg (M+2*dens))
  have priced' := mul_le_mul_of_nonneg_right (add_le_add_left adjust (16*dens^2)) (exp_pos (-(80*rate N))).le
  apply bound.trans
  change _≤(128*u^4*(4*u^8*(8*u)^704+2)^2+16)*dens^2*exp (-(80*rate N))
  convert priced' using 1; dsimp only [M,ShortScoreDenominator.R,rate]; ring

set_option maxRecDepth 12000 in
theorem absorbEnergy : ∀ᶠ N : ℕ in atTop,∀u : ℝ,0≤u → 8*u≤D N →
    (128*u^4*(4*u^8*(8*u)^704+2)^2+16)*exp (-(80*rate N))≤exp (-(79*rate N)) := by
  filter_upwards [logarithmBudget 10000 (by norm_num) 1 (by norm_num : (0:ℝ)<13/100),geometry,Ltop.eventually_ge_atTop 1]
    with N pay g ll
  intro u uz big
  let d := D N
  have dp := zero_lt_one.trans_le g.1
  have ud : u≤d := by change 8*u≤d at big;linarith only [uz,big]
  have four := pow_le_pow_left₀ uz ud 4
  have eight := pow_le_pow_left₀ uz ud 8
  have high := pow_le_pow_left₀ (mul_nonneg (by norm_num) uz) big 704
  have raw := mul_le_mul eight high (pow_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤8) uz) 704) (pow_nonneg dp.le 8)
  have prod : u^8*(8*u)^704≤d^712 := by convert raw using 1; dsimp only [d]; ring
  have d1 : 1≤d^712 := one_le_pow₀ (n := _) g.1
  have cap : 4*u^8*(8*u)^704+2≤6*d^712 := by nlinarith only [prod,d1]
  have nn := mul_nonneg (pow_nonneg uz 8) (pow_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤8) uz) 704)
  have square := pow_le_pow_left₀ (by nlinarith only [nn] : 0≤4*u^8*(8*u)^704+2) cap 2
  have product := mul_le_mul four square (sq_nonneg _) (pow_nonneg dp.le 4)
  have max' : 128*u^4*(4*u^8*(8*u)^704+2)^2+16≤5000*d^1428 := by
    have d2 : 1≤d^1428 := one_le_pow₀ (n := _) g.1
    nlinarith only [product,d2]
  have ld : log d≤L N := log_le_log dp (by change d≤2*d;linarith only [dp])
  rw [pow_one] at pay
  have cost : log (5000*d^1428)≤rate N := by
    rw [log_mul (by norm_num) (pow_ne_zero _ dp.ne'),log_pow]
    push_cast
    change 10000*L N≤rate N at pay
    linarith only [ld,ll,pay,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5000)]
  have b := (log_le_iff_le_exp (mul_pos (by norm_num : (0:ℝ)<5000) (pow_pos dp 1428))).mp cost
  exact (mul_le_mul_of_nonneg_right (max'.trans b) (exp_pos _).le).trans_eq (by rw [←exp_add];congr 1;ring)

set_option maxRecDepth 12000 in
theorem fifthEnergyRate (rh : RiemannHypothesis) (c : ℝ) (cp : 0<c) : ∀ᶠ N : ℕ in atTop,∀x len h K : ℕ,
    0<x → 0<h → h≤N → 0<K → K≤2*(parentV N)^2 → h.Coprime K → 2*(h*K)≤len →
    log (N:ℝ)/64≤log (x:ℝ) → log (x:ℝ)≤4*log (N:ℝ) →
    c*ShortScoreDenominator.W N≤log ((len:ℝ)/h) →
    let r := (len:ℝ)/(x:ℝ)
    exp (-(meshCost N))/4≤r → r≤2*exp (-(meshCost N)) →
    contentEnergy N x len h K≤(SmoothRatios.Ψ (childY N) x/x)^2*exp (-(79*rate N)) := by
  have sep := Dtop.eventually (TiltedLimits.powers 4096 (1/3) 1 (by norm_num))
  filter_upwards [fifthEnergy rh c cp,absorbEnergy,inputIndex,geometry,sep] with N energy absorb ix g bound
  intro x len h K xp hp hn kp size cop wide xl xh width r rl rr
  let u := index N x
  obtain ⟨low,high,_⟩ := ix x xl xh
  change u≤256*scale N at high
  have uz : 0≤u := (pos_of_mul_pos_right ((rpow_pos_of_pos (zero_lt_one.trans_le g.1) (1/3:ℝ)).trans_le low) (by norm_num : (0:ℝ)≤4096)).le
  rw [rpow_one] at bound
  change 4096*scale N≤D N at bound
  have a := absorb u uz (by linarith only [bound,high,uz])
  have price := mul_le_mul_of_nonneg_left a (sq_nonneg (SmoothRatios.Ψ (childY N) x/x))
  exact (energy x len h K xp hp hn kp size cop wide xl xh width rl rr).trans
    ((by ac_rfl : (128*u^4*(4*u^8*(8*u)^704+2)^2+16)*(SmoothRatios.Ψ (childY N) x/x)^2*exp (-(80*rate N))=
      (SmoothRatios.Ψ (childY N) x/x)^2*((128*u^4*(4*u^8*(8*u)^704+2)^2+16)*exp (-(80*rate N)))).le.trans price)

/-- The determinant bound on the integer interval obtained by actually
rounding a fifth-source radial mesh cell. -/
theorem fifthFittedEnergy (rh : RiemannHypothesis) (C : ℝ) (C0 : 0≤C) : ∀ᶠ N : ℕ in atTop,
    ∀ (q h b k K : ℕ) (t l r : ℝ), 0<q → 0<h → 0<k → 0<K → K∣k → h.Coprime K →
    (parentV N:ℝ)/2≤b → b≤parentV N → q*k≤2*childY N*(parentV N)^2 → K≤2*(parentV N)^2 →
    0≤t → t≤1 → (h:ℝ)≤(N:ℝ)^(1/(mainDegree N:ℝ))*(parentV N:ℝ) →
    ShortScorePhysicalWidth.outer N q h b t/(2*(childY N:ℝ)^C)≤l → l≤ShortScorePhysicalWidth.outer N q h b t →
    exp (-(meshCost N))/3≤r → r≤exp (-(meshCost N)) →
    let x := ⌊l⌋₊
    let len := ShortScorePhysicalWidth.integerLength l r
    let d := SmoothRatios.Ψ (childY N) x/x
    contentEnergy N x len h K≤d^2*exp (-(79*rate N)) := by
  filter_upwards [fifthEnergyRate rh 1 zero_lt_one,ShortScorePhysicalWidth.fittedCells C 1 C0 zero_lt_one,geometry]
    with N energy fitted g
  intro q h b k K t l r qp hp kp Kp fac cop b0 b1 det size t0 t1 height lower upper r0 r1 x len d
  obtain ⟨xp,lp,xl,xh,lo,hi,hn,full,unit⟩ := fitted q h b k t l r qp hp kp b0 b1 det t0 t1 height lower upper r0 r1
  let m := h*k
  have mp : 0<m := Nat.mul_pos hp kp
  have W1 : 1≤ShortScoreDenominator.W N := (one_le_rpow g.1 (by norm_num : (0:ℝ)≤2/3)).trans
    (le_mul_of_one_le_right (rpow_nonneg (zero_le_one.trans g.1) _) g.2.1)
  have tw := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have width : log (2:ℝ)≤log ((len:ℝ)/m) := by
    change 1*ShortScoreDenominator.W N≤log ((len:ℝ)/m) at full
    linarith only [full,W1,tw]
  have wide : 2*m≤len := by
    have e := (le_div_iff₀ (Nat.cast_pos.mpr mp : (0:ℝ)<m)).mp ((log_le_log_iff (by norm_num : (0:ℝ)<2)
      (div_pos (Nat.cast_pos.mpr lp) (Nat.cast_pos.mpr mp))).mp width)
    exact_mod_cast e
  have per := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left h (Nat.le_of_dvd kp fac))
  exact energy x len h K xp hp hn Kp size cop (per.trans wide) xl xh unit lo hi

def angleScale (N : ℕ) := exp ((D N)^(1/6:ℝ)*(lam N)^2)
def angleBins (N : ℕ) := ⌈angleScale N⌉₊

theorem bitPrice : ∀ᶠ N : ℕ in atTop,16000000*(N.size:ℝ)^22≤exp (rate N) := by
  filter_upwards [geometry,Ltop.eventually_ge_atTop 3,logarithmBudget 1000 (by norm_num) 1 (by norm_num : (0:ℝ)<13/100),
    eventually_gt_atTop (0:ℕ)] with N g ll pay np
  have dp := zero_lt_one.trans_le g.1
  have xp : 0<(N.size:ℝ) := Nat.cast_pos.mpr (Nat.size_pos.mpr np)
  have ln : log (N:ℝ)=D N*lam N := (div_mul_cancel₀ _ (zero_lt_one.trans_le g.2.1).ne').symm
  have cap := (IntegerInputScales.logSize np)
  have m := mul_le_mul_of_nonneg_left g.2.2.2.2 dp.le
  have sz : (N.size:ℝ)≤3*(D N)^2 := by nlinarith only [cap,ln,m,g.1,sq_nonneg (D N-1)]
  have szlog := log_le_log xp sz
  rw [log_mul (by norm_num) (pow_ne_zero _ dp.ne'),log_pow] at szlog
  have ld : log (D N)≤L N := log_le_log dp (by change D N≤2*D N;linarith only [dp])
  have nlog : log (N.size:ℝ)≤4*L N := by
    push_cast at szlog
    linarith only [szlog,ld,ll,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have klog : log (16000000:ℝ)≤24 := by
    have K := log_le_log (by norm_num : (0:ℝ)<16000000) (by norm_num : (16000000:ℝ)≤2^24)
    rw [log_pow] at K
    push_cast at K
    linarith only [K,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  rw [pow_one] at pay
  apply (log_le_iff_le_exp (mul_pos (by norm_num : (0:ℝ)<16000000) (pow_pos xp 22))).mp
  rw [log_mul (by norm_num) (pow_ne_zero _ xp.ne'),log_pow]
  push_cast
  change 1000*L N≤rate N at pay
  linarith only [pay,ll,klog,nlog]

/-- On a pair separated on the printed angular grid the physical Gaussian
log-weight oscillation has a stretched-exponential reserve. -/
theorem fifthOscillation : ∀ᶠ N : ℕ in atTop,∀ (g : BinaryCoefficientLaw.Geometry) (n : ℕ) (s t Ro δ : ℝ),
    s=(g.a:ℝ)/g.b → t=(g.A:ℝ)/g.B → |s|≤11/12 → |t|≤11/12 →
    1/(angleBins N:ℝ)≤|t-s| → 0≤Ro → Ro≤32*(N.size:ℝ)^11 →
    0≤δ → δ≤16*(N.size:ℝ)^11*exp (-(meshCost N)) →
    2*Real.pi*(10*Ro*δ/(PhysicalCoefficientGrid.sinAngle g n)^2)≤exp (-(999*rate N)) := by
  filter_upwards [geometry,bitPrice] with N data price
  intro g n s t Ro δ sx tx s0 t0 gap _R0 R1 δ0 δ1
  let θ := angleScale N
  let J := angleBins N
  let e := exp (-(meshCost N))
  let a := PhysicalCoefficientGrid.sinAngle g n
  let m := (N.size:ℝ)
  have dp := zero_lt_one.trans_le data.1
  have θ1 : 1≤θ := one_le_exp (mul_nonneg (rpow_nonneg dp.le _) (sq_nonneg _))
  have θp := zero_lt_one.trans_le θ1
  have jp : 0<(J:ℝ) := θp.trans_le (Nat.le_ceil θ)
  have jb := Nat.ceil_lt_add_one θp.le
  change (J:ℝ)<θ+1 at jb
  have jj : (J:ℝ)≤2*θ := by linarith only [jb,θ1]
  have different := (div_pos zero_lt_one jp).trans_le gap
  have st : s≠t := by intro eq;rw [eq,sub_self,abs_zero] at different;exact (lt_irrefl _ different)
  have angle := EvaluationPlane.reciprocalSine n s0 t0 st
  rw [sx,tx] at angle
  change a⁻¹≤8/|((g.A:ℝ)/g.B)-((g.a:ℝ)/g.b)| at angle
  rw [←sx,←tx] at angle
  have invgap := one_div_le_one_div_of_le (div_pos zero_lt_one jp) gap
  rw [one_div_one_div] at invgap
  have apos := (PhysicalPairOmission.angles (g:=g) (n:=n)).1
  change 0<a at apos
  have aa : a⁻¹≤16*θ := by rw [div_eq_mul_one_div] at angle;linarith only [angle,invgap,jj]
  have deg : (3:ℝ)≤mainDegree N := by exact_mod_cast (ActualFieldDegree.rounding _).2.1
  have cost0 : 0≤log (100*(mainDegree N:ℝ)) := log_nonneg (by linarith only [deg])
  have cancel : e*θ^2≤exp (-(1000*rate N)) := by
    dsimp only [e,θ,angleScale,meshCost]
    rw [←exp_nat_mul,←exp_add,exp_le_exp]
    push_cast
    linarith only [cost0,mul_assoc (2:ℝ) ((D N)^(1/6:ℝ)) ((lam N)^2)]
  have mz : 0≤m := Nat.cast_nonneg _
  have sqn := pow_nonneg mz 11
  have ez : 0≤e := (exp_pos _).le
  have angles := pow_le_pow_left₀ (inv_pos.mpr apos).le aa 2
  have radii := mul_le_mul R1 δ1 δ0 (mul_nonneg (by norm_num : (0:ℝ)≤32) sqn)
  have both := mul_le_mul radii angles (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) sqn) (mul_nonneg (mul_nonneg (by norm_num) sqn) ez))
  have normcost := mul_le_mul_of_nonneg_left both (by positivity : 0≤20*Real.pi)
  have kc := mul_le_mul_of_nonneg_left cancel (show 0≤16000000*m^22 by positivity)
  have πp := mul_le_mul_of_nonneg_right pi_le_four (show 0≤2621440*m^22*(e*θ^2) by positivity)
  have endcap := mul_le_mul_of_nonneg_right price (exp_pos (-(1000*rate N))).le
  have e0 : 0≤m^22*(e*θ^2) := by positivity
  change 2*Real.pi*(10*Ro*δ/a^2)≤_
  rw [div_eq_mul_inv,←inv_pow]
  calc
    _ ≤ 16000000*m^22*(e*θ^2) := by nlinarith only [normcost,πp,e0]
    _ ≤ 16000000*m^22*exp (-(1000*rate N)) := kc
    _ ≤ _ := endcap.trans_eq (by rw [←exp_add];congr 1;ring)

end FifthSource

end ShortDescent
#print axioms ShortDescent.highDone
#print axioms ShortDescent.lowStep
#print axioms ShortDescent.finished
#print axioms ShortDescent.depthBound
#print axioms ShortDescent.absorbEnergy
#print axioms ShortDescent.fifthEnergy
#print axioms ShortDescent.fifthFullContent
#print axioms ShortDescent.fifthDensityFloor
#print axioms ShortDescent.fifthAllScores
#print axioms ShortDescent.fifthConditional
#print axioms ShortDescent.fullScoreBudget
#print axioms ShortDescent.fifthNumerator
#print axioms ShortDescent.meshRange
#print axioms ShortDescent.possibleEmptyChild
#print axioms ShortDescent.firstRange
#print axioms ShortDescent.inputIndex
#print axioms ShortDescent.cutoffAtInput
#print axioms ShortDescent.allDivisors
#print axioms ShortDescent.patternFromRH
#print axioms ShortDescent.sieveProducts
#print axioms ShortDescent.sourcePrice
#print axioms ShortDescent.atOnePrime
#print axioms ShortDescent.activeDebit
#print axioms ShortDescent.squareRootSteps

#print axioms ShortDescent.fifthFittedEnergy
#print axioms ShortDescent.fifthOscillation
