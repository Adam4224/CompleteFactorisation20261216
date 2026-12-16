module

public import SamplerTransfer
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! Astra 6.2. Charge the printed coordinate truncation, dyadic
rounding and maximum number of proposals at the actual bit size. -/
noncomputable section
namespace FiniteGaussianCost
open Real Finset BoundedGaussian GaussianFibres SamplerTransfer RootLikelihood
open scoped BigOperators Classical

def radius (σ j : ℕ) := σ*j^10
def points (σ j : ℕ) := Icc (-(radius σ j:ℤ)) (radius σ j:ℤ)
def precision (j : ℕ) : ℝ := 2*(2:ℝ)^(-(16*(j:ℝ)^12))

theorem powerPrice {j : ℝ} (jl : 64≤j) :
    let x := j^10
    64≤x ∧ j≤x ∧ 144≤j^4 ∧ 18*x+12≤exp x ∧ 2*j≤exp x ∧
    2*(2:ℝ)^(-(16*j^12))≤2*exp (-4*x) ∧
    exp (-Real.pi*x^2/2)≤exp (-4*x) ∧ exp (-3*x)≤1/2 := by
  intro x
  have j1 : 1≤j := by linarith only [jl]
  have jx : j≤x := le_self_pow₀ j1 (by decide : 10≠0)
  have xl := jl.trans jx
  have xz : 0≤x := by linarith only [xl]
  have lower := Real.pow_div_factorial_le_exp x xz 2
  norm_num [Nat.factorial] at lower
  have sq := mul_le_mul_of_nonneg_right xl xz
  have budget : 18*x+12≤exp x := by nlinarith only [sq,lower,xl]
  have l2 : (1/2:ℝ)≤log 2 := (show (1/2:ℝ)<0.6931471803 by norm_num).le.trans Real.log_two_gt_d9.le
  have j12 := pow_le_pow_right₀ j1 (by decide : 10≤12)
  have l2p := mul_le_mul_of_nonneg_right l2 (pow_nonneg (zero_le_one.trans j1) 12)
  have small : (2:ℝ)^(-(16*j^12))≤exp (-4*x) := by
    rw [rpow_def_of_pos (by norm_num)];apply exp_le_exp.mpr
    change j^10≤j^12 at j12
    dsimp only [x];nlinarith only [l2p,j12,pow_nonneg (zero_le_one.trans j1) 12]
  have big := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (sq_nonneg x)
  have e1 : exp (-3*x)≤1/2 := by
    rw [show -3*x=-(3*x) by ring,exp_neg,←one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith only [add_one_le_exp (3*x),xl]
  exact ⟨xl,jx,(by norm_num : (144:ℝ)≤64^4).trans (pow_le_pow_left₀ (by norm_num) jl 4),budget,
    by linarith only [budget,xl,jx],mul_le_mul_of_nonneg_left small (by norm_num),
    exp_le_exp.mpr (by nlinarith only [big,sq,xl]),e1⟩

theorem product (j σ D : ℕ) (jl : 64≤j) (sp : 0<σ) (dj : D≤j)
    (w : ℤ→ℝ) (M : ℝ) (M0 : (points σ j).card≤M) (M1 : M≤6*(radius σ j:ℝ))
    (nz : ∀a∈points σ j,0≤w a)
    (rounds : ∀a∈points σ j,0≤gaussian σ a-w a ∧ gaussian σ a-w a≤precision j)
    (f : List (Option ℤ)→ℝ) (test : ∀l,0≤f l ∧ f l≤1) :
    |vector (draw (points σ j) w M (j^24)) D f-vector (ideal σ) D f|≤exp (-((j:ℝ)^10)) := by
  let x := (j:ℝ)^10
  let S := points σ j
  let L := total (σ:ℝ)
  let B := ∑z∈S,w z
  have jr : (64:ℝ)≤j := by exact_mod_cast jl
  obtain ⟨xl,jx,j4,eb,dub,round,tailb,small⟩ := powerPrice jr
  change 64≤x at xl
  change (j:ℝ)≤x at jx
  change 18*x+12≤exp x at eb
  change 2*(j:ℝ)≤exp x at dub
  change precision j≤2*exp (-4*x) at round
  change exp (-Real.pi*x^2/2)≤exp (-4*x) at tailb
  change exp (-3*x)≤1/2 at small
  have sr : (1:ℝ)≤σ := by exact_mod_cast sp
  have spos : 0<(σ:ℝ) := Nat.cast_pos.mpr sp
  have xz : 0≤x := by positivity
  have raw := coarseTotal sr
  change (σ:ℝ)/3≤L ∧ L≤2*(σ:ℝ) at raw
  have Lp : 0<L := (by linarith only [spos] : 0<(σ:ℝ)/3).trans_le raw.1
  have rad : (radius σ j:ℝ)=(σ:ℝ)*x := by simp [radius,x]
  have card : (S.card:ℝ)=2*((σ:ℝ)*x)+1 := by
    dsimp only [S,points]
    rw [Int.card_Icc]
    have id : (↑(radius σ j):ℤ)+1- -↑(radius σ j)=↑(2*radius σ j+1:ℕ) := by push_cast;ring
    rw [id,Int.toNat_natCast];push_cast;rw [rad]
  have rc := BoundedGaussian.roundedMass σ (radius σ j) sp w (precision j) rounds
  change L-B≤(S.card:ℝ)*precision j+12*exp (-Real.pi*((radius σ j:ℝ)/σ)^2/2)*L at rc
  rw [rad,mul_div_cancel_left₀ x spos.ne'] at rc
  have one : 1≤(σ:ℝ)*x := by simpa only [one_mul] using mul_le_mul sr (by linarith only [xl] : 1≤x) zero_le_one spos.le
  have cardU : (S.card:ℝ)≤3*(σ:ℝ)*x := by nlinarith only [card,one]
  have sL : (σ:ℝ)≤3*L := by linarith only [raw.1]
  have cdL : (S.card:ℝ)≤9*x*L := cardU.trans (by nlinarith only [mul_le_mul_of_nonneg_right sL xz])
  let e := exp (-4*x)
  have ep : 0≤e := (exp_pos _).le
  have rm := mul_le_mul_of_nonneg_left round (Nat.cast_nonneg S.card : (0:ℝ)≤S.card)
  have rd := mul_le_mul_of_nonneg_right cdL (show 0≤2*e by linarith only [ep])
  have tb := mul_le_mul_of_nonneg_right tailb Lp.le
  have cost : L-B≤(18*x+12)*e*L := by
    change (S.card:ℝ)*precision j≤(S.card:ℝ)*(2*e) at rm
    change _≤e*L at tb
    nlinarith only [rc,rm,rd,tb]
  have expId : exp x*e=exp (-3*x) := by dsimp only [e];rw [←exp_add];congr 1;ring
  have paid := (mul_le_mul_of_nonneg_right eb ep).trans_eq expId
  have charge := cost.trans (mul_le_mul_of_nonneg_right paid Lp.le)
  have rate := (div_le_iff₀ Lp).mpr charge
  have bpos : 0<B := by linarith only [charge,mul_le_mul_of_nonneg_right small Lp.le,Lp]
  have blo : (σ:ℝ)/6≤B := by linarith only [charge,mul_le_mul_of_nonneg_right small Lp.le,raw.1]
  have dom (a) (ha : a∈S) := sub_nonneg.mp (rounds a ha).1
  have max1 (a : ℤ) : gaussian σ a≤1 := exp_le_one_iff.mpr (by nlinarith only [mul_nonneg Real.pi_pos.le (sq_nonneg ((a:ℝ)/σ))])
  have cap : B≤M := ((sum_le_sum (s:=S) (fun a ha => (dom a ha).trans (max1 a))).trans_eq (by simp [S])).trans M0
  have Mp := bpos.trans_le cap
  have Mσ : M≤6*((σ:ℝ)*x) := rad ▸ M1
  have js : 144*x^2≤(j:ℝ)^24 := by
    convert mul_le_mul_of_nonneg_right j4 (sq_nonneg x) using 1
    dsimp only [x];ring
  have fat : 4*x*M≤(j:ℝ)^24*B := by
    have l := mul_le_mul_of_nonneg_left Mσ (by positivity : 0≤4*x)
    have r := mul_le_mul js blo (by positivity) (pow_nonneg (Nat.cast_nonneg j) 24)
    nlinarith only [l,r]
  have exhaust : exp (-((j^24:ℕ):ℝ)*(B/M))≤e := by
    change _≤exp (-4*x);apply exp_le_exp.mpr
    rw [Nat.cast_pow,neg_mul,show -4*x=-(4*x) by ring,neg_le_neg_iff,←mul_div_assoc]
    exact (le_div_iff₀ Mp).mpr fat
  have taken := productTransfer sr S w M (j^24) nz dom bpos cap D f test
  have e3 : e≤exp (-3*x) := exp_le_exp.mpr (by linarith only [xz])
  have bound := (mul_le_mul_of_nonneg_left (add_le_add rate (exhaust.trans e3)) (Nat.cast_nonneg D : (0:ℝ)≤D)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr dj : (D:ℝ)≤j) (add_nonneg (exp_pos _).le (exp_pos _).le))
  have endB := mul_le_mul_of_nonneg_right dub (exp_pos (-3*x)).le
  rw [←exp_add,show x+-3*x= -2*x by ring] at endB
  apply taken.trans (bound.trans ?_)
  apply le_trans _ (exp_le_exp.mpr (by linarith only [xz]) : exp (-2*x)≤exp (-x))
  nlinarith only [endB]
end FiniteGaussianCost
#print axioms FiniteGaussianCost.product
