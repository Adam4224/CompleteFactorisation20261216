module

public import TiltedLocalCount

@[expose] public section

/-! Astra 6.2. Prefix normalization of the original integer count by
telescoping the local estimate. All summands have the same saddle. -/
noncomputable section
namespace TiltedPrefix
open Real Finset Filter TiltedPrimeBand TiltedLimits TiltedEuler TiltedFourier TiltedUnweight
open TiltedIntervalMass TiltedPhysicalDensity TiltedLocalCount DyadicSaddle SmoothRatios
open scoped BigOperators Classical Topology

def target (y : ℕ) (β s t : ℝ) := multiple y β t*scale s/β
def tolerance (u : ℝ) := error u+3/u

theorem targetPos (y : ℕ) {β s : ℝ} (bp : 0<β) (sp : 0<s) (t : ℝ) :
    0<target y β s t := div_pos (mul_pos (mul_pos (partitionPos y bp) (Real.exp_pos _))
      (one_div_pos.mpr (mul_pos (Real.sqrt_pos.mpr (by positivity)) sp))) bp

theorem shiftM (y : ℕ) (β t z : ℝ) : multiple y β (t+z)=multiple y β t*Real.exp (β*z) := by
  unfold multiple;rw [mul_add,Real.exp_add];ring

theorem shiftA (y : ℕ) (β s t z : ℝ) : target y β s (t+z)=target y β s t*Real.exp (β*z) := by
  unfold target;rw [shiftM];ring

theorem blockComparison (y : ℕ) {β s l w u : ℝ} (bp : 0<β) (bo : β≤1) (sp : 0<s)
    (wp : 0<w) (u1 : 1≤u) (wu : w≤1/u) :
    let R := reference y β l w s
    let V := target y β s (l+w)-target y β s l
    R≤V ∧ V≤R*(1+2/u) := by
  intro R V
  have up := zero_lt_one.trans_le u1
  have low := Real.add_one_le_exp (β*w)
  have other := Real.one_sub_le_exp_neg (β*w)
  have ep := Real.exp_pos (β*w)
  have h := mul_le_mul_of_nonneg_right other ep.le
  rw [Real.exp_neg,sub_mul,one_mul,inv_mul_cancel₀ ep.ne'] at h
  have t := (mul_le_of_le_one_left wp.le bo).trans wu
  have az := mul_nonneg bp.le wp.le
  have aw : |β*w|≤1 := by rw [abs_of_nonneg az];exact t.trans ((div_le_iff₀ up).mpr (by simpa using u1))
  have expHi := (le_abs_self (Real.exp (β*w)-1)).trans (Real.abs_exp_sub_one_le aw)
  rw [abs_of_nonneg az] at expHi
  have upper : Real.exp (β*w)≤1+2/u := by linarith only [expHi,t,show 2/u=2*(1/u) by ring]
  have p := mul_le_mul_of_nonneg_left upper az
  have core : R=target y β s l*(β*w) := by dsimp only [R,reference,target];field_simp [bp.ne'] <;> ring
  have delta : V=target y β s l*(Real.exp (β*w)-1) := by dsimp only [V];rw [shiftA];ring
  rw [core,delta]
  have pos := (targetPos y bp sp l).le
  constructor
  · exact mul_le_mul_of_nonneg_left (by linarith only [low]) pos
  · rw [mul_assoc]
    have d : Real.exp (β*w)-1≤ β*w*Real.exp (β*w) := by linarith only [h]
    exact mul_le_mul_of_nonneg_left (d.trans p) pos

theorem blockError (y : ℕ) {β s l w u : ℝ} (bp : 0<β) (bo : β≤1) (sp : 0<s)
    (wp : 0<w) (u1 : 1≤u) (wu : w≤1/u)
    (localBd : |count y l (l+w)-reference y β l w s|≤reference y β l w s*error u) :
    let V := target y β s (l+w)-target y β s l
    |count y l (l+w)-V|≤V*(error u+2/u) := by
  intro V
  let R := reference y β l w s
  have pos := errorNonneg (zero_lt_one.trans_le u1)
  obtain ⟨low,high⟩ := blockComparison y bp bo sp wp u1 wu
  have dist : |R-V|≤R*(2/u) := by
    rw [abs_of_nonpos (sub_nonpos.mpr low)]
    change V≤R*(1+2/u) at high
    linarith only [high,show R*(1+2/u)=R+R*(2/u) by ring]
  have z := (abs_add_le (count y l (l+w)-R) (R-V)).trans (add_le_add localBd dist)
  rw [sub_add_sub_cancel,←mul_add] at z
  exact z.trans (mul_le_mul_of_nonneg_right low (add_nonneg pos (by positivity)))

theorem blocks (y : ℕ) {β s t w u : ℝ} (bp : 0<β) (bo : β≤1) (sp : 0<s)
    (wp : 0<w) (u1 : 1≤u) (wu : w≤1/u) (k : ℕ)
    (localBd : ∀j : ℕ,j<k →
      let l := t-((j:ℝ)+1)*w
      |count y l (l+w)-reference y β l w s|≤reference y β l w s*error u) :
    let low := t-(k:ℝ)*w
    let Δ := target y β s t-target y β s low
    |(Ψ y (Real.exp t)-Ψ y (Real.exp low))-Δ|≤Δ*(error u+2/u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let l := t-((k:ℝ)+1)*w
    let mid := t-(k:ℝ)*w
    have id : l+w=mid := by dsimp only [l,mid];ring
    have h := ih (fun j hj => localBd j (Nat.lt_trans hj (Nat.lt_succ_self _)))
    have last := blockError y bp bo sp wp u1 wu (localBd k (Nat.lt_succ_self _))
    dsimp only at h last ⊢
    change |count y l (l+w)-(target y β s (l+w)-target y β s l)|≤_ at last
    change |(Ψ y (Real.exp t)-Ψ y (Real.exp mid))-(target y β s t-target y β s mid)|≤_ at h
    rw [id] at last
    rw [Nat.cast_succ]
    change |(Ψ y (Real.exp t)-Ψ y (Real.exp l))-(target y β s t-target y β s l)|≤_
    have sum := (abs_add_le ((Ψ y (Real.exp t)-Ψ y (Real.exp mid))-(target y β s t-target y β s mid))
      (count y l mid-(target y β s mid-target y β s l))).trans (add_le_add h last)
    unfold count at sum
    convert sum using 1
    · congr 1;ring
    · ring

theorem lowEnd (y : ℕ) {β s t J u : ℝ} (bp : 1/2≤β) (bo : β≤1) (sp : 0<s)
    (ul : 2048≤u) (sv : s≤u^5) (cut : 16*Real.log u≤J) :
    |Ψ y (Real.exp (t-J))-target y β s (t-J)|≤target y β s t/u := by
  have up : 0<u := by linarith only [ul]
  have u1 : 1≤u := by linarith only [ul]
  have bpos : 0<β := by linarith only [bp]
  have lu := Real.log_nonneg u1
  have Jz : 0≤J := (mul_nonneg (by norm_num) lu).trans cut
  have ex := Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right bp Jz,cut] : β*(-J)≤ -(8*Real.log u))
  rw [Real.exp_neg,show (8:ℝ)*Real.log u=(8:ℕ)*Real.log u by norm_num,Real.exp_nat_mul,Real.exp_log up] at ex
  have κ := (Real.sqrt_le_left (by norm_num : (0:ℝ)≤3)).mpr (by linarith only [Real.pi_le_four] : 2*Real.pi≤(3:ℝ)^2)
  have κp := Real.sqrt_pos.mpr (show 0<2*Real.pi by positivity)
  have op : 0≤multiple y β t := mul_nonneg (partitionPos y bpos).le (Real.exp_pos _).le
  have ar := (targetPos y bpos sp t).le
  have aa := (targetPos y bpos sp (t-J)).le
  have pp : 0≤Ψ y (Real.exp (t-J)) := Nat.cast_nonneg _
  have sum := abs_sub (Ψ y (Real.exp (t-J))) (target y β s (t-J))
  rw [abs_of_nonneg pp,abs_of_nonneg aa] at sum
  apply sum.trans ((add_le_add_left (prefixUpper y bpos (t-J)) _).trans _)
  rw [sub_eq_add_neg,shiftM,shiftA,←add_mul]
  have price : multiple y β t+target y β s t≤target y β s t*(3*u^5+1) := by
    have a := mul_le_mul κ sv sp.le (by norm_num : (0:ℝ)≤3)
    have inv : 1≤scale s*(3*u^5) := by
      rw [scale,one_div_mul_eq_div,le_div_iff₀ (mul_pos κp sp),one_mul];exact a
    have p := mul_le_mul_of_nonneg_left inv op
    have core : multiple y β t≤target y β s t*(3*u^5) := by
      have bet := mul_le_mul_of_nonneg_left bo op
      dsimp only [target];rw [div_mul_eq_mul_div,le_div_iff₀ bpos]
      nlinarith only [p,bet]
    nlinarith only [core]
  have tail := mul_le_mul price ex (Real.exp_pos _).le (mul_nonneg ar (by positivity))
  apply tail.trans
  have u2 : (4:ℝ)≤u^2 := by nlinarith only [ul,sq_nonneg (u-2)]
  have pow5 := one_le_pow₀ (n := 5) u1
  have scaleB : (3*u^5+1)*(u^8)⁻¹≤1/u := by
    rw [←div_eq_mul_inv,div_le_div_iff₀ (pow_pos up _) up]
    have nine := mul_le_mul_of_nonneg_right u2 (pow_nonneg up.le 6)
    have one := mul_le_mul_of_nonneg_right pow5 up.le
    nlinarith only [nine,one]
  rw [mul_assoc,div_eq_mul_one_div];exact mul_le_mul_of_nonneg_left scaleB ar

end TiltedPrefix
#print axioms TiltedPrefix.blocks
#print axioms TiltedPrefix.lowEnd
